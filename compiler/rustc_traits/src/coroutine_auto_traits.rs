//! Computes the conditions under which the witness of a coroutine implements an auto trait.
//!
//! Proving an auto trait for an async body looks through everything it awaits, which nests
//! as deeply as the async call graph. We instead look at each body once, with its generic
//! parameters left as is, and only keep the clauses which depend on its caller.
//!
//! All types handled here have their regions erased. We only replace these with bound
//! regions in the final result, using a separate region for each occurrence. This may be
//! stricter than necessary, so failing to prove these clauses does not mean that the
//! coroutine doesn't implement the trait.

use std::ops::ControlFlow;

use rustc_attr_ir::lang_items::LangItem;
use rustc_data_structures::fx::{FxHashSet, FxIndexMap, FxIndexSet};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_infer::infer::TyCtxtInferExt;
use rustc_infer::traits::{Obligation, ObligationCause};
use rustc_middle::ty::{
    self, GenericArgs, Ty, TyCtxt, TypeFlags, TypeVisitableExt, Upcast, fold_regions,
};
use rustc_trait_selection::traits::query::evaluate_obligation::InferCtxtExt;

/// Recursive async functions may require infinitely many clauses, e.g. `T: Send`,
/// `T::Next: Send`, `<T::Next as Step>::Next: Send` and so on. Give up in this case.
const MAX_CLAUSES: usize = 256;
const MAX_TYPES: usize = 1 << 14;

type Node = (DefId, DefId);

struct Walk<'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    todo: Vec<(DefId, Ty<'tcx>)>,
    seen: FxHashSet<(DefId, Ty<'tcx>)>,
    clauses: FxIndexSet<ty::Clause<'tcx>>,
}

impl<'tcx> Walk<'tcx> {
    fn new(tcx: TyCtxt<'tcx>, def_id: DefId) -> Self {
        Walk {
            tcx,
            typing_env: ty::TypingEnv::non_body_analysis(tcx, def_id),
            todo: vec![],
            seen: Default::default(),
            clauses: Default::default(),
        }
    }

    /// Whether the clause is known to hold regardless of where the coroutine is used.
    fn holds_globally(&self, clause: ty::Clause<'tcx>) -> bool {
        !clause.has_type_flags(
            TypeFlags::HAS_PARAM | TypeFlags::HAS_TY_OPAQUE | TypeFlags::HAS_TY_CORO,
        ) && self.tcx.clause_holds_globally(bind_erased_regions(self.tcx, clause))
    }

    fn push(&mut self, trait_def_id: DefId, ty: Ty<'tcx>) {
        let ty = ty::set_aliases_to_non_rigid(self.tcx, ty).skip_norm_wip();
        let ty = self.tcx.erase_and_anonymize_regions(ty);
        if self.seen.insert((trait_def_id, ty)) {
            self.todo.push((trait_def_id, ty));
        }
    }

    fn push_clause(&mut self, clause: ty::Clause<'tcx>) {
        if let Some(pred) = clause.as_trait_clause()
            && pred.polarity() == ty::ClausePolarity::Positive
            && self.tcx.trait_is_auto(pred.def_id())
            && let Some(pred) = pred.no_bound_vars()
        {
            self.push(pred.def_id(), pred.self_ty());
        } else {
            let clause = ty::set_aliases_to_non_rigid(self.tcx, clause).skip_norm_wip();
            let clause = self.tcx.erase_and_anonymize_regions(clause);
            if !self.holds_globally(clause) {
                self.clauses.insert(clause);
            }
        }
    }

    fn keep(&mut self, trait_def_id: DefId, ty: Ty<'tcx>) {
        self.clauses.insert(ty::TraitRef::new(self.tcx, trait_def_id, [ty]).upcast(self.tcx));
    }

    /// Adds the clauses of another coroutine, instantiated with `args`.
    fn push_instantiated(
        &mut self,
        clauses: impl IntoIterator<Item = ty::Clause<'tcx>>,
        args: GenericArgs<'tcx>,
    ) {
        for clause in clauses {
            if clause.has_param() {
                let clause = ty::EarlyBinder::bind(self.tcx, clause);
                self.push_clause(clause.instantiate(self.tcx, args).skip_norm_wip());
            } else {
                self.clauses.insert(clause);
            }
        }
    }

    /// Replaces types with their constituent types until only clauses remain which cannot be
    /// simplified. Opaque types and coroutines are handled by `leaf`.
    fn run(
        &mut self,
        mut leaf: impl FnMut(&mut Self, DefId, Ty<'tcx>) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        while let Some((trait_def_id, ty)) = self.todo.pop() {
            if self.seen.len() > MAX_TYPES || self.clauses.len() > MAX_CLAUSES {
                return ControlFlow::Break(());
            }
            self.step(trait_def_id, ty, &mut leaf)?;
        }
        ControlFlow::Continue(())
    }

    fn step(
        &mut self,
        trait_def_id: DefId,
        ty: Ty<'tcx>,
        leaf: &mut impl FnMut(&mut Self, DefId, Ty<'tcx>) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        let tcx = self.tcx;
        // Prefer using the trait solver for types which don't depend on the generics of the
        // coroutine, as it caches the result for everything they contain.
        if let ty::Adt(..) | ty::Dynamic(..) | ty::Ref(..) | ty::Alias(..) = ty.kind()
            && self.holds_globally(ty::TraitRef::new(tcx, trait_def_id, [ty]).upcast(tcx))
        {
            return ControlFlow::Continue(());
        }

        match ty.kind() {
            ty::Error(_) => return ControlFlow::Continue(()),
            ty::Alias(_, ty::AliasTy { kind: ty::Opaque { def_id }, .. }) => {
                let implied = tcx
                    .item_self_bounds(def_id)
                    .skip_binder()
                    .iter()
                    .any(|c| c.as_trait_clause().is_some_and(|c| c.def_id() == trait_def_id));
                return if implied {
                    ControlFlow::Continue(())
                } else {
                    leaf(self, trait_def_id, ty)
                };
            }
            // The associated types of opaque types are often opaque types themselves.
            ty::Alias(_, ty::AliasTy { kind: ty::Projection { .. }, .. }) => {
                match tcx.try_normalize_erasing_regions(self.typing_env, ty::Unnormalized::new(ty))
                {
                    Ok(normalized)
                        if !matches!(
                            normalized.kind(),
                            ty::Alias(_, ty::AliasTy { kind: ty::Projection { .. }, .. })
                        ) =>
                    {
                        self.push(trait_def_id, normalized)
                    }
                    _ => self.keep(trait_def_id, ty),
                }
                return ControlFlow::Continue(());
            }
            ty::Dynamic(data, _) if data.auto_traits().any(|def_id| def_id == trait_def_id) => {
                return ControlFlow::Continue(());
            }
            ty::Dynamic(..)
            | ty::Alias(..)
            | ty::Param(_)
            | ty::Foreign(_)
            | ty::Placeholder(_)
            | ty::Bound(..)
            | ty::Infer(_)
            | ty::UnsafeBinder(_)
            | ty::View(..) => {
                self.keep(trait_def_id, ty);
                return ControlFlow::Continue(());
            }
            _ => {}
        }

        let mut impls = vec![];
        tcx.for_each_impl_reject_via_simplified_self_ty(trait_def_id, ty, |impl_def_id| {
            impls.push(impl_def_id)
        });
        if !impls.is_empty() {
            if let [impl_def_id] = impls[..]
                && let Some(clauses) = self.impl_clauses(impl_def_id, ty)
            {
                for clause in clauses {
                    self.push_clause(clause);
                }
            } else {
                self.keep(trait_def_id, ty);
            }
            return ControlFlow::Continue(());
        }

        if tcx.trait_def(trait_def_id).safety.is_unsafe() && ty.has_unsafe_fields() {
            self.keep(trait_def_id, ty);
            return ControlFlow::Continue(());
        }

        match ty.kind() {
            ty::Bool
            | ty::Char
            | ty::Int(_)
            | ty::Uint(_)
            | ty::Float(_)
            | ty::Str
            | ty::Never
            | ty::FnDef(..)
            | ty::FnPtr(..) => {}
            ty::RawPtr(ty, _)
            | ty::Ref(_, ty, _)
            | ty::Pat(ty, _)
            | ty::Array(ty, _)
            | ty::Slice(ty) => self.push(trait_def_id, ty),
            ty::Tuple(tys) => tys.iter().for_each(|ty| self.push(trait_def_id, ty)),
            ty::Closure(_, args) => {
                self.push(trait_def_id, args.as_closure().tupled_upvars_ty());
            }
            ty::CoroutineClosure(_, args) => {
                self.push(trait_def_id, args.as_coroutine_closure().tupled_upvars_ty());
            }
            ty::Adt(def, args) if def.is_phantom_data() => {
                self.push(trait_def_id, args.type_at(0));
            }
            ty::Adt(def, args) => {
                for field in def.all_fields() {
                    let ty = tcx.type_of(field.did).instantiate(tcx, args).skip_norm_wip();
                    self.push(trait_def_id, ty);
                }
            }
            ty::Coroutine(..) | ty::CoroutineWitness(..) => return leaf(self, trait_def_id, ty),
            _ => unreachable!("handled above: {ty:?}"),
        }
        ControlFlow::Continue(())
    }

    /// The where-clauses which have to hold for `impl_def_id` to apply to `ty`. Returns `None`
    /// unless the impl is known to apply to `ty` as long as these do.
    fn impl_clauses(&self, impl_def_id: DefId, ty: Ty<'tcx>) -> Option<Vec<ty::Clause<'tcx>>> {
        let tcx = self.tcx;
        if tcx.impl_polarity(impl_def_id) != ty::ImplPolarity::Positive {
            return None;
        }

        // Check that the impl uses a different parameter for each argument.
        let impl_ty = tcx.impl_trait_ref(impl_def_id).skip_binder().self_ty();
        let pairs: Vec<(ty::GenericArg<'tcx>, ty::GenericArg<'tcx>)> =
            match (impl_ty.kind(), ty.kind()) {
                (ty::Adt(a, a_args), ty::Adt(b, b_args)) if a == b => {
                    a_args.iter().zip(b_args.iter()).collect()
                }
                (ty::Ref(a_re, a, a_mutbl), ty::Ref(b_re, b, b_mutbl)) if a_mutbl == b_mutbl => {
                    vec![(a_re.into(), b_re.into()), (a.into(), b.into())]
                }
                _ => return None,
            };
        let mut args = vec![None; tcx.generics_of(impl_def_id).count()];
        for (param, arg) in pairs {
            let index = match param.kind() {
                ty::GenericArgKind::Lifetime(re) => match re.kind() {
                    ty::ReEarlyParam(param) => param.index,
                    _ => return None,
                },
                ty::GenericArgKind::Type(ty) => match ty.kind() {
                    ty::Param(param) => param.index,
                    _ => return None,
                },
                ty::GenericArgKind::Const(ct) => match ct.kind() {
                    ty::ConstKind::Param(param) => param.index,
                    _ => return None,
                },
            };
            if args[index as usize].replace(arg).is_some() {
                return None;
            }
        }
        let args = args.into_iter().collect::<Option<Vec<_>>>()?;

        // Sizedness bounds already have to hold for `ty` to be well-formed.
        let assumed: Vec<_> = match ty.kind() {
            ty::Adt(def, args) => tcx
                .clauses_of(def.did())
                .instantiate(tcx, args)
                .clauses
                .into_iter()
                .map(|clause| clause.skip_norm_wip())
                .collect(),
            _ => vec![],
        };
        let is_assumed = |clause: &ty::Clause<'tcx>| {
            let Some(trait_def_id) = clause.as_trait_clause().map(|c| c.def_id()) else {
                return false;
            };
            let is_ref = ty.is_ref();
            (tcx.is_lang_item(trait_def_id, LangItem::Sized) && assumed.contains(clause))
                || (tcx.is_lang_item(trait_def_id, LangItem::MetaSized)
                    && (is_ref || assumed.contains(clause)))
                || (tcx.is_lang_item(trait_def_id, LangItem::PointeeSized)
                    && (is_ref || assumed.contains(clause)))
        };
        Some(
            tcx.clauses_of(impl_def_id)
                .instantiate(tcx, tcx.mk_args(&args))
                .clauses
                .into_iter()
                .map(|clause| clause.skip_norm_wip())
                .filter(|clause| !is_assumed(clause))
                .collect(),
        )
    }
}

/// Simplifies the types held by a single coroutine, without looking into opaque types and other
/// coroutines. The result has its regions erased.
pub(crate) fn coroutine_own_auto_trait_clauses<'tcx>(
    tcx: TyCtxt<'tcx>,
    (def_id, trait_def_id): (DefId, DefId),
) -> Option<ty::Clauses<'tcx>> {
    let mut walk = Walk::new(tcx, def_id);
    if let Some(layout) = tcx.mir_coroutine_witnesses(def_id) {
        for decl in layout.field_tys.iter().filter(|decl| !decl.ignore_for_traits) {
            walk.push(trait_def_id, decl.ty);
        }
    }
    let result = walk.run(|walk, trait_def_id, ty| {
        walk.keep(trait_def_id, ty);
        ControlFlow::Continue(())
    });
    result.is_continue().then(|| tcx.mk_clauses_from_iter(walk.clauses.into_iter()))
}

#[derive(Default)]
struct NodeState<'tcx> {
    clauses: FxIndexSet<ty::Clause<'tcx>>,
    /// The coroutines whose clauses depend on the clauses of this one.
    users: FxIndexSet<Node>,
}

/// See the module documentation. Returns `None` if there's no such list of clauses or if
/// computing it requires the hidden type of anything in `defining_scope`, as that
/// would result in a query cycle.
pub(crate) fn coroutine_auto_trait_clauses<'tcx>(
    tcx: TyCtxt<'tcx>,
    (def_id, trait_def_id, defining_scope): (DefId, DefId, &'tcx ty::List<LocalDefId>),
) -> Option<ty::Clauses<'tcx>> {
    let in_scope =
        |def_id: DefId| def_id.as_local().is_some_and(|def_id| defining_scope.contains(&def_id));

    // Coroutines may be mutually recursive. As auto traits are coinductive, we start by assuming
    // that every coroutine implements the trait and add clauses until reaching a fixpoint.
    let root = (def_id, trait_def_id);
    let mut nodes = FxIndexMap::<Node, NodeState<'tcx>>::default();
    nodes.insert(root, NodeState::default());
    let mut todo = FxIndexSet::from_iter([root]);
    while let Some(node) = todo.pop() {
        let mut walk = Walk::new(tcx, node.0);
        for clause in tcx.coroutine_own_auto_trait_clauses(node)? {
            walk.push_clause(clause);
        }
        let result = walk.run(|walk, trait_def_id, ty| {
            match ty.kind() {
                ty::Alias(_, ty::AliasTy { kind: ty::Opaque { def_id: opaque }, args, .. }) => {
                    if in_scope(opaque) {
                        return ControlFlow::Break(());
                    }
                    let ty = tcx.type_of(opaque).instantiate(tcx, args).skip_norm_wip();
                    walk.push(trait_def_id, ty);
                }
                ty::Coroutine(coroutine, args) => {
                    if in_scope(coroutine) {
                        return ControlFlow::Break(());
                    }
                    if tcx.is_lang_item(trait_def_id, LangItem::Unpin) {
                        walk.keep(trait_def_id, ty);
                        return ControlFlow::Continue(());
                    }
                    walk.push(trait_def_id, args.as_coroutine().tupled_upvars_ty());
                    walk.push(
                        trait_def_id,
                        Ty::new_coroutine_witness_for_coroutine(tcx, coroutine, args),
                    );
                }
                ty::CoroutineWitness(coroutine, args) => {
                    let callee = (coroutine, trait_def_id);
                    if coroutine.krate != def_id.krate {
                        // Crates cannot be mutually recursive.
                        let key = (coroutine, trait_def_id, ty::List::empty());
                        if let Some(clauses) = tcx.coroutine_auto_trait_clauses(key) {
                            let clauses = clauses.iter().map(|clause| {
                                let kind = tcx.instantiate_bound_regions_with_erased(clause.kind());
                                kind.upcast(tcx)
                            });
                            walk.push_instantiated(clauses, args);
                        } else {
                            walk.keep(trait_def_id, ty);
                        }
                    } else {
                        let state = nodes.entry(callee).or_insert_with(|| {
                            todo.insert(callee);
                            NodeState::default()
                        });
                        state.users.insert(node);
                        walk.push_instantiated(state.clauses.iter().copied(), args);
                    }
                }
                _ => unreachable!("unexpected leaf {ty:?}"),
            }
            ControlFlow::Continue(())
        });
        if result.is_break() {
            return None;
        }

        let state = &mut nodes[&node];
        let prev_len = state.clauses.len();
        state.clauses.extend(walk.clauses);
        if state.clauses.len() > MAX_CLAUSES {
            return None;
        }
        if state.clauses.len() != prev_len {
            todo.extend(state.users.iter().copied());
        }
    }

    let clauses = nodes[&root].clauses.iter().map(|&clause| bind_erased_regions(tcx, clause));
    Some(tcx.mk_clauses_from_iter(clauses))
}

pub(crate) fn clause_holds_globally<'tcx>(tcx: TyCtxt<'tcx>, clause: ty::Clause<'tcx>) -> bool {
    let infcx = tcx.infer_ctxt().build(ty::TypingMode::non_body_analysis());
    infcx.predicate_must_hold_considering_regions(&Obligation::new(
        tcx,
        ObligationCause::dummy(),
        ty::ParamEnv::empty(),
        clause,
    ))
}

fn bind_erased_regions<'tcx>(tcx: TyCtxt<'tcx>, clause: ty::Clause<'tcx>) -> ty::Clause<'tcx> {
    let kind = clause.kind();
    let mut vars = kind.bound_vars().to_vec();
    let kind = fold_regions(tcx, kind.skip_binder(), |re, debruijn| {
        if !re.is_erased() {
            return re;
        }
        let var = ty::BoundVar::from_usize(vars.len());
        vars.push(ty::BoundVariableKind::Region(ty::BoundRegionKind::Anon));
        let bound = ty::BoundRegion { var, kind: ty::BoundRegionKind::Anon };
        ty::Region::new_bound(tcx, debruijn, bound)
    });
    ty::Binder::bind_with_vars(kind, tcx.mk_bound_variable_kinds(&vars)).upcast(tcx)
}
