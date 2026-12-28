//@ compile-flags: -Znext-solver
//@ edition: 2024
//@ check-pass

// Whether an async body implements an auto trait is computed once per function, so
// recursion with ever-growing arguments is fine as long as the clauses don't grow.

use std::future::Future;
use std::sync::Arc;

fn is_send<T: Send>(_: T) {}

async fn tick() {}

async fn grow<T>(x: T) {
    tick().await;
    Box::pin(grow(vec![x])).await
}

async fn hold<T>(x: T) {
    tick().await;
    drop(x);
}

async fn run<F: Future>(f: F) -> F::Output {
    tick().await;
    f.await
}

fn only_vec_is_send<T>(x: Vec<T>)
where
    Vec<T>: Send,
{
    is_send(hold(x));
}

fn main() {
    is_send(grow(1u8));
    is_send(run(run(hold(Arc::new(1u8)))));
    only_vec_is_send(vec![1u8]);
}
