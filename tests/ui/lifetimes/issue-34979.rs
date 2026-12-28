//! Regression test for <https://github.com/rust-lang/rust/issues/34979>.

//@ revisions: current next
//@ ignore-compare-mode-next-solver (explicit revisions)
//@[next] compile-flags: -Znext-solver
//@[next] check-pass

trait Foo {}
impl<'a, T> Foo for &'a T {}

struct Ctx<'a>(&'a ())
where
    &'a (): Foo, //[current]~ ERROR: type annotations needed
    &'static (): Foo;

fn main() {}
