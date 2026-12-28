//@ compile-flags: -Znext-solver
//@ edition: 2024

// The regions of the types held by an async body are unknown, so this must not use an
// impl which only holds for some of them.

use std::marker::PhantomData;

struct OnlyStatic<'a>(PhantomData<(*const u8, &'a u8)>);
unsafe impl Send for OnlyStatic<'static> {}

fn is_send<T: Send>(_: T) {}

async fn tick() {}

async fn hold<'a>(_: &'a u8) {
    let x: OnlyStatic<'a> = OnlyStatic(PhantomData);
    tick().await;
    drop(x);
}

fn main() {
    let x = 1;
    is_send(hold(&x));
    //~^ ERROR higher-ranked lifetime error
}
