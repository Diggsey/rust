//@ compile-flags: -Znext-solver
//@ edition: 2024

use std::cell::Cell;
use std::rc::Rc;

fn is_send<T: Send>(_: T) {}

async fn tick() {}

async fn hold<T>(x: T) {
    tick().await;
    drop(x);
}

async fn a(n: u32) {
    if n > 0 {
        Box::pin(b(n - 1)).await
    }
}

async fn b(n: u32) {
    let rc = Rc::new(1);
    tick().await;
    drop(rc);
    a(n).await
}

fn main() {
    is_send(hold(&Cell::new(1)));
    //~^ ERROR `Cell<{integer}>` cannot be shared between threads safely
    is_send(a(1));
    //~^ ERROR future cannot be sent between threads safely
}
