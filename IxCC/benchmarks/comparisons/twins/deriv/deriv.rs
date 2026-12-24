// IxCC benchmark twin, safe Rust (Rc expression AST): fixture `deriv` (rung K3).
//
// Ports IxCC/benchmarks/fixtures/deriv/Deriv.lean and deriv.c:
// symbolic differentiation of `x^x` `n` times with bottom-up algebraic
// simplification (`mk_add`, `mk_mul`, `mk_pow`, `mk_ln`, `mk_inv`), using
// `std::rc::Rc` with iterative `Drop` (zero memory leaks).

use std::env;
use std::mem;
use std::process;
use std::rc::Rc;

enum ExprKind {
    Val(u64),
    Var,
    Add(Rc<Expr>, Rc<Expr>),
    Mul(Rc<Expr>, Rc<Expr>),
    Pow(Rc<Expr>, Rc<Expr>),
    Ln(Rc<Expr>),
    Inv(Rc<Expr>),
}

struct Expr(ExprKind);

impl Drop for Expr {
    fn drop(&mut self) {
        let first = mem::replace(&mut self.0, ExprKind::Var);
        let mut work: Vec<Rc<Expr>> = Vec::new();
        let mut cur = match first {
            ExprKind::Add(a, b) | ExprKind::Mul(a, b) | ExprKind::Pow(a, b) => {
                work.push(a);
                b
            }
            ExprKind::Ln(a) | ExprKind::Inv(a) => a,
            ExprKind::Val(_) | ExprKind::Var => return,
        };
        loop {
            if let Ok(mut e) = Rc::try_unwrap(cur) {
                match mem::replace(&mut e.0, ExprKind::Var) {
                    ExprKind::Add(a, b) | ExprKind::Mul(a, b) | ExprKind::Pow(a, b) => {
                        work.push(a);
                        cur = b;
                        continue;
                    }
                    ExprKind::Ln(a) | ExprKind::Inv(a) => {
                        cur = a;
                        continue;
                    }
                    ExprKind::Val(_) | ExprKind::Var => {}
                }
            }
            match work.pop() {
                Some(next) => cur = next,
                None => break,
            }
        }
    }
}

#[inline]
fn mk_val(v: u64) -> Rc<Expr> {
    Rc::new(Expr(ExprKind::Val(v)))
}

#[inline]
fn mk_var() -> Rc<Expr> {
    Rc::new(Expr(ExprKind::Var))
}

#[inline]
fn mk_add(a: Rc<Expr>, b: Rc<Expr>) -> Rc<Expr> {
    if matches!(a.0, ExprKind::Val(0)) {
        return b;
    }
    if matches!(b.0, ExprKind::Val(0)) {
        return a;
    }
    if let (ExprKind::Val(x), ExprKind::Val(y)) = (&a.0, &b.0) {
        return mk_val(x + y);
    }
    Rc::new(Expr(ExprKind::Add(a, b)))
}

#[inline]
fn mk_mul(a: Rc<Expr>, b: Rc<Expr>) -> Rc<Expr> {
    if matches!(a.0, ExprKind::Val(0)) || matches!(b.0, ExprKind::Val(0)) {
        return mk_val(0);
    }
    if matches!(a.0, ExprKind::Val(1)) {
        return b;
    }
    if matches!(b.0, ExprKind::Val(1)) {
        return a;
    }
    if let (ExprKind::Val(x), ExprKind::Val(y)) = (&a.0, &b.0) {
        return mk_val(x * y);
    }
    Rc::new(Expr(ExprKind::Mul(a, b)))
}

#[inline]
fn mk_pow(a: Rc<Expr>, b: Rc<Expr>) -> Rc<Expr> {
    if matches!(b.0, ExprKind::Val(0)) {
        return mk_val(1);
    }
    if matches!(b.0, ExprKind::Val(1)) {
        return a;
    }
    if matches!(a.0, ExprKind::Val(0)) {
        return mk_val(0);
    }
    if matches!(a.0, ExprKind::Val(1)) {
        return mk_val(1);
    }
    Rc::new(Expr(ExprKind::Pow(a, b)))
}

#[inline]
fn mk_ln(e: Rc<Expr>) -> Rc<Expr> {
    if matches!(e.0, ExprKind::Val(1)) {
        return mk_val(0);
    }
    Rc::new(Expr(ExprKind::Ln(e)))
}

#[inline]
fn mk_inv(e: Rc<Expr>) -> Rc<Expr> {
    if matches!(e.0, ExprKind::Val(1)) {
        return mk_val(1);
    }
    Rc::new(Expr(ExprKind::Inv(e)))
}

fn deriv(e: &Expr) -> Rc<Expr> {
    match &e.0 {
        ExprKind::Val(_) => mk_val(0),
        ExprKind::Var => mk_val(1),
        ExprKind::Add(f, g) => mk_add(deriv(f), deriv(g)),
        ExprKind::Mul(f, g) => {
            let df = deriv(f);
            let dg = deriv(g);
            mk_add(mk_mul(Rc::clone(f), dg), mk_mul(Rc::clone(g), df))
        }
        ExprKind::Pow(f, g) => {
            let df = deriv(f);
            let dg = deriv(g);
            let p = mk_pow(Rc::clone(f), Rc::clone(g));
            let t1 = mk_mul(mk_mul(Rc::clone(g), df), mk_inv(Rc::clone(f)));
            let t2 = mk_mul(mk_ln(Rc::clone(f)), dg);
            mk_mul(p, mk_add(t1, t2))
        }
        ExprKind::Ln(f) => mk_mul(deriv(f), mk_inv(Rc::clone(f))),
        ExprKind::Inv(f) => mk_mul(deriv(f), mk_inv(mk_mul(Rc::clone(f), Rc::clone(f)))),
    }
}

fn count_nodes(e: &Expr) -> u64 {
    match &e.0 {
        ExprKind::Val(_) | ExprKind::Var => 1,
        ExprKind::Ln(f) | ExprKind::Inv(f) => 1 + count_nodes(f),
        ExprKind::Add(f, g) | ExprKind::Mul(f, g) | ExprKind::Pow(f, g) => {
            1 + count_nodes(f) + count_nodes(g)
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: deriv N");
        process::exit(1);
    }
    let n: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: deriv N");
            process::exit(1);
        }
    };
    let mut e = mk_pow(mk_var(), mk_var());
    for _ in 0..n {
        e = deriv(&e);
    }
    let ans = count_nodes(&e);
    drop(e);
    println!("{}", ans);
}
