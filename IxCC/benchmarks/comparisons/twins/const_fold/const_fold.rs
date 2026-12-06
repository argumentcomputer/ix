// IxCC benchmark twin, safe Rust (Rc + Perceus-style reuse):
// fixture `const_fold` (rung K3).
//
// Ports IxCC/benchmarks/fixtures/const_fold/ConstFold.lean and const_fold.c:
// `Expr` (`Var`, `Val`, `Add`, `Mul`), `mk_expr`, `append_add`, `append_mul`,
// `reassoc`, recursive `const_folding`, `eval`, and iterative `Drop` (zero
// leaks and stack-safe deallocation). Runs on a worker thread with a large
// virtual stack so bench size n = 23 (right-spine recursion depth 2^23) runs
// cleanly under the default 8 MiB OS stack limit.

use std::env;
use std::mem;
use std::process;
use std::rc::Rc;
use std::thread;

enum ExprKind {
    #[allow(dead_code)]
    Var(u64),
    Val(u64),
    Add(Rc<Expr>, Rc<Expr>),
    Mul(Rc<Expr>, Rc<Expr>),
}

struct Expr(ExprKind);

impl Drop for Expr {
    fn drop(&mut self) {
        let first = mem::replace(&mut self.0, ExprKind::Val(0));
        let (l, r) = match first {
            ExprKind::Add(l, r) | ExprKind::Mul(l, r) => (l, r),
            _ => return,
        };
        let mut work: Vec<Rc<Expr>> = Vec::new();
        if matches!(l.0, ExprKind::Add(_, _) | ExprKind::Mul(_, _)) {
            work.push(l);
        } else {
            drop(l);
        }
        let mut cur = r;
        loop {
            if let Ok(mut e) = Rc::try_unwrap(cur) {
                match mem::replace(&mut e.0, ExprKind::Val(0)) {
                    ExprKind::Add(cl, cr) | ExprKind::Mul(cl, cr) => {
                        if matches!(cl.0, ExprKind::Add(_, _) | ExprKind::Mul(_, _)) {
                            work.push(cl);
                        } else {
                            drop(cl);
                        }
                        cur = cr;
                        continue;
                    }
                    _ => {}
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
fn mk_expr_cell(kind: ExprKind, reuse: Option<Rc<Expr>>) -> Rc<Expr> {
    if let Some(mut rc) = reuse {
        if let Some(slot) = Rc::get_mut(&mut rc) {
            slot.0 = kind;
            return rc;
        }
    }
    Rc::new(Expr(kind))
}

#[inline]
fn unpack_bin(mut rc: Rc<Expr>) -> (Rc<Expr>, Rc<Expr>, Option<Rc<Expr>>) {
    if let Some(slot) = Rc::get_mut(&mut rc) {
        match mem::replace(&mut slot.0, ExprKind::Val(0)) {
            ExprKind::Add(l, r) | ExprKind::Mul(l, r) => (l, r, Some(rc)),
            _ => unreachable!(),
        }
    } else {
        match &rc.0 {
            ExprKind::Add(l, r) | ExprKind::Mul(l, r) => (Rc::clone(l), Rc::clone(r), None),
            _ => unreachable!(),
        }
    }
}

fn mk_expr(n: u64, v: u64) -> Rc<Expr> {
    if n == 0 {
        if v == 0 {
            Rc::new(Expr(ExprKind::Var(1)))
        } else {
            Rc::new(Expr(ExprKind::Val(v)))
        }
    } else {
        Rc::new(Expr(ExprKind::Add(
            mk_expr(n - 1, v + 1),
            mk_expr(n - 1, v.saturating_sub(1)),
        )))
    }
}

fn append_add(mut e1: Rc<Expr>, e2: Rc<Expr>, reuse: Option<Rc<Expr>>) -> Rc<Expr> {
    if matches!(e1.0, ExprKind::Add(_, _)) {
        if Rc::strong_count(&e1) == 1 && Rc::weak_count(&e1) == 0 {
            let mut cur: &mut Rc<Expr> = &mut e1;
            while matches!(cur.0, ExprKind::Add(_, _))
                && Rc::strong_count(cur) == 1
                && Rc::weak_count(cur) == 0
            {
                match Rc::get_mut(cur) {
                    Some(Expr(ExprKind::Add(_, r))) => cur = r,
                    _ => unreachable!(),
                }
            }
            if !matches!(cur.0, ExprKind::Add(_, _)) {
                let slot_rc = match reuse {
                    Some(rc) if Rc::strong_count(&rc) == 1 && Rc::weak_count(&rc) == 0 => rc,
                    _ => Rc::new(Expr(ExprKind::Val(0))),
                };
                let tail = mem::replace(cur, slot_rc);
                if let Some(slot) = Rc::get_mut(cur) {
                    slot.0 = ExprKind::Add(tail, e2);
                }
                return e1;
            }
            let tail = mem::replace(cur, Rc::new(Expr(ExprKind::Val(0))));
            *cur = append_add(tail, e2, reuse);
            return e1;
        }
        let (l, r, _) = unpack_bin(e1);
        return mk_expr_cell(ExprKind::Add(l, append_add(r, e2, None)), reuse);
    }
    mk_expr_cell(ExprKind::Add(e1, e2), reuse)
}

fn append_mul(mut e1: Rc<Expr>, e2: Rc<Expr>, reuse: Option<Rc<Expr>>) -> Rc<Expr> {
    if matches!(e1.0, ExprKind::Mul(_, _)) {
        if Rc::strong_count(&e1) == 1 && Rc::weak_count(&e1) == 0 {
            let mut cur: &mut Rc<Expr> = &mut e1;
            while matches!(cur.0, ExprKind::Mul(_, _))
                && Rc::strong_count(cur) == 1
                && Rc::weak_count(cur) == 0
            {
                match Rc::get_mut(cur) {
                    Some(Expr(ExprKind::Mul(_, r))) => cur = r,
                    _ => unreachable!(),
                }
            }
            if !matches!(cur.0, ExprKind::Mul(_, _)) {
                let slot_rc = match reuse {
                    Some(rc) if Rc::strong_count(&rc) == 1 && Rc::weak_count(&rc) == 0 => rc,
                    _ => Rc::new(Expr(ExprKind::Val(0))),
                };
                let tail = mem::replace(cur, slot_rc);
                if let Some(slot) = Rc::get_mut(cur) {
                    slot.0 = ExprKind::Mul(tail, e2);
                }
                return e1;
            }
            let tail = mem::replace(cur, Rc::new(Expr(ExprKind::Val(0))));
            *cur = append_mul(tail, e2, reuse);
            return e1;
        }
        let (l, r, _) = unpack_bin(e1);
        return mk_expr_cell(ExprKind::Mul(l, append_mul(r, e2, None)), reuse);
    }
    mk_expr_cell(ExprKind::Mul(e1, e2), reuse)
}

fn reassoc(e: Rc<Expr>) -> Rc<Expr> {
    match e.0 {
        ExprKind::Add(_, _) => {
            let (l, r, reuse) = unpack_bin(e);
            let l1 = reassoc(l);
            let r1 = reassoc(r);
            append_add(l1, r1, reuse)
        }
        ExprKind::Mul(_, _) => {
            let (l, r, reuse) = unpack_bin(e);
            let l1 = reassoc(l);
            let r1 = reassoc(r);
            append_mul(l1, r1, reuse)
        }
        _ => e,
    }
}

fn const_folding(e: Rc<Expr>) -> Rc<Expr> {
    match e.0 {
        ExprKind::Add(_, _) => {
            let (l, r, reuse) = unpack_bin(e);
            let e1 = const_folding(l);
            let e2 = const_folding(r);
            if let ExprKind::Val(a) = e1.0 {
                if let ExprKind::Val(b) = e2.0 {
                    return mk_expr_cell(ExprKind::Val(a + b), reuse);
                }
                if let ExprKind::Add(ref el, ref er) = e2.0 {
                    if let ExprKind::Val(b) = er.0 {
                        let sum = a + b;
                        let (inner, _, e2_reuse) = unpack_bin(e2);
                        let val_reuse = e2_reuse.or_else(|| {
                            if Rc::strong_count(&e1) == 1 && Rc::weak_count(&e1) == 0 {
                                Some(e1)
                            } else {
                                None
                            }
                        });
                        let vnode = mk_expr_cell(ExprKind::Val(sum), val_reuse);
                        return mk_expr_cell(ExprKind::Add(vnode, inner), reuse);
                    }
                    if let ExprKind::Val(b) = el.0 {
                        let sum = a + b;
                        let (_, inner, e2_reuse) = unpack_bin(e2);
                        let val_reuse = e2_reuse.or_else(|| {
                            if Rc::strong_count(&e1) == 1 && Rc::weak_count(&e1) == 0 {
                                Some(e1)
                            } else {
                                None
                            }
                        });
                        let vnode = mk_expr_cell(ExprKind::Val(sum), val_reuse);
                        return mk_expr_cell(ExprKind::Add(vnode, inner), reuse);
                    }
                }
            }
            mk_expr_cell(ExprKind::Add(e1, e2), reuse)
        }
        ExprKind::Mul(_, _) => {
            let (l, r, reuse) = unpack_bin(e);
            let e1 = const_folding(l);
            let e2 = const_folding(r);
            if let ExprKind::Val(a) = e1.0 {
                if let ExprKind::Val(b) = e2.0 {
                    return mk_expr_cell(ExprKind::Val(a * b), reuse);
                }
                if let ExprKind::Mul(ref el, ref er) = e2.0 {
                    if let ExprKind::Val(b) = er.0 {
                        let prod = a * b;
                        let (inner, _, e2_reuse) = unpack_bin(e2);
                        let val_reuse = e2_reuse.or_else(|| {
                            if Rc::strong_count(&e1) == 1 && Rc::weak_count(&e1) == 0 {
                                Some(e1)
                            } else {
                                None
                            }
                        });
                        let vnode = mk_expr_cell(ExprKind::Val(prod), val_reuse);
                        return mk_expr_cell(ExprKind::Mul(vnode, inner), reuse);
                    }
                    if let ExprKind::Val(b) = el.0 {
                        let prod = a * b;
                        let (_, inner, e2_reuse) = unpack_bin(e2);
                        let val_reuse = e2_reuse.or_else(|| {
                            if Rc::strong_count(&e1) == 1 && Rc::weak_count(&e1) == 0 {
                                Some(e1)
                            } else {
                                None
                            }
                        });
                        let vnode = mk_expr_cell(ExprKind::Val(prod), val_reuse);
                        return mk_expr_cell(ExprKind::Mul(vnode, inner), reuse);
                    }
                }
            }
            mk_expr_cell(ExprKind::Mul(e1, e2), reuse)
        }
        _ => e,
    }
}

fn eval(mut e: &Expr) -> u64 {
    let mut acc = 0u64;
    loop {
        match &e.0 {
            ExprKind::Var(_) => return acc,
            ExprKind::Val(v) => return acc + *v,
            ExprKind::Add(l, r) => {
                acc += eval(l);
                e = r;
            }
            ExprKind::Mul(l, r) => return acc + eval(l) * eval(r),
        }
    }
}

fn run(n: u64) {
    let e = mk_expr(n, 1);
    let v1 = eval(&e);
    let folded = const_folding(reassoc(e));
    let v2 = eval(&folded);
    drop(folded);
    println!("{} {}", v1, v2);
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: const_fold N");
        process::exit(1);
    }
    let n: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: const_fold N");
            process::exit(1);
        }
    };
    let handle = thread::Builder::new()
        .stack_size(2 * 1024 * 1024 * 1024)
        .spawn(move || run(n))
        .expect("failed to spawn worker thread");
    handle.join().expect("worker thread panicked");
}
