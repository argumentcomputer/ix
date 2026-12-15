use std::env;
use std::process;
use std::rc::Rc;

enum Env {
    Nil,
    Cons(u64, Rc<Env>),
}

fn env_get(mut e: &Rc<Env>, mut idx: u64) -> u64 {
    loop {
        match &**e {
            Env::Nil => return 1,
            Env::Cons(v, next) => {
                if idx == 0 {
                    return *v;
                }
                e = next;
                idx -= 1;
            }
        }
    }
}

enum Expr {
    Lit(u64),
    Var(u64),
    Add(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
    Xor(Box<Expr>, Box<Expr>),
    LetIn(Box<Expr>, Box<Expr>),
    IfNZ(Box<Expr>, Box<Expr>, Box<Expr>),
    Pipe(Box<Expr>, Box<Expr>),
}

type Clos = Box<dyn Fn(&Rc<Env>) -> u64>;

fn compile(e: &Expr) -> Clos {
    match e {
        Expr::Lit(v) => {
            let v = *v;
            Box::new(move |_| v)
        }
        Expr::Var(idx) => {
            let idx = *idx;
            Box::new(move |env| env_get(env, idx))
        }
        Expr::Add(a, b) => {
            let fa = compile(a);
            let fb = compile(b);
            Box::new(move |env| (fa(env) + fb(env)) % 1000000007)
        }
        Expr::Mul(a, b) => {
            let fa = compile(a);
            let fb = compile(b);
            Box::new(move |env| (fa(env) * fb(env)) % 1000000007)
        }
        Expr::Xor(a, b) => {
            let fa = compile(a);
            let fb = compile(b);
            Box::new(move |env| (fa(env) ^ fb(env)) % 1000000007)
        }
        Expr::LetIn(rhs, body) => {
            let fr = compile(rhs);
            let fb = compile(body);
            Box::new(move |env| {
                let v = fr(env);
                let e1 = Rc::new(Env::Cons(v, Rc::clone(env)));
                fb(&e1)
            })
        }
        Expr::IfNZ(c, t, e) => {
            let fc = compile(c);
            let ft = compile(t);
            let fe = compile(e);
            Box::new(move |env| if fc(env) % 2 == 0 { ft(env) } else { fe(env) })
        }
        Expr::Pipe(x, body) => {
            let fx = compile(x);
            let fb = compile(body);
            Box::new(move |env| {
                let vx = fx(env);
                let e1 = Rc::new(Env::Cons((vx + 1) % 1000000007, Rc::clone(env)));
                let e2 = Rc::new(Env::Cons(vx, e1));
                fb(&e2)
            })
        }
    }
}

fn compose_clos(f: Clos, g: Clos) -> Clos {
    Box::new(move |env| {
        let v = g(env);
        let e1 = Rc::new(Env::Cons(v, Rc::clone(env)));
        f(&e1)
    })
}

fn mk_expr(d: u64, s: u64) -> Expr {
    if d == 0 {
        if s % 3 == 0 {
            Expr::Lit((s % 97) + 1)
        } else {
            Expr::Var(s % 5)
        }
    } else {
        let s1 = (s * 31 + 7) % 10007;
        let s2 = (s * 17 + 13) % 10007;
        match s % 6 {
            0 => Expr::Add(Box::new(mk_expr(d - 1, s1)), Box::new(mk_expr(d - 1, s2))),
            1 => Expr::Mul(Box::new(mk_expr(d - 1, s1)), Box::new(mk_expr(d - 1, s2))),
            2 => Expr::Xor(Box::new(mk_expr(d - 1, s1)), Box::new(mk_expr(d - 1, s2))),
            3 => Expr::LetIn(Box::new(mk_expr(d - 1, s1)), Box::new(mk_expr(d - 1, s2))),
            4 => Expr::IfNZ(
                Box::new(mk_expr(d - 1, s1)),
                Box::new(mk_expr(d - 1, s2)),
                Box::new(mk_expr(d - 1, s1 + s2)),
            ),
            _ => Expr::Pipe(Box::new(mk_expr(d - 1, s1)), Box::new(mk_expr(d - 1, s2))),
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: closure-interp N");
        process::exit(1);
    }
    let n: u64 = args[1].parse().unwrap_or_else(|_| process::exit(1));
    let mut base = Rc::new(Env::Nil);
    for k in (0..8u64).rev() {
        base = Rc::new(Env::Cons(k * 13 + 5, base));
    }
    let mut acc = 17u64;
    for r in 0..n {
        let e1 = mk_expr(5, r * 19 + 3);
        let e2 = mk_expr(4, r * 23 + 11);
        let f = compose_clos(compile(&e1), compile(&e2));
        for j in 0..50u64 {
            let i = r * 50 + j;
            let e_inner = Rc::new(Env::Cons((acc + i) % 1009, Rc::clone(&base)));
            let env = Rc::new(Env::Cons((i * 7 + 3) % 997, e_inner));
            let res = f(&env);
            acc = (acc * 131 + res) % 1000000007;
        }
    }
    println!("{}", acc);
}
