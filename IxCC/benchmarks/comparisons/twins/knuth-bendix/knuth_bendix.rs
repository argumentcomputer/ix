// IxCC benchmark twin, safe Rust (Rc term AST): fixture `knuth-bendix` (rung K3).
//
// Ports IxCC/benchmarks/fixtures/knuth-bendix/KnuthBendix.lean and knuth_bendix.c:
// exception-free Knuth-Bendix completion (`kb_no_exc`) of the free-group axioms
// under RPO (`U < * < I`, left-to-right lexicographic status) plus group-word
// normalization, using `std::rc::Rc` with deterministic deallocation.

use std::env;
use std::process;
use std::rc::Rc;

const SYM_U: u32 = 0;
const SYM_MUL: u32 = 1;
const SYM_INV: u32 = 2;
const SYM_A: u32 = 3;
const SYM_B: u32 = 4;
const SYM_C: u32 = 5;

enum Term {
    Var(u32),
    App(u32, Vec<Rc<Term>>),
}

struct Rule {
    lhs: Rc<Term>,
    rhs: Rc<Term>,
}

type Subst = Vec<(u32, Rc<Term>)>;
type Pair = (Rc<Term>, Rc<Term>);

#[inline]
fn mk_var(v: u32) -> Rc<Term> {
    Rc::new(Term::Var(v))
}

#[inline]
fn mk_app(sym: u32, args: Vec<Rc<Term>>) -> Rc<Term> {
    Rc::new(Term::App(sym, args))
}

fn term_eq(a: &Rc<Term>, b: &Rc<Term>) -> bool {
    if Rc::ptr_eq(a, b) {
        return true;
    }
    match (&**a, &**b) {
        (Term::Var(x), Term::Var(y)) => x == y,
        (Term::App(f1, a1), Term::App(f2, a2)) => {
            f1 == f2 && a1.len() == a2.len() && a1.iter().zip(a2.iter()).all(|(x, y)| term_eq(x, y))
        }
        _ => false,
    }
}

fn term_size(t: &Term) -> u64 {
    match t {
        Term::Var(_) => 1,
        Term::App(_, args) => 1 + args.iter().map(|a| term_size(a)).sum::<u64>(),
    }
}

fn occurs(v: u32, t: &Term) -> bool {
    match t {
        Term::Var(w) => *w == v,
        Term::App(_, args) => args.iter().any(|a| occurs(v, a)),
    }
}

fn max_var(t: &Term) -> u32 {
    match t {
        Term::Var(v) => v + 1,
        Term::App(_, args) => args.iter().map(|a| max_var(a)).max().unwrap_or(0),
    }
}

fn shift_vars(d: u32, t: &Term) -> Rc<Term> {
    match t {
        Term::Var(v) => mk_var(v + d),
        Term::App(f, args) => mk_app(*f, args.iter().map(|a| shift_vars(d, a)).collect()),
    }
}

fn lookup_subst<'a>(v: u32, s: &'a [(u32, Rc<Term>)]) -> Option<&'a Rc<Term>> {
    for (w, t) in s.iter().rev() {
        if *w == v {
            return Some(t);
        }
    }
    None
}

fn apply_subst(s: &[(u32, Rc<Term>)], t: &Term) -> Rc<Term> {
    match t {
        Term::Var(v) => match lookup_subst(*v, s) {
            Some(found) => Rc::clone(found),
            None => mk_var(*v),
        },
        Term::App(f, args) => mk_app(*f, args.iter().map(|a| apply_subst(s, a)).collect()),
    }
}

fn subst_one(v: u32, rep: &Rc<Term>, t: &Term) -> Rc<Term> {
    match t {
        Term::Var(w) => {
            if *w == v {
                Rc::clone(rep)
            } else {
                mk_var(*w)
            }
        }
        Term::App(f, args) => mk_app(*f, args.iter().map(|a| subst_one(v, rep, a)).collect()),
    }
}

fn match_term(s: &mut Subst, pat: &Term, t: &Rc<Term>) -> bool {
    match pat {
        Term::Var(v) => {
            if let Some(existing) = lookup_subst(*v, s) {
                term_eq(t, existing)
            } else {
                s.push((*v, Rc::clone(t)));
                true
            }
        }
        Term::App(f1, a1) => match &**t {
            Term::App(f2, a2) if f1 == f2 && a1.len() == a2.len() => {
                for (p, arg) in a1.iter().zip(a2.iter()) {
                    if !match_term(s, p, arg) {
                        return false;
                    }
                }
                true
            }
            _ => false,
        },
    }
}

fn unify(t1: &Rc<Term>, t2: &Rc<Term>) -> Option<Subst> {
    // Worklist stack: back is front of Lean's list.
    let mut wl: Vec<Pair> = vec![(Rc::clone(t1), Rc::clone(t2))];
    let mut s: Subst = Vec::new();
    for _ in 0..128 {
        let Some((a, b)) = wl.pop() else {
            return Some(s);
        };
        if term_eq(&a, &b) {
            continue;
        }
        match (&*a, &*b) {
            (Term::Var(v), _) => {
                let v = *v;
                if occurs(v, &b) {
                    return None;
                }
                for (l, r) in &mut wl {
                    *l = subst_one(v, &b, l);
                    *r = subst_one(v, &b, r);
                }
                for (_, t) in &mut s {
                    *t = subst_one(v, &b, t);
                }
                s.push((v, b));
            }
            (_, Term::Var(v)) => {
                let v = *v;
                if occurs(v, &a) {
                    return None;
                }
                for (l, r) in &mut wl {
                    *l = subst_one(v, &a, l);
                    *r = subst_one(v, &a, r);
                }
                for (_, t) in &mut s {
                    *t = subst_one(v, &a, t);
                }
                s.push((v, a));
            }
            (Term::App(f1, a1), Term::App(f2, a2)) if f1 == f2 && a1.len() == a2.len() => {
                for (x, y) in a1.iter().zip(a2.iter()).rev() {
                    wl.push((Rc::clone(x), Rc::clone(y)));
                }
            }
            _ => return None,
        }
    }
    if wl.is_empty() {
        Some(s)
    } else {
        None
    }
}

fn rpo_gt(fuel: u32, s: &Rc<Term>, t: &Rc<Term>) -> bool {
    if fuel == 0 {
        return false;
    }
    let Term::App(fs, sargs) = &**s else {
        return false;
    };
    for si in sargs {
        if term_eq(si, t) || rpo_gt(fuel - 1, si, t) {
            return true;
        }
    }
    let Term::App(ft, targs) = &**t else {
        return false;
    };
    if fs > ft {
        targs.iter().all(|tj| rpo_gt(fuel - 1, s, tj))
    } else if fs == ft {
        let mut lex = false;
        let mut sa = sargs.iter();
        let mut ta = targs.iter();
        while let (Some(x), Some(y)) = (sa.next(), ta.next()) {
            if !term_eq(x, y) {
                lex = rpo_gt(fuel - 1, x, y);
                break;
            }
        }
        lex && targs.iter().all(|tj| rpo_gt(fuel - 1, s, tj))
    } else {
        false
    }
}

fn try_rules(rules: &[Rule], t: &Rc<Term>) -> Option<Rc<Term>> {
    let mut s = Subst::new();
    for r in rules {
        s.clear();
        if match_term(&mut s, &r.lhs, t) {
            return Some(apply_subst(&s, &r.rhs));
        }
    }
    None
}

fn rewrite_once(rules: &[Rule], t: &Rc<Term>) -> Option<Rc<Term>> {
    let Term::App(f, args) = &**t else {
        return None;
    };
    for (i, a) in args.iter().enumerate() {
        if let Some(a1) = rewrite_once(rules, a) {
            let mut new_args = Vec::with_capacity(args.len());
            for (j, orig) in args.iter().enumerate() {
                if j == i {
                    new_args.push(Rc::clone(&a1));
                } else {
                    new_args.push(Rc::clone(orig));
                }
            }
            return Some(mk_app(*f, new_args));
        }
    }
    try_rules(rules, t)
}

fn normalize(rules: &[Rule], fuel: u32, t: &Rc<Term>) -> Rc<Term> {
    let mut cur = Rc::clone(t);
    for _ in 0..fuel {
        match rewrite_once(rules, &cur) {
            Some(next) => cur = next,
            None => break,
        }
    }
    cur
}

fn is_reducible_single(rule: &Rule, t: &Rc<Term>) -> bool {
    rewrite_once(std::slice::from_ref(rule), t).is_some()
}

fn replace_at(t: &Rc<Term>, path: &[usize], rep: &Rc<Term>) -> Rc<Term> {
    if path.is_empty() {
        return Rc::clone(rep);
    }
    let Term::App(f, args) = &**t else {
        return Rc::clone(t);
    };
    let idx = path[0];
    let mut new_args = Vec::with_capacity(args.len());
    for (i, a) in args.iter().enumerate() {
        if i == idx {
            new_args.push(replace_at(a, &path[1..], rep));
        } else {
            new_args.push(Rc::clone(a));
        }
    }
    mk_app(*f, new_args)
}

fn superpose_aux(
    l1: &Rc<Term>,
    r1: &Rc<Term>,
    l2: &Rc<Term>,
    r2: &Rc<Term>,
    skip_root: bool,
    sub: &Rc<Term>,
    path: &mut Vec<usize>,
    acc: &mut Vec<Pair>,
) {
    let Term::App(_, args) = &**sub else {
        return;
    };
    if !(skip_root && path.is_empty()) {
        if let Some(sigma) = unify(sub, l2) {
            let rep_l1 = replace_at(l1, path, r2);
            let left = apply_subst(&sigma, &rep_l1);
            let right = apply_subst(&sigma, r1);
            if !term_eq(&left, &right) {
                acc.push((left, right));
            }
        }
    }
    for (idx, arg) in args.iter().enumerate() {
        path.push(idx);
        superpose_aux(l1, r1, l2, r2, skip_root, arg, path, acc);
        path.pop();
    }
}

// Returns pairs in the exact head-to-tail order of Lean's `criticalPairs`.
fn critical_pairs(r1: &Rule, r2: &Rule, same_rule: bool) -> Vec<Pair> {
    let shift = max_var(&r1.lhs).max(max_var(&r1.rhs));
    let l2 = shift_vars(shift, &r2.lhs);
    let r2s = shift_vars(shift, &r2.rhs);
    let mut path = Vec::new();
    let mut rev_acc = Vec::new();
    superpose_aux(&r1.lhs, &r1.rhs, &l2, &r2s, same_rule, &r1.lhs, &mut path, &mut rev_acc);
    if !same_rule {
        let shift2 = max_var(&r2.lhs).max(max_var(&r2.rhs));
        let l1s = shift_vars(shift2, &r1.lhs);
        let r1s = shift_vars(shift2, &r1.rhs);
        superpose_aux(&r2.lhs, &r2.rhs, &l1s, &r1s, false, &r2.lhs, &mut path, &mut rev_acc);
    }
    // `rev_acc` pushed elements that Lean prepended, so reversing gives Lean's head-to-tail list.
    rev_acc.reverse();
    rev_acc
}

fn pair_weight(p: &Pair) -> u64 {
    term_size(&p.0) + term_size(&p.1)
}

fn insert_eq_sorted(p: Pair, queue: &mut Vec<Pair>) {
    // Queue is stored with front at the back of the Vec (descending weight)
    // or front at index 0 (ascending weight). Since queue is small, index 0 = front.
    let w = pair_weight(&p);
    let mut pos = 0;
    while pos < queue.len() && pair_weight(&queue[pos]) < w {
        pos += 1;
    }
    queue.insert(pos, p);
}

fn kb_loop(mut fuel: u32, mut rules: Vec<Rule>, mut queue: Vec<Pair>) -> Vec<Rule> {
    while fuel > 0 && !queue.is_empty() {
        fuel -= 1;
        let (m, n) = queue.remove(0);
        let m1 = normalize(&rules, 64, &m);
        let n1 = normalize(&rules, 64, &n);
        if term_eq(&m1, &n1) {
            continue;
        }
        let r_new = if rpo_gt(48, &m1, &n1) {
            Rule { lhs: m1, rhs: n1 }
        } else if rpo_gt(48, &n1, &m1) {
            Rule { lhs: n1, rhs: m1 }
        } else {
            continue;
        };

        let mut all_rules = Vec::with_capacity(rules.len() + 1);
        all_rules.push(Rule {
            lhs: Rc::clone(&r_new.lhs),
            rhs: Rc::clone(&r_new.rhs),
        });
        for r in &rules {
            all_rules.push(Rule {
                lhs: Rc::clone(&r.lhs),
                rhs: Rc::clone(&r.rhs),
            });
        }

        let mut kept: Vec<Rule> = Vec::with_capacity(rules.len());
        let mut requeued: Vec<Pair> = Vec::new();
        for r in &rules {
            if is_reducible_single(&r_new, &r.lhs) {
                requeued.push((Rc::clone(&r.lhs), Rc::clone(&r.rhs)));
            } else {
                let nrhs = normalize(&all_rules, 64, &r.rhs);
                kept.push(Rule {
                    lhs: Rc::clone(&r.lhs),
                    rhs: nrhs,
                });
            }
        }
        // In Lean, `interReduce` prepends requeued items, so reverse to match head-to-tail order.
        requeued.reverse();

        // In Lean: `cpsSelf := criticalPairs rNew rNew true`
        // `allCriticalPairs rNew kept cpsSelf`: folds kept left-to-right prepending `criticalPairs rNew r false ++ acc`.
        let mut cps = critical_pairs(&r_new, &r_new, true);
        for r in &kept {
            let mut pair_cps = critical_pairs(&r_new, r, false);
            pair_cps.append(&mut cps);
            cps = pair_cps;
        }

        for p in requeued {
            insert_eq_sorted(p, &mut queue);
        }
        for p in cps {
            insert_eq_sorted(p, &mut queue);
        }

        let mut next_rules = Vec::with_capacity(kept.len() + 1);
        next_rules.push(r_new);
        next_rules.extend(kept);
        rules = next_rules;
    }
    rules
}

fn t_u() -> Rc<Term> {
    mk_app(SYM_U, Vec::new())
}
fn t_mul(a: Rc<Term>, b: Rc<Term>) -> Rc<Term> {
    mk_app(SYM_MUL, vec![a, b])
}
fn t_inv(a: Rc<Term>) -> Rc<Term> {
    mk_app(SYM_INV, vec![a])
}
fn t_a() -> Rc<Term> {
    mk_app(SYM_A, Vec::new())
}
fn t_b() -> Rc<Term> {
    mk_app(SYM_B, Vec::new())
}
fn t_c() -> Rc<Term> {
    mk_app(SYM_C, Vec::new())
}

fn group_axioms(v0: u32) -> Vec<Pair> {
    vec![
        (t_mul(t_u(), mk_var(v0)), mk_var(v0)),
        (t_mul(t_inv(mk_var(v0)), mk_var(v0)), t_u()),
        (
            t_mul(t_mul(mk_var(v0), mk_var(v0 + 1)), mk_var(v0 + 2)),
            t_mul(mk_var(v0), t_mul(mk_var(v0 + 1), mk_var(v0 + 2))),
        ),
    ]
}

fn mk_test_word(k: u64) -> Rc<Term> {
    match k % 3 {
        0 => t_mul(
            t_inv(t_mul(t_a(), t_mul(t_b(), t_c()))),
            t_mul(t_a(), t_mul(t_b(), t_mul(t_c(), t_a()))),
        ),
        1 => t_inv(t_mul(t_inv(t_a()), t_mul(t_b(), t_inv(t_mul(t_c(), t_b()))))),
        _ => t_mul(
            t_mul(t_inv(t_b()), t_inv(t_a())),
            t_mul(t_mul(t_a(), t_b()), t_inv(t_inv(t_c()))),
        ),
    }
}

fn entry_aux(n: u64) -> u64 {
    let iters = if n == 0 { 1 } else { n };
    let mut acc: u64 = 0;
    for idx in 0..iters {
        let rules = kb_loop(512, Vec::new(), group_axioms((idx % 4) as u32));
        let rcount = rules.len() as u64;
        let rsize: u64 = rules
            .iter()
            .map(|r| term_size(&r.lhs) + term_size(&r.rhs))
            .sum();
        let tw = mk_test_word(idx);
        let wn = normalize(&rules, 128, &tw);
        let wsz = term_size(&wn);
        acc += rcount * 1009 + rsize * 31 + wsz;
    }
    acc
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: knuth_bendix N");
        process::exit(1);
    }
    let n: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: knuth_bendix N");
            process::exit(1);
        }
    };
    println!("{}", entry_aux(n));
}
