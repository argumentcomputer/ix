// IxCC benchmark twin, safe Rust (Rc term AST): fixture `boyer` (rung K3).
//
// Ports IxCC/benchmarks/fixtures/boyer/Boyer.lean and boyer.c:
// Gabriel Boyer-Moore term-rewriting tautology prover with head-indexed lemma
// database, bottom-up `rewrite` with `if`-lifting, and `tautologyp` using
// `std::rc::Rc` with deterministic deallocation (zero memory leaks).

use std::env;
use std::process;
use std::rc::Rc;

const SYM_FALSE: u32 = 0;
const SYM_TRUE: u32 = 1;
const SYM_IF: u32 = 2;
const SYM_NOT: u32 = 3;
const SYM_AND: u32 = 4;
const SYM_OR: u32 = 5;
const SYM_IMPLIES: u32 = 6;
const SYM_IFF: u32 = 7;
const SYM_EQUAL: u32 = 8;
const SYM_ZERO: u32 = 9;
const SYM_ONE: u32 = 10;
const SYM_TWO: u32 = 11;
const SYM_ADD1: u32 = 12;
const SYM_SUB1: u32 = 13;
const SYM_ZEROP: u32 = 14;
const SYM_FIX: u32 = 15;
const SYM_NUMBERP: u32 = 16;
const SYM_PLUS: u32 = 17;
const SYM_DIFFERENCE: u32 = 18;
const SYM_TIMES: u32 = 19;
const SYM_QUOTIENT: u32 = 20;
const SYM_REMAINDER: u32 = 21;
const SYM_LESSP: u32 = 22;
const SYM_NIL: u32 = 23;
const SYM_APPEND: u32 = 25;
const SYM_REVERSE: u32 = 26;
const SYM_MEMBER: u32 = 27;
const SYM_LENGTH: u32 = 28;
const SYM_F: u32 = 29;
const SYM_A: u32 = 30;
const SYM_B: u32 = 31;
const SYM_C: u32 = 32;
const SYM_D: u32 = 33;
const SYM_X: u32 = 34;
const SYM_Y: u32 = 35;
const SYM_BOOLEAN: u32 = 36;
const SYM_COUNT: usize = 37;

enum Term {
    Var(u32),
    Prop(u32, Vec<Rc<Term>>),
}

type Subst = Vec<(u32, Rc<Term>)>;
type LemmaTable = Vec<Vec<(Rc<Term>, Rc<Term>)>>;

#[inline]
fn mk_var(v: u32) -> Rc<Term> {
    Rc::new(Term::Var(v))
}

#[inline]
fn mk_prop(head: u32, args: Vec<Rc<Term>>) -> Rc<Term> {
    Rc::new(Term::Prop(head, args))
}

#[inline]
fn p0(h: u32) -> Rc<Term> {
    mk_prop(h, Vec::new())
}

#[inline]
fn p1(h: u32, a: Rc<Term>) -> Rc<Term> {
    mk_prop(h, vec![a])
}

#[inline]
fn p2(h: u32, a: Rc<Term>, b: Rc<Term>) -> Rc<Term> {
    mk_prop(h, vec![a, b])
}

#[inline]
fn p3(h: u32, a: Rc<Term>, b: Rc<Term>, c: Rc<Term>) -> Rc<Term> {
    mk_prop(h, vec![a, b, c])
}

fn term_eq(a: &Rc<Term>, b: &Rc<Term>) -> bool {
    if Rc::ptr_eq(a, b) {
        return true;
    }
    match (&**a, &**b) {
        (Term::Var(x), Term::Var(y)) => x == y,
        (Term::Prop(h1, a1), Term::Prop(h2, a2)) => {
            h1 == h2 && a1.len() == a2.len() && a1.iter().zip(a2.iter()).all(|(x, y)| term_eq(x, y))
        }
        _ => false,
    }
}

fn term_size(t: &Term) -> u64 {
    match t {
        Term::Var(_) => 1,
        Term::Prop(_, args) => 1 + args.iter().map(|a| term_size(a)).sum::<u64>(),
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
        Term::Prop(h, args) => mk_prop(*h, args.iter().map(|a| apply_subst(s, a)).collect()),
    }
}

fn one_way_unify1(s: &mut Subst, pat: &Term, t: &Rc<Term>) -> bool {
    match pat {
        Term::Var(v) => {
            if let Some(existing) = lookup_subst(*v, s) {
                term_eq(t, existing)
            } else {
                s.push((*v, Rc::clone(t)));
                true
            }
        }
        Term::Prop(h1, a1) => match &**t {
            Term::Prop(h2, a2) if h1 == h2 && a1.len() == a2.len() => {
                for (p, arg) in a1.iter().zip(a2.iter()) {
                    if !one_way_unify1(s, p, arg) {
                        return false;
                    }
                }
                true
            }
            _ => false,
        },
    }
}

fn add_lemma(table: &mut LemmaTable, head: u32, lhs: Rc<Term>, rhs: Rc<Term>) {
    table[head as usize].push((lhs, rhs));
}

fn init_lemmas() -> LemmaTable {
    let mut t: LemmaTable = (0..SYM_COUNT).map(|_| Vec::new()).collect();

    add_lemma(
        &mut t,
        SYM_IMPLIES,
        p2(SYM_IMPLIES, mk_var(0), mk_var(1)),
        p3(
            SYM_IF,
            mk_var(0),
            p3(SYM_IF, mk_var(1), p0(SYM_TRUE), p0(SYM_FALSE)),
            p0(SYM_TRUE),
        ),
    );
    add_lemma(
        &mut t,
        SYM_AND,
        p2(SYM_AND, mk_var(0), mk_var(1)),
        p3(
            SYM_IF,
            mk_var(0),
            p3(SYM_IF, mk_var(1), p0(SYM_TRUE), p0(SYM_FALSE)),
            p0(SYM_FALSE),
        ),
    );
    add_lemma(
        &mut t,
        SYM_OR,
        p2(SYM_OR, mk_var(0), mk_var(1)),
        p3(
            SYM_IF,
            mk_var(0),
            p0(SYM_TRUE),
            p3(SYM_IF, mk_var(1), p0(SYM_TRUE), p0(SYM_FALSE)),
        ),
    );
    add_lemma(
        &mut t,
        SYM_NOT,
        p1(SYM_NOT, mk_var(0)),
        p3(SYM_IF, mk_var(0), p0(SYM_FALSE), p0(SYM_TRUE)),
    );
    add_lemma(
        &mut t,
        SYM_IFF,
        p2(SYM_IFF, mk_var(0), mk_var(1)),
        p2(
            SYM_AND,
            p2(SYM_IMPLIES, mk_var(0), mk_var(1)),
            p2(SYM_IMPLIES, mk_var(1), mk_var(0)),
        ),
    );
    add_lemma(
        &mut t,
        SYM_BOOLEAN,
        p1(SYM_BOOLEAN, mk_var(0)),
        p2(
            SYM_OR,
            p2(SYM_EQUAL, mk_var(0), p0(SYM_TRUE)),
            p2(SYM_EQUAL, mk_var(0), p0(SYM_FALSE)),
        ),
    );
    add_lemma(
        &mut t,
        SYM_IF,
        p3(
            SYM_IF,
            p3(SYM_IF, mk_var(0), mk_var(1), mk_var(2)),
            mk_var(3),
            mk_var(4),
        ),
        p3(
            SYM_IF,
            mk_var(0),
            p3(SYM_IF, mk_var(1), mk_var(3), mk_var(4)),
            p3(SYM_IF, mk_var(2), mk_var(3), mk_var(4)),
        ),
    );

    // EQUAL lemmas
    add_lemma(
        &mut t,
        SYM_EQUAL,
        p2(SYM_EQUAL, p2(SYM_PLUS, mk_var(0), mk_var(1)), p0(SYM_ZERO)),
        p2(SYM_AND, p1(SYM_ZEROP, mk_var(0)), p1(SYM_ZEROP, mk_var(1))),
    );
    add_lemma(
        &mut t,
        SYM_EQUAL,
        p2(
            SYM_EQUAL,
            p2(SYM_PLUS, mk_var(0), mk_var(1)),
            p2(SYM_PLUS, mk_var(0), mk_var(2)),
        ),
        p2(SYM_EQUAL, p1(SYM_FIX, mk_var(1)), p1(SYM_FIX, mk_var(2))),
    );
    add_lemma(
        &mut t,
        SYM_EQUAL,
        p2(
            SYM_EQUAL,
            p0(SYM_ZERO),
            p2(SYM_DIFFERENCE, mk_var(0), mk_var(1)),
        ),
        p1(SYM_NOT, p2(SYM_LESSP, mk_var(1), mk_var(0))),
    );
    add_lemma(
        &mut t,
        SYM_EQUAL,
        p2(
            SYM_EQUAL,
            mk_var(0),
            p2(SYM_DIFFERENCE, mk_var(0), mk_var(1)),
        ),
        p2(
            SYM_AND,
            p1(SYM_NUMBERP, mk_var(0)),
            p2(
                SYM_OR,
                p2(SYM_EQUAL, mk_var(0), p0(SYM_ZERO)),
                p1(SYM_ZEROP, mk_var(1)),
            ),
        ),
    );
    add_lemma(
        &mut t,
        SYM_EQUAL,
        p2(SYM_EQUAL, p2(SYM_TIMES, mk_var(0), mk_var(1)), p0(SYM_ZERO)),
        p2(SYM_OR, p1(SYM_ZEROP, mk_var(0)), p1(SYM_ZEROP, mk_var(1))),
    );
    add_lemma(
        &mut t,
        SYM_EQUAL,
        p2(
            SYM_EQUAL,
            p2(SYM_APPEND, mk_var(0), mk_var(1)),
            p2(SYM_APPEND, mk_var(0), mk_var(2)),
        ),
        p2(SYM_EQUAL, mk_var(1), mk_var(2)),
    );
    add_lemma(
        &mut t,
        SYM_EQUAL,
        p2(SYM_EQUAL, mk_var(1), p2(SYM_TIMES, mk_var(0), mk_var(1))),
        p2(
            SYM_OR,
            p2(SYM_EQUAL, mk_var(1), p0(SYM_ZERO)),
            p2(
                SYM_AND,
                p1(SYM_NUMBERP, mk_var(1)),
                p2(SYM_EQUAL, mk_var(0), p0(SYM_ONE)),
            ),
        ),
    );
    add_lemma(
        &mut t,
        SYM_EQUAL,
        p2(SYM_EQUAL, mk_var(0), p2(SYM_TIMES, mk_var(0), mk_var(1))),
        p2(
            SYM_OR,
            p2(SYM_EQUAL, mk_var(0), p0(SYM_ZERO)),
            p2(
                SYM_AND,
                p1(SYM_NUMBERP, mk_var(0)),
                p2(SYM_EQUAL, mk_var(1), p0(SYM_ONE)),
            ),
        ),
    );
    add_lemma(
        &mut t,
        SYM_EQUAL,
        p2(SYM_EQUAL, p2(SYM_TIMES, mk_var(0), mk_var(1)), p0(SYM_ONE)),
        p2(
            SYM_AND,
            p1(SYM_NOT, p2(SYM_EQUAL, mk_var(0), p0(SYM_ZERO))),
            p2(
                SYM_AND,
                p1(SYM_NOT, p2(SYM_EQUAL, mk_var(1), p0(SYM_ZERO))),
                p2(
                    SYM_AND,
                    p1(SYM_NUMBERP, mk_var(0)),
                    p2(
                        SYM_AND,
                        p1(SYM_NUMBERP, mk_var(1)),
                        p2(
                            SYM_AND,
                            p2(SYM_EQUAL, p1(SYM_SUB1, mk_var(0)), p0(SYM_ZERO)),
                            p2(SYM_EQUAL, p1(SYM_SUB1, mk_var(1)), p0(SYM_ZERO)),
                        ),
                    ),
                ),
            ),
        ),
    );
    add_lemma(
        &mut t,
        SYM_EQUAL,
        p2(
            SYM_EQUAL,
            p2(SYM_DIFFERENCE, mk_var(0), mk_var(1)),
            p2(SYM_DIFFERENCE, mk_var(2), mk_var(1)),
        ),
        p3(
            SYM_IF,
            p2(SYM_LESSP, mk_var(0), mk_var(1)),
            p1(SYM_NOT, p2(SYM_LESSP, mk_var(1), mk_var(2))),
            p3(
                SYM_IF,
                p2(SYM_LESSP, mk_var(2), mk_var(1)),
                p1(SYM_NOT, p2(SYM_LESSP, mk_var(1), mk_var(0))),
                p2(SYM_EQUAL, p1(SYM_FIX, mk_var(0)), p1(SYM_FIX, mk_var(2))),
            ),
        ),
    );
    add_lemma(
        &mut t,
        SYM_EQUAL,
        p2(SYM_EQUAL, p2(SYM_LESSP, mk_var(0), mk_var(1)), mk_var(2)),
        p3(
            SYM_IF,
            p2(SYM_LESSP, mk_var(0), mk_var(1)),
            p2(SYM_EQUAL, p0(SYM_TRUE), mk_var(2)),
            p2(SYM_EQUAL, p0(SYM_FALSE), mk_var(2)),
        ),
    );
    add_lemma(
        &mut t,
        SYM_EQUAL,
        p2(SYM_EQUAL, mk_var(0), mk_var(0)),
        p0(SYM_TRUE),
    );
    add_lemma(
        &mut t,
        SYM_EQUAL,
        p2(SYM_EQUAL, p0(SYM_TRUE), p0(SYM_FALSE)),
        p0(SYM_FALSE),
    );
    add_lemma(
        &mut t,
        SYM_EQUAL,
        p2(SYM_EQUAL, p0(SYM_FALSE), p0(SYM_TRUE)),
        p0(SYM_FALSE),
    );

    // PLUS lemmas
    add_lemma(
        &mut t,
        SYM_PLUS,
        p2(SYM_PLUS, p2(SYM_PLUS, mk_var(0), mk_var(1)), mk_var(2)),
        p2(SYM_PLUS, mk_var(0), p2(SYM_PLUS, mk_var(1), mk_var(2))),
    );
    add_lemma(
        &mut t,
        SYM_PLUS,
        p2(
            SYM_PLUS,
            p2(SYM_REMAINDER, mk_var(0), mk_var(1)),
            p2(SYM_TIMES, mk_var(1), p2(SYM_QUOTIENT, mk_var(0), mk_var(1))),
        ),
        p1(SYM_FIX, mk_var(0)),
    );
    add_lemma(
        &mut t,
        SYM_PLUS,
        p2(SYM_PLUS, mk_var(0), p1(SYM_ADD1, mk_var(1))),
        p3(
            SYM_IF,
            p1(SYM_NUMBERP, mk_var(1)),
            p1(SYM_ADD1, p2(SYM_PLUS, mk_var(0), mk_var(1))),
            p1(SYM_ADD1, mk_var(0)),
        ),
    );
    add_lemma(
        &mut t,
        SYM_PLUS,
        p2(SYM_PLUS, mk_var(0), p0(SYM_ZERO)),
        p1(SYM_FIX, mk_var(0)),
    );
    add_lemma(
        &mut t,
        SYM_PLUS,
        p2(SYM_PLUS, p0(SYM_ZERO), mk_var(0)),
        p1(SYM_FIX, mk_var(0)),
    );

    // DIFFERENCE lemmas
    add_lemma(
        &mut t,
        SYM_DIFFERENCE,
        p2(SYM_DIFFERENCE, mk_var(0), mk_var(0)),
        p0(SYM_ZERO),
    );
    add_lemma(
        &mut t,
        SYM_DIFFERENCE,
        p2(SYM_DIFFERENCE, p2(SYM_PLUS, mk_var(0), mk_var(1)), mk_var(0)),
        p1(SYM_FIX, mk_var(1)),
    );
    add_lemma(
        &mut t,
        SYM_DIFFERENCE,
        p2(SYM_DIFFERENCE, p2(SYM_PLUS, mk_var(1), mk_var(0)), mk_var(0)),
        p1(SYM_FIX, mk_var(1)),
    );
    add_lemma(
        &mut t,
        SYM_DIFFERENCE,
        p2(
            SYM_DIFFERENCE,
            p2(SYM_PLUS, mk_var(0), mk_var(1)),
            p2(SYM_PLUS, mk_var(0), mk_var(2)),
        ),
        p2(SYM_DIFFERENCE, mk_var(1), mk_var(2)),
    );
    add_lemma(
        &mut t,
        SYM_DIFFERENCE,
        p2(
            SYM_DIFFERENCE,
            p2(SYM_TIMES, mk_var(1), mk_var(2)),
            p2(SYM_TIMES, mk_var(1), mk_var(0)),
        ),
        p2(SYM_TIMES, mk_var(1), p2(SYM_DIFFERENCE, mk_var(2), mk_var(0))),
    );
    add_lemma(
        &mut t,
        SYM_DIFFERENCE,
        p2(
            SYM_DIFFERENCE,
            p1(SYM_ADD1, p2(SYM_PLUS, mk_var(1), mk_var(2))),
            mk_var(2),
        ),
        p1(SYM_ADD1, mk_var(1)),
    );
    add_lemma(
        &mut t,
        SYM_DIFFERENCE,
        p2(
            SYM_DIFFERENCE,
            p1(SYM_ADD1, p1(SYM_ADD1, mk_var(0))),
            p0(SYM_TWO),
        ),
        p1(SYM_FIX, mk_var(0)),
    );

    // TIMES lemmas
    add_lemma(
        &mut t,
        SYM_TIMES,
        p2(SYM_TIMES, mk_var(0), p2(SYM_PLUS, mk_var(1), mk_var(2))),
        p2(
            SYM_PLUS,
            p2(SYM_TIMES, mk_var(0), mk_var(1)),
            p2(SYM_TIMES, mk_var(0), mk_var(2)),
        ),
    );
    add_lemma(
        &mut t,
        SYM_TIMES,
        p2(SYM_TIMES, p2(SYM_TIMES, mk_var(0), mk_var(1)), mk_var(2)),
        p2(SYM_TIMES, mk_var(0), p2(SYM_TIMES, mk_var(1), mk_var(2))),
    );
    add_lemma(
        &mut t,
        SYM_TIMES,
        p2(
            SYM_TIMES,
            mk_var(0),
            p2(SYM_DIFFERENCE, mk_var(2), mk_var(3)),
        ),
        p2(
            SYM_DIFFERENCE,
            p2(SYM_TIMES, mk_var(2), mk_var(0)),
            p2(SYM_TIMES, mk_var(3), mk_var(0)),
        ),
    );
    add_lemma(
        &mut t,
        SYM_TIMES,
        p2(SYM_TIMES, mk_var(0), p1(SYM_ADD1, mk_var(1))),
        p3(
            SYM_IF,
            p1(SYM_NUMBERP, mk_var(1)),
            p2(SYM_PLUS, mk_var(0), p2(SYM_TIMES, mk_var(0), mk_var(1))),
            p1(SYM_FIX, mk_var(0)),
        ),
    );

    // REMAINDER lemmas
    add_lemma(
        &mut t,
        SYM_REMAINDER,
        p2(SYM_REMAINDER, mk_var(0), p0(SYM_ONE)),
        p0(SYM_ZERO),
    );
    add_lemma(
        &mut t,
        SYM_REMAINDER,
        p2(SYM_REMAINDER, mk_var(0), mk_var(0)),
        p0(SYM_ZERO),
    );
    add_lemma(
        &mut t,
        SYM_REMAINDER,
        p2(SYM_REMAINDER, p2(SYM_TIMES, mk_var(0), mk_var(1)), mk_var(0)),
        p0(SYM_ZERO),
    );
    add_lemma(
        &mut t,
        SYM_REMAINDER,
        p2(SYM_REMAINDER, p2(SYM_TIMES, mk_var(0), mk_var(1)), mk_var(1)),
        p0(SYM_ZERO),
    );

    // QUOTIENT lemmas
    add_lemma(
        &mut t,
        SYM_QUOTIENT,
        p2(
            SYM_QUOTIENT,
            p2(SYM_PLUS, mk_var(0), p2(SYM_PLUS, mk_var(0), mk_var(1))),
            p0(SYM_TWO),
        ),
        p2(SYM_PLUS, mk_var(0), p2(SYM_QUOTIENT, mk_var(1), p0(SYM_TWO))),
    );
    add_lemma(
        &mut t,
        SYM_QUOTIENT,
        p2(SYM_QUOTIENT, p2(SYM_TIMES, mk_var(1), mk_var(0)), mk_var(1)),
        p3(
            SYM_IF,
            p1(SYM_ZEROP, mk_var(1)),
            p0(SYM_ZERO),
            p1(SYM_FIX, mk_var(0)),
        ),
    );

    // LESSP lemmas
    add_lemma(
        &mut t,
        SYM_LESSP,
        p2(SYM_LESSP, p2(SYM_REMAINDER, mk_var(0), mk_var(1)), mk_var(1)),
        p1(SYM_NOT, p1(SYM_ZEROP, mk_var(1))),
    );
    add_lemma(
        &mut t,
        SYM_LESSP,
        p2(SYM_LESSP, p2(SYM_QUOTIENT, mk_var(0), mk_var(1)), mk_var(0)),
        p2(
            SYM_AND,
            p1(SYM_NOT, p1(SYM_ZEROP, mk_var(0))),
            p3(
                SYM_IF,
                p1(SYM_ZEROP, mk_var(1)),
                p0(SYM_TRUE),
                p1(SYM_NOT, p2(SYM_EQUAL, mk_var(1), p0(SYM_ONE))),
            ),
        ),
    );
    add_lemma(
        &mut t,
        SYM_LESSP,
        p2(SYM_LESSP, p2(SYM_REMAINDER, mk_var(0), mk_var(1)), mk_var(0)),
        p2(
            SYM_AND,
            p1(SYM_NOT, p1(SYM_ZEROP, mk_var(1))),
            p2(
                SYM_AND,
                p1(SYM_NOT, p1(SYM_ZEROP, mk_var(0))),
                p1(SYM_NOT, p2(SYM_LESSP, mk_var(0), mk_var(1))),
            ),
        ),
    );
    add_lemma(
        &mut t,
        SYM_LESSP,
        p2(
            SYM_LESSP,
            p2(SYM_PLUS, mk_var(0), mk_var(1)),
            p2(SYM_PLUS, mk_var(0), mk_var(2)),
        ),
        p2(SYM_LESSP, mk_var(1), mk_var(2)),
    );
    add_lemma(
        &mut t,
        SYM_LESSP,
        p2(
            SYM_LESSP,
            p2(SYM_TIMES, mk_var(0), mk_var(2)),
            p2(SYM_TIMES, mk_var(1), mk_var(2)),
        ),
        p2(
            SYM_AND,
            p1(SYM_NOT, p1(SYM_ZEROP, mk_var(2))),
            p2(SYM_LESSP, mk_var(0), mk_var(1)),
        ),
    );
    add_lemma(
        &mut t,
        SYM_LESSP,
        p2(SYM_LESSP, mk_var(1), p2(SYM_PLUS, mk_var(0), mk_var(1))),
        p1(SYM_NOT, p1(SYM_ZEROP, mk_var(0))),
    );

    // ZEROP / FIX / NUMBERP / LIST lemmas
    add_lemma(
        &mut t,
        SYM_ZEROP,
        p1(SYM_ZEROP, mk_var(0)),
        p2(SYM_EQUAL, mk_var(0), p0(SYM_ZERO)),
    );
    add_lemma(
        &mut t,
        SYM_FIX,
        p1(SYM_FIX, mk_var(0)),
        p3(SYM_IF, p1(SYM_NUMBERP, mk_var(0)), mk_var(0), p0(SYM_ZERO)),
    );

    add_lemma(
        &mut t,
        SYM_NUMBERP,
        p1(SYM_NUMBERP, p2(SYM_PLUS, mk_var(0), mk_var(1))),
        p0(SYM_TRUE),
    );
    add_lemma(
        &mut t,
        SYM_NUMBERP,
        p1(SYM_NUMBERP, p2(SYM_TIMES, mk_var(0), mk_var(1))),
        p0(SYM_TRUE),
    );
    add_lemma(
        &mut t,
        SYM_NUMBERP,
        p1(SYM_NUMBERP, p2(SYM_DIFFERENCE, mk_var(0), mk_var(1))),
        p0(SYM_TRUE),
    );
    add_lemma(
        &mut t,
        SYM_NUMBERP,
        p1(SYM_NUMBERP, p2(SYM_REMAINDER, mk_var(0), mk_var(1))),
        p0(SYM_TRUE),
    );
    add_lemma(
        &mut t,
        SYM_NUMBERP,
        p1(SYM_NUMBERP, p2(SYM_QUOTIENT, mk_var(0), mk_var(1))),
        p0(SYM_TRUE),
    );
    add_lemma(
        &mut t,
        SYM_NUMBERP,
        p1(SYM_NUMBERP, p1(SYM_LENGTH, mk_var(0))),
        p0(SYM_TRUE),
    );
    add_lemma(
        &mut t,
        SYM_NUMBERP,
        p1(SYM_NUMBERP, p1(SYM_ADD1, mk_var(0))),
        p0(SYM_TRUE),
    );
    add_lemma(
        &mut t,
        SYM_NUMBERP,
        p1(SYM_NUMBERP, p0(SYM_ZERO)),
        p0(SYM_TRUE),
    );

    add_lemma(
        &mut t,
        SYM_APPEND,
        p2(SYM_APPEND, p2(SYM_APPEND, mk_var(0), mk_var(1)), mk_var(2)),
        p2(SYM_APPEND, mk_var(0), p2(SYM_APPEND, mk_var(1), mk_var(2))),
    );
    add_lemma(
        &mut t,
        SYM_APPEND,
        p2(SYM_APPEND, mk_var(0), p0(SYM_NIL)),
        mk_var(0),
    );

    add_lemma(
        &mut t,
        SYM_REVERSE,
        p1(SYM_REVERSE, p2(SYM_APPEND, mk_var(0), mk_var(1))),
        p2(
            SYM_APPEND,
            p1(SYM_REVERSE, mk_var(1)),
            p1(SYM_REVERSE, mk_var(0)),
        ),
    );
    add_lemma(
        &mut t,
        SYM_REVERSE,
        p1(SYM_REVERSE, p0(SYM_NIL)),
        p0(SYM_NIL),
    );

    add_lemma(
        &mut t,
        SYM_MEMBER,
        p2(SYM_MEMBER, mk_var(0), p2(SYM_APPEND, mk_var(1), mk_var(2))),
        p2(
            SYM_OR,
            p2(SYM_MEMBER, mk_var(0), mk_var(1)),
            p2(SYM_MEMBER, mk_var(0), mk_var(2)),
        ),
    );
    add_lemma(
        &mut t,
        SYM_MEMBER,
        p2(SYM_MEMBER, mk_var(0), p1(SYM_REVERSE, mk_var(1))),
        p2(SYM_MEMBER, mk_var(0), mk_var(1)),
    );
    add_lemma(
        &mut t,
        SYM_MEMBER,
        p2(SYM_MEMBER, mk_var(0), p0(SYM_NIL)),
        p0(SYM_FALSE),
    );

    add_lemma(
        &mut t,
        SYM_LENGTH,
        p1(SYM_LENGTH, p1(SYM_REVERSE, mk_var(0))),
        p1(SYM_LENGTH, mk_var(0)),
    );
    add_lemma(
        &mut t,
        SYM_LENGTH,
        p1(SYM_LENGTH, p2(SYM_APPEND, mk_var(0), mk_var(1))),
        p2(
            SYM_PLUS,
            p1(SYM_LENGTH, mk_var(0)),
            p1(SYM_LENGTH, mk_var(1)),
        ),
    );

    t
}

fn rewrite(lemmas: &LemmaTable, fuel: u32, t: &Rc<Term>) -> Rc<Term> {
    if fuel == 0 {
        return Rc::clone(t);
    }
    let Term::Prop(h, args) = &**t else {
        return Rc::clone(t);
    };
    let new_args: Vec<Rc<Term>> = args.iter().map(|a| rewrite(lemmas, fuel - 1, a)).collect();
    let t1 = mk_prop(*h, new_args);
    let idx = *h as usize;
    if idx < lemmas.len() {
        let mut s = Subst::new();
        for (lhs, rhs) in &lemmas[idx] {
            s.clear();
            if one_way_unify1(&mut s, lhs, &t1) {
                let inst = apply_subst(&s, rhs);
                return rewrite(lemmas, fuel - 1, &inst);
            }
        }
    }
    t1
}

fn mem_term(x: &Rc<Term>, lst: &[&Rc<Term>]) -> bool {
    lst.iter().rev().any(|y| term_eq(x, y))
}

fn truep(x: &Rc<Term>, lst: &[&Rc<Term>]) -> bool {
    if matches!(&**x, Term::Prop(SYM_TRUE, args) if args.is_empty()) {
        return true;
    }
    mem_term(x, lst)
}

fn falsep(x: &Rc<Term>, lst: &[&Rc<Term>]) -> bool {
    if matches!(&**x, Term::Prop(SYM_FALSE, args) if args.is_empty()) {
        return true;
    }
    mem_term(x, lst)
}

fn tautologyp<'a>(
    fuel: u32,
    x: &'a Rc<Term>,
    true_lst: &mut Vec<&'a Rc<Term>>,
    false_lst: &mut Vec<&'a Rc<Term>>,
) -> bool {
    if fuel == 0 {
        return false;
    }
    if truep(x, true_lst) {
        return true;
    }
    if falsep(x, false_lst) {
        return false;
    }
    if let Term::Prop(SYM_IF, args) = &**x {
        if args.len() == 3 {
            let a = &args[0];
            let b = &args[1];
            let c = &args[2];
            if truep(a, true_lst) {
                return tautologyp(fuel - 1, b, true_lst, false_lst);
            }
            if falsep(a, false_lst) {
                return tautologyp(fuel - 1, c, true_lst, false_lst);
            }
            true_lst.push(a);
            let ok_b = tautologyp(fuel - 1, b, true_lst, false_lst);
            true_lst.pop();
            if !ok_b {
                return false;
            }
            false_lst.push(a);
            let ok_c = tautologyp(fuel - 1, c, true_lst, false_lst);
            false_lst.pop();
            return ok_c;
        }
    }
    false
}

fn mk_gabriel_subst() -> Subst {
    vec![
        (
            4,
            p2(
                SYM_LESSP,
                p2(SYM_REMAINDER, p0(SYM_A), p0(SYM_B)),
                p2(SYM_MEMBER, p0(SYM_A), p1(SYM_LENGTH, p0(SYM_B))),
            ),
        ),
        (
            3,
            p2(
                SYM_EQUAL,
                p2(SYM_PLUS, p0(SYM_A), p0(SYM_B)),
                p2(SYM_DIFFERENCE, p0(SYM_X), p0(SYM_Y)),
            ),
        ),
        (
            2,
            p1(
                SYM_F,
                p1(
                    SYM_REVERSE,
                    p2(SYM_APPEND, p2(SYM_APPEND, p0(SYM_A), p0(SYM_B)), p0(SYM_NIL)),
                ),
            ),
        ),
        (
            1,
            p1(
                SYM_F,
                p2(
                    SYM_TIMES,
                    p2(SYM_TIMES, p0(SYM_A), p0(SYM_B)),
                    p2(SYM_PLUS, p0(SYM_C), p0(SYM_D)),
                ),
            ),
        ),
        (
            0,
            p1(
                SYM_F,
                p2(
                    SYM_PLUS,
                    p2(SYM_PLUS, p0(SYM_A), p0(SYM_B)),
                    p2(SYM_PLUS, p0(SYM_C), p0(SYM_ZERO)),
                ),
            ),
        ),
    ]
}

fn mk_obligation(sub: &[(u32, Rc<Term>)], idx: u64) -> Rc<Term> {
    let f = match idx % 3 {
        0 => p2(
            SYM_IMPLIES,
            p2(
                SYM_AND,
                p2(SYM_IMPLIES, mk_var(0), mk_var(1)),
                p2(
                    SYM_AND,
                    p2(SYM_IMPLIES, mk_var(1), mk_var(2)),
                    p2(
                        SYM_AND,
                        p2(SYM_IMPLIES, mk_var(2), mk_var(3)),
                        p2(SYM_IMPLIES, mk_var(3), mk_var(4)),
                    ),
                ),
            ),
            p2(SYM_IMPLIES, mk_var(0), mk_var(4)),
        ),
        1 => p2(
            SYM_IMPLIES,
            p2(
                SYM_AND,
                p2(SYM_IMPLIES, mk_var(0), mk_var(1)),
                p2(SYM_IMPLIES, mk_var(1), mk_var(2)),
            ),
            p2(SYM_IMPLIES, p1(SYM_NOT, mk_var(2)), p1(SYM_NOT, mk_var(0))),
        ),
        _ => p2(
            SYM_IMPLIES,
            p2(
                SYM_AND,
                p2(SYM_IMPLIES, mk_var(0), mk_var(1)),
                p2(SYM_IMPLIES, mk_var(2), mk_var(3)),
            ),
            p2(SYM_IMPLIES, mk_var(0), mk_var(4)),
        ),
    };
    apply_subst(sub, &f)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: boyer N");
        process::exit(1);
    }
    let n: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: boyer N");
            process::exit(1);
        }
    };
    let lemmas = init_lemmas();
    let sub = mk_gabriel_subst();
    let iters = if n == 0 { 1 } else { n };
    let mut acc: u64 = 0;
    for idx in 0..iters {
        let ob = mk_obligation(&sub, idx);
        let rw = rewrite(&lemmas, 128, &ob);
        let mut true_lst = Vec::new();
        let mut false_lst = Vec::new();
        let ok = tautologyp(256, &rw, &mut true_lst, &mut false_lst);
        let sz = term_size(&rw);
        acc += sz * 3 + if ok { 1 } else { 0 };
    }
    println!("{}", acc);
}
