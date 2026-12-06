//! K2 nqueens: idiomatic Rc-based Rust twin of NQueens.lean / nqueens.c.
//!
//! Uses `std::rc::Rc` with `Rc::get_mut` unique-cell reuse (Perceus / Lean RC
//! semantics) and iterative `Drop` for stack-safe deterministic deallocation
//! with zero memory leaks.

use std::env;
use std::process;
use std::rc::Rc;

struct IntNode {
    head: i32,
    tail: Option<Rc<IntNode>>,
}

impl Drop for IntNode {
    fn drop(&mut self) {
        let mut cur = self.tail.take();
        while let Some(rc) = cur {
            match Rc::try_unwrap(rc) {
                Ok(mut node) => cur = node.tail.take(),
                Err(_) => break,
            }
        }
    }
}

struct SolNode {
    head: Option<Rc<IntNode>>,
    tail: Option<Rc<SolNode>>,
}

impl Drop for SolNode {
    fn drop(&mut self) {
        let mut cur = self.tail.take();
        while let Some(rc) = cur {
            match Rc::try_unwrap(rc) {
                Ok(mut node) => {
                    let _ = node.head.take();
                    cur = node.tail.take();
                }
                Err(_) => break,
            }
        }
    }
}

type IntList = Option<Rc<IntNode>>;
type SolList = Option<Rc<SolNode>>;

#[inline]
fn alloc_int(head: i32, tail: IntList) -> Rc<IntNode> {
    Rc::new(IntNode { head, tail })
}

#[inline]
fn alloc_sol(head: IntList, tail: SolList, reuse: &mut Option<Rc<SolNode>>) -> Rc<SolNode> {
    if let Some(mut slot) = reuse.take() {
        if let Some(node) = Rc::get_mut(&mut slot) {
            node.head = head;
            node.tail = tail;
            return slot;
        }
    }
    Rc::new(SolNode { head, tail })
}

fn sol_len(mut xs: &SolList) -> u64 {
    let mut n: u64 = 0;
    while let Some(node) = xs {
        n += 1;
        xs = &node.tail;
    }
    n
}

fn safe(queen: i32, mut xs: &IntList) -> bool {
    let mut diag: i32 = 1;
    while let Some(node) = xs {
        let q = node.head;
        if queen == q || queen == q + diag || queen == q - diag {
            return false;
        }
        diag += 1;
        xs = &node.tail;
    }
    true
}

fn append_safe(k: i32, soln: &IntList, mut acc: SolList, mut reuse: Option<Rc<SolNode>>) -> SolList {
    let mut n = k;
    while n > 0 {
        if safe(n, soln) {
            let next_soln = Some(alloc_int(n, soln.clone()));
            acc = Some(alloc_sol(next_soln, acc, &mut reuse));
        }
        n -= 1;
    }
    acc
}

fn extend(n: i32, mut cur: SolList) -> SolList {
    let mut acc: SolList = None;
    while let Some(mut rc) = cur {
        let (soln, next, reuse) = if let Some(node) = Rc::get_mut(&mut rc) {
            let h = node.head.take();
            let t = node.tail.take();
            (h, t, Some(rc))
        } else {
            (rc.head.clone(), rc.tail.clone(), None)
        };
        acc = append_safe(n, &soln, acc, reuse);
        cur = next;
    }
    acc
}

fn find_solutions(n: i32) -> SolList {
    let mut acc: SolList = Some(Rc::new(SolNode {
        head: None,
        tail: None,
    }));
    for _ in 0..n {
        acc = extend(n, acc);
    }
    acc
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: nqueens N");
        process::exit(1);
    }
    let n: i32 = match args[1].parse() {
        Ok(v) if v >= 0 => v,
        _ => {
            eprintln!("usage: nqueens N");
            process::exit(1);
        }
    };
    let solns = find_solutions(n);
    println!("{}", sol_len(&solns));
}
