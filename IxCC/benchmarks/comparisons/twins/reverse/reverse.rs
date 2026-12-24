//! K2 reverse: idiomatic Rc-based Rust twin of Reverse.lean / reverse.c.
//!
//! Naive quadratic reverse over `std::rc::Rc` cons cells; `append` relinks its
//! uniquely owned first argument in place via `Rc::make_mut` / `Rc::get_mut`
//! (matching Lean/IxCC/Perceus RC cell reuse), and `Cell` implements iterative
//! `Drop` for stack-safe deallocation.

use std::env;
use std::process;
use std::rc::Rc;

#[derive(Clone)]
struct Cell {
    head: u64,
    tail: Option<Rc<Cell>>,
}

impl Drop for Cell {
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

type List = Option<Rc<Cell>>;

#[inline]
fn cons(head: u64, tail: List) -> List {
    Some(Rc::new(Cell { head, tail }))
}

fn append(mut xs: List, ys: List) -> List {
    if xs.is_none() {
        return ys;
    }
    let mut cur = &mut xs;
    while let Some(rc) = cur {
        let node = Rc::make_mut(rc);
        if node.tail.is_none() {
            node.tail = ys;
            break;
        }
        cur = &mut node.tail;
    }
    xs
}

fn rev(xs: List) -> List {
    let mut rc = match xs {
        Some(c) => c,
        None => return None,
    };
    if let Some(node) = Rc::get_mut(&mut rc) {
        let rest = node.tail.take();
        append(rev(rest), Some(rc))
    } else {
        let head = rc.head;
        let rest = rc.tail.clone();
        append(rev(rest), cons(head, None))
    }
}

fn mk_list(n: u64) -> List {
    let mut l: List = None;
    for i in 1..=n {
        l = cons(i, l);
    }
    l
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: reverse N");
        process::exit(1);
    }
    let n: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: reverse N");
            process::exit(1);
        }
    };
    let r = rev(mk_list(n));
    let mut len: u64 = 0;
    let mut sum: u64 = 0;
    let mut cur = &r;
    while let Some(c) = cur {
        len += 1;
        sum = (sum * 31 + c.head) % 1_000_000_007;
        cur = &c.tail;
    }
    println!("{len} {sum}");
}
