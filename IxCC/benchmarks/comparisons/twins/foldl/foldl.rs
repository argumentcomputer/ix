//! K2 foldl: idiomatic Rc-based Rust twin of Foldl.lean / foldl.c.
//!
//! Outer list holds `n` shared `Rc` references to one inner list of `n` ones
//! (`repeat (repeat 1 n) n`), folded with `foldl`. Iterative `Drop` avoids
//! stack overflow when dropping 40,000-element lists.

use std::env;
use std::process;
use std::rc::Rc;

struct ICell {
    head: u64,
    tail: Option<Rc<ICell>>,
}

impl Drop for ICell {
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

struct LCell {
    head: Option<Rc<ICell>>,
    tail: Option<Rc<LCell>>,
}

impl Drop for LCell {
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

type IList = Option<Rc<ICell>>;
type LList = Option<Rc<LCell>>;

fn add(x: u64, y: u64) -> u64 {
    x + y
}

fn foldl_i(f: fn(u64, u64) -> u64, mut acc: u64, mut xs: &IList) -> u64 {
    while let Some(node) = xs {
        acc = f(acc, node.head);
        xs = &node.tail;
    }
    acc
}

fn add_sum(x: u64, y: &IList) -> u64 {
    x + foldl_i(add, 0, y)
}

fn foldl_l(f: fn(u64, &IList) -> u64, mut acc: u64, mut xs: &LList) -> u64 {
    while let Some(node) = xs {
        acc = f(acc, &node.head);
        xs = &node.tail;
    }
    acc
}

fn repeat_i(x: u64, n: u64) -> IList {
    let mut l: IList = None;
    for _ in 0..n {
        l = Some(Rc::new(ICell { head: x, tail: l }));
    }
    l
}

fn repeat_l(x: IList, n: u64) -> LList {
    let mut l: LList = None;
    for _ in 0..n {
        l = Some(Rc::new(LCell {
            head: x.clone(),
            tail: l,
        }));
    }
    l
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: foldl N");
        process::exit(1);
    }
    let n: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: foldl N");
            process::exit(1);
        }
    };
    let outer = repeat_l(repeat_i(1, n), n);
    println!("{}", foldl_l(add_sum, 0, &outer));
}
