//! K2 queue: idiomatic Rc-based Rust twin of Queue.lean / queue.c.
//!
//! Two-list functional queue using `std::rc::Rc` with `Rc::get_mut` unique-cell
//! reuse during reversal and `Rc::try_unwrap` on pop, plus iterative `Drop` so
//! 5M-node queues deallocate without stack overflow.

use std::env;
use std::process;
use std::rc::Rc;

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

struct Queue {
    f: List,
    r: List,
}

#[inline]
fn cons(head: u64, tail: List) -> List {
    Some(Rc::new(Cell { head, tail }))
}

fn reverse_aux(mut l: List, mut acc: List) -> List {
    while let Some(mut rc) = l {
        if let Some(node) = Rc::get_mut(&mut rc) {
            let next = node.tail.take();
            node.tail = acc;
            acc = Some(rc);
            l = next;
        } else {
            acc = cons(rc.head, acc);
            l = rc.tail.clone();
        }
    }
    acc
}

#[inline]
fn checkf(mut q: Queue) -> Queue {
    if q.f.is_none() {
        q.f = reverse_aux(q.r.take(), None);
    }
    q
}

#[inline]
fn snoc(mut q: Queue, x: u64) -> Queue {
    q.r = cons(x, q.r);
    checkf(q)
}

#[inline]
fn head(q: &Queue) -> u64 {
    match &q.f {
        Some(c) => c.head,
        None => 0,
    }
}

#[inline]
fn tail(mut q: Queue) -> Queue {
    if let Some(rc) = q.f.take() {
        q.f = match Rc::try_unwrap(rc) {
            Ok(mut cell) => cell.tail.take(),
            Err(shared) => shared.tail.clone(),
        };
    }
    checkf(q)
}

fn use_queue(mut n: u64, mut q: Queue) -> Queue {
    while n != 0 {
        let v = n - 1;
        q = tail(snoc(snoc(q, v), v));
        n -= 1;
    }
    q
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: queue N");
        process::exit(1);
    }
    let n: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: queue N");
            process::exit(1);
        }
    };
    let q = use_queue(n, Queue { f: None, r: None });
    println!("{}", head(&q));
}
