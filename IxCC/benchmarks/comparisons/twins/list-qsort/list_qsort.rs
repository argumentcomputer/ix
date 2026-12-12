//! K2 list-qsort: idiomatic Rc-based Rust twin of ListQsort.lean / list_qsort.c.
//!
//! Functional quicksort on `std::rc::Rc` cons cells with head as pivot;
//! `part` and `append` relink uniquely owned cells in place via `Rc::get_mut`
//! (matching Lean/IxCC/Perceus RC cell reuse), and `Cell` uses iterative `Drop`.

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

fn part(mut l: List, pivot: u64) -> (List, List) {
    let mut l1: List = None;
    let mut l2: List = None;
    while let Some(mut rc) = l {
        if let Some(node) = Rc::get_mut(&mut rc) {
            let next = node.tail.take();
            if node.head <= pivot {
                node.tail = l1;
                l1 = Some(rc);
            } else {
                node.tail = l2;
                l2 = Some(rc);
            }
            l = next;
        } else {
            if rc.head <= pivot {
                l1 = cons(rc.head, l1);
            } else {
                l2 = cons(rc.head, l2);
            }
            l = rc.tail.clone();
        }
    }
    (l1, l2)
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

fn qsort_list(l: List) -> List {
    let mut rc = match l {
        Some(c) => c,
        None => return None,
    };
    let (pivot, tail, single) = if let Some(node) = Rc::get_mut(&mut rc) {
        let h = node.head;
        let t = node.tail.take();
        (h, t, Some(rc))
    } else {
        let h = rc.head;
        let t = rc.tail.clone();
        (h, t, cons(h, None))
    };
    let (l1, l2) = part(tail, pivot);
    append(qsort_list(l1), append(single, qsort_list(l2)))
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
        eprintln!("usage: list-qsort N");
        process::exit(1);
    }
    let n: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: list-qsort N");
            process::exit(1);
        }
    };
    let r = qsort_list(append(mk_list(n), mk_list(n)));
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
