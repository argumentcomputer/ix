use std::env;
use std::process;
use std::rc::Rc;
use std::thread;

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

fn worker(n_threads: u64, tid: u64, arg: u64) -> u64 {
    let n = arg as i32;
    if n <= 1 {
        return if tid == 0 { 1 } else { 0 };
    }
    let mut acc: u64 = 0;
    let mut task_idx: u64 = 0;
    for r0 in 1..=n {
        for r1 in 1..=n {
            if r1 == r0 || r1 == r0 + 1 || r1 == r0 - 1 {
                continue;
            }
            if task_idx % n_threads == tid {
                let prefix = Some(alloc_int(r1, Some(alloc_int(r0, None))));
                let mut solns: SolList = Some(Rc::new(SolNode {
                    head: prefix,
                    tail: None,
                }));
                for _ in 0..(n - 2) {
                    solns = extend(n, solns);
                }
                acc += sol_len(&solns);
                drop(solns);
            }
            task_idx += 1;
        }
    }
    acc
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: mt-nqueens T N");
        process::exit(1);
    }
    let n_threads: u64 = args[1].parse().unwrap_or_else(|_| process::exit(1));
    let arg: u64 = args[2].parse().unwrap_or_else(|_| process::exit(1));
    if n_threads < 1 || n_threads > 256 {
        process::exit(2);
    }

    let total: u64 = thread::scope(|s| {
        let mut handles = Vec::with_capacity((n_threads - 1) as usize);
        for tid in 1..n_threads {
            handles.push(s.spawn(move || worker(n_threads, tid, arg)));
        }
        let mut sum = worker(n_threads, 0, arg);
        for h in handles {
            sum += h.join().unwrap();
        }
        sum
    });
    println!("{}", total);
}
