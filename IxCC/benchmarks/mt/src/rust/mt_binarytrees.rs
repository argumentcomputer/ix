use std::env;
use std::process;
use std::rc::Rc;
use std::thread;

const MIN_N: u32 = 4;

struct Node {
    left: Tree,
    right: Tree,
}

type Tree = Option<Rc<Node>>;

fn make_tree(n: u32, d: u32) -> Tree {
    if d == 0 {
        Some(Rc::new(Node {
            left: None,
            right: None,
        }))
    } else {
        Some(Rc::new(Node {
            left: make_tree(n, d - 1),
            right: make_tree(n.wrapping_add(1), d - 1),
        }))
    }
}

fn check_tree(t: &Tree) -> u64 {
    match t {
        None => 0,
        Some(node) => 1 + check_tree(&node.left) + check_tree(&node.right),
    }
}

fn worker(n_threads: u64, tid: u64, arg: u64) -> u64 {
    let max_n = (MIN_N + 2).max(arg as u32);
    let stretch_n = max_n + 1;
    let mut acc: u64 = 0;

    if tid == 0 {
        let stretch = make_tree(stretch_n, stretch_n);
        acc += check_tree(&stretch);
    }

    let has_long = (n_threads == 1 && tid == 0) || (n_threads > 1 && tid == 1);
    let long_lived = if has_long {
        make_tree(max_n, max_n)
    } else {
        None
    };

    let mut d = MIN_N;
    while d <= max_n {
        let iters: u64 = 1u64 << (max_n - d + MIN_N);
        let lo = (iters * tid) / n_threads;
        let hi = (iters * (tid + 1)) / n_threads;
        for _ in lo..hi {
            let t = make_tree(d, d);
            acc += check_tree(&t);
        }
        d += 2;
    }

    if has_long {
        acc += check_tree(&long_lived);
        drop(long_lived);
    }

    acc
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: mt-binarytrees T N");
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
