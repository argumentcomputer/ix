// IxCC benchmark twin, safe Rust (Rc binary tree): fixture `binarytrees` (rung K3).
//
// Ports IxCC/benchmarks/fixtures/binarytrees/BinaryTrees.lean (single-threaded):
// `Tree`, `make`, `check`, `sum_t`, `depth`, and exact tab-separated output
// format matching upstream Lean / CLBG. Uses `std::rc::Rc` with deterministic
// deallocation (zero memory leaks).

use std::env;
use std::process;
use std::rc::Rc;

const MIN_N: u32 = 4;

struct Node {
    left: Tree,
    right: Tree,
}

type Tree = Option<Rc<Node>>;

fn make(d: u32) -> Tree {
    if d == 0 {
        Some(Rc::new(Node {
            left: None,
            right: None,
        }))
    } else {
        Some(Rc::new(Node {
            left: make(d - 1),
            right: make(d - 1),
        }))
    }
}

fn check(t: &Tree) -> u32 {
    match t {
        None => 0,
        Some(node) => 1 + check(&node.left) + check(&node.right),
    }
}

fn sum_t(d: u32, iterations: u64) -> u32 {
    let mut total: u32 = 0;
    for _ in 0..iterations {
        let t = make(d);
        total = total.wrapping_add(check(&t));
    }
    total
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: binarytrees N");
        process::exit(1);
    }
    let n: u32 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: binarytrees N");
            process::exit(1);
        }
    };

    let max_n = (MIN_N + 2).max(n);
    let stretch_n = max_n + 1;

    let stretch_check = {
        let stretch = make(stretch_n);
        check(&stretch)
    };
    println!("stretch tree of depth {}\t check: {}", stretch_n, stretch_check);

    let long_lived = make(max_n);

    let mut d = MIN_N;
    while d <= max_n {
        let iterations = 1u64 << (max_n - d + MIN_N);
        let c = sum_t(d, iterations);
        println!("{}\t trees of depth {}\t check: {}", iterations, d, c);
        d += 2;
    }

    let long_check = check(&long_lived);
    drop(long_lived);
    println!("long lived tree of depth {}\t check: {}", max_n, long_check);
}
