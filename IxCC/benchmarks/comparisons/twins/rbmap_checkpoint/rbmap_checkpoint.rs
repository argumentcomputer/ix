// IxCC benchmark twin, safe Rust (persistent RC red-black tree):
// fixture `rbmap_checkpoint` (rung K3).
//
// Ports IxCC/benchmarks/fixtures/rbmap_checkpoint/RbmapCheckpoint.lean:
// persistent path-copying red-black tree with `std::rc::Rc` preserving all
// checkpoints. Shared nodes are never mutated in place; `Rc::get_mut` only
// reuses unshared (rc == 1) nodes created along the current insertion path.

use std::env;
use std::process;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Color {
    Red,
    Black,
}

#[derive(Clone)]
struct Node {
    color: Color,
    val: bool,
    key: u64,
    left: Tree,
    right: Tree,
}

type Tree = Option<Rc<Node>>;

#[inline]
fn mk_node(
    color: Color,
    left: Tree,
    key: u64,
    val: bool,
    right: Tree,
    reuse: Option<Rc<Node>>,
) -> Tree {
    if let Some(mut rc) = reuse {
        if let Some(n) = Rc::get_mut(&mut rc) {
            n.color = color;
            n.val = val;
            n.key = key;
            n.left = left;
            n.right = right;
            return Some(rc);
        }
    }
    Some(Rc::new(Node {
        color,
        val,
        key,
        left,
        right,
    }))
}

#[inline]
fn unpack_node(mut rc: Rc<Node>) -> (Color, Tree, u64, bool, Tree, Option<Rc<Node>>) {
    if let Some(n) = Rc::get_mut(&mut rc) {
        let color = n.color;
        let val = n.val;
        let key = n.key;
        let left = n.left.take();
        let right = n.right.take();
        (color, left, key, val, right, Some(rc))
    } else {
        let color = rc.color;
        let val = rc.val;
        let key = rc.key;
        let left = rc.left.clone();
        let right = rc.right.clone();
        (color, left, key, val, right, None)
    }
}

#[inline]
fn is_red(t: &Tree) -> bool {
    matches!(t, Some(n) if n.color == Color::Red)
}

#[inline]
fn balance1(kv: u64, vv: bool, t: Tree, node: Tree, outer_reuse: Option<Rc<Node>>) -> Tree {
    let Some(node_rc) = node else {
        return None;
    };
    let (_, l, ky, vy, r, node_reuse) = unpack_node(node_rc);
    if is_red(&l) {
        let (_, ll, kx, vx, r1, l_reuse) = unpack_node(l.unwrap());
        let b_left = mk_node(Color::Black, ll, kx, vx, r1, l_reuse);
        let b_right = mk_node(Color::Black, r, kv, vv, t, outer_reuse);
        return mk_node(Color::Red, b_left, ky, vy, b_right, node_reuse);
    }
    if is_red(&r) {
        let (_, l2, kx, vx, rr, r_reuse) = unpack_node(r.unwrap());
        let b_left = mk_node(Color::Black, l, ky, vy, l2, node_reuse);
        let b_right = mk_node(Color::Black, rr, kv, vv, t, outer_reuse);
        return mk_node(Color::Red, b_left, kx, vx, b_right, r_reuse);
    }
    let red_left = mk_node(Color::Red, l, ky, vy, r, node_reuse);
    mk_node(Color::Black, red_left, kv, vv, t, outer_reuse)
}

#[inline]
fn balance2(t: Tree, kv: u64, vv: bool, node: Tree, outer_reuse: Option<Rc<Node>>) -> Tree {
    let Some(node_rc) = node else {
        return None;
    };
    let (_, l, ky, vy, r, node_reuse) = unpack_node(node_rc);
    if is_red(&l) {
        let (_, ll, kx, vx, r1, l_reuse) = unpack_node(l.unwrap());
        let b_left = mk_node(Color::Black, t, kv, vv, ll, outer_reuse);
        let b_right = mk_node(Color::Black, r1, ky, vy, r, node_reuse);
        return mk_node(Color::Red, b_left, kx, vx, b_right, l_reuse);
    }
    if is_red(&r) {
        let (_, l2, kx, vx, rr, r_reuse) = unpack_node(r.unwrap());
        let b_left = mk_node(Color::Black, t, kv, vv, l, outer_reuse);
        let b_right = mk_node(Color::Black, l2, kx, vx, rr, r_reuse);
        return mk_node(Color::Red, b_left, ky, vy, b_right, node_reuse);
    }
    let red_right = mk_node(Color::Red, l, ky, vy, r, node_reuse);
    mk_node(Color::Black, t, kv, vv, red_right, outer_reuse)
}

fn ins(kx: u64, vx: bool, t: Tree) -> Tree {
    let Some(rc) = t else {
        return mk_node(Color::Red, None, kx, vx, None, None);
    };
    let (c, a, ky, vy, b, reuse) = unpack_node(rc);
    if c == Color::Red {
        if kx < ky {
            mk_node(Color::Red, ins(kx, vx, a), ky, vy, b, reuse)
        } else if kx == ky {
            mk_node(Color::Red, a, kx, vx, b, reuse)
        } else {
            mk_node(Color::Red, a, ky, vy, ins(kx, vx, b), reuse)
        }
    } else if kx < ky {
        if is_red(&a) {
            balance1(ky, vy, b, ins(kx, vx, a), reuse)
        } else {
            mk_node(Color::Black, ins(kx, vx, a), ky, vy, b, reuse)
        }
    } else if kx == ky {
        mk_node(Color::Black, a, kx, vx, b, reuse)
    } else if is_red(&b) {
        balance2(a, ky, vy, ins(kx, vx, b), reuse)
    } else {
        mk_node(Color::Black, a, ky, vy, ins(kx, vx, b), reuse)
    }
}

#[inline]
fn set_black(t: Tree) -> Tree {
    let Some(mut rc) = t else {
        return None;
    };
    if let Some(n) = Rc::get_mut(&mut rc) {
        n.color = Color::Black;
        Some(rc)
    } else {
        Some(Rc::new(Node {
            color: Color::Black,
            val: rc.val,
            key: rc.key,
            left: rc.left.clone(),
            right: rc.right.clone(),
        }))
    }
}

#[inline]
fn insert(k: u64, v: bool, t: Tree) -> Tree {
    if is_red(&t) {
        set_black(ins(k, v, t))
    } else {
        ins(k, v, t)
    }
}

fn mk_map(mut n: u64, freq: u64) -> Vec<Tree> {
    let mut checkpoints = Vec::new();
    let mut m: Tree = None;
    while n > 0 {
        n -= 1;
        m = insert(n, n % 10 == 0, m);
        if n % freq == 0 {
            checkpoints.push(m.clone());
        }
    }
    checkpoints.push(m);
    checkpoints
}

fn fold_count(mut t: &Tree, mut acc: u64) -> u64 {
    while let Some(node) = t {
        acc = fold_count(&node.left, acc);
        if node.val {
            acc += 1;
        }
        t = &node.right;
    }
    acc
}

fn my_len(checkpoints: &[Tree]) -> u64 {
    checkpoints.iter().filter(|t| t.is_some()).count() as u64
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: rbmap_checkpoint N FREQ");
        process::exit(1);
    }
    let n: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: rbmap_checkpoint N FREQ");
            process::exit(1);
        }
    };
    let mut freq: u64 = match args[2].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: rbmap_checkpoint N FREQ");
            process::exit(1);
        }
    };
    if freq == 0 {
        freq = 1;
    }
    let checkpoints = mk_map(n, freq);
    let len = my_len(&checkpoints);
    let count = match checkpoints.last() {
        Some(t) => fold_count(t, 0),
        None => 0,
    };
    drop(checkpoints);
    println!("{} {}", len, count);
}
