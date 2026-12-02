// IxCC benchmark twin, safe Rust (Rc + FBIP zipper reuse): fixture `rbmap_fbip` (rung K3).
//
// Ports IxCC/benchmarks/fixtures/rbmap_fbip/RbmapFbip.lean (Lorenzen & Leijen
// zipper-based FBIP red-black tree): `Color`, `Tree`, `Zipper` (`NodeL`/`NodeR`/`Done`),
// `rebuild`, `balance`, `ins`, `insert`, `mk_map`, `fold`, and `main`.
// Uses `std::rc::Rc` with unified `Node` cells so descending `Tree` nodes are
// reused in place as `Zipper` frames via `Rc::get_mut` and rebuilt back into
// `Tree` nodes on ascent without reallocating uniquely owned cells.

use std::env;
use std::process;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Color {
    Red,
    Black,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Tree,
    ZipL,
    ZipR,
}

#[derive(Clone)]
struct Node {
    color: Color,
    role: Role,
    val: bool,
    key: u64,
    left: Link,
    right: Link,
}

type Link = Option<Rc<Node>>;

#[inline]
fn mk_cell(
    color: Color,
    role: Role,
    left: Link,
    key: u64,
    val: bool,
    right: Link,
    reuse: Option<Rc<Node>>,
) -> Link {
    if let Some(mut rc) = reuse {
        if let Some(n) = Rc::get_mut(&mut rc) {
            n.color = color;
            n.role = role;
            n.val = val;
            n.key = key;
            n.left = left;
            n.right = right;
            return Some(rc);
        }
    }
    Some(Rc::new(Node {
        color,
        role,
        val,
        key,
        left,
        right,
    }))
}

#[inline]
fn unpack(mut rc: Rc<Node>) -> (Color, Role, Link, u64, bool, Link, Option<Rc<Node>>) {
    if let Some(n) = Rc::get_mut(&mut rc) {
        let color = n.color;
        let role = n.role;
        let val = n.val;
        let key = n.key;
        let left = n.left.take();
        let right = n.right.take();
        (color, role, left, key, val, right, Some(rc))
    } else {
        let color = rc.color;
        let role = rc.role;
        let val = rc.val;
        let key = rc.key;
        let left = rc.left.clone();
        let right = rc.right.clone();
        (color, role, left, key, val, right, None)
    }
}

fn rebuild(mut t: Link, mut z: Link) -> Link {
    while let Some(z_rc) = z {
        let (c, role, l, k, v, r, reuse) = unpack(z_rc);
        match role {
            Role::ZipR => {
                // ZipR stores: left = l (Tree), right = parent zipper
                t = mk_cell(c, Role::Tree, l, k, v, t, reuse);
                z = r;
            }
            Role::ZipL => {
                // ZipL stores: left = parent zipper, right = r (Tree)
                t = mk_cell(c, Role::Tree, t, k, v, r, reuse);
                z = l;
            }
            Role::Tree => unreachable!(),
        }
    }
    t
}

fn balance(mut l: Link, mut k: u64, mut v: bool, mut r: Link, mut z: Link, mut cur_reuse: Option<Rc<Node>>) -> Link {
    loop {
        let Some(z1_rc) = z else {
            return mk_cell(Color::Black, Role::Tree, l, k, v, r, cur_reuse);
        };
        let (c1, role1, a1, k1, v1, b1, r1_reuse) = unpack(z1_rc);
        match (c1, role1) {
            (Color::Black, Role::ZipR) => {
                let red = mk_cell(Color::Red, Role::Tree, l, k, v, r, cur_reuse);
                let blk = mk_cell(Color::Black, Role::Tree, a1, k1, v1, red, r1_reuse);
                return rebuild(blk, b1);
            }
            (Color::Black, Role::ZipL) => {
                let red = mk_cell(Color::Red, Role::Tree, l, k, v, r, cur_reuse);
                let blk = mk_cell(Color::Black, Role::Tree, red, k1, v1, b1, r1_reuse);
                return rebuild(blk, a1);
            }
            (Color::Red, Role::ZipR) => {
                // a1 = l1, b1 = z1
                let Some(z2_rc) = b1 else {
                    let red = mk_cell(Color::Red, Role::Tree, l, k, v, r, cur_reuse);
                    return mk_cell(Color::Black, Role::Tree, a1, k1, v1, red, r1_reuse);
                };
                let (_, role2, a2, k2, v2, b2, r2_reuse) = unpack(z2_rc);
                match role2 {
                    Role::ZipR => {
                        // a2 = l2, b2 = z2
                        let nl = mk_cell(Color::Black, Role::Tree, a2, k2, v2, a1, r2_reuse);
                        let nr = mk_cell(Color::Black, Role::Tree, l, k, v, r, cur_reuse);
                        l = nl;
                        k = k1;
                        v = v1;
                        r = nr;
                        z = b2;
                        cur_reuse = r1_reuse;
                    }
                    Role::ZipL => {
                        // a2 = z2, b2 = r2
                        let nl = mk_cell(Color::Black, Role::Tree, a1, k1, v1, l, r1_reuse);
                        let nr = mk_cell(Color::Black, Role::Tree, r, k2, v2, b2, r2_reuse);
                        l = nl;
                        r = nr;
                        z = a2;
                    }
                    Role::Tree => unreachable!(),
                }
            }
            (Color::Red, Role::ZipL) => {
                // a1 = z1, b1 = r1
                let Some(z2_rc) = a1 else {
                    let red = mk_cell(Color::Red, Role::Tree, l, k, v, r, cur_reuse);
                    return mk_cell(Color::Black, Role::Tree, red, k1, v1, b1, r1_reuse);
                };
                let (_, role2, a2, k2, v2, b2, r2_reuse) = unpack(z2_rc);
                match role2 {
                    Role::ZipR => {
                        // a2 = l2, b2 = z2
                        let nl = mk_cell(Color::Black, Role::Tree, a2, k2, v2, l, r2_reuse);
                        let nr = mk_cell(Color::Black, Role::Tree, r, k1, v1, b1, r1_reuse);
                        l = nl;
                        r = nr;
                        z = b2;
                    }
                    Role::ZipL => {
                        // a2 = z2, b2 = r2
                        let nl = mk_cell(Color::Black, Role::Tree, l, k, v, r, cur_reuse);
                        let nr = mk_cell(Color::Black, Role::Tree, b1, k2, v2, b2, r2_reuse);
                        l = nl;
                        k = k1;
                        v = v1;
                        r = nr;
                        z = a2;
                        cur_reuse = r1_reuse;
                    }
                    Role::Tree => unreachable!(),
                }
            }
            (_, Role::Tree) => unreachable!(),
        }
    }
}

fn insert(kx: u64, vx: bool, mut t: Link) -> Link {
    let mut z: Link = None;
    while let Some(rc) = t {
        let (c, _, a, ky, vy, b, reuse) = unpack(rc);
        if kx < ky {
            z = mk_cell(c, Role::ZipL, z, ky, vy, b, reuse);
            t = a;
        } else if kx > ky {
            z = mk_cell(c, Role::ZipR, a, ky, vy, z, reuse);
            t = b;
        } else {
            let updated = mk_cell(c, Role::Tree, a, kx, vx, b, reuse);
            return rebuild(updated, z);
        }
    }
    balance(None, kx, vx, None, z, None)
}

fn mk_map(mut n: u64) -> Link {
    let mut m: Link = None;
    while n > 0 {
        n -= 1;
        m = insert(n, n % 10 == 0, m);
    }
    m
}

fn fold_count(mut t: &Link, mut acc: u64) -> u64 {
    while let Some(node) = t {
        acc = fold_count(&node.left, acc);
        if node.val {
            acc += 1;
        }
        t = &node.right;
    }
    acc
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: rbmap_fbip N");
        process::exit(1);
    }
    let n: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: rbmap_fbip N");
            process::exit(1);
        }
    };
    let m = mk_map(n);
    let ans = fold_count(&m, 0);
    drop(m);
    println!("{}", ans);
}
