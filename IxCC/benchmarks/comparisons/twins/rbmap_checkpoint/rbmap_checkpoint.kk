// IxCC benchmark twin, Koka 3.2.2: fixture `rbmap_checkpoint` (rung K3).
//
// Ports IxCC/benchmarks/fixtures/rbmap_checkpoint/RbmapCheckpoint.lean
// (and Koka's Perceus `rbtree-ck.kk`): persistent checkpoints of the
// functional red-black tree every `freq` insertions.
// Test n = 100000 freq = 10 ("10001 10000"), bench n = 2000000 freq = 1 ("2000001 200000").
//
// Build: $BENCH_KOKA -O2 -o rbmap_checkpoint rbmap_checkpoint.kk

module rbmap_checkpoint
import std/os/env

type color
  Red
  Black

type tree
  Leaf
  Node(color : color, left : tree, key : int, value : bool, right : tree)

fun is-red( t : tree ) : bool
  match t
    Node(Red, _, _, _, _) -> True
    _                     -> False

fun balance-left( l : tree, k : int, v : bool, r : tree ) : tree
  match l
    Node(_, Node(Red, lx, kx, vx, rx), ky, vy, ry) ->
      Node(Red, Node(Black, lx, kx, vx, rx), ky, vy, Node(Black, ry, k, v, r))
    Node(_, ly, ky, vy, Node(Red, lx, kx, vx, rx)) ->
      Node(Red, Node(Black, ly, ky, vy, lx), kx, vx, Node(Black, rx, k, v, r))
    Node(_, lx, kx, vx, rx) ->
      Node(Black, Node(Red, lx, kx, vx, rx), k, v, r)
    Leaf -> Leaf

fun balance-right( l : tree, k : int, v : bool, r : tree ) : tree
  match r
    Node(_, Node(Red, lx, kx, vx, rx), ky, vy, ry) ->
      Node(Red, Node(Black, l, k, v, lx), kx, vx, Node(Black, rx, ky, vy, ry))
    Node(_, lx, kx, vx, Node(Red, ly, ky, vy, ry)) ->
      Node(Red, Node(Black, l, k, v, lx), kx, vx, Node(Black, ly, ky, vy, ry))
    Node(_, lx, kx, vx, rx) ->
      Node(Black, l, k, v, Node(Red, lx, kx, vx, rx))
    Leaf -> Leaf

fun ins( t : tree, k : int, v : bool ) : tree
  match t
    Leaf -> Node(Red, Leaf, k, v, Leaf)
    Node(Red, l, kx, vx, r) ->
      if k < kx then Node(Red, ins(l, k, v), kx, vx, r)
      elif k == kx then Node(Red, l, k, v, r)
      else Node(Red, l, kx, vx, ins(r, k, v))
    Node(Black, l, kx, vx, r) ->
      if k < kx then
        if is-red(l) then balance-left(ins(l, k, v), kx, vx, r)
        else Node(Black, ins(l, k, v), kx, vx, r)
      elif k == kx then Node(Black, l, k, v, r)
      elif is-red(r) then balance-right(l, kx, vx, ins(r, k, v))
      else Node(Black, l, kx, vx, ins(r, k, v))

fun set-black( t : tree ) : tree
  match t
    Node(_, l, k, v, r) -> Node(Black, l, k, v, r)
    _                   -> t

fun insert( t : tree, k : int, v : bool ) : tree
  if is-red(t) then set-black(ins(t, k, v)) else ins(t, k, v)

fun fold( t : tree, b : int, f : (int, bool, int) -> int ) : int
  match t
    Leaf                -> b
    Node(_, l, k, v, r) -> fold(r, f(k, v, fold(l, b, f)), f)

fun mk-map-aux( freq : int, n : int, m : tree, r : list<tree> ) : div list<tree>
  if n <= 0 then Cons(m, r)
  else
    val k = n - 1
    val m1 = insert(m, k, k % 10 == 0)
    val r1 = if k % freq == 0 then Cons(m1, r) else r
    mk-map-aux(freq, k, m1, r1)

fun my-len( xs : list<tree>, acc : int ) : int
  match xs
    Cons(Node(_, _, _, _, _), rest) -> my-len(rest, acc + 1)
    Cons(_, rest)                   -> my-len(rest, acc)
    Nil                             -> acc

fun entry( n : int, freq0 : int ) : div (int, int)
  val freq = if freq0 == 0 then 1 else freq0
  val mlist = mk-map-aux(freq, n, Leaf, Nil)
  val top = match mlist
    Cons(t, _) -> t
    Nil        -> Leaf
  val v = fold(top, 0, fn(_, b, r) if b then r + 1 else r)
  (my-len(mlist, 0), v)

pub fun main()
  match get-args()
    Cons(sn, Cons(sf, Nil)) ->
      match (parse-int(sn), parse-int(sf))
        (Just(n), Just(f)) ->
          val (len, v) = entry(n, f)
          println(len.show ++ " " ++ v.show)
        _ -> throw("usage: rbmap_checkpoint N FREQ")
    _ -> throw("usage: rbmap_checkpoint N FREQ")
