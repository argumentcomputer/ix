// IxCC benchmark twin, Koka 3.2.2: fixture `binarytrees` (rung K3).
//
// Ports IxCC/benchmarks/fixtures/binarytrees/BinaryTrees.lean (and Koka's
// `binarytrees.kk`), printing the exact Lean/CLBG output lines.
// Test n = 14, bench n = 21.
//
// Build: $BENCH_KOKA -O2 -o binarytrees binarytrees.kk

module binarytrees
import std/os/env
import std/num/int32

type tree
  Tip
  Node(left : tree, right : tree)

fun make-aux( n : int32, d : int ) : div tree
  if d <= 0 then Node(Tip, Tip)
  else Node(make-aux(n, d - 1), make-aux(n.inc, d - 1))

fun make( d : int ) : div tree
  make-aux(d.int32, d)

fun check( t : tree ) : int
  match t
    Tip        -> 0
    Node(l, r) -> 1 + check(l) + check(r)

fun sum-t( d : int, i : int, acc : int ) : div int
  if i <= 0 then acc
  else sum-t(d, i - 1, acc + check(make(d)))

fun pow2( k : int ) : div int
  if k <= 0 then 1 else 2 * pow2(k - 1)

fun depth-loop( d : int, m : int, min-n : int ) : div list<(int, int, int)>
  if d <= m then
    val iters = pow2(m - d + min-n)
    val c = sum-t(d, iters, 0)
    Cons((iters, d, c), depth-loop(d + 2, m, min-n))
  else Nil

fun print-rows( rows : list<(int, int, int)> ) : console ()
  match rows
    Cons((m, d, c), rest) ->
      println(m.show ++ "\t trees of depth " ++ d.show ++ "\t check: " ++ c.show)
      print-rows(rest)
    Nil -> ()

pub fun main()
  match get-args()
    Cons(s, Nil) ->
      match parse-int(s)
        Just(n) ->
          val min-n = 4
          val max-n = if min-n + 2 > n then min-n + 2 else n
          val stretch-n = max-n + 1
          val c = check(make(stretch-n))
          val long-t = make(max-n)
          val rows = depth-loop(min-n, max-n, min-n)
          val long-c = check(long-t)
          println("stretch tree of depth " ++ stretch-n.show ++ "\t check: " ++ c.show)
          print-rows(rows)
          println("long lived tree of depth " ++ max-n.show ++ "\t check: " ++ long-c.show)
        Nothing -> throw("usage: binarytrees N")
    _ -> throw("usage: binarytrees N")
