// IxCC benchmark twin, Koka 3.2.2: fixture `nqueens` (rung K2).
//
// Adapted from upstream Koka `test/bench/koka/nqueens.kk` (vendored at
// IxCC/benchmarks/fixtures/nqueens/upstream/nqueens.kk), taking N from argv.
// Test n = 8 (92), bench n = 13 (73712).
//
// Build: $BENCH_KOKA -O2 -o nqueens nqueens.kk

module nqueens
import std/os/env
import std/num/int32

alias solution = list<int32>
alias solutions = list<list<int32>>

fun safe( queen : int32, diag : int32, ^xs : solution ) : bool
  match xs
    Cons(q, qs) -> (queen != q && queen != (q + diag) && queen != (q - diag) && safe(queen, diag.inc, qs))
    _           -> True

fun append-safe( queen : int32, xs : solution, xss : solutions ) : div solutions
  if queen <= 0.int32 then xss
  elif safe(queen, 1.int32, xs) then append-safe(queen.dec, xs, Cons(Cons(queen, xs), xss))
  else append-safe(queen.dec, xs, xss)

fun extend( queen : int32, acc : solutions, xss : solutions ) : div solutions
  match xss
    Cons(xs, rest) -> extend(queen, append-safe(queen, xs, acc), rest)
    Nil            -> acc

fun find-solutions( n : int32, queen : int32 ) : div solutions
  if queen.is-zero
    then [[]]
    else extend(n, [], find-solutions(n, queen.dec))

fun queens( n : int32 ) : div int
  find-solutions(n, n).length

pub fun main()
  match get-args()
    Cons(s, Nil) ->
      match parse-int(s)
        Just(n) -> println(queens(n.int32).show)
        Nothing -> throw("usage: nqueens N")
    _ -> throw("usage: nqueens N")
