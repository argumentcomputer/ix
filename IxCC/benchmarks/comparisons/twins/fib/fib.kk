// IxCC benchmark twin, Koka 3.2.2: fixture `fib` (rung K1).
//
// Ports IxCC/benchmarks/fixtures/fib/Fib.lean: structural recursion on 0/1/n+2.
// Numeric domain: Koka `int` (arbitrary precision with fast small-int path).
// Test n = 25 (75025), bench n = 40 (102334155).
//
// Build: $BENCH_KOKA -O2 -o fib fib.kk

module fib
import std/os/env

fun fib( n : int ) : div int
  if n <= 0 then 0
  elif n == 1 then 1
  else fib(n - 2) + fib(n - 1)

pub fun main()
  match get-args()
    Cons(s, Nil) ->
      match parse-int(s)
        Just(n) -> println(fib(n).show)
        Nothing -> throw("usage: fib N")
    _ -> throw("usage: fib N")
