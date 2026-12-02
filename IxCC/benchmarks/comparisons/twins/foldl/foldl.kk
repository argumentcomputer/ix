// IxCC benchmark twin, Koka 3.2.2: fixture `foldl` (rung K2).
//
// Ports IxCC/benchmarks/fixtures/foldl/Foldl.lean: nested foldl over
// `repeat (repeat 1 n) n`.
// Test n = 1000 (1000000), bench n = 40000 (1600000000).
//
// Build: $BENCH_KOKA -O2 -o foldl foldl.kk

module foldl
import std/os/env

fun my-foldl( f : (b, a) -> b, acc : b, xs : list<a> ) : b
  match xs
    Nil         -> acc
    Cons(x, xx) -> my-foldl(f, f(acc, x), xx)

fun my-repeat( x : a, n : int ) : div list<a>
  if n <= 0 then Nil
  else Cons(x, my-repeat(x, n - 1))

fun entry( n : int ) : div int
  val xss = my-repeat(my-repeat(1, n), n)
  my-foldl(fn(x, y) x + my-foldl(fn(a, b) a + b, 0, y), 0, xss)

pub fun main()
  match get-args()
    Cons(s, Nil) ->
      match parse-int(s)
        Just(n) -> println(entry(n).show)
        Nothing -> throw("usage: foldl N")
    _ -> throw("usage: foldl N")
