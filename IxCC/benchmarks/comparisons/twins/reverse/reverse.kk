// IxCC benchmark twin, Koka 3.2.2: fixture `reverse` (rung K2).
//
// Ports IxCC/benchmarks/fixtures/reverse/Reverse.lean: naive quadratic reverse
// with local append, building [n, ..., 1], reversing to [1, ..., n], and
// printing `length checksum`.
// Test n = 1000 ("1000 436778830"), bench n = 50000 ("50000 417490897").
//
// Build: $BENCH_KOKA -O2 -o reverse reverse.kk

module reverse
import std/os/env

fun my-append( xs : list<a>, ys : list<a> ) : list<a>
  match xs
    Nil         -> ys
    Cons(x, xx) -> Cons(x, my-append(xx, ys))

fun naive-rev( xs : list<a> ) : list<a>
  match xs
    Nil         -> Nil
    Cons(x, xx) -> my-append(naive-rev(xx), Cons(x, Nil))

fun mk-list( n : int ) : div list<int>
  if n <= 0 then Nil
  else Cons(n, mk-list(n - 1))

fun checksum( h : int, xs : list<int> ) : int
  match xs
    Nil         -> h
    Cons(x, xx) -> checksum((h * 31 + x) % 1000000007, xx)

pub fun main()
  match get-args()
    Cons(s, Nil) ->
      match parse-int(s)
        Just(n) ->
          val r = naive-rev(mk-list(n))
          println(r.length.show ++ " " ++ checksum(0, r).show)
        Nothing -> throw("usage: reverse N")
    _ -> throw("usage: reverse N")
