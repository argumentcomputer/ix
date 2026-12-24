// IxCC benchmark twin, Koka 3.2.2: fixture `list-qsort` (rung K2).
//
// Ports IxCC/benchmarks/fixtures/list-qsort/ListQsort.lean: functional list
// quicksort with partition + append on `append (mkList n) (mkList n)`.
// Test n = 500 ("1000 110629505"), bench n = 10000 ("20000 392040664").
//
// Build: $BENCH_KOKA -O2 -o list_qsort list_qsort.kk

module list_qsort
import std/os/env

fun part( p : (a) -> bool, xs : list<a>, l1 : list<a>, l2 : list<a> ) : (list<a>, list<a>)
  match xs
    Nil          -> (l1, l2)
    Cons(h, rst) ->
      if p(h) then part(p, rst, Cons(h, l1), l2)
      else part(p, rst, l1, Cons(h, l2))

fun my-append( xs : list<a>, ys : list<a> ) : list<a>
  match xs
    Nil         -> ys
    Cons(x, xx) -> Cons(x, my-append(xx, ys))

fun qsort( cmp : (a, a) -> bool, xs : list<a> ) : div list<a>
  match xs
    Nil        -> Nil
    Cons(h, t) ->
      val (l1, l2) = part(fn(y) cmp(y, h), t, Nil, Nil)
      my-append(qsort(cmp, l1), my-append(Cons(h, Nil), qsort(cmp, l2)))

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
          val r = qsort(fn(x, y) x <= y, my-append(mk-list(n), mk-list(n)))
          println(r.length.show ++ " " ++ checksum(0, r).show)
        Nothing -> throw("usage: list-qsort N")
    _ -> throw("usage: list-qsort N")
