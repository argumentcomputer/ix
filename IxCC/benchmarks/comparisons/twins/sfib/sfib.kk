// IxCC benchmark twin, Koka 3.2.2: fixture `sfib` (rung K1).
//
// Ports IxCC/benchmarks/fixtures/sfib/Sfib.lean (Koka `sfib-int.kk` recurrence):
// tail loop on `x * x + x + 2`, restarted to 1 above 10^9 so every value stays
// below 10^18 + 10^9 + 2 < 2^60.
// Test n = 1000 (258574), bench n = 100000000 (258574).
//
// Build: $BENCH_KOKA -O2 -o sfib sfib.kk

module sfib
import std/os/env
import std/num/int64

fun sfib-go( n : int64, x : int64 ) : div int64
  if n <= 0.int64 then x
  elif x > 1000000000.int64 then sfib-go(n - 1.int64, 1.int64)
  else sfib-go(n - 1.int64, x * x + x + 2.int64)

pub fun main()
  match get-args()
    Cons(s, Nil) ->
      match parse-int(s)
        Just(n) -> println(sfib-go(n.int64, 1.int64).int.show)
        Nothing -> throw("usage: sfib N")
    _ -> throw("usage: sfib N")
