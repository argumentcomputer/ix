// IxCC benchmark twin, Koka 3.2.2: fixture `queue` (rung K2).
//
// Ports IxCC/benchmarks/fixtures/queue/Queue.lean: Okasaki two-list functional
// queue with snoc/tail/checkf.
// Test n = 1000 (499), bench n = 5000000 (2499999).
//
// Build: $BENCH_KOKA -O2 -o queue queue.kk

module queue
import std/os/env

type fqueue<a>
  FQueue(front : list<a>, rear : list<a>)

fun rev-aux( xs : list<a>, acc : list<a> ) : list<a>
  match xs
    Nil         -> acc
    Cons(x, xx) -> rev-aux(xx, Cons(x, acc))

fun checkf( q : fqueue<a> ) : fqueue<a>
  match q
    FQueue(Nil, r) -> FQueue(rev-aux(r, Nil), Nil)
    _              -> q

fun snoc( q : fqueue<a>, x : a ) : fqueue<a>
  match q
    FQueue(f, r) -> checkf(FQueue(f, Cons(x, r)))

fun q-head( q : fqueue<int> ) : int
  match q
    FQueue(Cons(x, _), _) -> x
    _                     -> 0

fun q-tail( q : fqueue<a> ) : fqueue<a>
  match q
    FQueue(Cons(_, f), r) -> checkf(FQueue(f, r))
    _                     -> q

fun use-queue( n : int, q : fqueue<int> ) : div fqueue<int>
  if n <= 0 then q
  else
    val k = n - 1
    use-queue(k, q-tail(snoc(snoc(q, k), k)))

fun entry( n : int ) : div int
  q-head(use-queue(n, FQueue(Nil, Nil)))

pub fun main()
  match get-args()
    Cons(s, Nil) ->
      match parse-int(s)
        Just(n) -> println(entry(n).show)
        Nothing -> throw("usage: queue N")
    _ -> throw("usage: queue N")
