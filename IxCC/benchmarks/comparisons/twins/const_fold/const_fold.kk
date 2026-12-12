// IxCC benchmark twin, Koka 3.2.2: fixture `const_fold` (rung K3).
//
// Ports IxCC/benchmarks/fixtures/const_fold/ConstFold.lean (and Koka's `cfold.kk`):
// Expr AST, mkExpr, appendAdd, appendMul, reassoc, constFolding, eval.
// Uses saturating pred0 for Nat subtraction (v - 1) in mkExpr.
// Test n = 15 ("93011 93011"), bench n = 23 ("29607646 29607646").
//
// Build: $BENCH_KOKA -O2 -o const_fold const_fold.kk

module const_fold
import std/os/env

type expr
  Var(v : int)
  Val(v : int)
  Add(l : expr, r : expr)
  Mul(l : expr, r : expr)

fun pred0( v : int ) : int
  if v <= 0 then 0 else v - 1

fun mk-expr( n : int, v : int ) : div expr
  if n <= 0 then
    if v == 0 then Var(1) else Val(v)
  else
    Add(mk-expr(n - 1, v + 1), mk-expr(n - 1, pred0(v)))

fun append-add( e1 : expr, e3 : expr ) : expr
  match e1
    Add(a, b) -> Add(a, append-add(b, e3))
    _         -> Add(e1, e3)

fun append-mul( e1 : expr, e3 : expr ) : expr
  match e1
    Mul(a, b) -> Mul(a, append-mul(b, e3))
    _         -> Mul(e1, e3)

fun reassoc( e : expr ) : expr
  match e
    Add(e1, e2) -> append-add(reassoc(e1), reassoc(e2))
    Mul(e1, e2) -> append-mul(reassoc(e1), reassoc(e2))
    _           -> e

fun const-folding( e : expr ) : expr
  match e
    Add(e1, e2) ->
      val a1 = const-folding(e1)
      val a2 = const-folding(e2)
      match (a1, a2)
        (Val(a), Val(b))          -> Val(a + b)
        (Val(a), Add(x, Val(b)))  -> Add(Val(a + b), x)
        (Val(a), Add(Val(b), x))  -> Add(Val(a + b), x)
        _                         -> Add(a1, a2)
    Mul(e1, e2) ->
      val a1 = const-folding(e1)
      val a2 = const-folding(e2)
      match (a1, a2)
        (Val(a), Val(b))          -> Val(a * b)
        (Val(a), Mul(x, Val(b)))  -> Mul(Val(a * b), x)
        (Val(a), Mul(Val(b), x))  -> Mul(Val(a * b), x)
        _                         -> Mul(a1, a2)
    _ -> e

fun eval( e : expr ) : int
  match e
    Var(_)    -> 0
    Val(v)    -> v
    Add(l, r) -> eval(l) + eval(r)
    Mul(l, r) -> eval(l) * eval(r)

fun entry( n : int ) : div (int, int)
  val e = mk-expr(n, 1)
  val v1 = eval(e)
  val v2 = eval(const-folding(reassoc(e)))
  (v1, v2)

pub fun main()
  match get-args()
    Cons(s, Nil) ->
      match parse-int(s)
        Just(n) ->
          val (v1, v2) = entry(n)
          println(v1.show ++ " " ++ v2.show)
        Nothing -> throw("usage: const_fold N")
    _ -> throw("usage: const_fold N")
