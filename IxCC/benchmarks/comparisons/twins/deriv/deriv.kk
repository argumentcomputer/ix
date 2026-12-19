// IxCC benchmark twin, Koka 3.2.2: fixture `deriv` (rung K3).
//
// Ports IxCC/benchmarks/fixtures/deriv/Deriv.lean: symbolic differentiation
// of x^x with algebraic simplification (`mk-add`, `mk-mul`, `mk-pow`, `mk-ln`,
// `mk-inv`) and AST node counting.
// Test n = 6 (12847), bench n = 9 (3783890).
//
// Build: $BENCH_KOKA -O2 -o deriv deriv.kk

module deriv
import std/os/env

type expr
  Val(v : int)
  Var
  Add(l : expr, r : expr)
  Mul(l : expr, r : expr)
  Pow(l : expr, r : expr)
  Ln(e : expr)
  Inv(e : expr)

fun mk-add( a : expr, b : expr ) : expr
  match (a, b)
    (Val(0), _)       -> b
    (_, Val(0))       -> a
    (Val(x), Val(y))  -> Val(x + y)
    _                 -> Add(a, b)

fun mk-mul( a : expr, b : expr ) : expr
  match (a, b)
    (Val(0), _)       -> Val(0)
    (_, Val(0))       -> Val(0)
    (Val(1), _)       -> b
    (_, Val(1))       -> a
    (Val(x), Val(y))  -> Val(x * y)
    _                 -> Mul(a, b)

fun mk-pow( a : expr, b : expr ) : expr
  match (a, b)
    (_, Val(0))       -> Val(1)
    (_, Val(1))       -> a
    (Val(0), _)       -> Val(0)
    (Val(1), _)       -> Val(1)
    _                 -> Pow(a, b)

fun mk-ln( e : expr ) : expr
  match e
    Val(1) -> Val(0)
    _      -> Ln(e)

fun mk-inv( e : expr ) : expr
  match e
    Val(1) -> Val(1)
    _      -> Inv(e)

fun do-deriv( e : expr ) : expr
  match e
    Val(_)    -> Val(0)
    Var       -> Val(1)
    Add(f, g) -> mk-add(do-deriv(f), do-deriv(g))
    Mul(f, g) -> mk-add(mk-mul(f, do-deriv(g)), mk-mul(g, do-deriv(f)))
    Pow(f, g) ->
      mk-mul(mk-pow(f, g),
        mk-add(mk-mul(mk-mul(g, do-deriv(f)), mk-inv(f)), mk-mul(mk-ln(f), do-deriv(g))))
    Ln(f)     -> mk-mul(do-deriv(f), mk-inv(f))
    Inv(f)    -> mk-mul(do-deriv(f), mk-inv(mk-mul(f, f)))

fun count-nodes( e : expr ) : int
  match e
    Val(_)    -> 1
    Var       -> 1
    Add(f, g) -> 1 + count-nodes(f) + count-nodes(g)
    Mul(f, g) -> 1 + count-nodes(f) + count-nodes(g)
    Pow(f, g) -> 1 + count-nodes(f) + count-nodes(g)
    Ln(f)     -> 1 + count-nodes(f)
    Inv(f)    -> 1 + count-nodes(f)

fun nest-deriv( n : int, e : expr ) : div expr
  if n <= 0 then e else nest-deriv(n - 1, do-deriv(e))

fun entry( n : int ) : div int
  count-nodes(nest-deriv(n, Pow(Var, Var)))

pub fun main()
  match get-args()
    Cons(s, Nil) ->
      match parse-int(s)
        Just(n) -> println(entry(n).show)
        Nothing -> throw("usage: deriv N")
    _ -> throw("usage: deriv N")
