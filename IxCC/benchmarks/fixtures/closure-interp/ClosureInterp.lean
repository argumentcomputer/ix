/-! Benchmark `closure-interp` (RC-Friendly + P8 Closure Dispatch + CompCert VM / OCaml / CakeML).

Compiles expression trees into trees of first-class closures `Env → Nat`
capturing sub-closures and evaluates them over shared persistent lexical
environments (`Env`), exercising:
  1. First-class closure allocation & higher-order dispatch (P8 defunctionalization);
  2. Structural sharing (`rc > 1`) of `Env` tails across binary branches and `letIn`/`pipe`.
Uses zero arrays so BOTH `--rc on --opt` AND `--rc off --opt` compile cleanly. -/

namespace ClosureInterpBench

inductive Env where
  | nil
  | cons (val : Nat) (next : Env)

def envGet : Env → Nat → Nat
  | Env.nil, _ => 1
  | Env.cons v _, 0 => v
  | Env.cons _ next, k + 1 => envGet next k

inductive Expr where
  | lit (v : Nat)
  | var (idx : Nat)
  | add (a b : Expr)
  | mul (a b : Expr)
  | xor (a b : Expr)
  | letIn (rhs body : Expr)
  | ifNZ (c t e : Expr)
  | pipe (x body : Expr)

def compile : Expr → (Env → Nat)
  | Expr.lit v => fun _ => v
  | Expr.var idx => fun env => envGet env idx
  | Expr.add a b =>
    let fa := compile a
    let fb := compile b
    fun env => (fa env + fb env) % 1000000007
  | Expr.mul a b =>
    let fa := compile a
    let fb := compile b
    fun env => (fa env * fb env) % 1000000007
  | Expr.xor a b =>
    let fa := compile a
    let fb := compile b
    fun env => (Nat.xor (fa env) (fb env)) % 1000000007
  | Expr.letIn rhs body =>
    let fr := compile rhs
    let fb := compile body
    fun env =>
      let v := fr env
      fb (Env.cons v env)
  | Expr.ifNZ c t e =>
    let fc := compile c
    let ft := compile t
    let fe := compile e
    fun env =>
      if fc env % 2 == 0 then ft env else fe env
  | Expr.pipe x body =>
    let fx := compile x
    let fb := compile body
    fun env =>
      let vx := fx env
      fb (Env.cons vx (Env.cons ((vx + 1) % 1000000007) env))

def composeClos (f g : Env → Nat) : Env → Nat :=
  fun env =>
    let v := g env
    f (Env.cons v env)

def mkExpr : Nat → Nat → Expr
  | 0, s =>
    if s % 3 == 0 then Expr.lit (s % 97 + 1)
    else Expr.var (s % 5)
  | d + 1, s =>
    let s1 := (s * 31 + 7) % 10007
    let s2 := (s * 17 + 13) % 10007
    match s % 6 with
    | 0 => Expr.add (mkExpr d s1) (mkExpr d s2)
    | 1 => Expr.mul (mkExpr d s1) (mkExpr d s2)
    | 2 => Expr.xor (mkExpr d s1) (mkExpr d s2)
    | 3 => Expr.letIn (mkExpr d s1) (mkExpr d s2)
    | 4 => Expr.ifNZ (mkExpr d s1) (mkExpr d s2) (mkExpr d (s1 + s2))
    | _ => Expr.pipe (mkExpr d s1) (mkExpr d s2)

def mkBaseEnv : Nat → Env → Env
  | 0, acc => acc
  | k + 1, acc => mkBaseEnv k (Env.cons (k * 13 + 5) acc)

def evalBatch (f : Env → Nat) (base : Env) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let env := Env.cons ((i * 7 + 3) % 997) (Env.cons ((acc + i) % 1009) base)
    let r := f env
    evalBatch f base rem (i + 1) ((acc * 131 + r) % 1000000007)

def runRounds (base : Env) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rounds + 1, r, acc =>
    let e1 := mkExpr 5 (r * 19 + 3)
    let e2 := mkExpr 4 (r * 23 + 11)
    let f := composeClos (compile e1) (compile e2)
    let acc' := evalBatch f base 50 (r * 50) acc
    runRounds base rounds (r + 1) acc'

def runClosureInterp (n : Nat) : Nat :=
  let base := mkBaseEnv 8 Env.nil
  runRounds base n 0 17

end ClosureInterpBench

def entry (n : Nat) : Nat := ClosureInterpBench.runClosureInterp n

def main : List String → IO UInt32
  | [s] =>
    match s.toNat? with
    | some n => do
      IO.println (entry n)
      pure 0
    | none => do
      IO.eprintln "usage: closure-interp N"
      pure 1
  | _ => do
    IO.eprintln "usage: closure-interp N"
    pure 1
