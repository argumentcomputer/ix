import IxCC.Lir.Opt.Sym

/-!
# Difference-bound reasoning over unsigned 64-bit facts (`linCond`)

Decides an unsigned 64-bit order `a ⋈ b` from a list of branch facts by a bounded shortest-path
walk over difference constraints `u ≤ v + c` between the values (read as `toNat`) of
expressions. The constraints come from

- every 64-bit order or equality fact (`a <u b` is `a ≤ b - 1`),
- every node `x + k` whose addition provably does not wrap (by `rangeOf facts x`), which is
  exactly `k` (or `k - 2^64`) above `x`,
- every node's own `rangeOf` interval, as constraints against the constant node `0`.

This chains facts through constant offsets: `hi - 1 <u sz` from `lo <u hi` and `hi <u sz`, or
`j + 3 <u m` from `j + 7 <u m`. It is the last fallback of `condFromFactsEx`; soundness is
`linCond_sound` (`IxCC.Lir.Proof.Opt.Lin`).
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (Cond Width Word)

/-- The difference constraint `u ≤ v + c` between the unsigned values of `u` and `v`. -/
structure LinEdge where
  u : SymExpr
  v : SymExpr
  c : Int
  deriving Repr, Inhabited

/-- The constraints a 64-bit order or equality fact asserts. -/
def linFactEdges (f : PFact) : List LinEdge :=
  if f.width != .w64 then []
  else match f.cond, f.result with
  | .ult, true | .uge, false => [⟨f.lhs, f.rhs, -1⟩]
  | .ugt, true | .ule, false => [⟨f.rhs, f.lhs, -1⟩]
  | .ule, true | .ugt, false => [⟨f.lhs, f.rhs, 0⟩]
  | .uge, true | .ult, false => [⟨f.rhs, f.lhs, 0⟩]
  | .eq, true | .ne, false => [⟨f.lhs, f.rhs, 0⟩, ⟨f.rhs, f.lhs, 0⟩]
  | _, _ => []

/-- `e`'s interval from `facts`, as constraints against the constant `0`. -/
def linRangeEdges (facts : List PFact) (e : SymExpr) : List LinEdge :=
  let r := rangeOf facts e
  if r.lo ≤ r.hi then [⟨e, .imm 0, r.hi⟩, ⟨.imm 0, e, -(r.lo : Int)⟩] else []

/-- For `e = x + k`: the exact offset between `e` and `x` when the addition never wraps, or
always wraps exactly once, over `x`'s interval. -/
def linOffsetEdges (facts : List PFact) (e : SymExpr) : List LinEdge :=
  match e with
  | .bin .add .w64 x (.imm k) =>
      let rx := rangeOf facts x
      if rx.hi + k.toNat < 2 ^ 64 then
        [⟨e, x, (k.toNat : Int)⟩, ⟨x, e, -(k.toNat : Int)⟩]
      else if 2 ^ 64 ≤ rx.lo + k.toNat then
        [⟨e, x, (k.toNat : Int) - 2 ^ 64⟩, ⟨x, e, 2 ^ 64 - (k.toNat : Int)⟩]
      else []
  | _ => []

/-- The constraints that hold whenever node `e` evaluates: its interval, and for `e = x + k`
the offset to `x` and `x`'s interval. -/
def linNodeEdges (facts : List PFact) (e : SymExpr) : List LinEdge :=
  linRangeEdges facts e ++ linOffsetEdges facts e ++
    match e with
    | .bin .add .w64 x (.imm _) => linRangeEdges facts x
    | _ => []

/-- Facts the walk reads (the first 64-bit ones). -/
def linMaxFacts : Nat := 24

/-- Rounds of the walk (paths of at most this many constraints). -/
def linRounds : Nat := 4

/-- The 64-bit facts of `facts` that the walk reads. -/
def linFacts (facts : List PFact) : List PFact :=
  (facts.filter fun f => f.width == .w64).take linMaxFacts

/-- All constraints for a query on `a` and `b`: the facts', and those of every fact side and of
`a` and `b` themselves. -/
def linEdges (facts : List PFact) (a b : SymExpr) : List LinEdge :=
  let fs := linFacts facts
  fs.flatMap linFactEdges ++
    (a :: b :: fs.flatMap fun f => [f.lhs, f.rhs]).flatMap (linNodeEdges facts)

/-- The bound recorded for node `n` (the first entry wins). -/
def linGet (n : SymExpr) : List (SymExpr × Int) → Option Int
  | [] => none
  | (m, d) :: rest => if m == n then some d else linGet n rest

/-- Relax one constraint: `src ≤ u + d` and `u ≤ v + c` give `src ≤ v + (d + c)`. -/
def linRelax (dist : List (SymExpr × Int)) (e : LinEdge) : List (SymExpr × Int) :=
  match linGet e.u dist with
  | none => dist
  | some d =>
      match linGet e.v dist with
      | some d' => if d' ≤ d + e.c then dist else (e.v, d + e.c) :: dist
      | none => (e.v, d + e.c) :: dist

/-- `n` rounds of relaxing every constraint. -/
def linWalk : Nat → List LinEdge → List (SymExpr × Int) → List (SymExpr × Int)
  | 0, _, dist => dist
  | n + 1, es, dist => linWalk n es (es.foldl linRelax dist)

/-- The least `d` the walk finds with `a ≤ b + d`. -/
def linBound (facts : List PFact) (a b : SymExpr) : Option Int :=
  linGet b (linWalk linRounds (linEdges facts a b) [(a, 0)])

/-- Whether the walk shows `x ≤ y + k`. -/
def linLe (facts : List PFact) (x y : SymExpr) (k : Int) : Bool :=
  match linBound facts x y with
  | some d => decide (d ≤ k)
  | none => false

/-- `e` with one trailing `+ k` removed. -/
def linBase : SymExpr → SymExpr
  | .bin .add .w64 x (.imm _) => x
  | e => e

/-- Cheap filter: both sides (or their offset bases) occur in a 64-bit fact, or are constants. -/
def linRelevant (facts : List PFact) (a b : SymExpr) : Bool :=
  let fs := linFacts facts
  let occurs (e : SymExpr) : Bool :=
    match e with
    | .imm _ => true
    | _ =>
        let be := linBase e
        fs.any fun f => linBase f.lhs == be || linBase f.rhs == be
  !fs.isEmpty && occurs a && occurs b

/-- Decide the unsigned 64-bit `c.holds .w64 a b` by the difference-bound walk. -/
def linCond (facts : List PFact) (c : Cond) (a b : SymExpr) : Option Bool :=
  if !(c == .ult || c == .ule || c == .ugt || c == .uge) || !linRelevant facts a b then none
  else match c with
  | .ult =>
      if linLe facts a b (-1) then some true else if linLe facts b a 0 then some false else none
  | .ule =>
      if linLe facts a b 0 then some true else if linLe facts b a (-1) then some false else none
  | .ugt =>
      if linLe facts b a (-1) then some true else if linLe facts a b 0 then some false else none
  | .uge =>
      if linLe facts b a 0 then some true else if linLe facts a b (-1) then some false else none
  | _ => none

end IxCC.Lir.Opt
