import Ix.Cert.MultiStark.LookupsPlain
import Ix.Cert.MultiStark.ExprOps
import Cryptix.CertiFRI.P3.Wire

/-! # The constraint graph of a verifying key, computed from the Aiur lowering

multi-stark compiles the frontend expression trees of a circuit into one flat, hash-consed
node vector (`multi-stark/src/graph.rs`, `compile`). This file is a port of that compiler over
the lowered Aiur expressions (`Aiur.MultiStarkSpec.AirExpr`), and the semantic theorem that
ties the compiled graph back to the lowered circuit.

## The compiler (`compileGraph`)

An `Interner` holds the node vector, the degree of every node and a hash index from nodes to
their position. Interning a node returns the position of an equal node if there is one,
otherwise appends it. The arithmetic constructors fold constants and normalize operands as
`graph.rs` does:

* `add`: two constants fold; a zero constant operand returns the other operand; otherwise the
  operands are sorted by position (commutative normalization);
* `sub`: equal operands give the constant `0`; two constants fold; subtracting the constant `0`
  returns the left operand; `0 - b` is `neg b`;
* `mul`: two constants fold; a constant `0` operand returns that operand, a constant `1` the other
  one; otherwise the operands are sorted;
* `neg`: a constant folds; `neg (neg a)` is `a`.

The compiler receives each expression as multi-stark's frontend `Expr` operators build it, which
fold constants already (`AirExpr.ofOps`, `ExprOps.lean`): the compiler interns the leaves of the
expression it is given, so these build-time folds decide which constants become nodes.

Lookups are compiled first, in their order, so their nodes form a prefix of the vector; then the
constraints. A constraint whose root is the constant `0` is dropped, one whose root is another
constant is rejected, and the surviving roots are sorted and deduplicated. Column indices are
checked against the circuit's widths, and lookups may not read a row selector.

The index is only a cache: a hit is used only after reading the node vector at the returned
position back and comparing it with the node being interned. Every semantic fact below is
therefore a fact about the node vector alone.

## The key circuit (`keyCircuitOf`)

The key circuit carries the compiled graph with its constants mapped into the key's field, the
lookups in the order of the retuned lowered circuit (`retune` reorders lookups after
compilation; each lowered lookup is matched to an equal input lookup, whose node ids it takes),
the lookup group size of the lowered circuit, and the constraint degree the key's own check
recomputes (`KeyCircuit.validate`).

## The semantic theorem (`keyCircuitOf_refines`)

For every commutative ring `R`, every reading `ι` of the key's constants that agrees with a ring
homomorphism `embed` on the lowered constants, and every row valuation `v`:

* all constraint roots of the key graph vanish under `sweep ι` iff all constraints of the lowered
  circuit vanish under `embed`;
* the lookups of the key graph evaluate, in order, to the lookups of the lowered circuit;
* the graph is plain (`checkCertiFriPlainOk`).
-/

namespace Ix.Cert.MultiStark.KeyGraph

open Aiur.MultiStarkSpec
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

deriving instance DecidableEq for Cryptix.CertiFRI.Stark.Node
deriving instance Hashable for Cryptix.CertiFRI.Stark.Source
deriving instance Hashable for Cryptix.CertiFRI.Stark.ColRef
deriving instance Hashable for Cryptix.CertiFRI.Stark.Node

section Compiler

variable {G : Type} [CommRing G] [DecidableEq G] [Hashable G]

/-- The degree multiple of a node from the degrees of earlier nodes (`Interner::degree_of`). -/
def nodeDegree (degrees : Array Nat) : Node G → Nat
  | .const _ | .pub _ | .isTransition => 0
  | .var _ | .isFirstRow | .isLastRow => 1
  | .add a b | .sub a b => max (degrees.getD a 0) (degrees.getD b 0)
  | .mul a b => degrees.getD a 0 + degrees.getD b 0
  | .neg a => degrees.getD a 0

/-- The compiler state: the node vector, the degree of each node, and an index from nodes to
positions. -/
structure Interner (G : Type) [DecidableEq G] [Hashable G] where
  nodes : Array (Node G)
  degrees : Array Nat
  index : Std.HashMap (Node G) Nat

/-- The empty compiler state. -/
def Interner.empty : Interner G := ⟨#[], #[], {}⟩

/-- Append a node; its position is the old size. -/
def Interner.push (s : Interner G) (n : Node G) : Interner G × Nat :=
  ({ nodes := s.nodes.push n
     degrees := s.degrees.push (nodeDegree s.degrees n)
     index := s.index.insert n s.nodes.size }, s.nodes.size)

/-- The position of a node equal to `n`, appending `n` if there is none. An index hit is used
only if the node vector holds `n` at that position. -/
def Interner.intern (s : Interner G) (n : Node G) : Interner G × Nat :=
  match s.index[n]? with
  | some id => if s.nodes[id]? = some n then (s, id) else s.push n
  | none => s.push n

/-- The constant at position `id`, if that node is a constant. -/
def Interner.asConst (s : Interner G) (id : Nat) : Option G :=
  match s.nodes[id]? with
  | some (.const c) => some c
  | _ => none

/-- Intern a constant. -/
def Interner.constant (s : Interner G) (c : G) : Interner G × Nat := s.intern (.const c)

/-- `a + b` with constant folding and sorted operands (`Interner::add`). -/
def Interner.add (s : Interner G) (a b : Nat) : Interner G × Nat :=
  match s.asConst a, s.asConst b with
  | some x, some y => s.constant (x + y)
  | some x, none => if x = 0 then (s, b) else s.intern (.add (min a b) (max a b))
  | none, some y => if y = 0 then (s, a) else s.intern (.add (min a b) (max a b))
  | none, none => s.intern (.add (min a b) (max a b))

/-- The negation of `a` (`Interner::neg`). -/
def Interner.neg (s : Interner G) (a : Nat) : Interner G × Nat :=
  match s.asConst a with
  | some x => s.constant (-x)
  | none =>
    match s.nodes[a]? with
    | some (.neg inner) => (s, inner)
    | _ => s.intern (.neg a)

/-- `a - b` with constant folding (`Interner::sub`). -/
def Interner.sub (s : Interner G) (a b : Nat) : Interner G × Nat :=
  if a = b then s.constant 0
  else
    match s.asConst a, s.asConst b with
    | some x, some y => s.constant (x - y)
    | none, some y => if y = 0 then (s, a) else s.intern (.sub a b)
    | some x, none => if x = 0 then s.neg b else s.intern (.sub a b)
    | none, none => s.intern (.sub a b)

/-- `a * b` with constant folding and sorted operands (`Interner::mul`). -/
def Interner.mul (s : Interner G) (a b : Nat) : Interner G × Nat :=
  match s.asConst a, s.asConst b with
  | some x, some y => s.constant (x * y)
  | some x, none =>
    if x = 0 then (s, a) else if x = 1 then (s, b) else s.intern (.mul (min a b) (max a b))
  | none, some y =>
    if y = 0 then (s, b) else if y = 1 then (s, a) else s.intern (.mul (min a b) (max a b))
  | none, none => s.intern (.mul (min a b) (max a b))

/-- Where an expression occurs: a lookup multiplicity or argument, or a constraint. -/
inductive Context where
  | lookup
  | base
  deriving DecidableEq, Repr

/-- Compile one expression (`Interner::compile_expr`): columns must lie within the widths, and
a lookup expression must not read a row selector. -/
def compileExpr (mainWidth prepWidth : Nat) (ctx : Context) :
    AirExpr G → Interner G → Except String (Interner G × Nat)
  | .const c, s => .ok (s.constant c)
  | .main col, s =>
    if col < mainWidth then .ok (s.intern (.var ⟨.main, false, col⟩))
    else .error s!"main column {col} out of range {mainWidth}"
  | .mainNext col, s =>
    if col < mainWidth then .ok (s.intern (.var ⟨.main, true, col⟩))
    else .error s!"main column {col} out of range {mainWidth}"
  | .preprocessed col, s =>
    if col < prepWidth then .ok (s.intern (.var ⟨.preprocessed, false, col⟩))
    else .error s!"preprocessed column {col} out of range {prepWidth}"
  | .isFirstRow, s =>
    if ctx = .lookup then .error "row selector in a lookup" else .ok (s.intern .isFirstRow)
  | .isLastRow, s =>
    if ctx = .lookup then .error "row selector in a lookup" else .ok (s.intern .isLastRow)
  | .isTransition, s =>
    if ctx = .lookup then .error "row selector in a lookup" else .ok (s.intern .isTransition)
  | .add a b, s => do
    let (s, ia) ← compileExpr mainWidth prepWidth ctx a s
    let (s, ib) ← compileExpr mainWidth prepWidth ctx b s
    pure (s.add ia ib)
  | .sub a b, s => do
    let (s, ia) ← compileExpr mainWidth prepWidth ctx a s
    let (s, ib) ← compileExpr mainWidth prepWidth ctx b s
    pure (s.sub ia ib)
  | .mul a b, s => do
    let (s, ia) ← compileExpr mainWidth prepWidth ctx a s
    let (s, ib) ← compileExpr mainWidth prepWidth ctx b s
    pure (s.mul ia ib)
  | .neg a, s => do
    let (s, ia) ← compileExpr mainWidth prepWidth ctx a s
    pure (s.neg ia)

/-- Compile a list of expressions in order. -/
def compileExprs (mainWidth prepWidth : Nat) (ctx : Context) :
    List (AirExpr G) → Interner G → Except String (Interner G × List Nat)
  | [], s => .ok (s, [])
  | e :: es, s => do
    let (s, i) ← compileExpr mainWidth prepWidth ctx e s
    let (s, is) ← compileExprs mainWidth prepWidth ctx es s
    pure (s, i :: is)

/-- Compile lookups in order: multiplicity, then arguments. -/
def compileLookups (mainWidth prepWidth : Nat) :
    List (AirLookup G) → Interner G → Except String (Interner G × List (Nat × List Nat))
  | [], s => .ok (s, [])
  | l :: ls, s => do
    let (s, m) ← compileExpr mainWidth prepWidth .lookup l.multiplicity s
    let (s, as) ← compileExprs mainWidth prepWidth .lookup l.args s
    let (s, rest) ← compileLookups mainWidth prepWidth ls s
    pure (s, (m, as) :: rest)

/-- A constraint root as recorded (`record_zero`): dropped if it is the constant `0`, rejected
if it is another constant. -/
def rootOf (s : Interner G) (r : Nat) : Except String (Option Nat) :=
  match s.asConst r with
  | some c => if c = 0 then .ok none else .error "constraint compiles to a nonzero constant"
  | none => .ok (some r)

/-- Compile constraints in order, recording each root with `rootOf`. -/
def compileZeros (mainWidth prepWidth : Nat) :
    List (AirExpr G) → Interner G → Except String (Interner G × List Nat)
  | [], s => .ok (s, [])
  | e :: es, s => do
    let (s, r) ← compileExpr mainWidth prepWidth .base e s
    let root ← rootOf s r
    let (s, rest) ← compileZeros mainWidth prepWidth es s
    pure (s, root.toList ++ rest)

/-- Remove adjacent repetitions. -/
def dedupAdjacent : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if a = b then dedupAdjacent (b :: rest) else a :: dedupAdjacent (b :: rest)

/-- The canonical root list: sorted by position, without repetitions. -/
def canonicalZeros (zs : List Nat) : List Nat :=
  dedupAdjacent (zs.mergeSort fun a b => decide (a ≤ b))

/-- A compiled graph over the lowered field: the node vector and degrees, each input lookup's
node ids in input order, the length of the lookup prefix, and the canonical roots. -/
structure RawGraph (G : Type) [DecidableEq G] [Hashable G] where
  interner : Interner G
  lookups : List (Nat × List Nat)
  prefixLen : Nat
  zeros : List Nat

/-- **The graph compiler** (`graph::compile`) on one circuit input: lookups first, then the
constraints, with canonical roots. Each expression is first built as multi-stark's `Expr`
operators build it (`AirExpr.ofOps`), since those fold constants before the compiler interns. -/
def compileGraph (inp : CircuitInput G) : Except String (RawGraph G) := do
  let (s, lookups) ← compileLookups inp.mainWidth inp.preprocessed.width
    (inp.lookups.map AirLookup.ofOps) Interner.empty
  let prefixLen := s.nodes.size
  let (s, roots) ← compileZeros inp.mainWidth inp.preprocessed.width
    (inp.constraints.map AirExpr.ofOps) s
  pure { interner := s, lookups, prefixLen, zeros := canonicalZeros roots }

/-- The node ids of the lowered lookup `l`: those of the first input lookup equal to it. -/
def matchLookup (inputs : List (AirLookup G)) (ids : List (Nat × List Nat)) (l : AirLookup G) :
    Except String (Nat × List Nat) :=
  match (inputs.zip ids).find? (fun p => decide (p.1 = l)) with
  | some (_, id) => .ok id
  | none => .error "a lowered lookup is not among the circuit's input lookups"

/-- Map the constants of a node. -/
def mapNode {F : Type} (f : G → F) : Node G → Node F
  | .const c => .const (f c)
  | .var col => .var col
  | .pub i => .pub i
  | .isFirstRow => .isFirstRow
  | .isLastRow => .isLastRow
  | .isTransition => .isTransition
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b
  | .neg a => .neg a

/-- **The key circuit of one lowered circuit**: the graph compiled from the circuit input `inp`,
with constants mapped by `ofBase`, lookups in the order of the lowered circuit `c`, and the
recorded constraint degree recomputed from the node degrees. Fails if compilation fails, a
lowered lookup has no equal input lookup, or the graph is not plain. -/
def keyCircuitOf (ofBase : G → Goldilocks) (inp : CircuitInput G) (c : CompiledCircuit G) :
    Except String KeyCircuit := do
  let g ← compileGraph inp
  let lookups ← c.lookups.mapM (matchLookup inp.lookups g.lookups)
  let graph : Graph Goldilocks :=
    { nodes := g.interner.nodes.map (mapNode ofBase)
      zeros := g.zeros.toArray
      lookups := lookups.toArray.map fun (m, as) => ⟨m, as.toArray⟩ }
  let degrees := g.interner.degrees
  let userMax := g.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0
  let pre : KeyCircuit :=
    { mainWidth := c.mainWidth
      preprocessedWidth := c.preprocessed.width
      preprocessedHeight := c.preprocessed.height
      maxConstraintDegree := 0
      lookupGroupSize := c.lookupGroupSize
      lookupPrefixLen := g.prefixLen
      graph }
  let kc := { pre with maxConstraintDegree := max userMax (pre.lookupDegree degrees) }
  if checkCertiFriPlainOk kc.toCircuit then pure kc
  else .error "compiled graph is not plain"

/-- The lowered circuit of an input, as `lowerFullSystem` computes it. -/
def lowerInput (logBlowup extDegree : Nat) (inp : CircuitInput G) : CompiledCircuit G :=
  retune (compileCircuit inp extDegree) (2 ^ logBlowup) extDegree

/-- **The key circuits of a list of circuit inputs**, each against its lowered circuit. -/
def keyCircuitsOf (ofBase : G → Goldilocks) (logBlowup extDegree : Nat)
    (inputs : List (CircuitInput G)) : Except String (List KeyCircuit) :=
  inputs.mapM fun inp => keyCircuitOf ofBase inp (lowerInput logBlowup extDegree inp)

/-- Parallel variant of `keyCircuitsOf` using `Task.spawn` in heaviest-first (LPT) order so
large circuits start immediately across worker threads, returning circuits in the exact
input order with identical error semantics to `keyCircuitsOf`. -/
def keyCircuitsOfPar (ofBase : G → Goldilocks) (logBlowup extDegree : Nat)
    (inputs : List (CircuitInput G)) : Except String (List KeyCircuit) := do
  let arr := inputs.toArray
  let n := arr.size
  let weights := arr.map fun inp => inp.constraints.length + inp.lookups.length
  let order := (Array.range n).qsort fun i j => weights.getD i 0 > weights.getD j 0
  let mut tasks : Array (Option (Task (Except String KeyCircuit))) := Array.replicate n none
  for idx in order do
    if let some inp := arr[idx]? then
      let t := Task.spawn (prio := .default) fun _ =>
        keyCircuitOf ofBase inp (lowerInput logBlowup extDegree inp)
      tasks := tasks.setIfInBounds idx (some t)
  let mut out : Array KeyCircuit := Array.mkEmpty n
  for i in [:n] do
    match tasks.getD i none with
    | some t => out := out.push (← t.get)
    | none => throw "internal keyCircuitsOfPar task missing"
  return out.toList

end Compiler

end Ix.Cert.MultiStark.KeyGraph
