import IxCC.Lir.Syntax
import IxCC.Lir.WellFormed
import Std.Data.TreeSet

/-!
# Certified Single-Pass LIR Destination-Passing TRMC (`IxCC.Lir.Opt.Trmc`)

Rewrites self-recursive LIR functions whose recursive arms all have the
tail-modulo-store shape:

```
  ... prefix ...
  r := call f(recArgs)
  store.w64 [cell + fieldOff], r
  ret cell
```

(plus optional direct self tail-calls `.tail f recArgs` and base returns
`.ret [baseVal]`) into a single-pass O(1)-stack destination-passing loop
maintaining `(vHasHead, vHead, vHole)` in fresh virtual registers:

- **Entry parameters (`fr.entryParams`):** fresh distinct registers (same arity as
  `F.params`), keeping `F.params` uniquely defined at the loop header (Block `1`).
- **Block `0` (entry trampoline):** initializes `(vHasHead, vHead, vHole) := (0, 0, 0)`
  and forwards `fr.entryParams` to the TRMC loop header (Block `1`).
- **Block `1` (TRMC loop header):** receives `(F.params, vHasHead, vHead, vHole)` and
  forwards to original entry Block `2` (`0 + 2`).
- **Blocks `2 .. N + 1`:** the `N` original blocks shifted by `+2`:
  - Each TRMC arm `idx` computes `nh_idx := addr [cell + fieldOff]` and branches
    forward on `vHasHead == 0` to dedicated single-predecessor blocks `firstBlk`
    (`jump ⟨1, recArgs ++ [1, cell, nh_idx]⟩`) or `linkBlk`
    (`store.w64 [vHole], cell; jump ⟨1, recArgs ++ [1, vHead, nh_idx]⟩`).
  - Each direct self `.tail f recArgs` loops to Block `1` preserving `(vHasHead, vHead, vHole)`.
  - Each base `.ret [arg]` branches forward on `vHasHead == 0` to dedicated
    single-predecessor blocks `retDirBlk` (`ret [arg]`) or `retPatBlk`
    (`store.w64 [vHole], arg; ret [vHead]`).
- **Blocks `N + 2 ..`:** dedicated split blocks (`params := []`, 1 predecessor each),
  guaranteeing strict SSA, zero critical edges, and full reachability (`Program.wellFormed`).
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt.Trmc

open IxCC.Lir

abbrev NatSet := Std.TreeSet Nat compare

/-! ## Maximum virtual register bound -/

def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxList xs)

def maxVRegStmt (s : Stmt) : Nat :=
  max (maxList s.uses) (maxList s.defs)

def maxVRegTerm (t : Term) : Nat :=
  max (max (maxList t.uses) (maxList t.defs)) (maxList t.edgeUses)

def maxVRegBlock (b : Block) : Nat :=
  let bodyMax := b.body.foldl (fun acc s => max acc (maxVRegStmt s)) 0
  max (max (maxList b.params) bodyMax) (maxVRegTerm b.term)

/-- An upper bound `≥` every `VReg` appearing anywhere in `F` (parameters,
block parameters, statement uses/defs, and terminator uses/defs/edge args). -/
def maxVRegFunc (F : Func) : Nat :=
  max (maxList F.params) (F.blocks.foldl (fun acc b => max acc (maxVRegBlock b)) 0)

/-! ## Structural TRMC site recognition & eligibility check -/

/-- Decoded tail-modulo-store recursive site at the end of a block. -/
structure TrmcSite where
  prefixLen : Nat
  retReg : VReg
  recArgs : List Arg
  cellReg : VReg
  fieldOff : Int
  deriving DecidableEq, Repr, Inhabited

def isI32Disp (d : Int) : Bool :=
  decide (-2147483648 ≤ d) && decide (d < 2147483648)

def stmtCallsFn (fnId : FunId) : Stmt → Bool
  | .call _ g _ => g == fnId
  | _ => false

def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupNat xs

/-- Match a block whose tail is `r := call fnId recArgs; store.w64 [cell + off], r; ret cell`
with no earlier self-call to `fnId` in the prefix. -/
def matchTrmcBlock (fnId : FunId) (paramArity : Nat) (b : Block) : Option TrmcSite :=
  if 2 ≤ b.body.size then
    let m := b.body.size - 2
    match b.body[m]?, b.body[m + 1]?, b.term with
    | some (.call [r] g recArgs),
      some (.store .w64 { base := some (.v cell), index := none, disp := off } (.v r')),
      .ret [.v cell'] =>
        if g == fnId && r == r' && cell == cell' && r != cell &&
           recArgs.length == paramArity && isI32Disp off &&
           ((b.body.toList.take m).all fun s => !stmtCallsFn fnId s) then
          some { prefixLen := m, retReg := r, recArgs, cellReg := cell, fieldOff := off }
        else
          none
    | _, _, _ => none
  else
    none

/-- Direct callees of a function (both `.call` and `.tail`). -/
def funcCallees (f : Func) : List FunId :=
  f.blocks.toList.flatMap fun b =>
    b.body.toList.filterMap (fun | .call _ g _ => some g | _ => none) ++
      match b.term with
      | .tail g _ => [g]
      | _ => []

/-- Direct callees of `fn` in `P` (empty if out of bounds). -/
def calleesOf (P : Program) (fn : FunId) : List FunId :=
  match P.funcs[fn]? with
  | some f => funcCallees f
  | none => []

/-- Fuel-bounded BFS reachability over `P`'s call graph. -/
def bfsReach (P : Program) : Nat → NatSet → List FunId → NatSet
  | 0, seen, _ => seen
  | _, seen, [] => seen
  | fuel + 1, seen, frontier =>
      let (seen', fresh) := frontier.foldl (init := (seen, ([] : List FunId))) fun (s, acc) f =>
        if f < P.funcs.size && !s.contains f then (s.insert f, f :: acc) else (s, acc)
      bfsReach P fuel seen' (fresh.reverse.flatMap (calleesOf P))

/-- Every helper `g ≠ fnId` directly called/tail-called by `fnId` cannot transitively
reach `fnId` (ruling out mutual recursion re-entering `fnId` during a TRMC chain). -/
def noMutualRecursion (P : Program) (fnId : FunId) : Bool :=
  let helpers := (calleesOf P fnId).filter (· != fnId)
  let reached := bfsReach P (P.funcs.size + 1) {} helpers
  !reached.contains fnId

/-- Check whether a single block is valid for TRMC transformation of `fnId`. -/
def checkBlockForTrmc (fnId : FunId) (paramArity numBlocks : Nat) (b : Block) : Bool :=
  let edgesOk := b.term.edges.all fun e => decide (e.target < numBlocks)
  if !edgesOk then false
  else
    match matchTrmcBlock fnId paramArity b with
    | some _ => true
    | none =>
        b.body.toList.all (fun s => !stmtCallsFn fnId s) &&
        match b.term with
        | .tail g as => g == fnId && as.length == paramArity
        | .ret as => as.length == 1
        | _ => true

/-- Crisp decidable eligibility predicate for LIR single-pass DPS TRMC on `fnId`. -/
def checkTrmcFunc (P : Program) (fnId : FunId) : Bool :=
  match P.funcs[fnId]? with
  | none => false
  | some F =>
      match F.blocks[0]? with
      | none => false
      | some b0 =>
          F.results == 1 &&
          b0.params.isEmpty &&
          nodupNat F.params &&
          F.blocks.toList.all (checkBlockForTrmc fnId F.params.length F.blocks.size) &&
          F.blocks.toList.any (fun b => (matchTrmcBlock fnId F.params.length b).isSome) &&
          noMutualRecursion P fnId

/-! ## Single-pass DPS TRMC rewrite (strict SSA & zero critical edges) -/

/-- Fresh virtual registers allocated strictly above `maxVRegFunc F`. -/
structure FreshRegs where
  hasHead : VReg
  head : VReg
  hole : VReg
  entryParams : List VReg
  nextHoleBase : VReg
  deriving DecidableEq, Repr

def allocFresh (F : Func) : FreshRegs :=
  let base := maxVRegFunc F + 1
  { hasHead := base
    head := base + 1
    hole := base + 2
    entryParams := (List.range F.params.length).map (base + 3 + ·)
    nextHoleBase := base + 3 + F.params.length }

def shiftEdge (e : Edge) : Edge :=
  { e with target := e.target + 2 }

def shiftTermEdges (t : Term) : Term :=
  t.setEdges (t.edges.map shiftEdge)

/-- Dedicated single-predecessor split blocks emitted for original block `idx`. -/
def extraBlocksOf (fnId : FunId) (paramArity : Nat) (fr : FreshRegs) (idx : Nat) (b : Block) : List Block :=
  match matchTrmcBlock fnId paramArity b with
  | some site =>
      let nh := fr.nextHoleBase + idx
      [ { params := []
          body := #[]
          term := .jump ⟨1, site.recArgs ++ [.imm 1, .v site.cellReg, .v nh]⟩
          cold := b.cold },
        { params := []
          body := #[Stmt.store .w64 { base := some (.v fr.hole), index := none, disp := 0 } (.v site.cellReg)]
          term := .jump ⟨1, site.recArgs ++ [.imm 1, .v fr.head, .v nh]⟩
          cold := b.cold } ]
  | none =>
      match b.term with
      | .ret [arg] =>
          [ { params := []
              body := #[]
              term := .ret [arg]
              cold := b.cold },
            { params := []
              body := #[Stmt.store .w64 { base := some (.v fr.hole), index := none, disp := 0 } arg]
              term := .ret [.v fr.head]
              cold := b.cold } ]
      | _ => []

/-- Rewrite one original block `b` (at index `idx`) for placement at shifted label `idx + 2`,
using `extraBase` as the label of its first dedicated split block (if any). -/
def rewriteBlockAt (fnId : FunId) (paramArity : Nat) (fr : FreshRegs)
    (idx extraBase : Nat) (b : Block) : Block :=
  match matchTrmcBlock fnId paramArity b with
  | some site =>
      let nh := fr.nextHoleBase + idx
      let pref := b.body.toList.take site.prefixLen
      let holeAddr : Addr := { base := some (.v site.cellReg), index := none, disp := site.fieldOff }
      let body : Array Stmt := (pref ++ [Stmt.assign nh (.addr holeAddr)]).toArray
      { b with
        body
        term := .br .eq .w64 (.v fr.hasHead) (.imm 0) ⟨extraBase, []⟩ ⟨extraBase + 1, []⟩ }
  | none =>
      match b.term with
      | .tail g as =>
          if g == fnId then
            { b with
              term := .jump ⟨1, as ++ [.v fr.hasHead, .v fr.head, .v fr.hole]⟩ }
          else
            { b with term := shiftTermEdges b.term }
      | .ret [_] =>
          { b with
            term := .br .eq .w64 (.v fr.hasHead) (.imm 0) ⟨extraBase, []⟩ ⟨extraBase + 1, []⟩ }
      | _ =>
          { b with term := shiftTermEdges b.term }

def flatMapIdx {α β : Type} (f : Nat → α → List β) : Nat → List α → List β
  | _, [] => []
  | idx, a :: rest => f idx a ++ flatMapIdx f (idx + 1) rest

def offsetIdx {α β : Type} (f : Nat → α → List β) : Nat → List α → Nat → Nat
  | _, [], _ => 0
  | _, _ :: _, 0 => 0
  | idx, a :: rest, k + 1 => (f idx a).length + offsetIdx f (idx + 1) rest k

def rewriteMainBlocks (fnId : FunId) (paramArity : Nat) (fr : FreshRegs) :
    Nat → Nat → List Block → List Block
  | _, _, [] => []
  | idx, nextExtra, b :: rest =>
      let eb := extraBlocksOf fnId paramArity fr idx b
      rewriteBlockAt fnId paramArity fr idx nextExtra b ::
        rewriteMainBlocks fnId paramArity fr (idx + 1) (nextExtra + eb.length) rest

/-- Rewrite a TRMC-eligible function `F` into a single-pass O(1)-stack DPS loop
satisfying strict SSA, zero critical edges, and full reachability (`Program.wellFormed`). -/
def rewriteTrmcFunc (fnId : FunId) (F : Func) : Func :=
  let fr := allocFresh F
  let n := F.blocks.size
  let entryBlk : Block :=
    { params := []
      body := #[]
      term := .jump ⟨1, fr.entryParams.map .v ++ [.imm 0, .imm 0, .imm 0]⟩ }
  let headerBlk : Block :=
    { params := F.params ++ [fr.hasHead, fr.head, fr.hole]
      body := #[]
      term := .jump ⟨2, []⟩ }
  let mainBlks := rewriteMainBlocks fnId F.params.length fr 0 (2 + n) F.blocks.toList
  let extraBlks := flatMapIdx (extraBlocksOf fnId F.params.length fr) 0 F.blocks.toList
  { F with
    params := fr.entryParams
    blocks := ([entryBlk, headerBlk] ++ mainBlks ++ extraBlks).toArray }

/-- Apply certified TRMC to function `fnId` in `P` when `checkTrmcFunc P fnId = true`;
otherwise return `P` unchanged. -/
def trmcFuncInProgram (P : Program) (fnId : FunId) : Program :=
  if checkTrmcFunc P fnId then
    if h : fnId < P.funcs.size then
      { P with funcs := P.funcs.set fnId (rewriteTrmcFunc fnId P.funcs[fnId]) h }
    else P
  else
    P

/-- Apply certified TRMC across every eligible function in `P`. -/
def trmcProgram (P : Program) : Program :=
  (List.range P.funcs.size).foldl trmcFuncInProgram P

/-- Fail-closed recheck for a single-pass TRMC candidate `Q` against source `P`:
verifies `Q` equals `trmcProgram P`, checks `Q.wellFormed`, and requires at least
one eligible TRMC function (`checkTrmcFunc P fnId = true`) whenever `Q ≠ P`.
Dynamic `ProgramHoleIsolated` remains an explicit obligation of the caller
(`IxCC.Lir.Opt.Trmc.trmcProgram_sim`). -/
def recheckTrmc (P Q : Program) : Except String Program :=
  if Q != trmcProgram P then
    .error "lir.opt.trmc: candidate does not match trmcProgram output"
  else
    match Q.check with
    | .error msg => .error s!"lir.opt.trmc: rewritten program not well-formed: {msg}"
    | .ok () => .ok Q

/-- Any program accepted by `recheckTrmc` equals `trmcProgram P` and is well-formed. -/
theorem recheckTrmc_ok {P Q R : Program} (h : recheckTrmc P Q = .ok R) :
    R = Q ∧ Q = trmcProgram P ∧ Q.wellFormed = true := by
  unfold recheckTrmc at h
  by_cases hne : (Q != trmcProgram P) = true
  · simp [hne] at h
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    have hEq : Q = trmcProgram P := by
      cases hbeq : Q == trmcProgram P <;> simp [bne, hbeq] at hne ⊢
      exact eq_of_beq hbeq
    cases hchk : Q.check with
    | error msg => simp [hchk] at h
    | ok u =>
      cases u
      simp only [hchk, Except.ok.injEq] at h
      refine ⟨h.symm, hEq, ?_⟩
      simp [Program.wellFormed, hchk, Except.toBool]

end IxCC.Lir.Opt.Trmc
