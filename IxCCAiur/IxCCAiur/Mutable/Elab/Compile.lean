import IxCCAiur.Driver
import IxCCAiur.Mutable.Elab.WitnessIO
import IxCC.Recheck.Rc.Produce
import Aiur.Mutable.Export
import Aiur.Mutable.Circuit.Optimize
import Ix.Frontend.Elab.CircuitEntryV2

set_option autoImplicit false
set_option backward.do.legacy false

/-! # Certified `VerifyElabV2` → `IxCCAiur.Mutable` Goldilocks v3 `.ixa` Compiler CLI (`IxCCAiur.Mutable.Elab.Compile`)

Compiles a Lean-exported `.ixe` closure (from `ix compile`) through:
1. `Driver.frontAutoCertified` (`Recheck.ingress` → `Recheck.produce` → `Recheck.runFir`),
2. Fail-closed gates rejecting ANY remaining `Lit.str` (`strTot > 0`) or oversized integer literals
   (`!bigNatsOpt.isEmpty`),
3. `IxCCAiur.Mutable.Elab.WitnessIO.compileFirToMutableWithWitness` (`starkFirOpt` + Perceus/FBIP
   `checkOwnedAuto` + `witnessShapeCert` + `lowerOwnPlainWithCert` + witness-stream ingress
   `rt_witness_fill` / `rt_read_witness_bytes` / `witness_main<i>`), plus `checkBaseNoWitnessHints`
   (enforcing single-call witness-stream discipline, `P1-5`),
4. Certified Goldilocks `typecheckWithoutTables` (both base `prog` and extended `progW`) +
   `checkEntry` on every exported entry + certified `Aiur.Mutable.Circuit.compile` &
   `Aiur.Mutable.Circuit.checkMutSystemOpt` validation (`P1-2`),
5. `Aiur.Mutable.compileBytecodeChecked` + `Aiur.Mutable.encodeProgramBytes` → Goldilocks v3 `.ixa`
   package + `B2M16` provenance pin (`ixe_b2m16`, `ixa_b2m16`, `ixa_bytes`) in `manifest.txt` (`P2-3`)!

Usage:
  elab-mut-compile <input.ixe> <root_name> [--out <out.ixa>] [--dump-fixtures <dir>] [--plain]
-/

namespace IxCCAiur.Mutable.Elab.Compile

open IxCC
open IxCC.AiurBackend
open IxCCAiur.Mutable
open IxCCAiur.Mutable.Elab.WitnessIO
open Aiur.Mutable
open Aiur.Mutable.Circuit

/-- Count raw string literals (`Fir.Arg.lit (.str _)`) remaining in a `Fir.Code` term. -/
private def countStrArg : IxCC.Fir.Arg → Nat
  | .lit (.str _) => 1
  | _ => 0

private def countStrRhs : IxCC.Fir.Rhs → Nat
  | .arg a => countStrArg a
  | .ctor _ as | .prim _ as | .call _ as => as.foldl (fun acc a => acc + countStrArg a) 0
  | .proj .. => 0

mutual
private def countStrCode : IxCC.Fir.Code → Nat
  | .bind _ r k => countStrRhs r + countStrCode k
  | .jp _ _ _ b k => countStrCode b + countStrCode k
  | .jmp _ as | .tcall _ as => as.foldl (fun acc a => acc + countStrArg a) 0
  | .case _ alts d => countStrAlts alts + countStrOpt d
  | .ret a => countStrArg a
  | .trap => 0

private def countStrAlts : List IxCC.Fir.Alt → Nat
  | [] => 0
  | .mk _ b :: rest => countStrCode b + countStrAlts rest

private def countStrOpt : Option IxCC.Fir.Code → Nat
  | none => 0
  | some c => countStrCode c
end

/-- Diagnostic summary of any `Lit.str` occurrences in an `IxCC.Fir.Program`. -/
def strLitDiagnostics (fir : IxCC.Fir.Program) : Nat × List (IxCC.Fir.FunId × Nat) :=
  fir.funList.foldl (fun (tot, bad) (fid, fd) =>
    let n := countStrCode fd.body
    if n > 0 then (tot + n, bad ++ [(fid, n)]) else (tot, bad)) (0, [])

private def bigNatArg (a : IxCC.Fir.Arg) : List Nat :=
  match a with
  | .lit (.nat n) => if n ≥ IxCCAiur.Mutable.PrimSpec.natLimit then [n] else []
  | _ => []

private def bigNatRhs : IxCC.Fir.Rhs → List (String × List Nat)
  | .arg a => let xs := bigNatArg a; if xs.isEmpty then [] else [("arg", xs)]
  | .ctor _ as => let xs := as.flatMap bigNatArg; if xs.isEmpty then [] else [("ctor", xs)]
  | .prim op as => let xs := as.flatMap bigNatArg; if xs.isEmpty then [] else [(reprStr op, xs)]
  | .call f as => let xs := as.flatMap bigNatArg; if xs.isEmpty then [] else [(s!"call f{f}", xs)]
  | .proj .. => []

mutual
private def bigNatCode : IxCC.Fir.Code → List (String × List Nat)
  | .bind _ r k => bigNatRhs r ++ bigNatCode k
  | .jp _ _ _ b k => bigNatCode b ++ bigNatCode k
  | .jmp _ as => let xs := as.flatMap bigNatArg; if xs.isEmpty then [] else [("jmp", xs)]
  | .tcall f as => let xs := as.flatMap bigNatArg; if xs.isEmpty then [] else [(s!"tcall f{f}", xs)]
  | .case _ alts d => bigNatAlts alts ++ bigNatOpt d
  | .ret a => let xs := bigNatArg a; if xs.isEmpty then [] else [("ret", xs)]
  | .trap => []

private def bigNatAlts : List IxCC.Fir.Alt → List (String × List Nat)
  | [] => []
  | .mk _ b :: rest => bigNatCode b ++ bigNatAlts rest

private def bigNatOpt : Option IxCC.Fir.Code → List (String × List Nat)
  | none => []
  | some c => bigNatCode c
end

def bigNatDiagnostics (fir : IxCC.Fir.Program) : List (IxCC.Fir.FunId × List (String × List Nat)) :=
  fir.funList.filterMap fun (fid, fd) =>
    let bs := bigNatCode fd.body
    if bs.isEmpty then none else some (fid, bs)

/-! ### Identity `MutOptCert` Constructor & `checkMutSystemOpt` Verifier (`P1-2`) -/

private def mkSingletonBusCert {α : Type} (items : List α)
    (payloadLen : α → Nat) : List (BusGroupCert PrimSpec.GF) :=
  (List.range items.length).zip items |>.map fun (i, it) =>
    { origIndices := [i]
      cert := {
        sumProof := []
        boolProofs := []
        mutexProofs := []
        payloadProofs := [List.replicate (payloadLen it) []]
      } }

/-- Count AST nodes in an `ArithExpr` (used to prefer compact 2-term `dIdx` guard steps
over `sumIdx` steps whenever `rem` and `test` are tiny). -/
private def arithNodes : ArithExpr PrimSpec.GF → Nat
  | .const _ | .var _ => 1
  | .add a b | .sub a b | .mul a b => 1 + arithNodes a + arithNodes b

/-- Peel the leading parent variable `vp` from a `remaining` product `vp * tail`. -/
private def peelLeadingVar? : ArithExpr PrimSpec.GF → Option (Var × ArithExpr PrimSpec.GF)
  | .var vp => some (vp, .const 1)
  | .mul a b =>
    match peelLeadingVar? a with
    | some (vp, fa) => some (vp, .mul fa b)
    | none => none
  | _ => none

/-- Extract the list of selector variables from `selectors.foldl ArithExpr.add (.const 0)`. -/
private def extractVarSum? : ArithExpr PrimSpec.GF → Option (List Var)
  | .const k => if ZMod.val k == 0 then some [] else none
  | .add lhs (.var v) =>
    match extractVarSum? lhs with
    | some vs => some (v :: vs)
    | none => none
  | _ => none

/-- Index boolean constraints `v * (v - 1) = 0`, pairwise exclusion constraints `u * v = 0`,
compact definition constraints `v - (vp * tail) * test = 0`, and match-selector sum
constraints `(0 + s_0 + ... + s_{m-1}) - parent = 0`.
For each arm selector `s` with parent `vp`, builds the shortest low-degree one-step
`IdealProof` of `s * (1 - vp) = 0`:
- 2-term `dIdx` proof when `rem = vp * tail` and `arithNodes rem + arithNodes test ≤ 8`
  (covers arm 0 & arm 1 of every match, including all 2-arm `if`/`else`!),
- `sumIdx` + `bIdx` + `pairIdxs` proof otherwise (avoids exponential `(1 - t_0)*...*(1 - t_k)`
  expansion on deep arms of wide matches!). -/
private def indexChipGuards (cs : List (Constraint PrimSpec.GF)) :
    Std.HashMap Var Nat × Std.HashMap Var (Var × IdealProof PrimSpec.GF) :=
  let rec pass1 (idx : Nat) : List (Constraint PrimSpec.GF) →
      Std.HashMap Var Nat → Std.HashMap (Var × Var) Nat →
      Std.HashMap Var (Var × ArithExpr PrimSpec.GF × ArithExpr PrimSpec.GF × Nat) →
      Std.HashMap Var Nat × Std.HashMap (Var × Var) Nat ×
      Std.HashMap Var (Var × ArithExpr PrimSpec.GF × ArithExpr PrimSpec.GF × Nat)
    | [], bMap, pMap, dMap => (bMap, pMap, dMap)
    | c :: rest, bMap, pMap, dMap =>
      let bMap' := match c with
        | .mul (.var v1) (.sub (.var v2) (.const k)) =>
          if v1 == v2 && ZMod.val k == 1 then bMap.insert v1 idx else bMap
        | _ => bMap
      let pMap' := match c with
        | .mul (.var u) (.var v) =>
          let key := if u ≤ v then (u, v) else (v, u)
          pMap.insert key idx
        | _ => pMap
      let dMap' := match c with
        | .sub (.var v) (.mul rem test) =>
          if arithNodes rem + arithNodes test ≤ 8 then
            match peelLeadingVar? rem with
            | some (vp, tail) => dMap.insert v (vp, tail, test, idx)
            | none => dMap
          else dMap
        | _ => dMap
      pass1 (idx + 1) rest bMap' pMap' dMap'
  let (bMap, pMap, dMap) := pass1 0 cs {} {} {}
  let rec pass2 (idx : Nat) : List (Constraint PrimSpec.GF) →
      Std.HashMap Var (Var × IdealProof PrimSpec.GF) →
      Std.HashMap Var (Var × IdealProof PrimSpec.GF)
    | [], sMap => sMap
    | c :: rest, sMap =>
      let sMap' := match c with
        | .sub sumExpr (.var parent) =>
          match extractVarSum? sumExpr with
          | some vs =>
            if vs.isEmpty then sMap
            else
              vs.foldl (init := sMap) fun acc s =>
                -- Prefer compact 2-term dIdx proof when available for (s, parent)
                let compact? : Option (IdealProof PrimSpec.GF) :=
                  match dMap.get? s, bMap.get? parent with
                  | some (vp, tail, test, dIdx), some bParent =>
                    if vp == parent then
                      let factor := match tail, test with
                        | .const k, t => if ZMod.val k == 1 then t else .mul tail t
                        | tl, .const k => if ZMod.val k == 1 then tl else .mul tl test
                        | tl, t => .mul tl t
                      -- (1 - vp)*(s - (vp*tail)*test) + (-factor)*(vp*(vp - 1)) = s*(1 - vp)
                      some [(.sub (.const 1) (.var vp), dIdx), (.mul (.const (-1)) factor, bParent)]
                    else none
                  | _, _ => none
                match compact? with
                | some pf2 => acc.insert s (parent, pf2)
                | none =>
                  match bMap.get? s with
                  | none => acc
                  | some bIdx =>
                    let others := vs.filter (· != s)
                    let pairIdxs? := others.mapM fun u =>
                      pMap.get? (if s ≤ u then (s, u) else (u, s))
                    match pairIdxs? with
                    | none => acc
                    | some pairIdxs =>
                      -- s * (∑ vs - parent) - s*(s - 1) - ∑_{u≠s} s*u = s*(1 - parent)
                      let stepPf : IdealProof PrimSpec.GF :=
                        (.var s, idx) ::
                        (.const (-1), bIdx) ::
                        (pairIdxs.map fun pidx => (.const (-1), pidx))
                      acc.insert s (parent, stepPf)
          | none => sMap
        | _ => sMap
      pass2 (idx + 1) rest sMap'
  let sMap0 := pass2 0 cs {}
  -- Also register non-match derived enables such as `allocSlice`'s
  -- `nonEmpty - enable * (1 - isZero) = 0` (`dMap` entries not covered by a match sum).
  let sMapFinal := dMap.fold (init := sMap0) fun acc s (vp, tail, test, dIdx) =>
    if acc.contains s then acc
    else
      match bMap.get? vp with
      | none => acc
      | some bParent =>
        let factor := match tail, test with
          | .const k, t => if ZMod.val k == 1 then t else .mul tail t
          | tl, .const k => if ZMod.val k == 1 then tl else .mul tl test
          | tl, t => .mul tl t
        acc.insert s (vp, [(.sub (.const 1) (.var vp), dIdx), (.mul (.const (-1)) factor, bParent)])
  (bMap, sMapFinal)

/-- Construct a low-degree `IdealProof` showing `ve * (1 - vg) = 0` modulo `cs` via
O(depth)-monomial telescoping:
`ve*(1 - vg) = (1 - vg) * [ve*(1 - vp)] + ve * [vp*(1 - vg)]`. -/
private def proveGuardPoly (bMap : Std.HashMap Var Nat)
    (stepMap : Std.HashMap Var (Var × IdealProof PrimSpec.GF))
    (g : ArithExpr PrimSpec.GF) : Nat → ArithExpr PrimSpec.GF → IdealProof PrimSpec.GF
  | 0, _ => []
  | fuel + 1, en =>
    match en, g with
    | .var ve, .var vg =>
      if ve == vg then
        match bMap.get? vg with
        | some bIdx => [(.const (-1), bIdx)]
        | none => []
      else
        match stepMap.get? ve with
        | some (vp, stepPf) =>
          if vp == vg then stepPf
          else
            let subPf := proveGuardPoly bMap stepMap (.var vg) fuel (.var vp)
            let headScaled := stepPf.map fun (coeff, idx) =>
              (.mul (.sub (.const 1) (.var vg)) coeff, idx)
            let tailScaled := subPf.map fun (coeff, idx) =>
              (.mul (.var ve) coeff, idx)
            headScaled ++ tailScaled
        | none => []
    | _, _ => []

private def mkGuardProofs (chip : MutChip PrimSpec.GF) : List (IdealProof PrimSpec.GF) :=
  let (bMap, stepMap) := indexChipGuards chip.constraints
  (MutEvent.listLeafGuardPolys [] chip.events).map fun poly =>
    match poly with
    | .mul en (.sub (.const k) g) =>
      if ZMod.val k == 1 then proveGuardPoly bMap stepMap g 512 en else []
    | _ => []

/-- Construct an executable identity `MutChipOptCert` for a compiled `MutChip`. -/
def mkIdMutChipOptCert (chip : MutChip PrimSpec.GF) : MutChipOptCert PrimSpec.GF :=
  let guardPfs := mkGuardProofs chip
  { lift := (List.range chip.numVars).map ArithExpr.var
    inputProofs := List.replicate (chip.inputs.flatMap MutWireValue.words).length []
    outputProofs := List.replicate chip.output.words.length []
    tInProof := []
    tOutProof := []
    constraintProofs := (List.range chip.constraints.length).map fun i => [(.const 1, i)]
    sendGroups := mkSingletonBusCert chip.sends (fun s => (sendPayload ArithExpr.var s).length)
    droppedSends := []
    memoryGroups := mkSingletonBusCert chip.memory (fun m => (memPayload ArithExpr.var m).length)
    droppedMemory := []
    ramOpGroups := mkSingletonBusCert chip.ramOps (fun op => (ramPayload ArithExpr.var op).length)
    droppedRamOps := []
    tsCheckGroups := mkSingletonBusCert chip.tsChecks (fun chk => (tsCheckPayload ArithExpr.var chk).length)
    droppedTsChecks := []
    rangeCheckGroups := mkSingletonBusCert chip.rangeChecks (fun rc => (rangeCheckPayload ArithExpr.var rc).length)
    droppedRangeChecks := []
    sliceInitGroups := mkSingletonBusCert chip.sliceInits (fun op => (sliceInitPayload ArithExpr.var op).length)
    droppedSliceInits := []
    origEventGuardProofs := guardPfs
    optEventGuardProofs := guardPfs }

/-- Construct an executable identity `MutOptCert` for a compiled `MutSystem`. -/
def mkIdMutOptCert (sys : MutSystem PrimSpec.GF) : MutOptCert PrimSpec.GF :=
  { chipCerts := sys.chips.map mkIdMutChipOptCert }

/-! ### Certified `O(1)`-Array Equivalent of `checkMutChipOpt` (`P1-2`) -/

/-- `O(1)`-lookup array version of `Aiur.Mutable.Circuit.idealComb`, provably equal
on `cs.toArray` (`idealCombArr_eq`). -/
def idealCombArr {F : Type} [Zero F] (csArr : Array (Constraint F)) : IdealProof F → ArithExpr F
  | [] => .const 0
  | (coeff, idx) :: rest =>
      .add (.mul coeff (csArr.getD idx (.const 0))) (idealCombArr csArr rest)

theorem idealCombArr_eq {F : Type} [Zero F] (cs : List (Constraint F)) (pf : IdealProof F) :
    idealCombArr cs.toArray pf = idealComb cs pf := by
  induction pf with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨coeff, idx⟩
    simp only [idealCombArr, idealComb, ih]
    congr 2
    simp only [Array.getD, List.getD, List.size_toArray]
    by_cases h : idx < cs.length
    · simp [h]
    · simp [h]

/-- `O(1)`-lookup array version of `Aiur.Mutable.Circuit.checkIdealZero`, provably equal
on `cs.toArray` (`checkIdealZeroArr_eq`). -/
def checkIdealZeroArr {F : Type} [CommRing F] [DecidableEq F]
    (csArr : Array (Constraint F)) (target : ArithExpr F) (pf : IdealProof F) : Bool :=
  pf.all (fun p => decide (p.2 < csArr.size)) &&
  Aiur.Tiling.Poly.Identical (Aiur.Tiling.Poly.ofExpr target)
    (Aiur.Tiling.Poly.ofExpr (idealCombArr csArr pf))

theorem checkIdealZeroArr_eq {F : Type} [CommRing F] [DecidableEq F]
    (cs : List (Constraint F)) (target : ArithExpr F) (pf : IdealProof F) :
    checkIdealZeroArr cs.toArray target pf = checkIdealZero cs target pf := by
  simp [checkIdealZeroArr, checkIdealZero, idealCombArr_eq]

/-- `O(1)`-lookup array version of `Aiur.Mutable.Circuit.checkAllIdealZero`, provably equal
on `cs.toArray` (`checkAllIdealZeroArr_eq`). -/
def checkAllIdealZeroArr {F : Type} [CommRing F] [DecidableEq F] (csArr : Array (Constraint F)) :
    List (ArithExpr F) → List (IdealProof F) → Bool
  | [], [] => true
  | t :: ts, p :: ps => checkIdealZeroArr csArr t p && checkAllIdealZeroArr csArr ts ps
  | _, _ => false

theorem checkAllIdealZeroArr_eq {F : Type} [CommRing F] [DecidableEq F] (cs : List (Constraint F)) :
    ∀ (ts : List (ArithExpr F)) (ps : List (IdealProof F)),
      checkAllIdealZeroArr cs.toArray ts ps = checkAllIdealZero cs ts ps
  | [], [] => rfl
  | t :: ts, p :: ps => by
    simp [checkAllIdealZeroArr, checkAllIdealZero, checkIdealZeroArr_eq,
      checkAllIdealZeroArr_eq cs ts ps]
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

/-! #### Algebraic Identity Lemma for Self-Constraint Proofs (`c_i = 1 * c_i + 0`) -/

private theorem mono_insert_mem {v x : Nat} :
    ∀ {m : Aiur.Tiling.Mono}, x ∈ Aiur.Tiling.Mono.insert v m → x = v ∨ x ∈ m
  | [], hx => by simp [Aiur.Tiling.Mono.insert] at hx; exact Or.inl hx
  | w :: tl, hx => by
    unfold Aiur.Tiling.Mono.insert at hx
    split at hx
    · simp only [List.mem_cons] at hx ⊢
      rcases hx with rfl | rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr htl)
    · simp only [List.mem_cons] at hx ⊢
      rcases hx with rfl | hrest
      · exact Or.inr (Or.inl rfl)
      · rcases mono_insert_mem hrest with rfl | htl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr htl)

private theorem mono_insert_sorted (v : Nat) :
    ∀ {m : Aiur.Tiling.Mono}, m.Pairwise (· ≤ ·) → (Aiur.Tiling.Mono.insert v m).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | w :: tl, h => by
    rw [List.pairwise_cons] at h
    unfold Aiur.Tiling.Mono.insert
    split
    · rename_i hvw
      rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr h⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | htl
      · exact hvw
      · exact Nat.le_trans hvw (h.1 x htl)
    · rename_i hnot
      have hwv : w ≤ v := Nat.le_of_lt (Nat.lt_of_not_ge hnot)
      rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, mono_insert_sorted v h.2⟩
      rcases mono_insert_mem hx with rfl | htl
      · exact hwv
      · exact h.1 x htl

private theorem mono_insert_of_le {v : Nat} :
    ∀ {m : Aiur.Tiling.Mono}, (∀ x ∈ m, v ≤ x) → Aiur.Tiling.Mono.insert v m = v :: m
  | [], _ => rfl
  | w :: tl, h => by
    have hvw : v ≤ w := h w (List.mem_cons_self ..)
    simp [Aiur.Tiling.Mono.insert, hvw]

private theorem mono_mul_sorted :
    ∀ {m n : Aiur.Tiling.Mono}, m.Pairwise (· ≤ ·) → (Aiur.Tiling.Mono.mul m n).Pairwise (· ≤ ·)
  | _, [], hm => hm
  | _, v :: _, hm => mono_insert_sorted v (mono_mul_sorted hm)

private theorem mono_mul_nil_of_sorted :
    ∀ {m : Aiur.Tiling.Mono}, m.Pairwise (· ≤ ·) → Aiur.Tiling.Mono.mul [] m = m
  | [], _ => rfl
  | v :: tl, h => by
    rw [List.pairwise_cons] at h
    change Aiur.Tiling.Mono.insert v (Aiur.Tiling.Mono.mul [] tl) = v :: tl
    rw [mono_mul_nil_of_sorted h.2]
    exact mono_insert_of_le h.1

private theorem poly_ofExpr_sorted {F : Type} [CommRing F] :
    ∀ (e : ArithExpr F) (t : Aiur.Tiling.Mono × F),
      t ∈ Aiur.Tiling.Poly.ofExpr e → t.1.Pairwise (· ≤ ·)
  | .const _, _, ht => by simp [Aiur.Tiling.Poly.ofExpr, Aiur.Tiling.Poly.const] at ht; subst ht; simp
  | .var _, _, ht => by simp [Aiur.Tiling.Poly.ofExpr, Aiur.Tiling.Poly.var] at ht; subst ht; simp
  | .add x y, t, ht => by
    simp only [Aiur.Tiling.Poly.ofExpr, Aiur.Tiling.Poly.add, List.mem_append] at ht
    rcases ht with hx | hy
    · exact poly_ofExpr_sorted x t hx
    · exact poly_ofExpr_sorted y t hy
  | .sub x y, t, ht => by
    simp only [Aiur.Tiling.Poly.ofExpr, Aiur.Tiling.Poly.sub, Aiur.Tiling.Poly.neg,
      List.mem_append, List.mem_map] at ht
    rcases ht with hx | ⟨u, hu, rfl⟩
    · exact poly_ofExpr_sorted x t hx
    · exact poly_ofExpr_sorted y u hu
  | .mul x y, t, ht => by
    simp only [Aiur.Tiling.Poly.ofExpr, Aiur.Tiling.Poly.mul, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨a, ha, b, _, rfl⟩
    exact mono_mul_sorted (poly_ofExpr_sorted x a ha)

private theorem poly_mul_const_one_of_sorted {F : Type} [CommRing F] :
    ∀ {p : Aiur.Tiling.Poly F}, (∀ t ∈ p, t.1.Pairwise (· ≤ ·)) →
      Aiur.Tiling.Poly.mul (Aiur.Tiling.Poly.const (1 : F)) p = p
  | [], _ => rfl
  | (m, c) :: rest, h => by
    have hm : m.Pairwise (· ≤ ·) := h (m, c) (List.mem_cons_self ..)
    have hrest : ∀ t ∈ rest, t.1.Pairwise (· ≤ ·) := fun t ht => h t (List.mem_cons_of_mem _ ht)
    have ih := poly_mul_const_one_of_sorted hrest
    simp only [Aiur.Tiling.Poly.mul, Aiur.Tiling.Poly.const, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_cons, mono_mul_nil_of_sorted hm, one_mul] at ih ⊢
    exact congrArg ((m, c) :: ·) ih

private theorem checkIdealZero_self_cons {F : Type} [CommRing F] [DecidableEq F]
    (cs : List (Constraint F)) (i : Nat) (hi : i < cs.length) :
    checkIdealZero cs (cs[i]'hi) [(.const 1, i)] = true := by
  unfold checkIdealZero
  simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true hi, Bool.true_and]
  unfold idealComb Aiur.Tiling.Poly.Identical
  simp only [idealComb]
  have hget : cs.getD i (.const 0) = cs[i]'hi := by
    simp [List.getD, hi]
  rw [hget]
  have hmul : Aiur.Tiling.Poly.ofExpr (.mul (.const (1 : F)) (cs[i]'hi)) =
      Aiur.Tiling.Poly.ofExpr (cs[i]'hi) := by
    change Aiur.Tiling.Poly.mul (Aiur.Tiling.Poly.const (1 : F)) (Aiur.Tiling.Poly.ofExpr (cs[i]'hi)) = _
    exact poly_mul_const_one_of_sorted (poly_ofExpr_sorted (cs[i]'hi))
  have hnorm : Aiur.Tiling.Poly.norm
      (Aiur.Tiling.Poly.ofExpr (.add (.mul (.const (1 : F)) (cs[i]'hi)) (.const 0))) =
      Aiur.Tiling.Poly.norm (Aiur.Tiling.Poly.ofExpr (cs[i]'hi)) := by
    change Aiur.Tiling.Poly.norm
      (Aiur.Tiling.Poly.ofExpr (.mul (.const (1 : F)) (cs[i]'hi)) ++ [([], (0 : F))]) = _
    rw [hmul, Aiur.Tiling.Poly.norm, List.foldr_append]
    simp [Aiur.Tiling.Poly.insertTerm, Aiur.Tiling.Poly.norm]
  rw [hnorm]
  exact beq_self_eq_true _

private theorem checkAllIdealZero_self_cons_aux {F : Type} [CommRing F] [DecidableEq F]
    (cs : List (Constraint F)) :
    ∀ (k : Nat) (_hk : k ≤ cs.length),
      checkAllIdealZero cs (cs.drop k)
        ((List.range' k (cs.length - k)).map fun i => [(.const 1, i)]) = true := by
  intro k _hk
  generalize hm : cs.length - k = m
  induction m generalizing k with
  | zero =>
    have hge : cs.length ≤ k := by omega
    rw [List.drop_eq_nil_of_le hge]
    rfl
  | succ m ih =>
    have hlt : k < cs.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.range'_succ, List.map_cons, checkAllIdealZero,
      checkIdealZero_self_cons cs k hlt, Bool.true_and]
    exact ih (k + 1) (by omega) (by omega)

theorem checkAllIdealZero_self_cons {F : Type} [CommRing F] [DecidableEq F]
    (cs : List (Constraint F)) :
    checkAllIdealZero cs cs ((List.range cs.length).map fun i => [(.const 1, i)]) = true := by
  have h := checkAllIdealZero_self_cons_aux cs 0 (Nat.zero_le _)
  simpa [List.range_eq_range'] using h

/-- Check that `ps` is literally the canonical self-constraint proof list `[[(1,0)], [(1,1)], ...]`. -/
private def isSelfConsProofs {F : Type} [One F] [DecidableEq F]
    (n : Nat) (ps : List (IdealProof F)) : Bool :=
  listEqBy (listEqBy (fun a b => arithExprEq a.1 b.1 && decide (a.2 = b.2)))
    ps ((List.range n).map fun i => [(.const 1, i)])

/-- Fast `O(1)`-array self-chip validator, provably implying `checkMutChipOpt c c cert = true`
(`checkMutChipOptFast_implies`). Uses:
1. `checkAllIdealZero_self_cons` for identity `consOk` (`c_i = 1 * c_i + 0`, avoiding exponential
   `Poly.ofExpr` expansion on wide-match selector constraints),
2. `c.constraints.toArray` (`O(1)` array lookup) for all guard proofs,
3. single evaluation of identical `orig`/`opt` guard lists. -/
def checkMutChipOptFast {F : Type} [CommRing F] [DecidableEq F]
    (c : MutChip F) (cert : MutChipOptCert F) : Bool :=
  let σ := liftFn cert.lift
  let csArr := c.constraints.toArray
  let headerOk :=
    c.wellFormed && c.wellFormed &&
    decide (c.name = c.name) &&
    decide (c.isMutable = c.isMutable) &&
    decide (cert.lift.length = c.numVars) &&
    cert.lift.all (ArithExpr.inBounds c.numVars)
  let ifaceOk :=
    decide (c.inputs.map MutWireValue.type = c.inputs.map MutWireValue.type) &&
    decide (c.inputs.map (fun w => w.words.length) = c.inputs.map (fun w => w.words.length)) &&
    checkAllIdealEq c.constraints
      ((c.inputs.flatMap MutWireValue.words).map σ)
      ((c.inputs.flatMap MutWireValue.words).map ArithExpr.var)
      cert.inputProofs &&
    decide (c.output.type = c.output.type) &&
    decide (c.output.words.length = c.output.words.length) &&
    checkAllIdealEq c.constraints
      (c.output.words.map (ArithExpr.subst σ))
      c.output.words
      cert.outputProofs &&
    (match c.tIn, c.tIn with
     | some v1, some v2 => checkIdealEq c.constraints (σ v1) (.var v2) cert.tInProof
     | none, none => true
     | _, _ => false) &&
    (match c.tOut, c.tOut with
     | some e1, some e2 => checkIdealEq c.constraints (e1.subst σ) e2 cert.tOutProof
     | none, none => true
     | _, _ => false)
  let consOk :=
    if listEqBy arithExprEq (c.constraints.map (ArithExpr.subst σ)) c.constraints &&
       isSelfConsProofs c.constraints.length cert.constraintProofs then
      true
    else
      checkAllIdealZeroArr csArr (c.constraints.map (ArithExpr.subst σ)) cert.constraintProofs
  let sendsOk :=
    checkBusPartition c.constraints c.sends c.sends sendMetaMatch
      (fun s => s.enable.subst σ) (sendPayload σ)
      (fun s => s.enable) (sendPayload ArithExpr.var)
      cert.sendGroups cert.droppedSends
  let memOk :=
    checkBusPartition c.constraints c.memory c.memory memMetaMatch
      (fun m => m.enable.subst σ) (memPayload σ)
      (fun m => m.enable) (memPayload ArithExpr.var)
      cert.memoryGroups cert.droppedMemory
  let ramOk :=
    checkBusPartition c.constraints c.ramOps c.ramOps ramMetaMatch
      (fun op => op.enable.subst σ) (ramPayload σ)
      (fun op => op.enable) (ramPayload ArithExpr.var)
      cert.ramOpGroups cert.droppedRamOps
  let tsOk :=
    checkBusPartition c.constraints c.tsChecks c.tsChecks tsCheckMetaMatch
      (fun chk => chk.enable.subst σ) (tsCheckPayload σ)
      (fun chk => chk.enable) (tsCheckPayload ArithExpr.var)
      cert.tsCheckGroups cert.droppedTsChecks
  let rcOk :=
    checkBusPartition c.constraints c.rangeChecks c.rangeChecks rangeCheckMetaMatch
      (fun rc => rc.enable.subst σ) (rangeCheckPayload σ)
      (fun rc => rc.enable) (rangeCheckPayload ArithExpr.var)
      cert.rangeCheckGroups cert.droppedRangeChecks
  let siOk :=
    checkBusPartition c.constraints c.sliceInits c.sliceInits sliceInitMetaMatch
      (fun op => op.enable.subst σ) (sliceInitPayload σ)
      (fun op => op.enable) (sliceInitPayload ArithExpr.var)
      cert.sliceInitGroups cert.droppedSliceInits
  let guardsRaw := MutEvent.listLeafGuardPolys [] c.events
  let guardsSub := guardsRaw.map (ArithExpr.subst σ)
  let guardsOk :=
    if listEqBy arithExprEq guardsSub guardsRaw &&
       listEqBy (listEqBy (fun a b => arithExprEq a.1 b.1 && decide (a.2 = b.2)))
         cert.origEventGuardProofs cert.optEventGuardProofs then
      checkAllIdealZeroArr csArr guardsRaw cert.optEventGuardProofs
    else
      checkAllIdealZeroArr csArr guardsSub cert.origEventGuardProofs &&
      checkAllIdealZeroArr csArr guardsRaw cert.optEventGuardProofs
  let eventsOk :=
    listEqBy ramOpEq (MutEvent.listRamLeaves c.events) c.ramOps &&
    listEqBy mutSendEq (MutEvent.listCallLeaves c.events) (c.sends.filter (·.timing.isSome)) &&
    listEqBy sliceInitOpEq (MutEvent.listSliceInitLeaves c.events) c.sliceInits &&
    guardsOk
  headerOk && ifaceOk && consOk && sendsOk && memOk && ramOk && tsOk && rcOk && siOk && eventsOk

private theorem pairEq_eq {F : Type} [DecidableEq F] {a b : ArithExpr F × Nat}
    (h : (arithExprEq a.1 b.1 && decide (a.2 = b.2)) = true) : a = b := by
  rcases a with ⟨e1, i1⟩
  rcases b with ⟨e2, i2⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [arithExprEq_eq h.1, h.2]

theorem checkMutChipOptFast_implies {F : Type} [CommRing F] [DecidableEq F]
    (c : MutChip F) (cert : MutChipOptCert F)
    (h : checkMutChipOptFast c cert = true) :
    checkMutChipOpt c c cert = true := by
  simp only [checkMutChipOptFast, checkAllIdealZeroArr_eq, Bool.and_eq_true] at h
  simp only [checkMutChipOpt, Bool.and_eq_true]
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, ⟨⟨⟨hRam, hCall⟩, hSi⟩, hG⟩⟩
  have h3' : checkAllIdealZero c.constraints
      (c.constraints.map (ArithExpr.subst (liftFn cert.lift))) cert.constraintProofs = true := by
    split at h3
    · rename_i hsc
      have hc1 : c.constraints.map (ArithExpr.subst (liftFn cert.lift)) = c.constraints :=
        listEqBy_eq arithExprEq_eq hsc.1
      have hc2 : cert.constraintProofs = (List.range c.constraints.length).map fun i => [(.const 1, i)] :=
        listEqBy_eq (listEqBy_eq pairEq_eq) hsc.2
      rw [hc1, hc2]
      exact checkAllIdealZero_self_cons c.constraints
    · exact h3
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3'⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, ?_⟩
  split at hG
  · rename_i heq
    have hg1 : (MutEvent.listLeafGuardPolys [] c.events).map (ArithExpr.subst (liftFn cert.lift)) =
        MutEvent.listLeafGuardPolys [] c.events :=
      listEqBy_eq arithExprEq_eq heq.1
    have hg2 : cert.origEventGuardProofs = cert.optEventGuardProofs :=
      listEqBy_eq (listEqBy_eq pairEq_eq) heq.2
    rw [hg1, hg2]
    exact ⟨⟨⟨⟨⟨⟨⟨hRam, hCall⟩, hSi⟩, hG⟩, hRam⟩, hCall⟩, hSi⟩, hG⟩
  · simp only [Bool.and_eq_true] at hG
    exact ⟨⟨⟨⟨⟨⟨⟨hRam, hCall⟩, hSi⟩, hG.1⟩, hRam⟩, hCall⟩, hSi⟩, hG.2⟩

/-- Equivalence lemma: verifying unique chip names, matching `chipCerts.length`, and
`checkMutChipOptFast c cert = true` for every `(c, cert)` pair implies
`Aiur.Mutable.Circuit.checkMutSystemOpt sys sys cert = true`. -/
theorem checkMutSystemOpt_self_of_chips (sys : MutSystem PrimSpec.GF)
    (cert : MutOptCert PrimSpec.GF)
    (hlen : cert.chipCerts.length = sys.chips.length)
    (hnodup : (sys.chips.map (·.name)).Nodup)
    (hchips : ∀ p ∈ sys.chips.zip cert.chipCerts,
      checkMutChipOptFast p.1 p.2 = true) :
    Aiur.Mutable.Circuit.checkMutSystemOpt sys sys cert = true := by
  unfold Aiur.Mutable.Circuit.checkMutSystemOpt
  simp only [hlen, hnodup, decide_true, Bool.true_and, List.all_eq_true]
  intro ⟨⟨c1, c2⟩, cc⟩ hmem
  have hgo : ∀ (cs : List (MutChip PrimSpec.GF)) (certs : List (MutChipOptCert PrimSpec.GF)),
      ((c1, c2), cc) ∈ (cs.zip cs).zip certs → c1 = c2 ∧ (c1, cc) ∈ cs.zip certs := by
    intro cs
    induction cs with
    | nil => intro certs h; simp at h
    | cons c cs ih =>
      intro certs h
      cases certs with
      | nil => simp at h
      | cons cr crs =>
        simp only [List.zip_cons_cons, List.mem_cons] at h
        rcases h with heq | htail
        · cases heq
          exact ⟨rfl, List.mem_cons_self ..⟩
        · obtain ⟨heq, hmem'⟩ := ih crs htail
          exact ⟨heq, List.mem_cons_of_mem _ hmem'⟩
  obtain ⟨rfl, hpair⟩ := hgo sys.chips cert.chipCerts hmem
  exact checkMutChipOptFast_implies c1 cc (hchips (c1, cc) hpair)

/-- Parallel 8-worker execution of `checkMutChipOptFast`, provably equivalent
to `Aiur.Mutable.Circuit.checkMutSystemOpt sys sys optCert = true` by
`checkMutSystemOpt_self_of_chips`. -/
private def verifyMutSystemOptParallel (sys : MutSystem PrimSpec.GF)
    (optCert : MutOptCert PrimSpec.GF) (workers : Nat := 8) : IO (Bool × List String) := do
  if optCert.chipCerts.length != sys.chips.length then
    return (false, ["<chipCerts.length mismatch>"])
  if !decide (sys.chips.map (·.name)).Nodup then
    return (false, ["<duplicate chip names>"])
  let rawPairs := (sys.chips.zip optCert.chipCerts).toArray
  let pairs := rawPairs.qsort fun a b =>
    let wa := a.1.constraints.length * (a.2.origEventGuardProofs.length + 1)
    let wb := b.1.constraints.length * (b.2.origEventGuardProofs.length + 1)
    wa > wb
  let n := pairs.size
  let w := max 1 (min workers n)
  let mut tasks : Array (Task (Except IO.Error (List String))) := #[]
  for wid in [:w] do
    let t ← IO.asTask (prio := .dedicated) do
      let mut bad : List String := []
      let mut block : Nat := 0
      while block * w < n do
        let off := if block % 2 == 0 then wid else (w - 1 - wid)
        let i := block * w + off
        if h : i < pairs.size then
          let (c, cert) := pairs[i]
          if c.constraints.length > 50000 || cert.origEventGuardProofs.length > 10000 then
            IO.println s!"[elab-mut-compile]   start chip[{i}] {c.name} (cons={c.constraints.length}, guards={cert.origEventGuardProofs.length})"
            (← IO.getStdout).flush
          let tc0 ← IO.monoMsNow
          let okC := checkMutChipOptFast c cert
          let tc1 ← IO.monoMsNow
          if !okC then
            bad := bad ++ [c.name]
            IO.eprintln s!"[elab-mut-compile] FAIL chip[{i}] {c.name} in {tc1 - tc0} ms"
          else if tc1 - tc0 > 2000 then
            IO.println s!"[elab-mut-compile]   heavy chip {c.name} OK in {tc1 - tc0} ms (cons={c.constraints.length}, guards={cert.origEventGuardProofs.length})"
            (← IO.getStdout).flush
        block := block + 1
      return bad
    tasks := tasks.push t
  let mut allBad : List String := []
  for t in tasks do
    match t.get with
    | .ok bad => allBad := allBad ++ bad
    | .error e => return (false, [s!"<task error: {e}>"])
  return (allBad.isEmpty, allBad)

/-! ### Hex & Provenance Helpers (`P2-3`) -/

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def byteArrayToHex (ba : ByteArray) : String :=
  let rec go : Nat → Nat → List Char → String
    | 0, _, rev => String.ofList rev.reverse
    | r + 1, i, rev =>
      if h : i < ba.size then
        let b := (ba.data[i]'h).toNat
        go r (i + 1) (hexChar (b % 16) :: hexChar (b / 16) :: rev)
      else String.ofList rev.reverse
  go ba.size 0 []

structure CliOpts where
  ixePath      : String := ""
  roots        : List String := []
  outPath      : Option String := none
  dumpFixtures : Option String := none
  plain        : Bool := false
  deriving Repr

def parseArgs : List String → CliOpts → Except String CliOpts
  | [], o =>
    if o.dumpFixtures.isSome && o.ixePath.isEmpty then .ok o
    else if o.ixePath.isEmpty || o.roots.isEmpty then
      .error "usage: elab-mut-compile <input.ixe> <root1> [...] [--out <out.ixa>] [--plain] [--dump-fixtures <dir>]"
    else .ok o
  | "--out" :: p :: rest, o => parseArgs rest { o with outPath := some p }
  | "--dump-fixtures" :: d :: rest, o => parseArgs rest { o with dumpFixtures := some d }
  | "--plain" :: rest, o => parseArgs rest { o with plain := true }
  | arg :: rest, o =>
    if o.ixePath.isEmpty then parseArgs rest { o with ixePath := arg }
    else parseArgs rest { o with roots := o.roots ++ [arg] }

def dumpAndVerifyFixtures (dir : String)
    (provenanceLines : List String := []) : IO UInt32 := do
  IO.FS.createDirAll dir
  let mut manifestLines : List String := provenanceLines
  let mut failed : Nat := 0
  for (name, expected, pubWords, witArr) in Ix.Frontend.Elab.CircuitEntryV2.allCircuitFixtures do
    let actual := Ix.Frontend.Elab.CircuitEntryV2.evalEntryWithWords pubWords witArr
    let ok := actual == expected
    if !ok then
      IO.eprintln s!"[fixtures] FAIL {name}: expected={expected}, actual={actual}"
      failed := failed + 1
    else
      IO.println s!"[fixtures] PASS {name}: out={actual}, pubWords={pubWords.size}, witBytes={witArr.size}"
    -- Write 64-byte public digest (16 x u32_le) and raw witness bytes
    let mut pubBa := ByteArray.empty
    for w in pubWords do
      pubBa := Ix.Frontend.Elab.CircuitEntryV2.pushU32LEBytes pubBa w
    let witBa := Ix.Frontend.Elab.CircuitEntryV2.sliceToByteArray witArr 0 witArr.size
    IO.FS.writeBinFile s!"{dir}/{name}.pub" pubBa
    IO.FS.writeBinFile s!"{dir}/{name}.wit" witBa
    manifestLines := manifestLines ++ [s!"{name} {expected} {witBa.size}"]
  IO.FS.writeFile s!"{dir}/manifest.txt" ("\n".intercalate manifestLines ++ "\n")
  if failed > 0 then
    IO.eprintln s!"[fixtures] {failed} fixture(s) FAILED"
    return 1
  IO.println s!"[fixtures] ALL {Ix.Frontend.Elab.CircuitEntryV2.allCircuitFixtures.length} fixtures verified and written to {dir}"
  return 0

private def gkeyCid? : IxCC.Key.GKey → Option IxCC.Src.CId
  | .const c _ => some c
  | .byName c _ => some c
  | _ => none

def diagnoseLamBudget (bytes : ByteArray) (roots : List String)
    (ci : Driver.CertifiedFrontInputs) : IO Unit := do
  match Recheck.ingressAuto bytes roots ci.limits with
  | .error e => IO.eprintln s!"[diag] ingressAuto error: {e.message}"
  | .ok inp =>
    let cfg := Recheck.Config.forInput {} inp
    match Recheck.produceSource cfg inp with
    | .error e => IO.eprintln s!"[diag] produceSource error: {e.message}"
    | .ok ps =>
      match IxCC.Lam.erase ps.src ps.checked with
      | .error e => IO.eprintln s!"[diag] Lam.erase error: {e.message}"
      | .ok (lam, _) =>
        let cap := IxCC.Anf.maxLamNodes
        let namedMap := match IxCC.Src.AutoHints.extractNamedMap inp.env with
          | .ok m => m
          | .error _ => {}
        let addrToName : Std.HashMap IxCC.Ixon.Address String :=
          namedMap.toList.foldl (init := {}) fun m (nm, a) => m.insert a nm
        let sizes := lam.globalList.filterMap fun (gid, gl) =>
          let n := IxCC.Anf.lamNodesUpTo (cap * 4) gl.body
          if n > cap / 2 then
            let nm := match gkeyCid? gl.key with
              | some cid =>
                match ps.src.consts.get? cid with
                | some ce => addrToName.getD ce.addr s!"cid={cid}"
                | none => s!"cid={cid}"
              | none => s!"gid={gid}"
            some (n, gid, nm)
          else none
        let sorted := sizes.toArray.qsort (fun a b => a.1 > b.1)
        IO.eprintln s!"[diag] Lam globals > {cap/2} nodes (cap={cap}, total={lam.globalList.length}):"
        for (n, gid, nm) in sorted.toList.take 15 do
          IO.eprintln s!"  nodes={n} gid={gid} name={nm}"

def run (o : CliOpts) : IO UInt32 := do
  if o.ixePath.isEmpty then
    if let some dir := o.dumpFixtures then
      return (← dumpAndVerifyFixtures dir)
    IO.eprintln "[elab-mut-compile] missing input .ixe path"
    return 2
  let t0 ← IO.monoMsNow
  let bytes ← IO.FS.readBinFile o.ixePath
  let ixeHex := byteArrayToHex (AddressV1.b2m16Pure bytes).hash
  let tRead ← IO.monoMsNow
  IO.println s!"[elab-mut-compile] read {o.ixePath} ({bytes.size} B, b2m16={ixeHex}) in {tRead - t0} ms"
  (← IO.getStdout).flush
  let ci := Driver.certifiedFrontInputs none { dictSpecFirst := true }
  let inp ← match Recheck.ingressAuto bytes o.roots ci.limits with
    | .error e =>
      IO.eprintln s!"[elab-mut-compile] ingressAuto ERROR: {e.message}"
      return 1
    | .ok i => pure i
  let rcCfg := Recheck.Config.forInput {} inp
  let front ← match Recheck.RcReplay.produceFir rcCfg inp (nativeArrays := true) with
    | .error e =>
      IO.eprintln s!"[elab-mut-compile] RcReplay.produceFir ERROR: {e.message}"
      diagnoseLamBudget bytes o.roots ci
      return 1
    | .ok f => pure f
  let fir := front.rawFir
  let tFront ← IO.monoMsNow
  let (strTot, strBad) := strLitDiagnostics fir
  let bigNats := bigNatDiagnostics fir
  let bigNatsOpt := bigNatDiagnostics (starkFirOpt fir)
  IO.println s!"[elab-mut-compile] RcReplay.produceFir(nativeArrays=true) OK in {tFront - tRead} ms: firFns={fir.funList.length}, ctors={fir.ctors.length}, exports={fir.exports}, arrayPrims={front.tableStats.arrayAccepted.size}, strLits={strTot}, bigNatsRaw={bigNats.length}, bigNatsOpt={bigNatsOpt.length}"
  (← IO.getStdout).flush
  -- P1-2 FAIL CLOSED: reject ANY remaining Lit.str or oversized (>= 2^63) Nat literal!
  if strTot > 0 then
    IO.eprintln s!"[elab-mut-compile] FAIL-CLOSED ERROR: {strTot} Lit.str found in {strBad.length} FIR functions (first 10: {repr (strBad.take 10)})"
    return 1
  if !bigNatsOpt.isEmpty then
    IO.eprintln s!"[elab-mut-compile] FAIL-CLOSED ERROR: {bigNatsOpt.length} oversized Nat literal(s) >= 2^63 in starkFirOpt (first 10: {repr (bigNatsOpt.take 10)})"
    return 1
  if o.plain then
    match hcompP : compileFirToMutable fir with
    | .error e =>
      IO.eprintln s!"[elab-mut-compile] compileFirToMutable ERROR: {e}"
      return 1
    | .ok (_, prog) =>
      if !checkBaseNoWitnessHints prog then
        IO.eprintln "[elab-mut-compile] FAIL-CLOSED ERROR: plain compiled program references witness hint channels or helpers!"
        return 1
      let tLow ← IO.monoMsNow
      let fp := prog.toField PrimSpec.GF
      match htcP : typecheckWithoutTables fp with
      | .error e =>
        IO.eprintln s!"[elab-mut-compile] typecheckWithoutTables ERROR: {repr e}"
        return 1
      | .ok () =>
        let entries := (List.range fir.exports.length).map entryName
        for eName in entries do
          match Aiur.Mutable.checkEntry fp eName with
          | .error e =>
            IO.eprintln s!"[elab-mut-compile] plain checkEntry({eName}) ERROR: {repr e}"
            return 1
          | .ok () => pure ()
        let tTc ← IO.monoMsNow
        -- P1-3 FAIL CLOSED: plain mode ALSO enforces compileCircuitChecked + checkMutSystemOpt!
        let sys ← match Examples.compileCircuitChecked fp with
          | .error e =>
            IO.eprintln s!"[elab-mut-compile] plain compileCircuitChecked ERROR: {repr e}"
            return 1
          | .ok s => pure s
        let optCert := mkIdMutOptCert sys
        let (optOk, badChips) ← verifyMutSystemOptParallel sys optCert 8
        if !optOk then
          IO.eprintln s!"[elab-mut-compile] FAIL-CLOSED ERROR: plain checkMutSystemOpt failed on {badChips.length}/{sys.chips.length} chips (first 10: {badChips.take 10})!"
          return 1
        let tOpt ← IO.monoMsNow
        IO.println s!"[elab-mut-compile] plain compileFirToMutable + checkMutSystemOpt OK in {tLow - tFront} ms (tc={tTc - tLow} ms, opt={tOpt - tTc} ms, chips={sys.chips.length}): mutFns={prog.functions.length}, noMemo={prog.noMemoize}, entries={entries}"
        if let some outP := o.outPath then
          match compileBytecodeChecked fp
              (Examples.compileFirToMutable_typecheck_of_withoutTables hcompP htcP)
              entries with
          | .error e =>
            IO.eprintln s!"[elab-mut-compile] plain compileBytecodeChecked ERROR: {e}"
            return 1
          | .ok bc =>
            match encodeProgramBytes bc Aiur.Library.U32.Goldilocks.modulus ZMod.val none with
            | .error e =>
              IO.eprintln s!"[elab-mut-compile] encodeProgramBytes ERROR: {e}"
              return 1
            | .ok pkgBytes =>
              IO.FS.writeBinFile outP pkgBytes
              let tEnd ← IO.monoMsNow
              IO.println s!"[elab-mut-compile] wrote {outP} ({pkgBytes.size} B, v{mutBytecodeVersion bc}, bcFns={bc.functions.length}) in {tEnd - tOpt} ms (total {tEnd - t0} ms)"
        return 0
  else
    match hcomp : compileFirToMutableWithWitness fir with
    | .error e =>
      IO.eprintln s!"[elab-mut-compile] compileFirToMutableWithWitness ERROR: {e}"
      return 1
    | .ok (_, prog, progW) =>
      -- P1-5 FAIL CLOSED: verify base program contains zero witness hint channels / helpers!
      if !checkBaseNoWitnessHints prog then
        IO.eprintln "[elab-mut-compile] FAIL-CLOSED ERROR: base compiled program references witness hint channels or helpers!"
        return 1
      let tLow ← IO.monoMsNow
      let fpBase := prog.toField PrimSpec.GF
      match typecheckWithoutTables fpBase with
      | .error e =>
        IO.eprintln s!"[elab-mut-compile] base prog typecheckWithoutTables ERROR: {repr e}"
        return 1
      | .ok () =>
        let fpW := progW.toField PrimSpec.GF
        match htcW : typecheckWithoutTables fpW with
        | .error e =>
          IO.eprintln s!"[elab-mut-compile] progW typecheckWithoutTables ERROR: {repr e}"
          return 1
        | .ok () =>
          let entries := (List.range fir.exports.length).map witnessEntryName
          for eName in entries do
            match Aiur.Mutable.checkEntry fpW eName with
            | .error e =>
              IO.eprintln s!"[elab-mut-compile] checkEntry({eName}) ERROR: {repr e}"
              return 1
            | .ok () => pure ()
          let tTc ← IO.monoMsNow
          IO.println s!"[elab-mut-compile] compileFirToMutableWithWitness + tc OK in {tLow - tFront} ms (tc={tTc - tLow} ms): baseFns={prog.functions.length}, witFns={progW.functions.length}, noMemo={progW.noMemoize}, entries={entries}"
          (← IO.getStdout).flush
          -- P1-2 FAIL CLOSED: compile to certified MutSystem via compileCircuitChecked
          -- (provably equal to Aiur.Mutable.Circuit.compile by compileCircuitChecked_ok_eq)
          -- and validate checkMutSystemOpt!
          let sys ← match Examples.compileCircuitChecked fpW with
            | .error e =>
              IO.eprintln s!"[elab-mut-compile] compileCircuitChecked ERROR: {repr e}"
              return 1
            | .ok s => pure s
          let tCirc ← IO.monoMsNow
          IO.println s!"[elab-mut-compile] compileCircuitChecked OK in {tCirc - tTc} ms: chips={sys.chips.length}"
          (← IO.getStdout).flush
          let optCert := mkIdMutOptCert sys
          let tCert ← IO.monoMsNow
          let maxPfLen := optCert.chipCerts.foldl (fun m cc =>
            cc.origEventGuardProofs.foldl (fun m2 pf => max m2 pf.length) m) 0
          let totGuards := optCert.chipCerts.foldl (fun s cc => s + cc.origEventGuardProofs.length) 0
          let mut emptyGuardChips : List (String × Nat) := []
          for (c, cc) in sys.chips.zip optCert.chipCerts do
            let nEmpty : Nat := cc.origEventGuardProofs.foldl (fun s pf => if pf.isEmpty then s + 1 else s) 0
            if nEmpty > 0 then
              emptyGuardChips := emptyGuardChips ++ [(c.name, nEmpty)]
          IO.println s!"[elab-mut-compile] mkIdMutOptCert OK in {tCert - tCirc} ms (totGuards={totGuards}, maxPfLen={maxPfLen}, emptyGuardChips={emptyGuardChips.length})"
          (← IO.getStdout).flush
          if !emptyGuardChips.isEmpty then
            IO.eprintln s!"[elab-mut-compile] FAIL-CLOSED ERROR: empty guard proofs on {emptyGuardChips.take 10}!"
            return 1
          let (optOk, badChips) ← verifyMutSystemOptParallel sys optCert 8
          if !optOk then
            IO.eprintln s!"[elab-mut-compile] FAIL-CLOSED ERROR: checkMutSystemOpt failed on {badChips.length}/{sys.chips.length} chips (first 10: {badChips.take 10})!"
            return 1
          let tOpt ← IO.monoMsNow
          IO.println s!"[elab-mut-compile] checkMutSystemOpt OK (8-way parallel, certified by checkMutSystemOpt_self_of_chips) in {tOpt - tCert} ms (chips={sys.chips.length})"
          (← IO.getStdout).flush
          let mut provLines : List String := [
            s!"# root {String.intercalate "," o.roots}",
            s!"# ixe_bytes {bytes.size}",
            s!"# ixe_b2m16 {ixeHex}",
            s!"# check_mut_system_opt pass chips={sys.chips.length}"
          ]
          if let some outP := o.outPath then
            match compileBytecodeChecked fpW
                (compileFirToMutableWithWitness_typecheck_of_withoutTables hcomp htcW)
                entries with
            | .error e =>
              IO.eprintln s!"[elab-mut-compile] compileBytecodeChecked ERROR: {e}"
              return 1
            | .ok bc =>
              match encodeProgramBytes bc Aiur.Library.U32.Goldilocks.modulus ZMod.val none with
              | .error e =>
                IO.eprintln s!"[elab-mut-compile] encodeProgramBytes ERROR: {e}"
                return 1
              | .ok pkgBytes =>
                let ixaHex := byteArrayToHex (AddressV1.b2m16Pure pkgBytes).hash
                IO.FS.writeBinFile outP pkgBytes
                let tEnd ← IO.monoMsNow
                IO.println s!"[elab-mut-compile] wrote {outP} ({pkgBytes.size} B, b2m16={ixaHex}, v{mutBytecodeVersion bc}, bcFns={bc.functions.length}) in {tEnd - tOpt} ms (total {tEnd - t0} ms)"
                provLines := provLines ++ [
                  s!"# ixa_bytes {pkgBytes.size}",
                  s!"# ixa_b2m16 {ixaHex}"
                ]
          if let some dir := o.dumpFixtures then
            let rc ← dumpAndVerifyFixtures dir provLines
            if rc != 0 then return rc
          return 0

end IxCCAiur.Mutable.Elab.Compile

def main (argv : List String) : IO UInt32 := do
  match IxCCAiur.Mutable.Elab.Compile.parseArgs argv {} with
  | .error e =>
    IO.eprintln e
    return 2
  | .ok o => IxCCAiur.Mutable.Elab.Compile.run o
