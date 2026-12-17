import IxCCAiur.BigNatGlMulProof
import IxCCAiur.Compression.Refine.SysDes.Lib

/-! # Canonical eight-byte conversion in the native Goldilocks library

The reference world supplies the actual byte-range lookups, recomposition and strict
modulus test. Complete field representatives can use all eight bytes.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.NativeGlBytesProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Ix.Cert.MultiStarkRefinement (glValModel glLtPModel leBytes8Nat gl_to_bytes_spec
  glValModel_eq_natCast glLtPModel_eq_one_iff)
open BigNatGlMul (byteWord)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (byteV)
open MultiStarkSource.Transfer
open CompressionIntrinsicsProof (GLF)

/-- Eight byte-checked coordinates with a unique natural representative strictly below the prime. -/
def CanonicalWord (v : GLF) (out : SourceValue GLF) : Prop :=
  ∃ bs : Fin 8 → UInt8, out = byteWord bs ∧ leBytes8Nat bs = v.val ∧ glLtPModel bs = 1 ∧ glValModel bs = v

theorem reference_toBytes {v : GLF} {out : SourceValue GLF} {h h' : Heap GLF} {cs : List (Call GLF)}
    (ev : ObsFn W "Goldilocks::gl_to_bytes" [.field v] h out h' cs) :
    CanonicalWord v out ∧ h' = h := by
  obtain ⟨k, m1, _, v0, v1, c0, c1, m2, _, v2, v3, c2, c3, m3, _, v4, v5, c4, c5, m4, _, v6, v7,
    c6, c7, vw, m5, _, vu, m6, _, _, p0, p1, f01, p2, p3, f23, p4, p5, f45, p6, p7, f67, egv, hvw,
    elt, hvu, hr, hh, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«Goldilocks::gl_to_bytes».obs ev
  obtain ⟨a0, a1, _, _, he01, rfl⟩ := Refine.SysDes.fromFields_obs f01
  obtain ⟨a2, a3, _, _, he23, rfl⟩ := Refine.SysDes.fromFields_obs f23
  obtain ⟨a4, a5, _, _, he45, rfl⟩ := Refine.SysDes.fromFields_obs f45
  obtain ⟨a6, a7, _, _, he67, rfl⟩ := Refine.SysDes.fromFields_obs f67
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he01 he23 he45 he67
  obtain ⟨rfl, rfl⟩ := he01
  obtain ⟨rfl, rfl⟩ := he23
  obtain ⟨rfl, rfl⟩ := he45
  obtain ⟨rfl, rfl⟩ := he67
  obtain ⟨hv, rfl⟩ := Refine.SysDes.glVal_bytes egv
  obtain ⟨hlt, rfl⟩ := Refine.SysDes.glLtP_one elt hvu
  subst hr hh
  rw [hvw] at hv
  let bs : Fin 8 → UInt8 := ![a0, a1, a2, a3, a4, a5, a6, a7]
  have pack : leBytes8Nat bs = Refine.SysDes.le8 a0 a1 a2 a3 a4 a5 a6 a7 := rfl
  have bound : glLtPModel bs = 1 := (glLtPModel_eq_one_iff bs).mpr (pack ▸ hlt)
  have value : glValModel bs = v := by
    rw [glValModel_eq_natCast, pack]
    exact (Value.field.inj hv).symm
  exact ⟨⟨bs, rfl, (gl_to_bytes_spec value bound).1, bound, value⟩, rfl⟩

def byteNames : List String :=
  multistark_closure% "Goldilocks::gl_to_bytes" ++ multistark_closure% "Goldilocks::gl_from_bytes" ++
    multistark_closure% "UInt64::to_bytes" ++ multistark_closure% "UInt64::from_bytes"

theorem reference_fromBytes (bs : Fin 8 → UInt8) {out : SourceValue GLF}
    {h h' : Heap GLF} {cs : List (Call GLF)}
    (ev : ObsFn W "Goldilocks::gl_from_bytes" [byteWord bs] h out h' cs) :
    glLtPModel bs = 1 ∧ out = .field (glValModel bs) ∧ h' = h := by
  obtain ⟨_, _, _, _, lt, one, val, _⟩ := MultiStarkSource.Aggregate.Obs.«Goldilocks::gl_from_bytes».obs ev
  obtain ⟨bound, rfl⟩ := Refine.SysDes.glLtP_one (b0 := bs 0) (b1 := bs 1) (b2 := bs 2) (b3 := bs 3)
    (b4 := bs 4) (b5 := bs 5) (b6 := bs 6) (b7 := bs 7) lt one
  obtain ⟨value, rfl⟩ := Refine.SysDes.glVal_bytes (b0 := bs 0) (b1 := bs 1) (b2 := bs 2) (b3 := bs 3)
    (b4 := bs 4) (b5 := bs 5) (b6 := bs 6) (b7 := bs 7) val
  refine ⟨(glLtPModel_eq_one_iff bs).2 bound, ?_, rfl⟩
  rw [glValModel_eq_natCast]
  exact value

theorem toBytes_of_agreement {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    {v : GLF} {out : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn world "Goldilocks::gl_to_bytes" [.field v] h out h') : CanonicalWord v out ∧ h' = h := by
  have rend := EvalFn.transfer agree ev (by decide +kernel)
  obtain ⟨_, obs⟩ := rend.observe
  exact reference_toBytes obs

theorem fromBytes_of_agreement {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    (bs : Fin 8 → UInt8) {out : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn world "Goldilocks::gl_from_bytes" [byteWord bs] h out h') :
    glLtPModel bs = 1 ∧ out = .field (glValModel bs) ∧ h' = h := by
  have rend := EvalFn.transfer agree ev (by decide +kernel)
  obtain ⟨_, obs⟩ := rend.observe
  exact reference_fromBytes bs obs

theorem canonical_of_guard {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    (bs : Fin 8 → UInt8) {h h' : Heap GLF}
    (ev : EvalFn world "Goldilocks::gl_lt_p" [byteWord bs] h (.field 1) h') :
    leBytes8Nat bs < StarkWire.glPrime ∧ h' = h := by
  obtain ⟨_, obs⟩ := (EvalFn.transfer agree ev (by decide +kernel)).observe
  exact Refine.SysDes.glLtP_one (b0 := bs 0) (b1 := bs 1) (b2 := bs 2) (b3 := bs 3)
    (b4 := bs 4) (b5 := bs 5) (b6 := bs 6) (b7 := bs 7) obs rfl

theorem out_of_range_excludes_fast {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    (bs : Fin 8 → UInt8) (outside : StarkWire.glPrime ≤ leBytes8Nat bs) {h h' : Heap GLF} :
    ¬EvalFn world "Goldilocks::gl_lt_p" [byteWord bs] h (.field 1) h' :=
  fun ev => (Nat.not_lt_of_ge outside) (canonical_of_guard agree bs ev).1

/-- `sourceAgree` checks every reachable helper body and its calls. The shared table
condition also fixes the semantics of lookups reached by those bodies. -/
theorem agreement_of_checks {s : Source GLF} {fuel : Nat}
    (functions : sourceAgree s MultiStarkSource.Aggregate.source byteNames fuel = true)
    (tables : s.tables = MultiStarkSource.Aggregate.source.tables) : Agree s.world W (· ∈ byteNames) :=
  agree_of_sourceAgree functions tables

private abbrev TableData := String × Aiur.Ty × List (Aiur.Constant GLF)

private def tableData (t : Aiur.Table GLF) : TableData := (t.name, t.rowType, t.rows)
private def restoreTable (data : TableData) : Aiur.Table GLF := ⟨data.1, data.2.1, data.2.2⟩

private theorem restoreTables (ts : List (Aiur.Table GLF)) : (ts.map tableData).map restoreTable = ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    change restoreTable (tableData t) :: (rest.map tableData).map restoreTable = t :: rest
    rw [ih]
    cases t
    rfl

/-- Compare the static programs produced by `Generic.prepare`, including every lookup
row. Such programs contain no executable functions. -/
def sameStaticTables (a b : Aiur.Program GLF) : Bool :=
  a.functions.isEmpty && b.functions.isEmpty && decide (a.enums = b.enums) && decide (a.maps = b.maps) &&
    decide (a.tables.map tableData = b.tables.map tableData)

theorem tables_of_check {a b : Aiur.Program GLF} (h : sameStaticTables a b = true) : a = b := by
  simp [sameStaticTables, and_assoc] at h
  obtain ⟨fa, fb, enums, maps, rows⟩ := h
  have exactRows := congrArg (List.map restoreTable) rows
  rw [restoreTables, restoreTables] at exactRows
  cases a
  cases b
  simp_all

private theorem tableData_injective {t₁ t₂ : Aiur.Table GLF} (h : tableData t₁ = tableData t₂) :
    t₁ = t₂ := by
  cases t₁
  cases t₂
  simp only [tableData, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

private theorem optTableData_eq {ot₁ ot₂ : Option (Aiur.Table GLF)}
    (h : ot₁.map tableData = ot₂.map tableData) : ot₁ = ot₂ := by
  cases ot₁ <;> cases ot₂ <;> simp only [Option.map_none, Option.map_some, Option.some.injEq,
    reduceCtorEq] at h
  · rfl
  · exact congrArg some (tableData_injective h)

/-- Compare only the enums, maps, and referenced input/output tables named in `names`, allowing
additional static tables (such as `FixedIxvmKey::*`) in `a` or `b`. -/
def tablesAgreeOn (a b : Aiur.Program GLF) (names : List String) : Bool :=
  decide (a.enums = b.enums) &&
  names.all fun name =>
    match a.findMap? name, b.findMap? name with
    | none, none => true
    | some m1, some m2 =>
      decide (m1 = m2) &&
      decide ((a.findTable? m1.input).map tableData = (b.findTable? m2.input).map tableData) &&
      decide ((a.findTable? m1.output).map tableData = (b.findTable? m2.output).map tableData)
    | _, _ => false

theorem lookupMap_eq_of_tablesAgreeOn {a b : Aiur.Program GLF} {names : List String}
    (h : tablesAgreeOn a b names = true) {name : String} (hn : name ∈ names)
    (args : List (SourceValue GLF)) :
    Aiur.lookupMap a name args = Aiur.lookupMap b name args := by
  simp only [tablesAgreeOn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨henums, hall⟩ := h
  have hnm := hall name hn
  unfold Aiur.lookupMap Aiur.Program.mapRows
  cases hm1 : a.findMap? name with
  | none =>
    cases hm2 : b.findMap? name with
    | none => rfl
    | some m2 => simp [hm1, hm2] at hnm
  | some m1 =>
    cases hm2 : b.findMap? name with
    | none => simp [hm1, hm2] at hnm
    | some m2 =>
      simp only [hm1, hm2, Bool.and_eq_true, decide_eq_true_eq] at hnm
      obtain ⟨⟨rfl, hin⟩, hout⟩ := hnm
      have hin' : a.findTable? m1.input = b.findTable? m1.input := optTableData_eq hin
      have hout' : a.findTable? m1.output = b.findTable? m1.output := optTableData_eq hout
      simp only [henums, hin', hout']

theorem agree_of_sourceAgree_tables {s₁ s₂ : Source GLF} {S : List String} {fuel : Nat}
    (hc : sourceAgree s₁ s₂ S fuel = true)
    (ht : tablesAgreeOn s₁.tables s₂.tables S = true) :
    Agree s₁.world s₂.world (· ∈ S) where
  prepare name hn args := by
    have h := List.all_eq_true.mp hc name hn
    simp only [Source.world, sourceWorld]
    cases h₁ : s₁.program.sourceFunction? name with
    | none =>
      cases h₂ : s₂.program.sourceFunction? name with
      | none => rw [lookupMap_eq_of_tablesAgreeOn ht hn args]
      | some g => simp [h₁, h₂] at h
    | some f =>
      cases h₂ : s₂.program.sourceFunction? name with
      | none => simp [h₁, h₂] at h
      | some g =>
        simp only [h₁, h₂, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨htypes, hparams⟩, hbody⟩, hfree⟩, -⟩ := h
        have hfg : f = g := by
          cases f; cases g
          simp only at htypes hparams hbody
          subst htypes hparams hbody
          rfl
        subst hfg
        exact prepare_enums _ _ f hfree args
  closed name hn args types locals expr hprep := by
    have h := List.all_eq_true.mp hc name hn
    cases h₁ : s₁.program.sourceFunction? name with
    | some f =>
      obtain ⟨rfl, -, rfl⟩ := Source.world_prepare_of_sourceFunction h₁ hprep
      cases h₂ : s₂.program.sourceFunction? name with
      | none => simp [h₁, h₂] at h
      | some g =>
        simp only [h₁, h₂, Bool.and_eq_true] at h
        exact chk_sound (fun T hT c => typed_agree T hT c) (source_constDepth s₁)
          (source_constDepth s₂) fuel _ _ h.2
    | none =>
      simp only [Source.world, sourceWorld, h₁] at hprep
      cases hl : Aiur.lookupMap s₁.tables name args with
      | error e => simp [hl, bind, Except.bind] at hprep
      | ok row =>
        simp [hl, bind, Except.bind, pure, Except.pure] at hprep
        obtain ⟨rfl, rfl, rfl⟩ := hprep
        exact closed_constantExpr row

def checkAgreement (s : Source GLF) (fuel : Nat := 2) : Bool :=
  sourceAgree s MultiStarkSource.Aggregate.source byteNames fuel &&
    tablesAgreeOn s.tables MultiStarkSource.Aggregate.source.tables byteNames

theorem agreement_of_check {s : Source GLF} {fuel : Nat} (h : checkAgreement s fuel = true) :
    Agree s.world W (· ∈ byteNames) := by
  simp only [checkAgreement, Bool.and_eq_true] at h
  exact agree_of_sourceAgree_tables h.1 h.2

theorem wordFromBytes {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    {bs out : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn world "UInt64::from_bytes" [bs] h out h') : out = bs ∧ h' = h := by
  obtain ⟨_, obs⟩ := (EvalFn.transfer agree ev (by decide +kernel)).observe
  obtain ⟨rfl, rfl, _⟩ := MultiStarkSource.Aggregate.Obs.«UInt64::from_bytes».obs obs
  exact ⟨rfl, rfl⟩

theorem wordToBytes {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    {word out : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn world "UInt64::to_bytes" [word] h out h') : out = word ∧ h' = h := by
  obtain ⟨_, obs⟩ := (EvalFn.transfer agree ev (by decide +kernel)).observe
  obtain ⟨rfl, rfl, _⟩ := MultiStarkSource.Aggregate.Obs.«UInt64::to_bytes».obs obs
  exact ⟨rfl, rfl⟩

/-- The canonical branch's actual conversion calls and native `.binary .mul` jointly
return a canonical limb representation of the Lean operation for full-width inputs. -/
theorem canonical_branch {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    (kernel : KernelPrimSpec.KernelPrimContracts world) (x y : Fin 8 → UInt8)
    {locals : Environment GLF Nat} {a b product bytes word out : SourceValue GLF}
    {h ha hb hm hbytes hw h' : Heap GLF}
    (convA : EvalFn world "Goldilocks::gl_from_bytes" [byteWord x] h a ha)
    (convB : EvalFn world "Goldilocks::gl_from_bytes" [byteWord y] ha b hb)
    (lookA : locals.find? (·.1 == "a") = some ("a", a))
    (lookB : locals.find? (·.1 == "b") = some ("b", b))
    (mul : EvalExpr world [] locals (.binary .mul (.var "a") (.var "b")) hb product hm)
    (toBytes : EvalFn world "Goldilocks::gl_to_bytes" [product] hm bytes hbytes)
    (toWord : EvalFn world "UInt64::from_bytes" [bytes] hbytes word hw)
    (toLimbs : EvalFn world "KernelPrim::klimbs_of_u64" [word] hw out h') :
    Heap.Extends h h' ∧ leBytes8Nat x < StarkWire.glPrime ∧ leBytes8Nat y < StarkWire.glPrime ∧
      KernelPrimSpec.RepLimbsC h' (StarkWire.glMul (leBytes8Nat x) (leBytes8Nat y)) out := by
  obtain ⟨cx, rfl, rfl⟩ := fromBytes_of_agreement agree x convA
  obtain ⟨cy, rfl, rfl⟩ := fromBytes_of_agreement agree y convB
  obtain ⟨_, _, _, left, right, productEq⟩ := Gadgets.evalExpr_binary_inv mul
  obtain ⟨foundA, rfl⟩ := Gadgets.evalExpr_var_inv left
  obtain ⟨foundB, rfl⟩ := Gadgets.evalExpr_var_inv right
  rw [lookA] at foundA
  rw [lookB] at foundB
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at foundA foundB
  subst foundA foundB
  simp only [evalBinOp, Except.ok.injEq] at productEq
  subst product
  obtain ⟨⟨z, rfl, _, cz, rz⟩, rfl⟩ := toBytes_of_agreement agree toBytes
  obtain ⟨rfl, rfl⟩ := wordFromBytes agree toWord
  exact BigNatGlMul.nativeProduct_checkedBytes kernel x y z cx cy cz rz toLimbs

/-- info: 'IxCC.AiurBackend.NativeGlBytesProof.canonical_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonical_branch
/-- info: 'IxCC.AiurBackend.NativeGlBytesProof.out_of_range_excludes_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms out_of_range_excludes_fast

end IxCC.AiurBackend.NativeGlBytesProof
