import Ix.Cert.ProgramBridge.OuterLinkKey
import Ix.Cert.ProgramBridge.OuterZkKey

set_option autoImplicit false

/-! # The outer link of the hiding outer key

The hiding outer lowering (`OuterZkKey`) differs from the transparent one in the lookup group
sizes of its circuits (the fixed tables start at group size `1`, every circuit is retuned for the
hiding quotient degree, which may also permute a circuit's `lookups` list to keep quotient degrees
within the hiding bound), so in the stage-2 layout, the constraint degrees and the quotient
degrees. The semantic link of a key to the lowering (`KeyGraphSem`, `FixedTableSem`) reads none of
these: it reads the constraint graphs' nodes and zeros, the lookups up to permutation, the
fixed-trace positions and shapes of the system, and the fixed traces. `zkSysAgreeB sT sZ` decides
that the hiding system `sZ` agrees with the transparent system `sT` on exactly those: same circuit
count, same fixed-trace positions, and circuit by circuit the same constraint-graph nodes and
zeros, a permutation of the lookup list, and the same fixed-trace shape.

`outerZkLink_formalKey_of_checks`: from the transparent outer link's runnable checks, the hiding
key's computation and `outerZkLinkChecksB` (`zkSysAgreeB`, the bounds of the hiding system, and
equal least heights of the two profiles, so equal padded fixed tables), the hiding key's system
`sZ` and the padded fixed traces `T` of the program under it satisfy `OuterLink`.
-/

namespace Cryptix.CertiFRI.Stark

deriving instance DecidableEq for Node
deriving instance DecidableEq for Lookup
deriving instance DecidableEq for Graph

end Cryptix.CertiFRI.Stark

namespace Ix.Cert.ProgramBridge

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Stark (System)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey
open Ix.Cert.IxVMBridge (callableIndexFast)

/-- Remove the first occurrence of `x` from `ys`, returning `some` of the remainder or `none`. -/
def eraseFirst? {α : Type} [DecidableEq α] (x : α) : List α → Option (List α)
  | [] => none
  | y :: ys =>
    if x = y then some ys
    else (eraseFirst? x ys).map (y :: ·)

theorem eraseFirst?_perm {α : Type} [DecidableEq α] {x : α} {ys zs : List α}
    (h : eraseFirst? x ys = some zs) : ys.Perm (x :: zs) := by
  induction ys generalizing zs with
  | nil => simp [eraseFirst?] at h
  | cons y ys ih =>
    simp only [eraseFirst?] at h
    split at h
    · subst_vars
      injection h with h
      subst h
      exact List.Perm.refl _
    · cases h' : eraseFirst? x ys with
      | none => simp [h'] at h
      | some rs =>
        simp [h'] at h
        subst h
        exact (List.Perm.cons y (ih h')).trans (List.Perm.swap x y rs)

/-- Computable permutation check between two lists with decidable equality. -/
def listPermB {α : Type} [DecidableEq α] : List α → List α → Bool
  | [], ys => ys.isEmpty
  | x :: xs, ys =>
    match eraseFirst? x ys with
    | none => false
    | some ys' => listPermB xs ys'

theorem listPermB_sound {α : Type} [DecidableEq α] {xs ys : List α}
    (h : listPermB xs ys = true) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons _ _ => simp [listPermB] at h
  | cons x xs ih =>
    simp only [listPermB] at h
    cases h' : eraseFirst? x ys with
    | none => simp [h'] at h
    | some ys' =>
      simp [h'] at h
      exact (List.Perm.cons x (ih h)).trans (eraseFirst?_perm h').symm

/-- **The hiding system agrees with the transparent one** on everything the semantic link reads:
the circuit count, the fixed-trace positions, and per circuit the constraint-graph nodes and zeros,
lookup list up to permutation, and fixed-trace width and height. -/
def zkSysAgreeB (sT sZ : System Goldilocks Digest) : Bool :=
  sT.circuits.size == sZ.circuits.size &&
    decide (sT.preprocessedIndices = sZ.preprocessedIndices) &&
    (List.range sT.circuits.size).all fun ci =>
      let cT := sT.circuits.getD ci default
      let cZ := sZ.circuits.getD ci default
      decide (cT.graph.nodes = cZ.graph.nodes) &&
        decide (cT.graph.zeros = cZ.graph.zeros) &&
        (decide (cT.graph.lookups = cZ.graph.lookups) ||
          listPermB cT.graph.lookups.toList cZ.graph.lookups.toList) &&
        cT.preprocessedWidth == cZ.preprocessedWidth &&
        cT.preprocessedHeight == cZ.preprocessedHeight

theorem zkSysAgreeB_spec {sT sZ : System Goldilocks Digest} (h : zkSysAgreeB sT sZ = true) :
    sT.circuits.size = sZ.circuits.size ∧ sT.preprocessedIndices = sZ.preprocessedIndices ∧
      ∀ ci,
        (sT.circuits.getD ci default).graph.nodes = (sZ.circuits.getD ci default).graph.nodes ∧
        (sT.circuits.getD ci default).graph.zeros = (sZ.circuits.getD ci default).graph.zeros ∧
        (sT.circuits.getD ci default).graph.lookups.toList.Perm
          (sZ.circuits.getD ci default).graph.lookups.toList ∧
        (sT.circuits.getD ci default).preprocessedWidth =
          (sZ.circuits.getD ci default).preprocessedWidth ∧
        (sT.circuits.getD ci default).preprocessedHeight =
          (sZ.circuits.getD ci default).preprocessedHeight := by
  simp only [zkSysAgreeB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hsize, hidx⟩, hall⟩ := h
  refine ⟨hsize, hidx, fun ci => ?_⟩
  by_cases hci : ci < sT.circuits.size
  · obtain ⟨⟨⟨⟨hn, hz⟩, hl⟩, hw⟩, hh⟩ := hall ci hci
    refine ⟨hn, hz, ?_, hw, hh⟩
    rcases hl with heq | hperm
    · rw [heq]
    · exact listPermB_sound hperm
  · have hT : sT.circuits.getD ci default = default := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    have hZ : sZ.circuits.getD ci default = default := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    rw [hT, hZ]
    exact ⟨rfl, rfl, List.Perm.refl _, rfl, rfl⟩

theorem keyGraphSem_of_zkSysAgree {sT sZ : System Goldilocks Digest}
    {lowered : List (CompiledCircuit Fp)} (h : zkSysAgreeB sT sZ = true)
    (hs : Ix.Cert.IxVMBridge.KeyGraphSem sT lowered) :
    Ix.Cert.IxVMBridge.KeyGraphSem sZ lowered := by
  obtain ⟨hsize, -, hall⟩ := zkSysAgreeB_spec h
  unfold Ix.Cert.IxVMBridge.KeyGraphSem Ix.Cert.IxVMBridge.keyNodeVal at hs ⊢
  obtain ⟨hlen, hsem⟩ := hs
  refine ⟨hsize.symm.trans hlen, fun ci hci R _ φ v => ?_⟩
  obtain ⟨hn, hz, hl, -, -⟩ := hall ci
  obtain ⟨hzero, hlook⟩ := hsem ci hci φ v
  refine ⟨?_, ?_⟩
  · intro hzZ
    apply hzero
    intro z hmem
    rw [hn]
    exact hzZ z (hz ▸ hmem)
  · rw [← hn]
    exact (List.Perm.map _ hl.symm).trans hlook

theorem fixedTrace_zkSysAgree {sT sZ : System Goldilocks Digest} (h : zkSysAgreeB sT sZ = true)
    (tables : Array Ix.Cert.MultiStark.FixedTables.Table) :
    Ix.Cert.MultiStark.FixedTables.fixedTrace sZ tables =
      Ix.Cert.MultiStark.FixedTables.fixedTrace sT tables := by
  obtain ⟨hsize, hidx, -⟩ := zkSysAgreeB_spec h
  unfold Ix.Cert.MultiStark.FixedTables.fixedTrace
  rw [hsize, hidx]

theorem fixedTableSem_of_zkSysAgree {sT sZ : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks} {source : Aiur.Circuit.System Fp}
    {callableId : String → Nat} {nFn : ℕ} {tbls : List (CircuitInput Fp)}
    (h : zkSysAgreeB sT sZ = true) (hs : FixedTableSem sT T source callableId nFn tbls) :
    FixedTableSem sZ T source callableId nFn tbls := by
  obtain ⟨-, hidx, hall⟩ := zkSysAgreeB_spec h
  intro i hi hpos
  obtain ⟨hsome, hh, H⟩ := hs i hi hpos
  have hfr : fixedRowFp sZ T (nFn + i) = fixedRowFp sT T (nFn + i) := by
    funext r j
    simp only [fixedRowFp, (hall (nFn + i)).2.2.2.1]
  refine ⟨hidx ▸ hsome, (hall (nFn + i)).2.2.2.2 ▸ hh, fun tr htr hprep => ?_⟩
  refine H tr ((hall (nFn + i)).2.2.2.2 ▸ htr) fun r hr => ?_
  rw [hprep r hr, hfr]

/-- **The runnable checks of the hiding outer link**, beyond the transparent outer link's: the
hiding system agrees with the transparent one (`zkSysAgreeB`), its largest log trace height is at
most the transparent one's (so the transparent bounds hold of it), and both profiles pad the fixed
tables to the same least height. -/
def outerZkLinkChecksB (fri : FriParams) (keyT : Key) (keyZ : ZkKey) : Bool :=
  match keyT.toSystem, keyZ.toSystem with
  | some sT, some sZ =>
    zkSysAgreeB sT sZ && decide (sZ.maxLogDegree ≤ sT.maxLogDegree) &&
      outerMinLogHeightZk fri == outerMinLogHeight fri
  | _, _ => false

theorem outerZkLinkChecksB_spec {fri : FriParams} {keyT : Key} {keyZ : ZkKey}
    {sT sZ : System Goldilocks Digest} (h : outerZkLinkChecksB fri keyT keyZ = true)
    (hT : keyT.toSystem = some sT) (hZ : keyZ.toSystem = some sZ) :
    zkSysAgreeB sT sZ = true ∧ sZ.maxLogDegree ≤ sT.maxLogDegree ∧
      outerMinLogHeightZk fri = outerMinLogHeight fri := by
  unfold outerZkLinkChecksB at h
  rw [hT, hZ] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem sysLookups_zkSysAgree {sT sZ : System Goldilocks Digest} (h : zkSysAgreeB sT sZ = true) :
    sysLookups sZ = sysLookups sT := by
  obtain ⟨hsize, -, hall⟩ := zkSysAgreeB_spec h
  unfold sysLookups
  rw [← hsize]
  congr 1
  exact List.map_congr_left fun ci _ => by
    have hl := (hall ci).2.2.1.length_eq
    simpa [Array.length_toList] using hl.symm

/-- **An outer link moves to an agreeing system with no taller traces** and the same fixed
traces. -/
def OuterLink.toAgree {src : Aiur.Generic.Source Fp} {entry : String} {key key' : Key}
    {sT sZ : System Goldilocks Digest} {T : FixedKeygen.FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : OuterLink src entry key sT T idx argsOf wordsOf) (hagree : zkSysAgreeB sT sZ = true)
    (hmax : sZ.maxLogDegree ≤ sT.maxLogDegree) :
    OuterLink src entry key' sZ T idx argsOf wordsOf :=
  have hsize := (zkSysAgreeB_spec hagree).1
  have hpow : 2 ^ sZ.maxLogDegree ≤ 2 ^ sT.maxLogDegree := Nat.pow_le_pow_right (by norm_num) hmax
  { L with
    sem := keyGraphSem_of_zkSysAgree hagree L.sem
    fixedSem := by
      have h1 : FixedTableSem sT T (Depth.system L.cert.cfg L.cert.prepared.system) L.callableId
          (lowerPlanFunctionsOrdered L.callableId L.cert.plan).length
          (lowerFixedTables (F := Fp) L.fixedMaps L.logBlowup) := by
        have := L.fixedSem
        unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp at this
        unfold FixedTableSem fixedRowFp
        exact this
      have h2 := fixedTableSem_of_zkSysAgree hagree h1
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold FixedTableSem fixedRowFp at h2
      exact h2
    rowsBound := by
      rw [← hsize]
      exact (Nat.mul_le_mul_left _ hpow).trans L.rowsBound
    romBound := (Nat.mul_le_mul_left _ hpow).trans L.romBound
    lookupBound := by
      rw [sysLookups_zkSysAgree hagree]
      have := Nat.mul_le_mul_left (sysLookups sT) hpow
      have := L.lookupBound
      omega
    twoMax := hmax.trans L.twoMax }

/-- **The outer link of the hiding outer key, from runnable checks** (see the module docstring):
for the transparent outer key `keyT` and the hiding outer key `keyZ` of the same certificate at the
same profile, with systems `sT` and `sZ`, the hiding key's system and the padded fixed traces of the
program under it satisfy `OuterLink`. -/
theorem outerZkLink_formalKey_of_checks {src : Aiur.Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {widths : List ℕ}
    {id : String → Except String Nat} {cert : CompiledCertOf src entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : ℕ} {fri : FriParams} {keyT : Key}
    {keyZ : ZkKey} {sT sZ : System Goldilocks Digest}
    (hb : buildExportedOf src entry groups = .ok ⟨id, cert⟩)
    (hex : src.exportExecution [entry] = .ok ex)
    (hkT : outerKeyOfCertOf fri cert ex entryIdx = .ok keyT) (hsT : keyT.toSystem = some sT)
    (hlink : outerLinkChecksB fri (certBytecodeOf cert ex)
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan keyT = true)
    (hchk : rootChecksOfB cert widths (callableIndexFast (certBytecodeOf cert ex)) entryIdx =
      true)
    (hsZ : keyZ.toSystem = some sZ) (hzk : outerZkLinkChecksB fri keyT keyZ = true) :
    Nonempty (OuterLink src entry keyZ.key sZ
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sZ
        ((fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
          (2 ^ outerMinLogHeightZk fri)))
      entryIdx (tupleArgs (widths := widths)) (tupleWords (widths := widths))) := by
  obtain ⟨-, ⟨L⟩⟩ := outerLink_formalKey_of_checks hb hex hkT hsT hlink hchk
  obtain ⟨hagree, hmax, hmin⟩ := outerZkLinkChecksB_spec hzk hsT hsZ
  have hT : Ix.Cert.MultiStark.FixedTables.fixedTrace sZ
      ((fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
        (2 ^ outerMinLogHeightZk fri)) =
      Ix.Cert.MultiStark.FixedTables.fixedTrace sT (outerTables fri (certBytecodeOf cert ex)) := by
    rw [fixedTrace_zkSysAgree hagree, hmin]
    rfl
  rw [hT]
  exact ⟨L.toAgree hagree hmax⟩

end Ix.Cert.ProgramBridge
