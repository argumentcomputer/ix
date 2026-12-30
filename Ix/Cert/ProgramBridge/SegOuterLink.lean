import Ix.Cert.ProgramBridge.OuterLink
import Aiur.MultiStarkBridgePolicy

set_option autoImplicit false

/-! # The link between a segmented batch key at an outer FRI profile and one entry of a program

The first hop of the shipped `lean-tiling2-v1` ladder proves `CompressWrap::verify_root` with the
BATCH backend at an outer FRI profile (`Backend::for_batch_on_device_with_fri_and_policy`): the
function circuits of the plan, the fixed tables, and vectorized ROM circuits WITH memory
segmentation (`MEMSEG` boundary messages), under a key with stage-1 pinning, each circuit's lookups
grouped by the FRI-aware policy. `OuterLink` describes the other outer lowering, with unsegmented
ROM circuits and no messages, and does not apply to it.

`SegOuterLink source entry key sys T idx argsOf wordsOf` is `ProgramLink` at an arbitrary blowup
`2 ^ logBlowup` in place of `2 ^ 2`: the key's system `sys` and fixed traces `T` are linked to
`lowerFullSystem` of a certified compilation with SEGMENTED vectorized ROM circuits and to the
lowered fixed tables of the program, and the key's `MEMSEG` widths and ROM row weights to the ROM
widths of the program (`keyRom`, `romLanes`, which Ix's message and row policies are read
against). The root-message facts are those of the batch link (`RootFactsOf`).

The link is stated against the legacy lowering `lowerFullSystem`. The shipped key is computed from
the policy-aware lowering `lowerFullSystemWithPolicy`, whose circuits have the same constraints and
a permutation of the same lookups; `KeyGraphSem` reads nothing else, so it moves between the two
(`keyGraphSem_of_policy`, `keyGraphSem_lowerFullSystem_of_withPolicy`), for every policy, query
count and zero-knowledge flag.

`segKeyRomOkB` decides the two fields that read the key (`keyRom`, `romLanes`) on the key itself.
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey
open Ix.Cert.MultiStark.Pinned (keyRomWidths keyCircuitRowWeight)
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling.Bridge (checkChipEnables)
open Aiur.Tiling.Grouped (allChips circuitNames)

/-! ## The link -/

/-- **The link between a segmented batch key and the entry `entry` of `source`** (see the module
docstring). -/
structure SegOuterLink (source : Aiur.Generic.Source Fp) (entry : String) (key : Key)
    (sys : System Goldilocks Digest) (T : FixedKeygen.FixedTrace Goldilocks) (idx : ℕ) {Pub : Type}
    (argsOf : Pub → List (SourceValue Fp)) (wordsOf : Pub → List Fp) where
  logBlowup : ℕ
  id : String → Except String Nat
  cert : CompiledCertOf source entry id
  callableId : String → Nat
  idOk : ∀ x n, id x = .ok n → n = callableId x
  fixedMaps : List FixedMapMeta
  romWidths : List Nat
  names : (circuitNames cert.plan).Nodup
  romNodup : romWidths.Nodup
  romWidthsLt : ∀ w ∈ romWidths, w < 2 ^ 63
  memWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63
  enables : ∀ c ∈ allChips cert.plan, checkChipEnables c = true
  keyRom : ∀ w ∈ (keyRomWidths key).toList, w ∈ romWidths
  sem : Ix.Cert.IxVMBridge.KeyGraphSem sys
    (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true 3 .vectorized)
  fixedSem : Ix.Cert.IxVMBridge.FixedTableSem sys T (Depth.system cert.cfg cert.prepared.system)
    callableId (lowerPlanFunctionsOrdered callableId cert.plan).length
    (lowerFixedTables (F := Fp) fixedMaps logBlowup)
  romLanes : ∀ (j : ℕ) (hj : j < romWidths.length),
    romLayoutLanes .vectorized romWidths[j] ≤
      keyCircuitRowWeight (key.circuits.getD
        ((lowerPlanFunctionsOrdered callableId cert.plan).length +
          (lowerFixedTables (F := Fp) fixedMaps logBlowup).length + j) default)
  root : RootFactsOf cert callableId idx argsOf wordsOf

/-- **A segmented link on the same system with another commitment to its fixed traces.** The
semantic fields move by `keyGraphSem_congr_sys` and `fixedTableSem_congr_sys`; the key and the
fields that read it are unchanged. -/
def SegOuterLink.withFixedCommit {source : Aiur.Generic.Source Fp} {entry : String} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedKeygen.FixedTrace Goldilocks} {idx : ℕ} {Pub : Type}
    {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : SegOuterLink source entry key sys T idx argsOf wordsOf) (d : Digest) :
    SegOuterLink source entry key (sys.withFixedCommit d) T idx argsOf wordsOf where
  logBlowup := L.logBlowup
  id := L.id
  cert := L.cert
  callableId := L.callableId
  idOk := L.idOk
  fixedMaps := L.fixedMaps
  romWidths := L.romWidths
  names := L.names
  romNodup := L.romNodup
  romWidthsLt := L.romWidthsLt
  memWidth := L.memWidth
  enables := L.enables
  keyRom := L.keyRom
  sem := keyGraphSem_congr_sys rfl L.sem
  fixedSem := fixedTableSem_congr_sys rfl rfl L.fixedSem
  romLanes := L.romLanes
  root := L.root

/-! ## The fields that read the key, as one runnable test -/

/-- **The key's `MEMSEG` widths are ROM widths of the program, and the row weight of the key's
`j`-th ROM circuit, at position `base + j`, is at least the lanes of the `j`-th ROM width.** -/
def segKeyRomOkB (key : Key) (romWidths : List ℕ) (base : ℕ) : Bool :=
  (keyRomWidths key).toList.all (fun w => decide (w ∈ romWidths)) &&
    (List.range romWidths.length).all fun j =>
      match romWidths[j]? with
      | some w => decide (romLayoutLanes .vectorized w ≤
          keyCircuitRowWeight (key.circuits.getD (base + j) default))
      | none => false

theorem segKeyRomOkB_spec {key : Key} {romWidths : List ℕ} {base : ℕ}
    (h : segKeyRomOkB key romWidths base = true) :
    (∀ w ∈ (keyRomWidths key).toList, w ∈ romWidths) ∧
      ∀ (j : ℕ) (hj : j < romWidths.length),
        romLayoutLanes .vectorized romWidths[j] ≤
          keyCircuitRowWeight (key.circuits.getD (base + j) default) := by
  simp only [segKeyRomOkB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have hj' := h.2 j hj
  rw [List.getElem?_eq_getElem hj] at hj'
  simpa using hj'

/-! ## The key-graph semantics under a lookup grouping policy -/

/-- **The key-graph semantics reads a lowering through its constraints and its lookups up to
order**: it moves from the images of a list under `f` to its images under `g` when the two give,
input by input, the same constraints and a permutation of the same lookups. -/
theorem keyGraphSem_map_of_perm {s : System Goldilocks Digest} {α : Type} (inputs : List α)
    (f g : α → CompiledCircuit Fp)
    (hc : ∀ a, (f a).constraints = (g a).constraints)
    (hl : ∀ a, (f a).lookups.Perm (g a).lookups)
    (h : Ix.Cert.IxVMBridge.KeyGraphSem s (inputs.map f)) :
    Ix.Cert.IxVMBridge.KeyGraphSem s (inputs.map g) := by
  unfold Ix.Cert.IxVMBridge.KeyGraphSem at h ⊢
  obtain ⟨hsize, hsem⟩ := h
  refine ⟨by simpa using hsize, fun ci hci R _ φ v => ?_⟩
  have hci' : ci < (inputs.map f).length := by simpa using hci
  have h1 := hsem ci hci' φ v
  simp only [List.getElem_map] at h1 ⊢
  obtain ⟨hz, hp⟩ := h1
  exact ⟨fun hzero e he => hz hzero e (by rw [hc]; exact he), hp.trans ((hl _).map _)⟩

/-- **The key-graph semantics of a policy-aware lowering is that of the legacy lowering of the
same inputs**: `retuneWithPolicy` and `retune` keep the constraints of the compiled circuit and
permute its lookups, at every policy, query count and zero-knowledge flag. -/
theorem keyGraphSem_of_policy {s : System Goldilocks Digest} (inputs : List (CircuitInput Fp))
    (lb : ℕ) (isZk : Bool) (numQueries : ℕ) (policy : LookupGroupPolicy)
    (h : Ix.Cert.IxVMBridge.KeyGraphSem s
      (inputs.map (Aiur.MultiStarkBridgeForward.compileRetuneWithPolicy lb goldilocksExtDegree
        isZk numQueries policy))) :
    Ix.Cert.IxVMBridge.KeyGraphSem s
      (inputs.map (Ix.Cert.MultiStark.KeyGraph.lowerInput lb goldilocksExtDegree)) :=
  keyGraphSem_map_of_perm inputs _ _
    (fun a => Aiur.MultiStarkBridgeForward.compileRetuneWithPolicy_constraints_eq lb
      goldilocksExtDegree isZk numQueries policy a)
    (fun a => Aiur.MultiStarkBridgeForward.compileRetuneWithPolicy_lookups_perm lb
      goldilocksExtDegree isZk numQueries policy a) h

/-- **The key-graph semantics of `lowerFullSystemWithPolicy` is that of `lowerFullSystem`.** -/
theorem keyGraphSem_lowerFullSystem_of_withPolicy {s : System Goldilocks Digest}
    {source : Circuit.System Fp} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (lb : ℕ) (segmented : Bool)
    (romLayout : RomLayout) (isZk : Bool) (numQueries : ℕ) (policy : LookupGroupPolicy)
    (h : Ix.Cert.IxVMBridge.KeyGraphSem s
      (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths lb segmented
        goldilocksExtDegree romLayout isZk numQueries policy)) :
    Ix.Cert.IxVMBridge.KeyGraphSem s
      (lowerFullSystem callableId plan fixedMaps romWidths lb segmented goldilocksExtDegree
        romLayout) := by
  have h' : Ix.Cert.IxVMBridge.KeyGraphSem s
      ((lowerFullInputs callableId plan fixedMaps romWidths lb segmented romLayout).map
        (Aiur.MultiStarkBridgeForward.compileRetuneWithPolicy lb goldilocksExtDegree isZk
          numQueries policy)) := h
  rw [lowerFullSystem_eq_map_lowerInput]
  exact keyGraphSem_of_policy _ lb isZk numQueries policy h'

/-! ## Axiom fence -/

/-- info: 'Ix.Cert.ProgramBridge.keyGraphSem_lowerFullSystem_of_withPolicy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyGraphSem_lowerFullSystem_of_withPolicy

/-- info: 'Ix.Cert.ProgramBridge.segKeyRomOkB_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms segKeyRomOkB_spec

end Ix.Cert.ProgramBridge
