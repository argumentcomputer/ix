import IxCCAiur.FibCert
import IxCCAiur.BidirectionalClaim
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMDlcOuterE2E
import IxCCAiur.Compression.Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E

/-!
# Concrete Non-Vacuous Shape-17 `DynamicLink` (DLC) Witness & Closed E2E Capstones
(`Refine.EndToEnd.CompiledIxVMDlcWitness`)

Constructs the repository's **first concrete, genuinely non-vacuous Shape-17 `DynamicLink`
(DLC) witness** backed by the kernel-certified compiled Goldilocks Aiur circuit
`IxCC.AiurBackend.FibCert` (`K1.fib`, `Prog::main0`, `fibPlanMod.checkMemo`), ruling out
both vacuous extremes (`fun _ => True` and `fun _ => False`), and plugs it directly into
`CompiledIxVMAggrE2E`, `CompiledIxVMDlcOuterE2E`, and `ConstructiveMultiHopAllShapesE2E`
to obtain **100% closed, non-trivial concrete DLC E2E soundness theorems** with ZERO
abstract `accepts`, `sem`, `batchClaim`, or `hDLTrace` parameters!

## Module Structure

1. **Section 1 — Concrete `FibCert` Shape-17 `DynamicLink` `TraceRelation`, Unconditional
   `EvalSound` & `PropSound`, Concrete Kernel-Verified Inhabitation, & Non-Triviality:**
   - Defines `FibCheckMemoAccepted (x y : FibG)`, `fibDlcEntryIdx := 0` (matching
     `FibCert.fibId "Prog::main0" = .ok 0`), `fibDlcEncodeEval`, `fibDlcEncodeProp`,
     `fibDlcStmt`, `fibDlcTraceRelation`, and `fibDlcStatementValid`.
   - Proves **100% unconditional Tier-1 `EvalSound`** (`fibDlc_evalSound`,
     `fibDlc_evalSound_nat`) and **`PropSound`** (`fibDlc_propSound`) directly from
     `FibCert.fib_concrete_source_backward_eq_K1_fib`, extracting **`y.val = K1.fib x.val`**
     with zero extra hypotheses.
   - Constructs explicit memoized `fibPlanMod.checkMemo` traces (`fibWitnessRows`) of lengths
     `4`, `4`, `13`, and `23` (`≪ 2 ^ 39`) and **kernel-verifies** positive inhabitation at
     `K1.fib 0 = 0`, `K1.fib 1 = 1`, `K1.fib 5 = 5`, and `K1.fib 10 = 55`
     (`fibCheckMemoAccepted_{0_0,1_1,5_5,10_55}`, `fibDlc_accepts_{0_0,1_1,5_5,10_55}`, plus
     unconditional inhabitation of `BidirectionalClaim.CheckMemoAcceptsFibSource 5 5` with
     zero `htrace` hypothesis!).
   - Proves **concrete non-triviality / negative controls** rejecting every false claim
     (`fibDlc_rejects_wrong_output`, `fibDlc_rejects_wrong_vk`, `fibDlc_rejects_wrong_entryIdx`,
     `fibDlc_rejects_5_6`, `fibDlc_rejects_10_54`), plus exact biconditionals
     `fibDlc_5_iff` (`↔ y = 5`) and `fibDlc_10_iff` (`↔ y = 55`).

2. **Section 2 — Concrete Non-Vacuous `Aggr.AggrSemantics` (`fibDlcAggrSemantics`), `hDLTrace`,
   Shape-17 & Shape-18 Mode-3a Inhabitation, & `PinnedAcceptedAggrTree` Extraction:**
   - Instantiates every field and all 6 semantic laws of `Aggr.AggrSemantics` concretely over
     `Ix.Cert.Aggr.kResidualMonoid` and `Ix.Cert.Aggr.ConditionalCheckedWithLinks`, with
     `DynamicLinkValid := fibDlcStatementValid vkDigest` and non-vacuous `FibEvalHolds`,
     `FibLinkHolds`, `FibLinkedRecords`, and `fibLinkSound` (discharged directly from
     `reify_accepted_eval_trace` + `fibDlc_evalSound`).
   - Proves `fibDlc_hDLTrace`, concrete Shape-17 `AggrDerivation19` inhabitation at `5 → 5`
     and `10 → 55`, concrete Shape-18 Mode-3a (`dischargeEvalViaDynamicLink`, validator
     `10 → 12`) inhabitation at `5 → 5`, unconditional non-existence of any `AggrDerivation19`
     or `PinnedAcceptedAggrTree` for false `5 → 6`, concrete `PinnedAcceptedAggrTree`
     construction for any pinned envelope-compliant external child proof, and direct
     `y.val = K1.fib x.val` extraction from any `PinnedAcceptedAggrTree`.

3. **Section 3 — Concrete Failure Events (`PcdFibDlcVSetFails`, `FrontendPcdFibDlcVSetFails`)
   & Exact Propositional Equivalence with `PcdDynamicLinkVSetFails` / `FrontendPcdDynamicLinkVSetFails`:**
   - Bundles the full 3-way `PcdDynamicLinkVSetFails` failure event with explicit `y.val = K1.fib x.val`
     enforcement on every accepted `fibDlcStmt vkDigest x y` and every accepted `.dynamicLinkStmt s`,
     and proves exact propositional equality (`pcdFibDlcVSetFails_eq`, `frontendPcdFibDlcVSetFails_eq`).

4. **Section 4 — Closed Concrete `FibCert` DLC E2E Capstones (Inner PCD, 3-Stage Outer STARK,
   4-Stage Frontend + Outer STARK, & Multi-Hop `4`-Hop / `8`-Hop `LeanTiling2V1`):**
   - Instantiates `CompiledIxVMAggrE2E`, `CompiledIxVMDlcOuterE2E` (all 24 Shape-17 headlines:
     `{handwritten_aggr, fixed_ixvm_aggr}` × `{3-stage, 4-stage}` × `6` outer modes), and
     `ConstructiveMultiHopAllShapesE2E` (arbitrary `(m + 1)`-hop, `4`-hop, & `8`-hop
     heterogeneous chains × `{handwritten_aggr, fixed_ixvm_aggr}`), bundling `FibDlcWitnessFacts`
     with the 122–123 bit cryptographic soundness bound ruling out `PcdFibDlcVSetFails` /
     `FrontendPcdFibDlcVSetFails`.

5. **Section 5 — Mechanical Axiom Hygiene Fences:**
   - Locks every public theorem strictly to `[propext, Classical.choice, Quot.sound]`.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`,
zero warnings; strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMDlcWitness

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

/-! ## Section 1: Concrete `FibCert` (`K1.fib`) Shape-17 `DynamicLink` `TraceRelation`, Soundness (`EvalSound` & `PropSound`), Kernel-Verified Inhabitation, & Non-Triviality -/

section ConcreteFibDlcSpec

open IxCC.AiurBackend IxCC.AiurBackend.FibCert

/-- Concrete Goldilocks base field of `FibCert`. -/
abbrev FibG : Type := Claim.G

/-- Entrypoint index `0` of `Prog::main0` in `FibCert.fibId`. -/
def fibDlcEntryIdx : UInt64 := 0

/-- `fibDlcEntryIdx` matches `FibCert.fibId "Prog::main0" = .ok 0`. -/
theorem fibDlcEntryIdx_matches_fibId :
    fibId "Prog::main0" = .ok fibDlcEntryIdx.toNat := rfl

/-- Canonical deterministic verifying-key digest domain tag for the `FibCert` DLC circuit.
All definitions and theorems below also parameterize over an arbitrary pinned `vkDigest : Address`. -/
def fibDlcCanonicalVkDigest : _root_.Address :=
  _root_.Address.blake3Pure "ix/dynamic-link/sq8-fib-cert/v1".toUTF8

/-- External `Ix.DynamicLink.CircuitRef` identifying `FibCert`'s `Prog::main0` at `vkDigest`. -/
def fibDlcCircuitRef (vkDigest : _root_.Address) : Ix.DynamicLink.CircuitRef where
  vkDigest := vkDigest
  entryIdx := fibDlcEntryIdx

/-- Canonical Multi-STARK public claim word encoding `[1, 0, x, y]` for `Prog::main0(x) = y`. -/
def fibDlcEncodeEval (x y : FibG) : Array UInt64 :=
  #[1, fibDlcEntryIdx, UInt64.ofNat x.val, UInt64.ofNat y.val]

/-- Predicate-mode public claim word encoding for a Goldilocks input-output pair `(x, y)`. -/
def fibDlcEncodeProp (p : FibG × FibG) : Array UInt64 :=
  fibDlcEncodeEval p.1 p.2

/-- Canonical `Nat`-domain public claim word encoding for Goldilocks-bounded `(x, y)`. -/
def fibDlcEncodeEvalNat
    (x y : {n : Nat // n < Aiur.Library.U32.Goldilocks.modulus}) : Array UInt64 :=
  fibDlcEncodeEval (x.1 : FibG) (y.1 : FibG)

/-- Concrete unbridged Shape-17 `DynamicLinkStatement` asserting `Prog::main0(x) = y` under
external circuit digest `vkDigest`. -/
def fibDlcStmt (vkDigest : _root_.Address) (x y : FibG) : Ix.DynamicLink.DynamicLinkStatement where
  circuit := fibDlcCircuitRef vkDigest
  pubInputs := #[UInt64.ofNat x.val]
  pubOutputs := #[UInt64.ofNat y.val]
  bridge? := none

/-- Concrete bridged Shape-17 `DynamicLinkStatement` attaching an explicit `BridgeBinding`
(for Shape-18 Mode-3a `dischargeEvalViaDynamicLink`). -/
def fibDlcBridgedStmt (vkDigest : _root_.Address) (x y : FibG)
    (bridge : Ix.DynamicLink.BridgeBinding) : Ix.DynamicLink.DynamicLinkStatement where
  circuit := fibDlcCircuitRef vkDigest
  pubInputs := #[UInt64.ofNat x.val]
  pubOutputs := #[UInt64.ofNat y.val]
  bridge? := some bridge

theorem fibDlcStmt_expectedMultiStarkClaim (vkDigest : _root_.Address) (x y : FibG) :
    (fibDlcStmt vkDigest x y).expectedMultiStarkClaim = fibDlcEncodeEval x y := rfl

theorem fibDlcBridgedStmt_expectedMultiStarkClaim (vkDigest : _root_.Address) (x y : FibG)
    (bridge : Ix.DynamicLink.BridgeBinding) :
    (fibDlcBridgedStmt vkDigest x y bridge).expectedMultiStarkClaim = fibDlcEncodeEval x y := rfl

private theorem fibG_val_lt_u64 (x : FibG) : x.val < UInt64.size := by
  have hlt : x.val < Aiur.Library.U32.Goldilocks.modulus := ZMod.val_lt x
  have hmod : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl
  have hsize : UInt64.size = 18446744069414584321 + 4294967295 := by decide
  omega

private theorem ui64_ofNat_fibG_inj {a b : FibG}
    (h : UInt64.ofNat a.val = UInt64.ofNat b.val) : a = b := by
  have ha : (UInt64.ofNat a.val).toNat = a.val := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (fibG_val_lt_u64 a)]
  have hb : (UInt64.ofNat b.val).toNat = b.val := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (fibG_val_lt_u64 b)]
  have hval : a.val = b.val := by
    rw [← ha, ← hb, h]
  exact ZMod.val_injective _ hval

/-- `fibDlcEncodeEval` is injective on Goldilocks pairs `(x, y)`. -/
theorem fibDlcEncodeEval_inj {x₁ y₁ x₂ y₂ : FibG}
    (h : fibDlcEncodeEval x₁ y₁ = fibDlcEncodeEval x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  unfold fibDlcEncodeEval at h
  have hlist : ([1, fibDlcEntryIdx, UInt64.ofNat x₁.val, UInt64.ofNat y₁.val] : List UInt64) =
      [1, fibDlcEntryIdx, UInt64.ofNat x₂.val, UInt64.ofNat y₂.val] :=
    congrArg Array.toList h
  simp only [List.cons.injEq, true_and, and_true] at hlist
  exact ⟨ui64_ofNat_fibG_inj hlist.1, ui64_ofNat_fibG_inj hlist.2⟩

/-- Concrete Goldilocks `checkMemo` acceptance predicate on `FibCert.fibPlanMod` for
`Prog::main0(x) = y` within the Goldilocks row cap `2 ^ 39`. -/
def FibCheckMemoAccepted (x y : FibG) : Prop :=
  ∃ (rom : Aiur.WidthROM FibG)
    (wires : List (Aiur.WireValue FibG)) (output : Aiur.WireValue FibG)
    (root : Aiur.Circuit.Message FibG) (rows : List (Aiur.Circuit.WeightedRow FibG)),
    rom.Valid ∧
    Aiur.Circuit.Erasure.Signed fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩ ∧
    Aiur.Optimized.Depth.erase fibDcfg root =
      Aiur.Circuit.Erasure.message fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩ ∧
    root.channel ∉ fibDcfg.names ∧
    rows.length ≤ 2 ^ 39 ∧
    fibPlanMod.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok () ∧
    Aiur.DecodesValues fibSpecialized.program.enums wires (Aiur.entryValues [.field x]) ∧
    output.decode fibSpecialized.program.enums = some (.field y)

/-- `FibCheckMemoAccepted` is equivalent to `BidirectionalClaim.CheckMemoAcceptsFibSource`. -/
theorem fibCheckMemoAccepted_iff_bidirectional (x y : Nat) :
    FibCheckMemoAccepted (x : FibG) (y : FibG) ↔
      BidirectionalClaim.CheckMemoAcceptsFibSource x y := by
  constructor
  · rintro ⟨rom, wires, output, root, rows, hV, hS, hE, hN, hB, hC, hD, hO⟩
    exact ⟨rom, wires, output, root, rows, hV, hD, hO, hS, hE, hN, hB, hC⟩
  · rintro ⟨rom, wires, output, root, rows, hV, hD, hO, hS, hE, hN, hB, hC⟩
    exact ⟨rom, wires, output, root, rows, hV, hS, hE, hN, hB, hC, hD, hO⟩

/-- **100% Unconditional Backward Soundness of `FibCheckMemoAccepted`:**
directly discharges `y.val = K1.fib x.val` via `FibCert.fib_concrete_source_backward_eq_K1_fib`. -/
theorem fibCheckMemoAccepted_eq_K1_fib {x y : FibG} (h : FibCheckMemoAccepted x y) :
    y.val = K1.fib x.val := by
  obtain ⟨_, _, _, _, _, hV, hS, hE, hN, hB, hC, hD, hO⟩ := h
  exact fib_concrete_source_backward_eq_K1_fib hV hS hE hN hB hC hD hO

/-- **Concrete Non-Vacuous `Ix.DynamicLink.TraceRelation` for `FibCert` (`K1.fib`):**
accepts `(hC, entryC, claim)` iff `hC = vkDigest`, `entryC = 0`, and `claim = [1, 0, x, y]`
for a Goldilocks pair `(x, y)` admitted by `FibCert.fibPlanMod.checkMemo` within `2 ^ 39` rows. -/
def fibDlcTraceRelation (vkDigest : _root_.Address) : Ix.DynamicLink.TraceRelation :=
  fun hC entryC claim =>
    hC = vkDigest ∧
    entryC = fibDlcEntryIdx ∧
    ∃ x y : FibG, claim = fibDlcEncodeEval x y ∧ FibCheckMemoAccepted x y

/-- Concrete non-vacuous `DynamicLinkValid` predicate backed by `fibDlcTraceRelation`. -/
def fibDlcStatementValid (vkDigest : _root_.Address)
    (s : Ix.DynamicLink.DynamicLinkStatement) : Prop :=
  fibDlcTraceRelation vkDigest s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim

/-- **Unconditional Concrete Tier-1 `EvalSound` for `FibCert` (`K1.fib`):**
every accepted trace on `[1, 0, x, y]` proves **`y.val = K1.fib x.val`**. -/
theorem fibDlc_evalSound (vkDigest : _root_.Address) :
    Ix.DynamicLink.EvalSound (fibDlcTraceRelation vkDigest) vkDigest fibDlcEntryIdx
      fibDlcEncodeEval (fun x y => y.val = K1.fib x.val) := by
  intro x y ⟨_, _, x', y', hEnc, hAcc⟩
  obtain ⟨rfl, rfl⟩ := fibDlcEncodeEval_inj hEnc
  exact fibCheckMemoAccepted_eq_K1_fib hAcc

/-- **Unconditional Concrete Tier-1 `EvalSound` on Goldilocks-bounded `Nat` values:**
every accepted trace on `[1, 0, x, y]` proves **`y.1 = K1.fib x.1`**. -/
theorem fibDlc_evalSound_nat (vkDigest : _root_.Address) :
    Ix.DynamicLink.EvalSound (fibDlcTraceRelation vkDigest) vkDigest fibDlcEntryIdx
      fibDlcEncodeEvalNat (fun x y => y.1 = K1.fib x.1) := by
  intro x y hAcc
  have hEq := fibDlc_evalSound vkDigest (x.1 : FibG) (y.1 : FibG) hAcc
  dsimp only at hEq
  rwa [ZMod.val_natCast_of_lt y.2, ZMod.val_natCast_of_lt x.2] at hEq

/-- **Unconditional Concrete Tier-1 `PropSound` for `FibCert` (`K1.fib`):**
every accepted trace on a pair `p = (x, y)` proves **`p.2.val = K1.fib p.1.val`**. -/
theorem fibDlc_propSound (vkDigest : _root_.Address) :
    Ix.DynamicLink.PropSound (fibDlcTraceRelation vkDigest) vkDigest fibDlcEntryIdx
      fibDlcEncodeProp (fun p => p.2.val = K1.fib p.1.val) :=
  fun p hAcc => fibDlc_evalSound vkDigest p.1 p.2 hAcc

/-! ### Explicit Memoized `fibPlanMod.checkMemo` Witnesses & Concrete Kernel-Verified Inhabitation -/

private def fibCheckU56Row (n : Nat) (mult : Int := 1) : Aiur.Circuit.WeightedRow FibG :=
  let b0 : FibG := ((n % 256 : Nat) : FibG)
  let b1 : FibG := (((n / 256) % 256 : Nat) : FibG)
  let b2 : FibG := (((n / 65536) % 256 : Nat) : FibG)
  let b3 : FibG := (((n / 16777216) % 256 : Nat) : FibG)
  let b4 : FibG := (((n / 4294967296) % 256 : Nat) : FibG)
  let b5 : FibG := (((n / 1099511627776) % 256 : Nat) : FibG)
  let b6 : FibG := (((n / 281474976710656) % 256 : Nat) : FibG)
  ⟨⟨"Prog::check_u56", [(n : FibG), b0, b1, b2, b3, b4, b5, b6, 0, 1]⟩, mult⟩

private def fibF1Row (k : Nat) (mult : Int) : Aiur.Circuit.WeightedRow FibG :=
  let vals : List FibG :=
    match k with
    | 0 => [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
    | 1 => [1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1]
    | m + 2 =>
      let xG : FibG := ((m + 2 : Nat) : FibG)
      let xm1G : FibG := ((m + 1 : Nat) : FibG)
      let f2 : FibG := (K1.fib m : FibG)
      let f1 : FibG := (K1.fib (m + 1) : FibG)
      [xG, f2 + f1, 0, 1, xG⁻¹, 0, 1, xm1G⁻¹, f2, f1, 1]
  ⟨⟨"Prog::f1", vals⟩, mult⟩

/-- Explicit memoized physical trace of length at most `2 * x + 4` for `Prog::main0(x) = K1.fib x`
accepted by `FibCert.fibPlanMod.checkMemo` (`4` rows at `x = 0`, `4` at `x = 1`, `13` at `x = 5`,
`23` at `x = 10`, all `≪ 2 ^ 39`). -/
def fibWitnessRows (x : Nat) : List (Aiur.Circuit.WeightedRow FibG) :=
  let yG : FibG := (K1.fib x : FibG)
  let xG : FibG := (x : FibG)
  let mainRow : Aiur.Circuit.WeightedRow FibG := ⟨⟨"Prog::main0", [xG, yG, 1]⟩, 1⟩
  let f0Row : Aiur.Circuit.WeightedRow FibG := ⟨⟨"Prog::f0", [xG, yG, 1]⟩, 1⟩
  let f1Rows : List (Aiur.Circuit.WeightedRow FibG) :=
    match x with
    | 0 => [fibF1Row 0 1]
    | 1 => [fibF1Row 1 1]
    | m + 2 =>
      (List.range (m + 3)).map fun k =>
        let mult : Int := if k = 0 ∨ k = m + 1 ∨ k = m + 2 then 1 else 2
        fibF1Row k mult
  let u56Rows : List (Aiur.Circuit.WeightedRow FibG) :=
    fibCheckU56Row x 1 ::
      match x with
      | 0 | 1 => []
      | m + 2 => (List.range (m + 1)).map fun j => fibCheckU56Row (K1.fib (j + 2)) 1
  mainRow :: f0Row :: (f1Rows ++ u56Rows)

/-- Root message for `Prog::main0(x) = y` in `Depth.system fibDcfg fibPhysicalMod.system`. -/
def fibWitnessRoot (x y : FibG) : Aiur.Circuit.Message FibG :=
  ⟨"Prog::main0", [⟨.tuple [.field], [x]⟩], ⟨.tuple [.field], [y]⟩⟩

private def fibEmptyWidthRom : Aiur.WidthROM FibG := ⟨[]⟩

private def fibEmptyRawRom : Aiur.WireROM FibG :=
  Aiur.Circuit.Erasure.rawROM fibEmptyWidthRom

private theorem fibEmptyWidthRom_valid : fibEmptyWidthRom.Valid := by
  simp [Aiur.WidthROM.Valid, fibEmptyWidthRom]

private theorem wireValue_decode_field (v : FibG) :
    Aiur.WireValue.decode fibSpecialized.program.enums ⟨.field, [v]⟩ = some (.field v) := by
  have hlay : fibSpecialized.program.enums.layout .field = .ok .field := by
    simp [Aiur.Declarations.layout, Aiur.Ty.checkNames, Aiur.Declarations.expand,
      Aiur.Ty.layoutWith, bind, Except.bind, pure, Except.pure]
  have hdec : Aiur.Layout.decode (F := FibG) .field [v] = some (.field v) := by
    rw [Aiur.Layout.decode]
  simp only [Aiur.WireValue.decode, hlay, Except.toOption, bind, Option.bind, hdec,
    Aiur.Value.hasType, Aiur.Value.type, Aiur.Value.wellFormed, decide_true, Bool.and_self,
    ↓reduceIte]

private theorem fibCheckMemoAccepted_of_witness (x y : FibG)
    (rows : List (Aiur.Circuit.WeightedRow FibG))
    (hlen : rows.length ≤ 2 ^ 39)
    (hchk : fibPlanMod.checkMemo fibEmptyRawRom (fibWitnessRoot x y) rows = .ok ()) :
    FibCheckMemoAccepted x y := by
  let wires : List (Aiur.WireValue FibG) := [⟨.field, [x]⟩]
  let output : Aiur.WireValue FibG := ⟨.field, [y]⟩
  have hSigned : Aiur.Circuit.Erasure.Signed fibGenericArtifact.system
      ⟨"Prog::main0", wires, output⟩ := by
    intro target hfind
    have hfind0 : fibGenericArtifact.system.findChip? "Prog::main0" =
        some fibGenericArtifact.system.chips[0] := by
      decide +kernel
    have ht : target = fibGenericArtifact.system.chips[0] :=
      Option.some.inj (hfind.symm.trans hfind0)
    subst ht
    have hsig : Aiur.Circuit.Erasure.signature fibGenericArtifact.system.chips[0] =
        ([(.field, 1)], (.field, 1)) := by
      decide +kernel
    rw [hsig]
    rfl
  have hErase : Aiur.Optimized.Depth.erase fibDcfg (fibWitnessRoot x y) =
      Aiur.Circuit.Erasure.message fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩ := by
    have hdyn : Aiur.Circuit.Erasure.dynamic fibGenericArtifact.system "Prog::main0" = true := by
      decide +kernel
    have hrec : fibDcfg.recursive "Prog::main0" = false := by
      decide +kernel
    simp [Aiur.Optimized.Depth.erase, hrec, fibWitnessRoot, Aiur.Circuit.Erasure.message,
      hdyn, Aiur.Circuit.Erasure.flatten, Aiur.Circuit.Erasure.pack, wires, output]
  have hOutside : (fibWitnessRoot x y).channel ∉ fibDcfg.names := by
    change "Prog::main0" ∉ fibDcfg.names
    decide
  have hDec : Aiur.DecodesValues fibSpecialized.program.enums wires (Aiur.entryValues [.field x]) := by
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    simpa [Aiur.entryValues, Aiur.Value.mapAddress] using wireValue_decode_field x
  have hOut : output.decode fibSpecialized.program.enums = some (.field y) :=
    wireValue_decode_field y
  exact ⟨fibEmptyWidthRom, wires, output, fibWitnessRoot x y, rows,
    fibEmptyWidthRom_valid, hSigned, hErase, hOutside, hlen, hchk, hDec, hOut⟩

set_option maxRecDepth 2000000 in
/-- Kernel-verified `4`-row `fibPlanMod.checkMemo` acceptance for `K1.fib 0 = 0`. -/
theorem fibWitness_0_0_checkMemo :
    fibPlanMod.checkMemo fibEmptyRawRom (fibWitnessRoot 0 0) (fibWitnessRows 0) = .ok () := by
  decide +kernel

set_option maxRecDepth 2000000 in
/-- Kernel-verified `4`-row `fibPlanMod.checkMemo` acceptance for `K1.fib 1 = 1`. -/
theorem fibWitness_1_1_checkMemo :
    fibPlanMod.checkMemo fibEmptyRawRom (fibWitnessRoot 1 1) (fibWitnessRows 1) = .ok () := by
  decide +kernel

set_option maxRecDepth 2000000 in
/-- Kernel-verified `13`-row `fibPlanMod.checkMemo` acceptance for `K1.fib 5 = 5`. -/
theorem fibWitness_5_5_checkMemo :
    fibPlanMod.checkMemo fibEmptyRawRom (fibWitnessRoot 5 5) (fibWitnessRows 5) = .ok () := by
  decide +kernel

set_option maxRecDepth 2000000 in
/-- Kernel-verified `23`-row `fibPlanMod.checkMemo` acceptance for `K1.fib 10 = 55`. -/
theorem fibWitness_10_55_checkMemo :
    fibPlanMod.checkMemo fibEmptyRawRom (fibWitnessRoot 10 55) (fibWitnessRows 10) = .ok () := by
  decide +kernel

/-- **Unconditional Concrete Inhabitation at `K1.fib 0 = 0` (`4 ≤ 2^39` rows).** -/
theorem fibCheckMemoAccepted_0_0 : FibCheckMemoAccepted 0 0 :=
  fibCheckMemoAccepted_of_witness 0 0 (fibWitnessRows 0) (by decide) fibWitness_0_0_checkMemo

/-- **Unconditional Concrete Inhabitation at `K1.fib 1 = 1` (`4 ≤ 2^39` rows).** -/
theorem fibCheckMemoAccepted_1_1 : FibCheckMemoAccepted 1 1 :=
  fibCheckMemoAccepted_of_witness 1 1 (fibWitnessRows 1) (by decide) fibWitness_1_1_checkMemo

/-- **Unconditional Concrete Inhabitation at `K1.fib 5 = 5` (`13 ≤ 2^39` rows).** -/
theorem fibCheckMemoAccepted_5_5 : FibCheckMemoAccepted 5 5 :=
  fibCheckMemoAccepted_of_witness 5 5 (fibWitnessRows 5) (by decide) fibWitness_5_5_checkMemo

/-- **Unconditional Concrete Inhabitation at `K1.fib 10 = 55` (`23 ≤ 2^39` rows).** -/
theorem fibCheckMemoAccepted_10_55 : FibCheckMemoAccepted 10 55 :=
  fibCheckMemoAccepted_of_witness 10 55 (fibWitnessRows 10) (by decide) fibWitness_10_55_checkMemo

/-- **Zero-Hypothesis Inhabitation of `BidirectionalClaim.CheckMemoAcceptsFibSource 5 5`:**
discharges the `2 ^ 39` row bound constructively via `fibWitnessRows 5` (`13` rows), with zero
`htrace` hypothesis! -/
theorem checkMemoAcceptsFibSource_5_5 :
    BidirectionalClaim.CheckMemoAcceptsFibSource 5 5 :=
  (fibCheckMemoAccepted_iff_bidirectional 5 5).mp fibCheckMemoAccepted_5_5

/-- **Positive Non-Vacuity (`K1.fib 0 = 0`):** `fibDlcTraceRelation` accepts `[1, 0, 0, 0]`. -/
theorem fibDlc_accepts_0_0 (vkDigest : _root_.Address) :
    fibDlcTraceRelation vkDigest vkDigest fibDlcEntryIdx #[1, 0, 0, 0] :=
  ⟨rfl, rfl, 0, 0, rfl, fibCheckMemoAccepted_0_0⟩

/-- **Positive Non-Vacuity (`K1.fib 1 = 1`):** `fibDlcTraceRelation` accepts `[1, 0, 1, 1]`. -/
theorem fibDlc_accepts_1_1 (vkDigest : _root_.Address) :
    fibDlcTraceRelation vkDigest vkDigest fibDlcEntryIdx #[1, 0, 1, 1] :=
  ⟨rfl, rfl, 1, 1, rfl, fibCheckMemoAccepted_1_1⟩

/-- **Positive Non-Vacuity (`K1.fib 5 = 5`):** `fibDlcTraceRelation` accepts `[1, 0, 5, 5]`. -/
theorem fibDlc_accepts_5_5 (vkDigest : _root_.Address) :
    fibDlcTraceRelation vkDigest vkDigest fibDlcEntryIdx #[1, 0, 5, 5] :=
  ⟨rfl, rfl, 5, 5, rfl, fibCheckMemoAccepted_5_5⟩

/-- **Positive Non-Vacuity (`K1.fib 10 = 55`):** `fibDlcTraceRelation` accepts `[1, 0, 10, 55]`. -/
theorem fibDlc_accepts_10_55 (vkDigest : _root_.Address) :
    fibDlcTraceRelation vkDigest vkDigest fibDlcEntryIdx #[1, 0, 10, 55] :=
  ⟨rfl, rfl, 10, 55, rfl, fibCheckMemoAccepted_10_55⟩

/-! ### Concrete Non-Triviality — Rejection of False Claims & Exact Concrete Biconditionals -/

/-- **Negative Control (Wrong Output):** `fibDlcTraceRelation` rejects EVERY `(x, y)` with
`y.val ≠ K1.fib x.val` (ruling out any vacuous `fun _ => True` relation). -/
theorem fibDlc_rejects_wrong_output (vkDigest : _root_.Address) {x y : FibG}
    (hne : y.val ≠ K1.fib x.val) :
    ¬ fibDlcTraceRelation vkDigest vkDigest fibDlcEntryIdx (fibDlcEncodeEval x y) :=
  fun hAcc => hne (fibDlc_evalSound vkDigest x y hAcc)

/-- **Negative Control (Wrong Verifying Key):** `fibDlcTraceRelation` rejects any mismatched `vkDigest`. -/
theorem fibDlc_rejects_wrong_vk (vkDigest : _root_.Address)
    {hC : _root_.Address} {entryC : UInt64} {claim : Array UInt64}
    (hne : hC ≠ vkDigest) :
    ¬ fibDlcTraceRelation vkDigest hC entryC claim :=
  fun hAcc => hne hAcc.1

/-- **Negative Control (Wrong Entry Index):** `fibDlcTraceRelation` rejects any `entryC ≠ 0`. -/
theorem fibDlc_rejects_wrong_entryIdx (vkDigest : _root_.Address)
    {hC : _root_.Address} {entryC : UInt64} {claim : Array UInt64}
    (hne : entryC ≠ fibDlcEntryIdx) :
    ¬ fibDlcTraceRelation vkDigest hC entryC claim :=
  fun hAcc => hne hAcc.2.1

/-- **Concrete Negative Control (`fib 5 ≠ 6`):** rejects `[1, 0, 5, 6]`. -/
theorem fibDlc_rejects_5_6 (vkDigest : _root_.Address) :
    ¬ fibDlcTraceRelation vkDigest vkDigest fibDlcEntryIdx #[1, 0, 5, 6] :=
  fibDlc_rejects_wrong_output vkDigest (x := (5 : FibG)) (y := (6 : FibG)) (by decide)

/-- **Concrete Negative Control (`fib 10 ≠ 54`):** rejects `[1, 0, 10, 54]`. -/
theorem fibDlc_rejects_10_54 (vkDigest : _root_.Address) :
    ¬ fibDlcTraceRelation vkDigest vkDigest fibDlcEntryIdx #[1, 0, 10, 54] :=
  fibDlc_rejects_wrong_output vkDigest (x := (10 : FibG)) (y := (54 : FibG)) (by decide)

/-- **Exact Concrete Biconditional at `x = 5`:**
`fibDlcTraceRelation vkDigest vkDigest 0 (fibDlcEncodeEval 5 y) ↔ y = 5`. -/
theorem fibDlc_5_iff (vkDigest : _root_.Address) (y : FibG) :
    fibDlcTraceRelation vkDigest vkDigest fibDlcEntryIdx (fibDlcEncodeEval 5 y) ↔ y = 5 := by
  constructor
  · intro hAcc
    have hEq : y.val = K1.fib (5 : FibG).val := fibDlc_evalSound vkDigest 5 y hAcc
    have h5 : K1.fib (5 : FibG).val = (5 : FibG).val := by decide
    exact ZMod.val_injective _ (hEq.trans h5)
  · rintro rfl
    exact fibDlc_accepts_5_5 vkDigest

/-- **Exact Concrete Biconditional at `x = 10`:**
`fibDlcTraceRelation vkDigest vkDigest 0 (fibDlcEncodeEval 10 y) ↔ y = 55`. -/
theorem fibDlc_10_iff (vkDigest : _root_.Address) (y : FibG) :
    fibDlcTraceRelation vkDigest vkDigest fibDlcEntryIdx (fibDlcEncodeEval 10 y) ↔ y = 55 := by
  constructor
  · intro hAcc
    have hEq : y.val = K1.fib (10 : FibG).val := fibDlc_evalSound vkDigest 10 y hAcc
    have h10 : K1.fib (10 : FibG).val = (55 : FibG).val := by decide
    exact ZMod.val_injective _ (hEq.trans h10)
  · rintro rfl
    exact fibDlc_accepts_10_55 vkDigest

end ConcreteFibDlcSpec

/-! ## Section 2: Concrete Non-Vacuous `Aggr.AggrSemantics` (`fibDlcAggrSemantics`), `hDLTrace`, Shape-17 & Shape-18 Mode-3a Inhabitation, & `PinnedAcceptedAggrTree` Extraction -/

section ConcreteFibAggrSemantics

/-- Canonical 8-byte little-endian encoding of a `UInt64` word. -/
def u64LeBytes (w : UInt64) : ByteArray :=
  ByteArray.mk #[
    (w >>> 0).toUInt8,
    (w >>> 8).toUInt8,
    (w >>> 16).toUInt8,
    (w >>> 24).toUInt8,
    (w >>> 32).toUInt8,
    (w >>> 40).toUInt8,
    (w >>> 48).toUInt8,
    (w >>> 56).toUInt8
  ]

/-- Content address committing a Goldilocks field word `x : FibG`. -/
def fibWordAddr (x : FibG) : _root_.Address :=
  _root_.Address.blake3Pure (u64LeBytes (UInt64.ofNat x.val))

/-- Non-vacuous `EvalHolds` predicate for `FibCert` (`K1.fib`): an `EvalAssumption` `e₀`
holds when its `lhs`/`rhs` commit to Goldilocks `(x, y)` satisfying `y.val = K1.fib x.val`. -/
def FibEvalHolds (_b : _root_.Address) (e₀ : Ix.DynamicLink.EvalAssumption) : Prop :=
  ∃ x y : FibG,
    e₀.lhs = fibWordAddr x ∧
    e₀.rhs = fibWordAddr y ∧
    y.val = K1.fib x.val

/-- Non-vacuous allowlist predicate `FibLinkHolds` pinning `FibCert`'s `(vkDigest, 0)` circuit
and claim role binding `b`. -/
def FibLinkHolds (vkDigest b : _root_.Address) (entry : Ix.DynamicLink.LinkedCircuitEntry) : Prop :=
  entry.vkDigest = vkDigest ∧ entry.entryIdx = fibDlcEntryIdx ∧ entry.binding = b

/-- Non-vacuous Shape-18 Mode-3a binding relation connecting a Shape-17 `DynamicLinkStatement`,
binding `b`, discharged `EvalAssumption` `e₀`, and committed `LinkedCircuitEntry`. -/
def FibLinkedRecords (vkDigest : _root_.Address)
    (stmt : Ix.DynamicLink.DynamicLinkStatement) (b : _root_.Address)
    (e₀ : Ix.DynamicLink.EvalAssumption) (entry : Ix.DynamicLink.LinkedCircuitEntry) : Prop :=
  stmt.circuit.vkDigest = entry.vkDigest ∧
  stmt.circuit.entryIdx = entry.entryIdx ∧
  entry.vkDigest = vkDigest ∧
  entry.entryIdx = fibDlcEntryIdx ∧
  entry.binding = b ∧
  ∃ x y : FibG,
    stmt.expectedMultiStarkClaim = fibDlcEncodeEval x y ∧
    e₀.lhs = fibWordAddr x ∧
    e₀.rhs = fibWordAddr y

/-- **Unconditional Mode-3a Link Soundness (`fibLinkSound`):**
discharges `FibEvalHolds b e₀` directly from `fibDlcStatementValid` + `reify_accepted_eval_trace`
+ `fibDlc_evalSound`! -/
theorem fibLinkSound (vkDigest : _root_.Address)
    {stmt : Ix.DynamicLink.DynamicLinkStatement} {b : _root_.Address}
    {e₀ : Ix.DynamicLink.EvalAssumption} {entry : Ix.DynamicLink.LinkedCircuitEntry}
    (hDL : fibDlcStatementValid vkDigest stmt)
    (hRec : FibLinkedRecords vkDigest stmt b e₀ entry)
    (_hLnk : FibLinkHolds vkDigest b entry) :
    FibEvalHolds b e₀ := by
  obtain ⟨hVk, hIdx, hVkPin, hIdxPin, _, x, y, hClaim, hLhs, hRhs⟩ := hRec
  have hVkS : stmt.circuit.vkDigest = vkDigest := hVk.trans hVkPin
  have hIdxS : stmt.circuit.entryIdx = fibDlcEntryIdx := hIdx.trans hIdxPin
  have hBridge : Ix.DynamicLink.EvalSound (fibDlcTraceRelation vkDigest)
      stmt.circuit.vkDigest stmt.circuit.entryIdx fibDlcEncodeEval (fun x y => y.val = K1.fib x.val) := by
    rw [hVkS, hIdxS]
    exact fibDlc_evalSound vkDigest
  exact ⟨x, y, hLhs, hRhs,
    Ix.DynamicLink.reify_accepted_eval_trace
      (R := fun a b : FibG => b.val = K1.fib a.val) hDL hClaim.symm hBridge⟩

/-- **Concrete Non-Vacuous `Aggr.AggrSemantics` Instantiation (`fibDlcAggrSemantics`):**
replaces trivial `fun _ => True` semantics with the certified `FibCert` (`K1.fib`) trace
relation (`DynamicLinkValid := fibDlcStatementValid vkDigest`), real `kResidualMonoid`, real
`ConditionalCheckedWithLinks`, and sound Mode-3a `FibLinkedRecords` / `fibLinkSound`. -/
def fibDlcAggrSemantics (vkDigest : _root_.Address) :
    _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry where
  Checked := Ix.Cert.Aggr.ConditionalCheckedWithLinks
    (fun _ _ => False) FibEvalHolds (FibLinkHolds vkDigest) (fun b x => x = b)
  Dep := fun _ _ => False
  BindingValid := fun b => b = vkDigest
  LiteralClassOf := fun b k => b = k
  EvalValid := Ix.Cert.Aggr.ConditionalEvalValid (fun _ _ => False) FibEvalHolds
  DynamicLinkValid := fibDlcStatementValid vkDigest
  LinkedRecords := FibLinkedRecords vkDigest
  residualMonoid := Ix.Cert.Aggr.kResidualMonoid
  shardCount := fun _ => 0
  shardResidual := fun _ _ => 0
  messagesAcc := fun _ => (1 : Ix.Cert.MultiStark.K)
  checked_mono_ax := fun hSub hC hAx hEv hLnk =>
    hC (fun a ha => hAx a (hSub a ha)) hEv hLnk
  checked_discharge_eval := fun hRem hE hC hAx hAfter hLnk =>
    hC hAx (fun e he => by
      rcases (hRem.before_iff e).mp he with rfl | hm
      · exact hE hAx
      · exact hAfter e hm) hLnk
  checked_discharge_eval_via_link := fun hRem hDL hRec hMerge hC =>
    Ix.Cert.Aggr.conditionalCheckedWithLinks_discharge_via_link hRem hMerge
      (fibLinkSound vkDigest hDL hRec) hC
  evalValid_mono_ax := fun hSub hE => Ix.Cert.Aggr.conditionalEvalValid_mono_ax hSub hE
  checked_to_class := fun hCls hC => by
    subst hCls
    exact hC
  batch_balance_sound := fun _ _ _ _ _ _ hZero _ _ => by
    simp [Ix.Cert.Aggr.kResidualMonoid, _root_.Aggr.rangeSum, _root_.Aggr.rangeSumAux] at hZero

/-- Concrete `batchClaim` companion for `fibDlcAggrSemantics`. -/
def fibDlcBatchClaim :
    Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop :=
  fun _ _ _ _ _ _ => False

/-- **Concrete `hDLTrace` Bridge (`fibDlc_hDLTrace`):**
connects `(fibDlcAggrSemantics vkDigest).DynamicLinkValid s` directly to
`fibDlcTraceRelation vkDigest s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim`. -/
theorem fibDlc_hDLTrace (vkDigest : _root_.Address) :
    ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      (fibDlcAggrSemantics vkDigest).DynamicLinkValid s →
      fibDlcTraceRelation vkDigest s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim :=
  fun _ h => h

theorem fibDlcAggrSemantics_accepts_0_0 (vkDigest : _root_.Address) :
    (fibDlcAggrSemantics vkDigest).DynamicLinkValid (fibDlcStmt vkDigest 0 0) :=
  fibDlc_accepts_0_0 vkDigest

theorem fibDlcAggrSemantics_accepts_1_1 (vkDigest : _root_.Address) :
    (fibDlcAggrSemantics vkDigest).DynamicLinkValid (fibDlcStmt vkDigest 1 1) :=
  fibDlc_accepts_1_1 vkDigest

theorem fibDlcAggrSemantics_accepts_5_5 (vkDigest : _root_.Address) :
    (fibDlcAggrSemantics vkDigest).DynamicLinkValid (fibDlcStmt vkDigest 5 5) :=
  fibDlc_accepts_5_5 vkDigest

theorem fibDlcAggrSemantics_accepts_10_55 (vkDigest : _root_.Address) :
    (fibDlcAggrSemantics vkDigest).DynamicLinkValid (fibDlcStmt vkDigest 10 55) :=
  fibDlc_accepts_10_55 vkDigest

theorem fibDlcAggrSemantics_rejects_5_6 (vkDigest : _root_.Address) :
    ¬ (fibDlcAggrSemantics vkDigest).DynamicLinkValid (fibDlcStmt vkDigest 5 6) :=
  fibDlc_rejects_5_6 vkDigest

theorem fibDlcAggrSemantics_rejects_10_54 (vkDigest : _root_.Address) :
    ¬ (fibDlcAggrSemantics vkDigest).DynamicLinkValid (fibDlcStmt vkDigest 10 54) :=
  fibDlc_rejects_10_54 vkDigest

theorem fibDlcAggrSemantics_rejects_wrong_vk (vkDigest : _root_.Address)
    {s : Ix.DynamicLink.DynamicLinkStatement} (hne : s.circuit.vkDigest ≠ vkDigest) :
    ¬ (fibDlcAggrSemantics vkDigest).DynamicLinkValid s :=
  fibDlc_rejects_wrong_vk vkDigest hne

/-- Concrete Shape-17 `AggrDerivation19` inhabitant for `K1.fib 5 = 5`. -/
theorem fibDlc_derivation19_5_5 (vkDigest : _root_.Address) :
    _root_.Aggr.AggrDerivation19 (fibDlcAggrSemantics vkDigest) fibDlcBatchClaim
      (.dynamicLinkStmt (fibDlcStmt vkDigest 5 5)) :=
  .dynamicLink (fibDlcAggrSemantics_accepts_5_5 vkDigest)

/-- Concrete Shape-17 `AggrDerivation19` inhabitant for `K1.fib 10 = 55`. -/
theorem fibDlc_derivation19_10_55 (vkDigest : _root_.Address) :
    _root_.Aggr.AggrDerivation19 (fibDlcAggrSemantics vkDigest) fibDlcBatchClaim
      (.dynamicLinkStmt (fibDlcStmt vkDigest 10 55)) :=
  .dynamicLink (fibDlcAggrSemantics_accepts_10_55 vkDigest)

/-- **Unconditional Negative Control on `AggrDerivation19`:**
NO derivation in `AggrDerivation19 (fibDlcAggrSemantics vkDigest)` can derive false `fib 5 = 6`. -/
theorem fibDlc_no_derivation19_5_6 (vkDigest : _root_.Address) :
    ¬ _root_.Aggr.AggrDerivation19 (fibDlcAggrSemantics vkDigest) fibDlcBatchClaim
      (.dynamicLinkStmt (fibDlcStmt vkDigest 5 6)) :=
  fun hD => fibDlcAggrSemantics_rejects_5_6 vkDigest (_root_.Aggr.aggrDerivation19_dynamicLink_sound hD)

/-- Concrete `EvalAssumption` leaf for `Prog::main0(x) = y` at type address `typ`. -/
def fibDlcEvalAsm (x y : FibG) (typ : _root_.Address) : Ix.DynamicLink.EvalAssumption where
  lhs := fibWordAddr x
  rhs := fibWordAddr y
  typ := typ
  circuit? := none

/-- Concrete canonical `LinkedCircuitEntry` for `FibCert` at `vkDigest`. -/
def fibDlcLinkedEntry (vkDigest targetConst certConst evalType spec binding : _root_.Address) :
    Ix.DynamicLink.LinkedCircuitEntry where
  vkDigest := vkDigest
  entryIdx := fibDlcEntryIdx
  codec := .rawWords
  targetConst := targetConst
  certConst := certConst
  evalType := evalType
  spec := spec
  binding := binding

/-- **Concrete Shape-18 Mode-3a (`dischargeEvalViaDynamicLink`) Non-Vacuity Witness:**
discharges the concrete `EvalAssumption` `fib 5 = 5` using our Shape-17 `FibCert` derivation,
transitioning validator `10 → 12` (`.evalAssumed → .linked`) and recording the canonical
`LinkedCircuitEntry` into `LinkedAfter`! -/
theorem fibDlc_mode3a_derivation19_5_5 (vkDigest targetConst certConst evalType spec : _root_.Address) :
    let entry := fibDlcLinkedEntry vkDigest targetConst certConst evalType spec vkDigest
    _root_.Aggr.AggrDerivation19 (fibDlcAggrSemantics vkDigest) fibDlcBatchClaim
      (.checkEnv (.linked vkDigest)
        (fun x => x = vkDigest) (fun _ => False) (fun _ => False)
        (fun _ => False) (fun l => l = entry)) := by
  dsimp only
  let e₀ := fibDlcEvalAsm 5 5 evalType
  let entry := fibDlcLinkedEntry vkDigest targetConst certConst evalType spec vkDigest
  let bridge : Ix.DynamicLink.BridgeBinding := {
    spec := spec
    binding := vkDigest
    targetConst := targetConst
    codec := .rawWords
    certConst := certConst
  }
  have hLeaf : _root_.Aggr.LeafValid19 (fibDlcAggrSemantics vkDigest) (.evalAssumed vkDigest)
      (fun x => x = vkDigest) (fun _ => False) (fun _ => False) (fun e => e = e₀) := {
    unlinked := rfl
    disjoint := fun _ _ hF => hF
    checked_under_cond := fun _ _ hx _ _ _ => hx
    closed := fun _ _ _ hDep => False.elim hDep
  }
  have hChildDL : _root_.Aggr.AggrDerivation19 (fibDlcAggrSemantics vkDigest) fibDlcBatchClaim
      (.dynamicLinkStmt (fibDlcBridgedStmt vkDigest 5 5 bridge)) :=
    .dynamicLink (fibDlc_accepts_5_5 vkDigest)
  have hRem : _root_.Aggr.EvalRemoveRel (fun e => e = e₀) (fun _ => False) e₀ := {
    removed_mem := rfl
    removed_not_after := fun h => h
    before_iff := fun e => ⟨fun he => Or.inl he, fun h => h.elim id False.elim⟩
  }
  have hRec : (fibDlcAggrSemantics vkDigest).LinkedRecords
      (fibDlcBridgedStmt vkDigest 5 5 bridge) vkDigest e₀ entry :=
    ⟨rfl, rfl, rfl, rfl, rfl, 5, 5, rfl, rfl, rfl⟩
  have hMerge : _root_.Aggr.LinkedMergeRel (fun _ => False) entry (fun l => l = entry) :=
    fun _ => ⟨fun h => Or.inr h, fun h => h.elim False.elim id⟩
  exact .dischargeEvalViaDynamicLink (mode := .evalAssumed vkDigest) rfl
    (.leaf hLeaf) hChildDL hRem hRec hMerge

/-- **Concrete `PinnedAcceptedAggrTree` Constructor at `K1.fib 5 = 5`:**
given ANY pinned, security-envelope-compliant external Multi-STARK child proof `wExt`,
constructs an explicit `PinnedAcceptedAggrTree` rooted at `.dynamicLinkStmt (fibDlcStmt vk 5 5)`
for `vk = Address.blake3Pure (byteListToByteArray wExt.vkBytes)`. -/
def fibDlc_pinnedTree_5_5 {wExt : AggregatePure.ChildProofWitness}
    (hPin : AggregateSpec.PinnedChildProof wExt)
    (hEnv : Ix.Cert.Aggr.Shape17SecurityEnvelopeOk
      (AggregateSpec.toStarkParams (StarkWire.readSystem wExt.vkBytes).val.params)) :
    let vk := AggregateSpec.blake3Addr32 (CompressWrapSpec.byteListToByteArray wExt.vkBytes)
    AggregateSpec.PinnedAcceptedAggrTree (fibDlcAggrSemantics vk) fibDlcBatchClaim
      (.dynamicLinkStmt (fibDlcStmt vk 5 5)) :=
  .dynamicLink hPin hEnv rfl none (fun h => nomatch h) (fibDlcAggrSemantics_accepts_5_5 _)

/-- **Concrete `PinnedAcceptedAggrTree` Constructor at `K1.fib 10 = 55`.** -/
def fibDlc_pinnedTree_10_55 {wExt : AggregatePure.ChildProofWitness}
    (hPin : AggregateSpec.PinnedChildProof wExt)
    (hEnv : Ix.Cert.Aggr.Shape17SecurityEnvelopeOk
      (AggregateSpec.toStarkParams (StarkWire.readSystem wExt.vkBytes).val.params)) :
    let vk := AggregateSpec.blake3Addr32 (CompressWrapSpec.byteListToByteArray wExt.vkBytes)
    AggregateSpec.PinnedAcceptedAggrTree (fibDlcAggrSemantics vk) fibDlcBatchClaim
      (.dynamicLinkStmt (fibDlcStmt vk 10 55)) :=
  .dynamicLink hPin hEnv rfl none (fun h => nomatch h) (fibDlcAggrSemantics_accepts_10_55 _)

/-- **Unconditional Negative Control on `PinnedAcceptedAggrTree`:**
NO external proof can construct a `PinnedAcceptedAggrTree` for false `fib 5 = 6`. -/
theorem fibDlc_no_pinnedTree_5_6 (vkDigest : _root_.Address) :
    IsEmpty (AggregateSpec.PinnedAcceptedAggrTree (fibDlcAggrSemantics vkDigest) fibDlcBatchClaim
      (.dynamicLinkStmt (fibDlcStmt vkDigest 5 6))) :=
  ⟨fun t => fibDlc_no_derivation19_5_6 vkDigest t.toDerivation19⟩

/-- **Direct Semantic Extraction (`PinnedAcceptedAggrTree → y.val = K1.fib x.val`):**
every `PinnedAcceptedAggrTree` rooted at `.dynamicLinkStmt (fibDlcStmt vkDigest x y)` yields
**`y.val = K1.fib x.val`** via `AggrDerivation19` + `reify_accepted_eval_trace` + `fibDlc_evalSound`. -/
theorem fibDlc_pinnedTree_eq_K1_fib (vkDigest : _root_.Address) {x y : FibG}
    (t : AggregateSpec.PinnedAcceptedAggrTree (fibDlcAggrSemantics vkDigest) fibDlcBatchClaim
      (.dynamicLinkStmt (fibDlcStmt vkDigest x y))) :
    y.val = K1.fib x.val :=
  Ix.DynamicLink.reify_accepted_eval_trace
    (R := fun a b : FibG => b.val = K1.fib a.val)
    (fibDlc_hDLTrace vkDigest _ (_root_.Aggr.aggrDerivation19_dynamicLink_sound t.toDerivation19))
    rfl
    (fibDlc_evalSound vkDigest)

/-- **Full Statement Extraction from Any `PinnedAcceptedAggrTree` Rooted at `.dynamicLinkStmt s`:**
recovers `s.circuit.vkDigest = vkDigest`, `s.circuit.entryIdx = 0`, and Goldilocks `(x, y)`
with `s.expectedMultiStarkClaim = fibDlcEncodeEval x y` and **`y.val = K1.fib x.val`**. -/
theorem fibDlc_pinnedTree_extract_stmt (vkDigest : _root_.Address)
    {s : Ix.DynamicLink.DynamicLinkStatement}
    (t : AggregateSpec.PinnedAcceptedAggrTree (fibDlcAggrSemantics vkDigest) fibDlcBatchClaim
      (.dynamicLinkStmt s)) :
    s.circuit.vkDigest = vkDigest ∧
    s.circuit.entryIdx = fibDlcEntryIdx ∧
    ∃ x y : FibG,
      s.expectedMultiStarkClaim = fibDlcEncodeEval x y ∧
      y.val = K1.fib x.val := by
  have hValid : (fibDlcAggrSemantics vkDigest).DynamicLinkValid s :=
    _root_.Aggr.aggrDerivation19_dynamicLink_sound t.toDerivation19
  have hTrace := fibDlc_hDLTrace vkDigest s hValid
  obtain ⟨hVk, hIdx, x, y, hEnc, _⟩ := hValid
  have hBridge : Ix.DynamicLink.PropSound (fibDlcTraceRelation vkDigest)
      s.circuit.vkDigest s.circuit.entryIdx fibDlcEncodeProp (fun p => p.2.val = K1.fib p.1.val) := by
    rw [hVk, hIdx]
    exact fibDlc_propSound vkDigest
  exact ⟨hVk, hIdx, x, y, hEnc,
    Ix.DynamicLink.reify_accepted_prop_trace
      (P := fun p : FibG × FibG => p.2.val = K1.fib p.1.val) (x := (x, y))
      hTrace hEnc.symm hBridge⟩

/-- **Concrete Non-Vacuity & Soundness Bundle (`FibDlcWitnessFacts`):**
packages Tier-1 `EvalSound` (`y.val = K1.fib x.val`), Tier-1 `PropSound`, kernel-verified
positive inhabitation (`fib 0 = 0`, `fib 1 = 1`, `fib 5 = 5`, `fib 10 = 55`), and negative
rejection (`fib 5 ≠ 6`, `fib 10 ≠ 54`) into a single reusable conclusion component. -/
def FibDlcWitnessFacts (vkDigest : _root_.Address) : Prop :=
  Ix.DynamicLink.EvalSound (fibDlcTraceRelation vkDigest) vkDigest fibDlcEntryIdx
    fibDlcEncodeEval (fun x y => y.val = K1.fib x.val) ∧
  Ix.DynamicLink.PropSound (fibDlcTraceRelation vkDigest) vkDigest fibDlcEntryIdx
    fibDlcEncodeProp (fun p => p.2.val = K1.fib p.1.val) ∧
  (fibDlcAggrSemantics vkDigest).DynamicLinkValid (fibDlcStmt vkDigest 0 0) ∧
  (fibDlcAggrSemantics vkDigest).DynamicLinkValid (fibDlcStmt vkDigest 1 1) ∧
  (fibDlcAggrSemantics vkDigest).DynamicLinkValid (fibDlcStmt vkDigest 5 5) ∧
  (fibDlcAggrSemantics vkDigest).DynamicLinkValid (fibDlcStmt vkDigest 10 55) ∧
  ¬ (fibDlcAggrSemantics vkDigest).DynamicLinkValid (fibDlcStmt vkDigest 5 6) ∧
  ¬ (fibDlcAggrSemantics vkDigest).DynamicLinkValid (fibDlcStmt vkDigest 10 54)

/-- Unconditional proof of `FibDlcWitnessFacts vkDigest` for every pinned `vkDigest : Address`. -/
theorem fibDlcWitnessFacts (vkDigest : _root_.Address) : FibDlcWitnessFacts vkDigest :=
  ⟨fibDlc_evalSound vkDigest,
   fibDlc_propSound vkDigest,
   fibDlcAggrSemantics_accepts_0_0 vkDigest,
   fibDlcAggrSemantics_accepts_1_1 vkDigest,
   fibDlcAggrSemantics_accepts_5_5 vkDigest,
   fibDlcAggrSemantics_accepts_10_55 vkDigest,
   fibDlcAggrSemantics_rejects_5_6 vkDigest,
   fibDlcAggrSemantics_rejects_10_54 vkDigest⟩

/-- **Zero-Parameter Closed Non-Vacuity Package (`fibDlc_concrete_nonvacuity_summary`):**
instantiates the entire Shape-17 `DynamicLink` interface at `fibDlcCanonicalVkDigest` with
ZERO hypotheses and ZERO free parameters, proving simultaneously:
1. Tier-1 `EvalSound` (`y.val = K1.fib x.val`) and `PropSound` from `FibCert.fibPlanMod.checkMemo`,
2. the `hDLTrace` bridge from `fibDlcAggrSemantics` to `fibDlcTraceRelation`,
3. positive kernel-verified inhabitation at `K1.fib 5 = 5` (both `DynamicLinkValid` and `AggrDerivation19`),
4. negative controls ruling out false `fib 5 = 6` at `DynamicLinkValid`, `AggrDerivation19`,
   and `PinnedAcceptedAggrTree` (`IsEmpty`), and
5. the exact biconditional `fibDlcTraceRelation ... (fibDlcEncodeEval 5 y) ↔ y = 5`. -/
theorem fibDlc_concrete_nonvacuity_summary :
    FibDlcWitnessFacts fibDlcCanonicalVkDigest ∧
    (∀ s : Ix.DynamicLink.DynamicLinkStatement,
      (fibDlcAggrSemantics fibDlcCanonicalVkDigest).DynamicLinkValid s →
      fibDlcTraceRelation fibDlcCanonicalVkDigest s.circuit.vkDigest s.circuit.entryIdx
        s.expectedMultiStarkClaim) ∧
    _root_.Aggr.AggrDerivation19 (fibDlcAggrSemantics fibDlcCanonicalVkDigest) fibDlcBatchClaim
      (.dynamicLinkStmt (fibDlcStmt fibDlcCanonicalVkDigest 5 5)) ∧
    ¬ _root_.Aggr.AggrDerivation19 (fibDlcAggrSemantics fibDlcCanonicalVkDigest) fibDlcBatchClaim
      (.dynamicLinkStmt (fibDlcStmt fibDlcCanonicalVkDigest 5 6)) ∧
    IsEmpty (AggregateSpec.PinnedAcceptedAggrTree (fibDlcAggrSemantics fibDlcCanonicalVkDigest)
      fibDlcBatchClaim (.dynamicLinkStmt (fibDlcStmt fibDlcCanonicalVkDigest 5 6))) ∧
    (∀ y : FibG,
      fibDlcTraceRelation fibDlcCanonicalVkDigest fibDlcCanonicalVkDigest fibDlcEntryIdx
        (fibDlcEncodeEval 5 y) ↔ y = 5) :=
  ⟨fibDlcWitnessFacts fibDlcCanonicalVkDigest,
   fibDlc_hDLTrace fibDlcCanonicalVkDigest,
   fibDlc_derivation19_5_5 fibDlcCanonicalVkDigest,
   fibDlc_no_derivation19_5_6 fibDlcCanonicalVkDigest,
   fibDlc_no_pinnedTree_5_6 fibDlcCanonicalVkDigest,
   fibDlc_5_iff fibDlcCanonicalVkDigest⟩

/-- **Production `AggregateSpec.compiledShardedAggrSemantics` Plug-In (`compiledShardedAggrSemantics_fibDlc_witness`):**
instantiates production `AggregateSpec.compiledShardedAggrSemantics` with `DynamicLinkValid :=
fibDlcStatementValid vkDigest`, `LinkedRecords := FibLinkedRecords vkDigest`, `LinkHolds :=
FibLinkHolds vkDigest`, `EvalHolds := FibEvalHolds`, and `hLinkSound := fibLinkSound vkDigest`,
proving that it satisfies `hDLTrace`, accepts `K1.fib 5 = 5`, and rejects false `fib 5 = 6`. -/
theorem compiledShardedAggrSemantics_fibDlc_witness.{u}
    (vkDigest : _root_.Address)
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (V : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (seeds : List _root_.Address)
    (Dep : _root_.Address → _root_.Address → Prop)
    (AxHolds : _root_.Address → _root_.Address → Prop)
    (shardCount : Nat → Nat)
    (shardResidual : Nat → Nat → Ix.Cert.MultiStark.K)
    (messagesAccFn : Nat → Ix.Cert.MultiStark.K)
    (hBatchSound : ∀ (batchId : Nat) (mode : _root_.Aggr.ValidatorMode _root_.Address)
      (S A Ax : _root_.Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop),
      Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId)
        (_root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        Ix.Cert.Aggr.kResidualMonoid.zero →
      (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
        (_root_.Address → Prop) → (_root_.Address → Prop) →
        (Ix.DynamicLink.EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S A Ax EvalA →
      ((mode.bindingCond (fun b => b = b₀) → ∀ x, S x →
          Ix.Cert.Aggr.ConditionalCheckedWithLinks AxHolds FibEvalHolds (FibLinkHolds vkDigest)
            (fun _ x => x ∈ seeds →
              AggregateSpec.CompiledShardedKernelModel.{u} V hashedBlobs refs b₀ seeds)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S x → Dep x y → S y ∨ A y))) :
    let sem := AggregateSpec.compiledShardedAggrSemantics.{u} cfg V hashedBlobs refs b₀ seeds
      Dep AxHolds FibEvalHolds (FibLinkHolds vkDigest) (fun b k => b = k)
      (fibDlcStatementValid vkDigest) (FibLinkedRecords vkDigest) (fibLinkSound vkDigest)
      (fun h => by subst h; exact id) (fun h => by subst h; exact id) (fun h => by subst h; exact id)
      shardCount shardResidual messagesAccFn hBatchSound
    (∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      fibDlcTraceRelation vkDigest s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim) ∧
    sem.DynamicLinkValid (fibDlcStmt vkDigest 5 5) ∧
    ¬ sem.DynamicLinkValid (fibDlcStmt vkDigest 5 6) :=
  ⟨fun _ h => h, fibDlc_accepts_5_5 vkDigest, fibDlc_rejects_5_6 vkDigest⟩

end ConcreteFibAggrSemantics

/-! ## Section 3: Concrete `FibCert` Failure Events (`PcdFibDlcVSetFails`, `FrontendPcdFibDlcVSetFails`) & Exact Equivalences -/

section ConcreteFibDlcEvents

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.MultiStark
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionIx
open IxCCAiur.Frontend.CompiledEndToEnd (FrontendIxVMComposedConclusion)
open Refine.EndToEnd.CompiledIxVMAggrE2E Refine.EndToEnd.CompiledIxVMDlcOuterE2E

universe u

/-- **Root- & Leaf-Linked Concrete `FibCert` (`K1.fib`) Shape-17 Failure Disjunct
(`PcdFibDlcRootFails`):**
binds an adversary-supplied bridged/leaf-bearing Shape-17 aggregation tree `tW` directly to `n₀.2.1`
(`PcdRootAggrClaims`) and depth-`≤ d` kind-0 compiled-IxVM leaves (`PcdAggrTreeLeavesInPcd`), and
folds the concrete `FibCert` specialization (`s.circuit.vkDigest = vkDigest`,
`s.circuit.entryIdx = fibDlcEntryIdx`, exact `fibDlcEncodeEval x y` decoding, and
`y.val = K1.fib x.val`) directly inside the root-linked predicate — eliminating BOTH disconnected
`∨ False` disjuncts! -/
def PcdFibDlcRootFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vkDigest : _root_.Address)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  let sem := fibDlcAggrSemantics vkDigest
  ∃ (s : Ix.DynamicLink.DynamicLinkStatement)
    (allowedDig outDig : StarkWire.Digest32Words)
    (tbl : List ByteArray) (tW : AggregatePure.AggrTreeWitness)
    (ctxNL : PcdAggrNonLeafCtx hΩ sem fibDlcBatchClaim allowedDig tbl (AggregateSpec.TreeUsesChild tW)),
    PcdRootAggrClaims n₀ allowedDig outDig ∧
    AggregatePure.verifyAggregateRoot allowedDig outDig tW = 1 ∧
    AggregateSpec.AggrTreeCovered tbl tW ∧
    AggregateSpec.AllTreeChildrenPinnedAdmissible tW ∧
    PcdAggrTreeLeavesInPcd kA kV idxV ch n₀ d l allowedDig tW ∧
    (∃ (w : AggregatePure.ChildProofWitness) (ap : AggregatePure.AllowedParams)
       (dig : StarkWire.Digest32Words),
       AggregateSpec.TreeUsesChild tW w ∧
       AggregateSpec.ChildDigestAccepted 0 ap allowedDig w dig) ∧
    ctxNL.dec.stmtOfDigest outDig = .dynamicLinkStmt s ∧
    ¬ (Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem fibDlcBatchClaim (.dynamicLinkStmt s)) ∧
       _root_.Aggr.AggrDerivation19 sem fibDlcBatchClaim (.dynamicLinkStmt s) ∧
       _root_.Aggr.AggrNodeHolds sem (.dynamicLinkStmt s) ∧
       sem.DynamicLinkValid s ∧
       s.circuit.vkDigest = vkDigest ∧
       s.circuit.entryIdx = fibDlcEntryIdx ∧
       (∃ x y : FibG,
         s.expectedMultiStarkClaim = fibDlcEncodeEval x y ∧
         y.val = K1.fib x.val) ∧
       (∀ x y : FibG,
         s.expectedMultiStarkClaim = fibDlcEncodeEval x y →
         y.val = K1.fib x.val) ∧
       (∀ (α β : Type) (encode : α → β → Array UInt64) (R : α → β → Prop) (x : α) (y : β),
         encode x y = s.expectedMultiStarkClaim →
         Ix.DynamicLink.EvalSound (fibDlcTraceRelation vkDigest) s.circuit.vkDigest
           s.circuit.entryIdx encode R →
         R x y) ∧
       (∀ (α : Type) (encode : α → Array UInt64) (P : α → Prop) (x : α),
         encode x = s.expectedMultiStarkClaim →
         Ix.DynamicLink.PropSound (fibDlcTraceRelation vkDigest) s.circuit.vkDigest
           s.circuit.entryIdx encode P →
         P x))

/-- **Concrete `FibCert` Shape-17 DLC + `VSet.{u}` + `TopoShardOrdered` Depth-`d` Failure Event
(`PcdFibDlcVSetFails`):**
combines `CompiledIxVMVSetFullConsumerFails` (as `Or.inl`) and sharded `TopoShardOrdered` gluing.

Note (`IX-5`): The former third disjunct (`PcdFibDlcRootFails`, quantifying existentially over
`PcdAggrNonLeafCtx` / `verifyAggregateRoot = 1`) has been dropped to match `PcdDynamicLinkVSetFails`
so this failure event carries no unextracted root-context disjunct; extraction from `ix_aggr`
execution to `verifyAggregateRoot = 1` is deferred to Wave 4. Positional parameter `_vkDigest` is
preserved for downstream signature compatibility. -/
def PcdFibDlcVSetFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (_vkDigest : _root_.Address)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l ∨
  (∃ (bindRef : ByteArray) (b : _root_.Address)
      (shardSpecs : List (ByteArray × Ix.Claim)),
      PcdShardedPartitionWitness kA kV idxV ch n₀ d l bindRef b shardSpecs ∧
      (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
          (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
        shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
        IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
        IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet.{u} pBind b shards) ∧
      ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs)

/-- Pointwise equivalence between folded `PcdFibDlcRootFails` and `PcdDynamicLinkRootFails`
instantiated at `(fibDlcTraceRelation vkDigest, fibDlcAggrSemantics vkDigest, fibDlcBatchClaim)`. -/
theorem pcdFibDlcRootFails_iff_dynamicLinkRootFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vkDigest : _root_.Address) (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) :
    PcdFibDlcRootFails hΩ vkDigest kA kV idxV ch n₀ d l ↔
    PcdDynamicLinkRootFails hΩ
      (fibDlcTraceRelation vkDigest) (fibDlcAggrSemantics vkDigest) fibDlcBatchClaim
      kA kV idxV ch n₀ d l := by
  constructor
  · rintro ⟨s, allowedDig, outDig, tbl, tW, ctxNL, hRoot, hok, hcov, hadm, hLeaves, hBridged,
      hStmt, hNotFib⟩
    refine ⟨s, allowedDig, outDig, tbl, tW, ctxNL, hRoot, hok, hcov, hadm, hLeaves, hBridged,
      hStmt, fun ⟨⟨t⟩, hDeriv, hHolds, hValid, hEval, hProp⟩ => ?_⟩
    obtain ⟨hVk, hIdx, x₀, y₀, hEnc₀, hFib₀⟩ := fibDlc_pinnedTree_extract_stmt vkDigest t
    refine hNotFib ⟨⟨t⟩, hDeriv, hHolds, hValid, hVk, hIdx, ⟨x₀, y₀, hEnc₀, hFib₀⟩, ?_, hEval, hProp⟩
    intro x y hEnc
    obtain ⟨rfl, rfl⟩ := fibDlcEncodeEval_inj (hEnc₀.symm.trans hEnc)
    exact hFib₀
  · rintro ⟨s, allowedDig, outDig, tbl, tW, ctxNL, hRoot, hok, hcov, hadm, hLeaves, hBridged,
      hStmt, hNotDL⟩
    exact ⟨s, allowedDig, outDig, tbl, tW, ctxNL, hRoot, hok, hcov, hadm, hLeaves, hBridged,
      hStmt, fun ⟨ht, hDeriv, hHolds, hValid, _, _, _, _, hEval, hProp⟩ =>
        hNotDL ⟨ht, hDeriv, hHolds, hValid, hEval, hProp⟩⟩

theorem pcdFibDlcVSetFails_iff (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vkDigest : _root_.Address) (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) :
    PcdFibDlcVSetFails hΩ vkDigest kA kV idxV ch n₀ d l ↔
    PcdDynamicLinkVSetFails hΩ
      (fibDlcTraceRelation vkDigest) (fibDlcAggrSemantics vkDigest) fibDlcBatchClaim
      kA kV idxV ch n₀ d l := by
  unfold PcdFibDlcVSetFails PcdDynamicLinkVSetFails
  exact Iff.rfl

theorem pcdFibDlcVSetFails_eq (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vkDigest : _root_.Address) (kA kV : Key) (idxV : ℕ) :
    PcdFibDlcVSetFails hΩ vkDigest kA kV idxV =
    PcdDynamicLinkVSetFails hΩ
      (fibDlcTraceRelation vkDigest) (fibDlcAggrSemantics vkDigest) fibDlcBatchClaim
      kA kV idxV := by
  funext ch n₀ d l
  exact propext (pcdFibDlcVSetFails_iff hΩ vkDigest kA kV idxV ch n₀ d l)

/-- Deterministic tree soundness directly for `PcdFibDlcVSetFails`. -/
theorem not_pcdFibDlcVSetFails_of_not_fullFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vkDigest : _root_.Address) {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l) :
    ¬ PcdFibDlcVSetFails hΩ vkDigest kA kV idxV ch n₀ d l := by
  rw [pcdFibDlcVSetFails_iff]
  exact not_pcdDynamicLinkVSetFails_of_not_fullFails hΩ (fibDlc_hDLTrace vkDigest) hNotFails

/-- **Concrete 4-Stage Frontend + `FibCert` Shape-17 DLC Failure Event
(`FrontendPcdFibDlcVSetFails`):**
combines `PcdFibDlcVSetFails` (with ZERO `∨ False` disjuncts) with tree-wide
`FrontendIxVMComposedConclusion hΩ dF dV` across all verified compiled-IxVM leaves at depth `≤ d`. -/
def FrontendPcdFibDlcVSetFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vkDigest : _root_.Address)
    (entryIdxF : ℕ) (claimsF : ByteArray)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  PcdFibDlcVSetFails hΩ vkDigest kA kV idxV ch n₀ d l ∨
  (∃ (dF : Digest16) (p : List ℕ) (n : ByteNode) (dV : Digest16),
    ClaimsFor entryIdxF dF claimsF ∧
    p.length ≤ d ∧ nodeAt ch l n₀ p = some n ∧ IsVmNode kA kV n ∧
    ClaimsFor idxV dV n.2.1 ∧
    ¬ FrontendIxVMComposedConclusion hΩ dF dV)

theorem frontendPcdFibDlcVSetFails_iff (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vkDigest : _root_.Address)
    (entryIdxF : ℕ) (claimsF : ByteArray) (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) :
    FrontendPcdFibDlcVSetFails hΩ vkDigest entryIdxF claimsF kA kV idxV ch n₀ d l ↔
    FrontendPcdDynamicLinkVSetFails hΩ
      (fibDlcTraceRelation vkDigest) (fibDlcAggrSemantics vkDigest) fibDlcBatchClaim
      entryIdxF claimsF kA kV idxV ch n₀ d l := by
  unfold FrontendPcdFibDlcVSetFails FrontendPcdDynamicLinkVSetFails
  rw [pcdFibDlcVSetFails_iff]

theorem frontendPcdFibDlcVSetFails_eq (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vkDigest : _root_.Address) (entryIdxF : ℕ) (kA kV : Key) (idxV : ℕ) :
    (fun claimsF => FrontendPcdFibDlcVSetFails hΩ vkDigest entryIdxF claimsF kA kV idxV) =
    (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ
      (fibDlcTraceRelation vkDigest) (fibDlcAggrSemantics vkDigest) fibDlcBatchClaim
      entryIdxF claimsF kA kV idxV) := by
  funext claimsF ch n₀ d l
  exact propext (frontendPcdFibDlcVSetFails_iff hΩ vkDigest entryIdxF claimsF kA kV idxV ch n₀ d l)

/-! ### Finding 48 Anti-Vacuity & Forged-Root Refutability Controls for `PcdFibDlcVSetFails` -/

/-- **Root-Linkage Control (`not_pcdFibDlcRootFails_empty_claims`):**
a PCD root with empty claims bytes (`n₀.2.1 = ByteArray.empty`) CANNOT satisfy
`PcdFibDlcRootFails`. -/
theorem not_pcdFibDlcRootFails_empty_claims (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vkDigest : _root_.Address) {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hEmpty : n₀.2.1 = ByteArray.empty) :
    ¬ PcdFibDlcRootFails hΩ vkDigest kA kV idxV ch n₀ d l := by
  rintro ⟨_, _, _, _, _, _, hRoot, _, _, _, _, _, _, _⟩
  exact not_pcdRootAggrClaims_empty hEmpty hRoot

/-- **Constructive Forged-Root Refutability Control (`pcdFibDlcRootFails_of_forged_fib_5_6`,
ZERO `ctxNL` Hypothesis):**
on concrete `FibCert` (`fibDlcAggrSemantics vkDigest`), ANY forged bridged Shape-17 root
claiming false `fib 5 = 6` (`fibDlcBridgedStmt vkDigest 5 6 bridge`) over a finite witness table
satisfying `Blake3BindingOn tbl` with a forged kind-0 leaf in `tW` constructively triggers
`PcdFibDlcRootFails` (refuting `∨ False` directly on `fib 5 = 6`)! -/
theorem pcdFibDlcRootFails_of_forged_fib_5_6 (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vkDigest : _root_.Address) (bridge : Ix.DynamicLink.BridgeBinding)
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    {allowedDig outDig : StarkWire.Digest32Words}
    {tbl : List ByteArray} {tW : AggregatePure.AggrTreeWitness}
    (hB : AggregateSpec.Blake3BindingOn tbl)
    (hRoot : PcdRootAggrClaims n₀ allowedDig outDig)
    (hok : AggregatePure.verifyAggregateRoot allowedDig outDig tW = 1)
    (hcov : AggregateSpec.AggrTreeCovered tbl tW)
    (hadm : AggregateSpec.AllTreeChildrenPinnedAdmissible tW)
    (hLeaves : PcdAggrTreeLeavesInPcd kA kV idxV ch n₀ d l allowedDig tW)
    (hForgedLeaf : ∃ (w : AggregatePure.ChildProofWitness) (ap : AggregatePure.AllowedParams)
        (dig : StarkWire.Digest32Words),
        AggregateSpec.TreeUsesChild tW w ∧
        AggregateSpec.ChildDigestAccepted 0 ap allowedDig w dig ∧
        ∀ dd : Digest16, digest32OfDigest16 dd = dig →
          ¬ IxVMVSetFullLeafConclusion hΩ dd)
    (hStmt : (AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest outDig =
      .dynamicLinkStmt (fibDlcBridgedStmt vkDigest 5 6 bridge)) :
    PcdFibDlcRootFails hΩ vkDigest kA kV idxV ch n₀ d l := by
  obtain ⟨w, ap, dig, hUse, hChild, hNoConc⟩ := hForgedLeaf
  have hNotHold : ¬ TreeLeafConclusionsHold hΩ allowedDig (AggregateSpec.TreeUsesChild tW) := by
    intro hHold
    obtain ⟨dd, hDig, hConc⟩ := hHold hUse hChild
    exact hNoConc dd hDig hConc
  exact
    ⟨fibDlcBridgedStmt vkDigest 5 6 bridge, allowedDig, outDig, tbl, tW,
      PcdAggrNonLeafCtx.ofCanonicalForged hB rfl hNotHold,
      hRoot, hok, hcov, hadm, hLeaves, ⟨w, ap, dig, hUse, hChild⟩, hStmt,
      fun hGood =>
        (by decide : (6 : FibG).val ≠ K1.fib (5 : FibG).val)
          (hGood.2.2.2.2.2.2.2.1 (5 : FibG) (6 : FibG)
            (fibDlcBridgedStmt_expectedMultiStarkClaim vkDigest 5 6 bridge))⟩

/-- **Anti-`∨ False` Non-Equivalence Control (`frontendPcdFibDlcVSetFails_not_equiv_fullFails`):**
proves `FrontendPcdFibDlcVSetFails` is strictly stronger than `CompiledIxVMVSetFullConsumerFails`
alone whenever a frontend claim `dF` breaks `FrontendIxVMComposedConclusion hΩ dF dV` against a
valid compiled-IxVM leaf while `¬ CompiledIxVMVSetFullConsumerFails` holds. -/
theorem frontendPcdFibDlcVSetFails_not_equiv_fullFails
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vkDigest : _root_.Address) {entryIdxF : ℕ} {claimsF : ByteArray}
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    {dF dV : Digest16} {p : List ℕ} {n : ByteNode}
    (hNotFull : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l)
    (hclF : ClaimsFor entryIdxF dF claimsF)
    (hp : p.length ≤ d) (hn : nodeAt ch l n₀ p = some n)
    (hVm : IsVmNode kA kV n) (hclV : ClaimsFor idxV dV n.2.1)
    (hNotComp : ¬ FrontendIxVMComposedConclusion hΩ dF dV) :
    ¬ (FrontendPcdFibDlcVSetFails hΩ vkDigest entryIdxF claimsF kA kV idxV ch n₀ d l ↔
       CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l) :=
  fun hIff => hNotFull (hIff.mp (Or.inr ⟨dF, p, n, dV, hclF, hp, hn, hVm, hclV, hNotComp⟩))

end ConcreteFibDlcEvents

/-! ## Section 4: Closed Concrete `FibCert` DLC E2E Capstones (Inner PCD, 3-Stage Outer STARK, 4-Stage Frontend + Outer STARK, & Multi-Hop `LeanTiling2V1`) -/

section ConcreteFibDlcE2E

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed Cryptix.CertiFRI.P3.CompactZkTransfer
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch compactSingleOf)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (AcceptedBatchInWithCap rootChecksFields16B)
open IxCCAiur.Frontend (verifyElabIxonLitePure)
open IxCCAiur.Frontend.CompiledEndToEnd
  (CertifiedFrontendLinkedBelow CompiledElabIxonLiteConclusion FrontendIxVMComposedConclusion)
open Refine.Outer (OuterMirrorLenientHolds)
open Refine.EndToEnd.CompiledIxVMAggrE2E Refine.EndToEnd.CompiledIxVMOuterE2E Refine.EndToEnd.FrontendOuterE2E
open Refine.EndToEnd.CompiledIxVMDlcOuterE2E Refine.EndToEnd.ConstructiveMultiHopE2E
open Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E

universe u

/-! ### Part 4A: Production Handwritten Aggregator (`MultiStark.aggregateProgram`) — Inner PCD, 3-Stage Outer STARK, 4-Stage Frontend + Outer STARK, & Multi-Hop E2E -/

section HandwrittenAggr

variable (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
variable (vkDigest : _root_.Address)
variable {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
variable (hdecA : decodeKey vkA = some kA)
variable (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
variable (hsA : kA.toPinnedSystem = some sysA)
variable {rowCap : Nat}
variable {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
variable {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
variable {frontOpts : FrontOptions} {fr : Front}
variable (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
variable {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
variable {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
variable {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
variable (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
  false false false compression fuelErase fuelEraseMin deadFieldErase
  constFold partialEvalTargeted true true false profileRows = .ok l)
variable (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
  none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
variable {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
variable (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
variable (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
  ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
    [encVerifyParams transCIds p,
     .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
    .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
variable {bindSlope bindSlack maxDepth : Nat}
variable (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
  l.prepared.environment.source bindSlope bindSlack maxDepth)
variable (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
variable {groupsV : List (String × List String)}
variable {idV : String → Except String Nat}
variable {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
variable {exV : Aiur.Execution.Export Fp} {idxV : Nat}
variable {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
variable {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
variable (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
variable (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
variable (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
variable (hsV : kV.toPinnedSystem = some sysV)
variable (hdecV : decodeKey vkV = some kV)
variable (hfixedV : Pinned.noFixedOk kV = false)
variable (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
variable (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
variable (hDepthCap :
  groupedCallDepth rowCap
    certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
variable (hHfuel :
  checkStaticHfuelParametric false rowCap fuelEraseMin
    certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth
    bindSlope bindSlack
    (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
    (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
    (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      rowCap)
    0 constFold = true)

include hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel

/-- **Closed Concrete `FibCert` Shape-17 DLC Inner 123-Bit Depth-`d` PCD Headline
(Production Handwritten Aggregator `MultiStark.aggregateProgram`):**
ZERO abstract `accepts`, `sem`, `batchClaim`, or `hDLTrace` parameters! Bundles
`FibDlcWitnessFacts vkDigest` with the 123-bit PCD soundness bound ruling out `PcdFibDlcVSetFails`. -/
theorem compiled_ixvm_driver_handwritten_aggr_fibDlc_bits_123_strict_withCap (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := fibDlcTraceRelation vkDigest)
      (sem := fibDlcAggrSemantics vkDigest)
      (batchClaim := fibDlcBatchClaim)
      (fibDlc_hDLTrace vkDigest)
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  rw [← pcdFibDlcVSetFails_eq hΩ vkDigest kA kV idxV] at hInner
  exact ⟨fibDlcWitnessFacts vkDigest, hMod, hAstA, hAstRec, hpinV_facts, hInner⟩

/-! #### 3-Stage Outer STARK E2E (`FibCert` Concrete Shape-17 DLC × Handwritten Aggregator) -/

/-- **Closed Concrete 3-Stage Transparent `OuterCompact` (`OuterMirrorLenientHolds`) →
Handwritten Aggregator → Compiled IxVM (`FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_ixvm_outer_compact_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO OuterMirrorLenientHolds
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) := by
  have h := compiled_ixvm_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    hP hpre LO hret hsysO hckO hwO hrootO hkcO s₀
  rw [← pcdFibDlcVSetFails_eq hΩ vkDigest kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 3-Stage Pinned-VK `--stark-zk` `OuterZkCompact` →
Handwritten Aggregator → Compiled IxVM (`FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO OuterMirrorLenientHolds
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) := by
  have h := compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    LO hret hacc hkO hdecO hsysO hTO hRootO s₀
  rw [← pcdFibDlcVSetFails_eq hΩ vkDigest kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 3-Stage Constructive Bridge-Free Transparent `LeanTiling2V1` Option C
(`SingleCircuit`) → Handwritten Aggregator → Compiled IxVM (`FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_ixvm_tiling2_single_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) := by
  have h := compiled_ixvm_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO s₀
  rw [← pcdFibDlcVSetFails_eq hΩ vkDigest kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 3-Stage Constructive Bridge-Free Transparent `LeanTiling2V1` Option B
(`MixedCompact` strict) → Handwritten Aggregator → Compiled IxVM (`FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_ixvm_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) := by
  have h := compiled_ixvm_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO s₀
  rw [← pcdFibDlcVSetFails_eq hΩ vkDigest kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 3-Stage Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1`
Option C (`SingleCircuit`) → Handwritten Aggregator → Compiled IxVM (`FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) := by
  have h := compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO s₀
  rw [← pcdFibDlcVSetFails_eq hΩ vkDigest kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 3-Stage Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1`
Option B (`MixedCompact` strict) → Handwritten Aggregator → Compiled IxVM (`FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) := by
  have h := compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO s₀
  rw [← pcdFibDlcVSetFails_eq hΩ vkDigest kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-! #### Multi-Hop (`(m + 1)`-Hop, `4`-Hop, `8`-Hop) Constructive Bridge-Free `LeanTiling2V1` 3-Stage E2E (`FibCert` Shape-17 DLC × Handwritten Aggregator) -/

/-- **Closed Concrete Arbitrary `(m + 1)`-Hop Heterogeneous Constructive `LeanTiling2V1` 3-Stage E2E
(`FibCert` Shape-17 DLC × Handwritten Aggregator, 122–123 bits):**
requires `ValidMultiHopSchedule hops` (pinned multi-arity intermediate hops; terminal transparent
or `--stark-zk` hop) and delivers explicit claim-chaining (`MultiHopChainedNarrowMirrorHolds`). -/
theorem compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    (s₀ : Digest) {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) := by
  have h := compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := fibDlcTraceRelation vkDigest)
    (sem := fibDlcAggrSemantics vkDigest)
    (batchClaim := fibDlcBatchClaim)
    (fibDlc_hDLTrace vkDigest) hops hSched
  rw [← pcdFibDlcVSetFails_eq hΩ vkDigest kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete `4`-Hop (`compactFourHops = 4`) Heterogeneous Constructive `LeanTiling2V1`
3-Stage E2E (`FibCert` Shape-17 DLC × Handwritten Aggregator, 122–123 bits).** -/
theorem compiled_ixvm_4hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    (s₀ : Digest) (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    hΩ vkDigest hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ hops hSched

/-- **Closed Concrete `8`-Hop (`maxAiurHops = 8`) Heterogeneous Constructive `LeanTiling2V1`
3-Stage E2E (`FibCert` Shape-17 DLC × Handwritten Aggregator, 122–123 bits).** -/
theorem compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    (s₀ : Digest) (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    hΩ vkDigest hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ hops hSched

/-! #### 4-Stage Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Handwritten Aggregator → Outer STARK E2E (`FibCert` Shape-17 DLC) -/

section HandwrittenAggr_FourStage

variable {rowCapF : Nat} {frontF : Front} {idxF : Nat}
variable (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
  (fun d => (List.ofFn d).map .field))
variable {ptrSlopeF ptrSlackF : Nat}
variable (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
  cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
variable {groupsF : List (String × List String)}
variable {idF : String → Except String Nat}
variable {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
variable {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
variable {keyF : Key} {sysF : System Goldilocks Digest}
variable {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
variable (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
variable (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
variable (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
variable (hsysF : keyF.toPinnedSystem = some sysF)
variable (hdecF : decodeKey vkBytesF = some keyF)
variable (hkeyF : Pinned.keyOk keyF = true)
variable (hbaseF : Pinned.keyedBaseOk keyF = true)
variable (hplainF : Pinned.keyedPlainOk keyF = true)
variable (hfixedF : Pinned.noFixedOk keyF = false)
variable (hrootF : rootChecksFields16B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
variable (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
variable (hTF : fixedTraceOk sysF
  (FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
variable (hDepthCapF :
  groupedCallDepth rowCapF
    certF.compiled.inlined.program.functions.length
    certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
variable (hHfuelF :
  checkStaticHfuelParametric false rowCapF cF.minFuel
    certF.compiled.inlined.program.functions.length
    certF.compiled.inlined.maxExpandDepth
    cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
    (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
    0 = true)
variable (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
variable (hqpowF : keyF.params.queryPowBits = 20)

include cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF

/-- **Closed Concrete 4-Stage Frontend → `IxonLite` → Compiled IxVM → Handwritten Aggregator →
Transparent `OuterCompact` (`FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_frontend_outer_compact_handwritten_aggr_fibDlc_vset_e2e_bits_122_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO OuterMirrorLenientHolds
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdFibDlcVSetFails hΩ vkDigest entryIdxF claimsF kA kV idxV) := by
  have h := compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF
    hHfuelF hblF hqnF hqpowF hP hpre LO hret hsysO hckO hwO hrootO hkcO s₀
  rw [← frontendPcdFibDlcVSetFails_eq hΩ vkDigest entryIdxF kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 4-Stage Frontend → `IxonLite` → Compiled IxVM → Handwritten Aggregator →
Pinned-VK `--stark-zk` `OuterZkCompact` (`FibCert` Shape-17 DLC, 123 / 121 bits).** -/
theorem compiled_frontend_outer_zk_pinnedVk_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO OuterMirrorLenientHolds
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdFibDlcVSetFails hΩ vkDigest entryIdxF claimsF kA kV idxV) := by
  have h := compiled_frontend_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF
    hHfuelF hblF hqnF hqpowF LO hret hacc hkO hdecO hsysO hTO hRootO s₀
  rw [← frontendPcdFibDlcVSetFails_eq hΩ vkDigest entryIdxF kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 4-Stage Frontend → `IxonLite` → Compiled IxVM → Handwritten Aggregator →
Constructive Bridge-Free Transparent `LeanTiling2V1` Option C (`SingleCircuit`, `FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_122_strict_withCap
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdFibDlcVSetFails hΩ vkDigest entryIdxF claimsF kA kV idxV) := by
  have h := compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF
    hHfuelF hblF hqnF hqpowF hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO s₀
  rw [← frontendPcdFibDlcVSetFails_eq hΩ vkDigest entryIdxF kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 4-Stage Frontend → `IxonLite` → Compiled IxVM → Handwritten Aggregator →
Constructive Bridge-Free Transparent `LeanTiling2V1` Option B (`MixedCompact` strict, `FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_122_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdFibDlcVSetFails hΩ vkDigest entryIdxF claimsF kA kV idxV) := by
  have h := compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF
    hHfuelF hblF hqnF hqpowF hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO s₀
  rw [← frontendPcdFibDlcVSetFails_eq hΩ vkDigest entryIdxF kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 4-Stage Frontend → `IxonLite` → Compiled IxVM → Handwritten Aggregator →
Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option C (`SingleCircuit`, `FibCert` Shape-17 DLC, 123 / 121 bits).** -/
theorem compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdFibDlcVSetFails hΩ vkDigest entryIdxF claimsF kA kV idxV) := by
  have h := compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF
    hHfuelF hblF hqnF hqpowF LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO s₀
  rw [← frontendPcdFibDlcVSetFails_eq hΩ vkDigest entryIdxF kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 4-Stage Frontend → `IxonLite` → Compiled IxVM → Handwritten Aggregator →
Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option B (`MixedCompact` strict, `FibCert` Shape-17 DLC, 123 / 121 bits).** -/
theorem compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdFibDlcVSetFails hΩ vkDigest entryIdxF claimsF kA kV idxV) := by
  have h := compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF
    hHfuelF hblF hqnF hqpowF LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO s₀
  rw [← frontendPcdFibDlcVSetFails_eq hΩ vkDigest entryIdxF kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

end HandwrittenAggr_FourStage

end HandwrittenAggr

/-! ### Part 4B: Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) — Inner PCD, 3-Stage Outer STARK, 4-Stage Frontend + Outer STARK, & Multi-Hop E2E -/

section FixedIxvmAggr

variable (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
variable (vkDigest : _root_.Address)
variable {progA : Aiur.Modules.Program Fp}
variable {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
variable (hdecA : decodeKey vkA = some kA)
variable (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
variable (hsA : kA.toPinnedSystem = some sysA)
variable {rowCap : Nat}
variable {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
variable {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
variable {frontOpts : FrontOptions} {fr : Front}
variable (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
variable {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
variable {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
variable {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
variable (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
  false false false compression fuelErase fuelEraseMin deadFieldErase
  constFold partialEvalTargeted true true false profileRows = .ok l)
variable (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
  none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
variable {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
variable (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
variable (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
  ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
    [encVerifyParams transCIds p,
     .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
    .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
variable {bindSlope bindSlack maxDepth : Nat}
variable (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
  l.prepared.environment.source bindSlope bindSlack maxDepth)
variable (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
variable {groupsV : List (String × List String)}
variable {idV : String → Except String Nat}
variable {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
variable {exV : Aiur.Execution.Export Fp} {idxV : Nat}
variable {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
variable {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
variable (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
variable (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
variable (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
variable (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
variable (hsV : kV.toPinnedSystem = some sysV)
variable (hdecV : decodeKey vkV = some kV)
variable (hfixedV : Pinned.noFixedOk kV = false)
variable (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
variable (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
variable (hDepthCap :
  groupedCallDepth rowCap
    certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
variable (hHfuel :
  checkStaticHfuelParametric false rowCap fuelEraseMin
    certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth
    bindSlope bindSlack
    (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
    (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
    (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      rowCap)
    0 constFold = true)

include hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel

/-- **Closed Concrete `FibCert` Shape-17 DLC Inner 123-Bit Depth-`d` PCD Headline
(Production Fixed-Leaf-VK Handwritten Aggregator `aggregateProgramWithIxvmKeyPure vkV`).** -/
theorem compiled_ixvm_driver_fixed_ixvm_aggr_fibDlc_bits_123_strict_withCap (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := fibDlcTraceRelation vkDigest)
      (sem := fibDlcAggrSemantics vkDigest)
      (batchClaim := fibDlcBatchClaim)
      (fibDlc_hDLTrace vkDigest)
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  rw [← pcdFibDlcVSetFails_eq hΩ vkDigest kA kV idxV] at hInner
  exact ⟨fibDlcWitnessFacts vkDigest, hMod, hAstA, hAstRec, hpinV_facts, hInner⟩

/-! #### 3-Stage Outer STARK E2E (`FibCert` Concrete Shape-17 DLC × Fixed-Leaf-VK Aggregator) -/

/-- **Closed Concrete 3-Stage Transparent `OuterCompact` (`OuterMirrorLenientHolds`) →
Fixed-Leaf-VK Aggregator → Compiled IxVM (`FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_ixvm_outer_compact_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO OuterMirrorLenientHolds
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) := by
  have h := compiled_ixvm_outer_compact_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    hP hpre LO hret hsysO hckO hwO hrootO hkcO s₀
  rw [← pcdFibDlcVSetFails_eq hΩ vkDigest kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 3-Stage Pinned-VK `--stark-zk` `OuterZkCompact` →
Fixed-Leaf-VK Aggregator → Compiled IxVM (`FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO OuterMirrorLenientHolds
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) := by
  have h := compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    LO hret hacc hkO hdecO hsysO hTO hRootO s₀
  rw [← pcdFibDlcVSetFails_eq hΩ vkDigest kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 3-Stage Constructive Bridge-Free Transparent `LeanTiling2V1` Option C
(`SingleCircuit`) → Fixed-Leaf-VK Aggregator → Compiled IxVM (`FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_ixvm_tiling2_single_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) := by
  have h := compiled_ixvm_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO s₀
  rw [← pcdFibDlcVSetFails_eq hΩ vkDigest kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 3-Stage Constructive Bridge-Free Transparent `LeanTiling2V1` Option B
(`MixedCompact` strict) → Fixed-Leaf-VK Aggregator → Compiled IxVM (`FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_ixvm_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) := by
  have h := compiled_ixvm_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO s₀
  rw [← pcdFibDlcVSetFails_eq hΩ vkDigest kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 3-Stage Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1`
Option C (`SingleCircuit`) → Fixed-Leaf-VK Aggregator → Compiled IxVM (`FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) := by
  have h := compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO s₀
  rw [← pcdFibDlcVSetFails_eq hΩ vkDigest kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 3-Stage Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1`
Option B (`MixedCompact` strict) → Fixed-Leaf-VK Aggregator → Compiled IxVM (`FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) := by
  have h := compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO s₀
  rw [← pcdFibDlcVSetFails_eq hΩ vkDigest kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-! #### Multi-Hop (`(m + 1)`-Hop, `4`-Hop, `8`-Hop) Constructive Bridge-Free `LeanTiling2V1` 3-Stage E2E (`FibCert` Shape-17 DLC × Fixed-Leaf-VK Aggregator) -/

/-- **Closed Concrete Arbitrary `(m + 1)`-Hop Heterogeneous Constructive `LeanTiling2V1` 3-Stage E2E
(`FibCert` Shape-17 DLC × Fixed-Leaf-VK Aggregator, 122–123 bits):**
requires `ValidMultiHopSchedule hops` and delivers explicit claim-chaining
(`MultiHopChainedNarrowMirrorHolds`). -/
theorem compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    (s₀ : Digest) {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) := by
  have h := compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := fibDlcTraceRelation vkDigest)
    (sem := fibDlcAggrSemantics vkDigest)
    (batchClaim := fibDlcBatchClaim)
    (fibDlc_hDLTrace vkDigest) hprog hops hSched
  rw [← pcdFibDlcVSetFails_eq hΩ vkDigest kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete `4`-Hop (`compactFourHops = 4`) Heterogeneous Constructive `LeanTiling2V1`
3-Stage E2E (`FibCert` Shape-17 DLC × Fixed-Leaf-VK Aggregator, 122–123 bits).** -/
theorem compiled_ixvm_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    (s₀ : Digest) (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    hΩ vkDigest hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ hops hSched

/-- **Closed Concrete `8`-Hop (`maxAiurHops = 8`) Heterogeneous Constructive `LeanTiling2V1`
3-Stage E2E (`FibCert` Shape-17 DLC × Fixed-Leaf-VK Aggregator, 122–123 bits).** -/
theorem compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    (s₀ : Digest) (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdFibDlcVSetFails hΩ vkDigest kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    hΩ vkDigest hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ hops hSched

/-! #### 4-Stage Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Fixed-Leaf-VK Aggregator → Outer STARK E2E (`FibCert` Shape-17 DLC) -/

section FixedIxvmAggr_FourStage

variable {rowCapF : Nat} {frontF : Front} {idxF : Nat}
variable (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
  (fun d => (List.ofFn d).map .field))
variable {ptrSlopeF ptrSlackF : Nat}
variable (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
  cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
variable {groupsF : List (String × List String)}
variable {idF : String → Except String Nat}
variable {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
variable {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
variable {keyF : Key} {sysF : System Goldilocks Digest}
variable {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
variable (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
variable (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
variable (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
variable (hsysF : keyF.toPinnedSystem = some sysF)
variable (hdecF : decodeKey vkBytesF = some keyF)
variable (hkeyF : Pinned.keyOk keyF = true)
variable (hbaseF : Pinned.keyedBaseOk keyF = true)
variable (hplainF : Pinned.keyedPlainOk keyF = true)
variable (hfixedF : Pinned.noFixedOk keyF = false)
variable (hrootF : rootChecksFields16B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
variable (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
variable (hTF : fixedTraceOk sysF
  (FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
variable (hDepthCapF :
  groupedCallDepth rowCapF
    certF.compiled.inlined.program.functions.length
    certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
variable (hHfuelF :
  checkStaticHfuelParametric false rowCapF cF.minFuel
    certF.compiled.inlined.program.functions.length
    certF.compiled.inlined.maxExpandDepth
    cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
    (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
    0 = true)
variable (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
variable (hqpowF : keyF.params.queryPowBits = 20)

include cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF

/-- **Closed Concrete 4-Stage Frontend → `IxonLite` → Compiled IxVM → Fixed-Leaf-VK Aggregator →
Transparent `OuterCompact` (`FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_frontend_outer_compact_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_122_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO OuterMirrorLenientHolds
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdFibDlcVSetFails hΩ vkDigest entryIdxF claimsF kA kV idxV) := by
  have h := compiled_frontend_outer_compact_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF
    hHfuelF hblF hqnF hqpowF hP hpre LO hret hsysO hckO hwO hrootO hkcO s₀
  rw [← frontendPcdFibDlcVSetFails_eq hΩ vkDigest entryIdxF kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 4-Stage Frontend → `IxonLite` → Compiled IxVM → Fixed-Leaf-VK Aggregator →
Pinned-VK `--stark-zk` `OuterZkCompact` (`FibCert` Shape-17 DLC, 123 / 121 bits).** -/
theorem compiled_frontend_outer_zk_pinnedVk_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO OuterMirrorLenientHolds
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdFibDlcVSetFails hΩ vkDigest entryIdxF claimsF kA kV idxV) := by
  have h := compiled_frontend_outer_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF
    hHfuelF hblF hqnF hqpowF LO hret hacc hkO hdecO hsysO hTO hRootO s₀
  rw [← frontendPcdFibDlcVSetFails_eq hΩ vkDigest entryIdxF kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 4-Stage Frontend → `IxonLite` → Compiled IxVM → Fixed-Leaf-VK Aggregator →
Constructive Bridge-Free Transparent `LeanTiling2V1` Option C (`SingleCircuit`, `FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_frontend_tiling2_single_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_122_strict_withCap
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdFibDlcVSetFails hΩ vkDigest entryIdxF claimsF kA kV idxV) := by
  have h := compiled_frontend_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF
    hHfuelF hblF hqnF hqpowF hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO s₀
  rw [← frontendPcdFibDlcVSetFails_eq hΩ vkDigest entryIdxF kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 4-Stage Frontend → `IxonLite` → Compiled IxVM → Fixed-Leaf-VK Aggregator →
Constructive Bridge-Free Transparent `LeanTiling2V1` Option B (`MixedCompact` strict, `FibCert` Shape-17 DLC, 122–123 bits).** -/
theorem compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_122_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdFibDlcVSetFails hΩ vkDigest entryIdxF claimsF kA kV idxV) := by
  have h := compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF
    hHfuelF hblF hqnF hqpowF hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO s₀
  rw [← frontendPcdFibDlcVSetFails_eq hΩ vkDigest entryIdxF kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 4-Stage Frontend → `IxonLite` → Compiled IxVM → Fixed-Leaf-VK Aggregator →
Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option C (`SingleCircuit`, `FibCert` Shape-17 DLC, 123 / 121 bits).** -/
theorem compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdFibDlcVSetFails hΩ vkDigest entryIdxF claimsF kA kV idxV) := by
  have h := compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF
    hHfuelF hblF hqnF hqpowF LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO s₀
  rw [← frontendPcdFibDlcVSetFails_eq hΩ vkDigest entryIdxF kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

/-- **Closed Concrete 4-Stage Frontend → `IxonLite` → Compiled IxVM → Fixed-Leaf-VK Aggregator →
Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option B (`MixedCompact` strict, `FibCert` Shape-17 DLC, 123 / 121 bits).** -/
theorem compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    FibDlcWitnessFacts vkDigest ∧
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdFibDlcVSetFails hΩ vkDigest entryIdxF claimsF kA kV idxV) := by
  have h := compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ (batchClaim := fibDlcBatchClaim) (fibDlc_hDLTrace vkDigest) hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF
    hHfuelF hblF hqnF hqpowF LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO s₀
  rw [← frontendPcdFibDlcVSetFails_eq hΩ vkDigest entryIdxF kA kV idxV] at h
  exact ⟨fibDlcWitnessFacts vkDigest, h⟩

end FixedIxvmAggr_FourStage

end FixedIxvmAggr

end ConcreteFibDlcE2E

/-! ## Section 5: Mechanical Axiom Hygiene Fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx_matches_fibId' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlcEntryIdx_matches_fibId

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeEval_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlcEncodeEval_inj

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibCheckMemoAccepted_eq_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibCheckMemoAccepted_eq_K1_fib

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_evalSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_evalSound

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_evalSound_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_evalSound_nat

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_propSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_propSound

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibWitness_0_0_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibWitness_0_0_checkMemo

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibWitness_1_1_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibWitness_1_1_checkMemo

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibWitness_5_5_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibWitness_5_5_checkMemo

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibWitness_10_55_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibWitness_10_55_checkMemo

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibCheckMemoAccepted_0_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibCheckMemoAccepted_0_0

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibCheckMemoAccepted_1_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibCheckMemoAccepted_1_1

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibCheckMemoAccepted_5_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibCheckMemoAccepted_5_5

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibCheckMemoAccepted_10_55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibCheckMemoAccepted_10_55

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.checkMemoAcceptsFibSource_5_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkMemoAcceptsFibSource_5_5

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_accepts_0_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_accepts_0_0

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_accepts_1_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_accepts_1_1

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_accepts_5_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_accepts_5_5

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_accepts_10_55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_accepts_10_55

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_rejects_wrong_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_rejects_wrong_output

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_rejects_5_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_rejects_5_6

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_rejects_10_54' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_rejects_10_54

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_5_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_5_iff

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_10_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_10_iff

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibLinkSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibLinkSound

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_hDLTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_hDLTrace

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_derivation19_5_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_derivation19_5_5

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_derivation19_10_55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_derivation19_10_55

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_no_derivation19_5_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_no_derivation19_5_6

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_mode3a_derivation19_5_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_mode3a_derivation19_5_5

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_no_pinnedTree_5_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_no_pinnedTree_5_6

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_pinnedTree_eq_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_pinnedTree_eq_K1_fib

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_pinnedTree_extract_stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_pinnedTree_extract_stmt

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcWitnessFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlcWitnessFacts

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_concrete_nonvacuity_summary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibDlc_concrete_nonvacuity_summary

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiledShardedAggrSemantics_fibDlc_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledShardedAggrSemantics_fibDlc_witness

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.pcdFibDlcVSetFails_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdFibDlcVSetFails_eq

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.pcdFibDlcRootFails_iff_dynamicLinkRootFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdFibDlcRootFails_iff_dynamicLinkRootFails

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.not_pcdFibDlcVSetFails_of_not_fullFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdFibDlcVSetFails_of_not_fullFails

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.frontendPcdFibDlcVSetFails_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontendPcdFibDlcVSetFails_eq

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.not_pcdFibDlcRootFails_empty_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdFibDlcRootFails_empty_claims

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.pcdFibDlcRootFails_of_forged_fib_5_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdFibDlcRootFails_of_forged_fib_5_6

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.frontendPcdFibDlcVSetFails_not_equiv_fullFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontendPcdFibDlcVSetFails_not_equiv_fullFails

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_driver_handwritten_aggr_fibDlc_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_handwritten_aggr_fibDlc_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_outer_compact_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_tiling2_single_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_single_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_4hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_outer_compact_handwritten_aggr_fibDlc_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_compact_handwritten_aggr_fibDlc_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_outer_zk_pinnedVk_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_zk_pinnedVk_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_driver_fixed_ixvm_aggr_fibDlc_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fixed_ixvm_aggr_fibDlc_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_outer_compact_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_tiling2_single_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_single_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_outer_compact_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_compact_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_outer_zk_pinnedVk_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_zk_pinnedVk_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_tiling2_single_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_single_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap

end AxiomFences

end Refine.EndToEnd.CompiledIxVMDlcWitness
