import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract.SingleHop
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHop

/-!
# Anti-Vacuity Controls, Mechanical Axiom Audit Fences, & Unconditional / Pinned Per-Chip Capstones
(`Refine.EndToEnd.CompiledIxVMOuterExtract.ControlsAndUncond`)

Anti-vacuity and tamper-sensitivity controls (closed-tree `κ = 0` satisfiability, bad-leaf
refutability, non-vacuous `IsAggrNode`/`Valid` enforcement, and live-parameter tamper controls),
mechanical `#guard_msgs in #print axioms` fences (strictly `[propext, Classical.choice, Quot.sound]`),
and Section 6 unconditional dead-binder discharge (`hWf`/`hStep`/`hDLTrace`) & pinned-dimension
per-chip capstones.

Split from `CompiledIxVMOuterExtract.lean` (Sections 5–6).
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMOuterExtract

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed Cryptix.CertiFRI.P3.CompactZkTransfer
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch
   compactSingleOf decodeKey_encodeKey)
open Cryptix.CertiFRI.P3.ByteFaithful (ZkSingleAttempt)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement
  (packDigest8V05 addressV05_blake3Pure_size packDigest8V05_inj certifri_blake3_eq_address_blake3Pure)
open WireBridge (digest8OfWords)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor claimFp batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Aggr.MultiStarkAggrPcd (AggrWitnessedRelFor)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (rootChecksFields16B)
open Refine.Lenient (verifyMultiStarkProofPureF)
open Refine.Outer
  (RecursionEntryMirrorLenient OuterMirrorLenientHolds outerVerify_source_sound_closed
   outerVerify_zk_source_sound_bits_123_7_closed)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.ConstructiveMultiHopE2E (compactFourHops maxAiurHops)
open Refine.EndToEnd.CompressWrapMultiHopE2E
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E


universe u

/-! ## Section 5: Anti-Vacuity Controls (Satisfiability & Refutability) & Mechanical Axiom Audit Fences -/

section AntiVacuityControls

/-- Generic closed-tree `ChildKnowledgeAfter` constructor for any explicit invariant
`Valid : Log ByteAns → Node → Prop` extending `R.Good` across child nodes (so `R.Good` may be
root-only while `Valid` holds on outer, intermediate-hop, and inner nodes alike!). -/
private theorem childKnowledge_of_closed_valid {K Node : Type}
    (setup : OracleComp ByteAns K) (R : RecSystem ByteAns Node)
    (Class : AdversaryClass ByteAns K Node) (Leaf Holds : Node → Prop)
    (Witnessed : Node → List Node → Prop)
    (Valid : Log ByteAns → Node → Prop)
    (hroot : ∀ l n, R.Good l n → Valid l n)
    (hleaf : ∀ l n, Valid l n → Leaf n → Holds n)
    (hwit : ∀ l n, Valid l n → ¬ Leaf n → Witnessed n (R.children l n))
    (hclosed : ∀ l n, Valid l n → ∀ c ∈ R.children l n, Valid l c) :
    ChildKnowledgeAfter setup R Class Leaf Holds Witnessed (fun _ _ => 0) := by
  intro A adv Q _ root _
  refine ⟨Valid, R.children, hleaf, hwit, fun l n _ hG => ⟨hroot l n hG, rfl⟩, fun k => ?_⟩
  refine (prob_eq_zero_of_outcome fun r l _ ⟨_, _, hall, p, hp, m, hm, hv⟩ => ?_).le
  have hne : p ≠ [] := by
    rintro rfl
    simp at hp
  obtain ⟨q, i, rfl⟩ := exists_snoc_of_ne_nil hne
  obtain ⟨m', hm', hmem⟩ := nodeAt_snoc hm
  exact hv (hclosed l m' (hall q (by simp at hp; omega) m' hm') m hmem)

/-- **Anti-Vacuity Control 1A (Single-Hop Closed-Tree Satisfiability at Error `0`):**
On `outerExtractRecSystem`, for ANY explicit tree invariant `Valid : Log ByteAns → OuterExtractNode → Prop`
(non-vacuously true on BOTH `.outer` roots and `.inner` descendants!) extending `R.Good`, where
valid leaves satisfy `OuterExtractHoldsWithCap`, valid non-leaves satisfy `OuterInnerWitnessedRel`,
and children of valid nodes remain valid, standard `ChildKnowledgeAfter` holds unconditionally with
error `fun _ _ => 0`! -/
theorem outerExtract_childKnowledge_of_closed
    {AttO : Type} {specO : ThreeStageOuterSpec Digest AttO}
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    {progA : Aiur.Modules.Program Fp}
    {preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {rowCap : Nat} {kA kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idxV : Nat}
    {children : Log ByteAns → OuterExtractNode → List OuterExtractNode}
    {calls : Log ByteAns → OuterExtractNode → OuterExtractNode → Log ByteAns}
    (Class : AdversaryClass ByteAns Digest OuterExtractNode)
    (Valid : Log ByteAns → OuterExtractNode → Prop)
    (hroot : ∀ l n, (outerExtractRecSystem specO hvO children calls).Good l n → Valid l n)
    (hleaf : ∀ l n, Valid l n →
      OuterExtractLeaf kA kV n → OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV n)
    (hwit : ∀ l n, Valid l n →
      ¬ OuterExtractLeaf kA kV n →
      OuterInnerWitnessedRel preambleOf preparedA argsOf execChildren kA kV n (children l n))
    (hclosed : ∀ l n, Valid l n →
      ∀ c ∈ children l n, Valid l c) :
    ChildKnowledgeAfter specO.setupO (outerExtractRecSystem specO hvO children calls) Class
      (OuterExtractLeaf kA kV)
      (OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV)
      (OuterInnerWitnessedRel preambleOf preparedA argsOf execChildren kA kV)
      (fun _ _ => 0) :=
  childKnowledge_of_closed_valid specO.setupO (outerExtractRecSystem specO hvO children calls) Class
    (OuterExtractLeaf kA kV) (OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV)
    (OuterInnerWitnessedRel preambleOf preparedA argsOf execChildren kA kV)
    Valid hroot hleaf hwit hclosed

/-- **Anti-Vacuity Control 1B (Multi-Hop Closed-Tree Satisfiability at Error `0`):**
On `multiHopExtractRecSystem m`, for ANY explicit tree invariant
`Valid : Log ByteAns → MultiHopExtractNode m → Prop` (non-vacuously true on `.finalHop`,
`.midHop`, and `.inner` nodes!) extending `R.Good`, where valid leaves satisfy
`MultiHopExtractHoldsWithCap`, valid non-leaves satisfy `MultiHopWitnessedRel`, and children of
valid nodes remain valid, standard `ChildKnowledgeAfter` holds unconditionally with error
`fun _ _ => 0`! -/
theorem multiHopExtract_childKnowledge_of_closed
    {m : ℕ} {AttO : Type} {specFinal : ThreeStageOuterSpec Digest AttO}
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier V specFinal.queryBoundVerifyO specFinal.verifyO)
    {hLast : ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    {progA : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {rowCap : Nat} {kA kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idxV : Nat}
    {children : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {calls : Log ByteAns → MultiHopExtractNode m → MultiHopExtractNode m → Log ByteAns}
    (Class : AdversaryClass ByteAns Digest (MultiHopExtractNode m))
    (Valid : Log ByteAns → MultiHopExtractNode m → Prop)
    (hroot : ∀ l n, (multiHopExtractRecSystem m specFinal hvFinal children calls).Good l n → Valid l n)
    (hleaf : ∀ l n, Valid l n →
      MultiHopExtractLeaf m kA kV n → MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV n)
    (hwit : ∀ l n, Valid l n →
      ¬ MultiHopExtractLeaf m kA kV n →
      MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n (children l n))
    (hclosed : ∀ l n, Valid l n →
      ∀ c ∈ children l n, Valid l c) :
    ChildKnowledgeAfter specFinal.setupO (multiHopExtractRecSystem m specFinal hvFinal children calls)
      Class (MultiHopExtractLeaf m kA kV)
      (MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV)
      (MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV)
      (fun _ _ => 0) :=
  childKnowledge_of_closed_valid specFinal.setupO
    (multiHopExtractRecSystem m specFinal hvFinal children calls) Class
    (MultiHopExtractLeaf m kA kV) (MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV)
    (MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV)
    Valid hroot hleaf hwit hclosed

/-- **Anti-Vacuity Control 2 (Refutability):**
If an outer root node `n₀` is accepted with valid outer witness (`R.Good`) and carries an extracted
leaf child `c` whose statement `Holds c` is false, then `ChildKnowledgeAfter` is REFUTED at every
`κ` with `κ 0 0 < 1` (proving the outer-to-inner `ChildKnowledgeAfter` hypothesis is strictly
non-trivial and falsifiable!). -/
theorem not_outerExtract_childKnowledge_of_falseLeaf
    {R : RecSystem ByteAns OuterExtractNode}
    {Leaf Holds : OuterExtractNode → Prop}
    {Witnessed : OuterExtractNode → List OuterExtractNode → Prop}
    {n₀ c : OuterExtractNode}
    (hVerOnly : ∀ b l, Outcome (R.verifier.verifyM n₀) [] b l → b = true ∧ R.Good l n₀ ∧
      c ∈ R.children l n₀)
    (hLeaf : Leaf c) (hFalse : ¬ Holds c)
    {κ : ℕ → ℕ → ℝ} (hκ : κ 0 0 < 1) :
    ¬ ChildKnowledgeAfter (.pure () : OracleComp ByteAns Unit) R
        (allAdversaries Unit OuterExtractNode) Leaf Holds Witnessed κ := by
  intro hCK
  obtain ⟨Valid, ch, hleafV, -, hgood, hlev⟩ :=
    hCK Unit (fun _ => .pure ()) 0 (fun _ => trivial) (fun _ => n₀) trivial
  have hb := hlev 0
  have hOne : prob (fun r l => r.2 = true ∧ R.Good l n₀ ∧
      (∀ p : List ℕ, p.length ≤ 0 → ∀ m, nodeAt ch l n₀ p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = 0 + 1 ∧ ∃ m, nodeAt ch l n₀ p = some m ∧ ¬ Valid l m)
      (Ix.Cert.Aggr.Recursion.experiment R.verifier
        (afterSetup (.pure () : OracleComp ByteAns Unit) fun _ => .pure ())
        (fun _ => n₀)) [] = 1 := by
    refine prob_eq_one_of_outcome fun r l hr => ?_
    unfold Ix.Cert.Aggr.Recursion.experiment afterSetup at hr
    simp only [pure_bind] at hr
    obtain ⟨b, l', hbOut, hpure⟩ := outcome_bind.mp hr
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hpure
    obtain ⟨rfl, hG, hcmem⟩ := hVerOnly b l hbOut
    have hAccV : Accepts R.verifier l n₀ := accepts_of_outcome hbOut
    obtain ⟨hValRoot, hChRoot⟩ := hgood l n₀ hAccV hG
    rw [← hChRoot] at hcmem
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hcmem
    refine ⟨rfl, hG, ?_, [i], rfl, c, by simp [nodeAt, hi], fun hv => hFalse (hleafV l c hv hLeaf)⟩
    intro p hp m hm
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp0
    simp only [nodeAt, Option.some.injEq] at hm
    exact hm ▸ hValRoot
  rw [hOne] at hb
  linarith

/-- **Anti-Vacuity / Tamper Control 3A (`kA` stage-1 pinning is live in `InnerAggrKeyBound`):**
tampering with `kA` by clearing `stage1Pinning := false` refutes `InnerAggrKeyBound progA` for
EVERY `progA`. -/
theorem not_innerAggrKeyBound_of_stage1Pinning_false
    (progA : Aiur.Modules.Program Fp) (kA : Key) :
    ¬ InnerAggrKeyBound progA { kA with params := { kA.params with stage1Pinning := false } } := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsA, _, _⟩
  simp [Key.toPinnedSystem] at hsA

/-- **Anti-Vacuity / Tamper Control 3B (`kA` fixed-table commitment is live in
`InnerAggrKeyBound`):**
tampering with `kA` by clearing `preprocessedCommit := none` refutes `InnerAggrKeyBound progA` for
EVERY `progA`. -/
theorem not_innerAggrKeyBound_of_no_commit
    (progA : Aiur.Modules.Program Fp) (kA : Key) :
    ¬ InnerAggrKeyBound progA { kA with preprocessedCommit := none } := by
  intro h
  obtain ⟨_, hrootA⟩ := h.preprocessedCommit_exists
  cases hrootA

/-- **Anti-Vacuity / Tamper Control 3C (`progA` is live in `InnerAggrKeyBound`):**
replacing `progA` with an empty program `⟨[], []⟩` (missing `MultiStark::ix_aggr`) refutes
`InnerAggrKeyBound ⟨[], []⟩ kA` for EVERY `kA : Key`. -/
theorem not_innerAggrKeyBound_empty_progA (kA : Key) :
    ¬ InnerAggrKeyBound (⟨[], []⟩ : Aiur.Modules.Program Fp) kA := by
  rintro ⟨prepA, selA, _⟩
  have hclosed := selA.resolved.closed
  have hcov := prepA.environment.assembly.fragments.covers
  cases hvals : prepA.environment.assembly.fragments.values with
  | nil =>
    rw [hvals, List.map_nil] at hcov
    let t : Aiur.Modules.Ref := selA.resolved.target
    have hcl : prepA.environment.assembly.instances.contains t = true := hclosed
    rw [← hcov] at hcl
    cases hcl
  | cons f _ =>
    have hfound := f.found
    unfold Aiur.Modules.Program.findModule? at hfound
    cases hfound

/-- **Anti-Vacuity / Tamper Control 3D (`kV` uniquely binds `encodeKey kV` in `hprog`):**
distinct decodable keys `kV₁ ≠ kV₂` produce distinct encodings `encodeKey kV₁ ≠ encodeKey kV₂`,
so replacing the previously free `{vkV : ByteArray}` with `encodeKey kV` in
`aggregateProgramWithIxvmKeyPure (encodeKey kV) = .ok progA` genuinely binds `progA` to `kV`! -/
theorem encodeKey_ne_of_ne_decodable {kV₁ kV₂ : Key}
    (h1 : decodeKey (encodeKey kV₁) = some kV₁)
    (h2 : decodeKey (encodeKey kV₂) = some kV₂)
    (hne : kV₁ ≠ kV₂) :
    encodeKey kV₁ ≠ encodeKey kV₂ := by
  intro heq
  apply hne
  exact Option.some.inj (h1.symm.trans ((congrArg decodeKey heq).trans h2))

/-- **Anti-Vacuity / Tamper Control 3E (`hops 0 .. hops (m - 1)` and `pins 0 .. pins (m - 1)` are
all live in `ShippedHopsBindPins`):**
tampering with ANY intermediate hop `hops i.castSucc` VK or ANY `(pins i).vkDigest` refutes
`ShippedHopsBindPins kA hops pins`! -/
theorem not_shippedHopsBindPins_of_tampered_pinDigest {m : ℕ} {kA : Key}
    {hops : Fin (m + 1) → ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    (i : Fin m)
    (hne : (_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash ≠ (pins i).vkDigest) :
    ¬ ShippedHopsBindPins kA hops pins :=
  fun h => hne (h.1 i)

/-- **Anti-Vacuity / Tamper Control 3F (pin entry metadata is live in `ShippedHopsBindPins`):**
for any wide pin `(pins i).tiling2Spec? = none`, tampering with `(pins i).entryCallChannel` (away
from `1`) or `(pins i).entryFnIndex` refutes `ShippedHopsBindPins kA hops pins`. -/
theorem not_shippedHopsBindPins_of_tampered_wideEntry {m : ℕ} {kA : Key}
    {hops : Fin (m + 1) → ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    (i : Fin m) (hnone : (pins i).tiling2Spec? = none)
    (hne : (pins i).entryCallChannel ≠ 1 ∨
      (pins i).entryFnIndex ≠
        (hops i.castSucc).toCompressWrapNarrowHop.base.idOf
          (hops i.castSucc).toCompressWrapNarrowHop.extName) :
    ¬ ShippedHopsBindPins kA hops pins := by
  intro h
  have hi := h.2.1 i
  rw [hnone] at hi
  rcases hne with hc | hf
  · exact hc hi.1
  · exact hf hi.2

/-- **Anti-Vacuity / Tamper Control 3G (`FixedHop` hop-0 `predKey` binds `kA`):**
if hop `0` uses `FixedHop` with baked predecessor key `predKey ≠ encodeKey kA`, then
`ShippedHopsBindPins kA hops pins` is refuted. -/
theorem not_shippedHopsBindPins_of_tampered_fixedHop0 {m : ℕ} {kA : Key}
    {hops : Fin (m + 1) → ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    {predKey : ByteArray} {hsz : predKey.size < 2 ^ 64}
    (hprog0 : shippedNarrowHopOuterProg (hops 0) = .fixedHop predKey hsz)
    (hne : predKey ≠ encodeKey kA) :
    ¬ ShippedHopsBindPins kA hops pins :=
  fun h => hne (h.2.2.1 predKey hsz hprog0)

/-- **Anti-Vacuity / Tamper Control 3H (`FixedHop` hop-`i.succ` `predKey` binds `hops i.castSucc`):**
if hop `i.succ` uses `FixedHop` with baked predecessor key `predKey ≠ (hops i.castSucc).vkBytes`,
then `ShippedHopsBindPins kA hops pins` is refuted. -/
theorem not_shippedHopsBindPins_of_tampered_fixedHopSucc {m : ℕ} {kA : Key}
    {hops : Fin (m + 1) → ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    (i : Fin m) {predKey : ByteArray} {hsz : predKey.size < 2 ^ 64}
    (hprogS : shippedNarrowHopOuterProg (hops i.succ) = .fixedHop predKey hsz)
    (hne : predKey ≠ (hops i.castSucc).vkBytes) :
    ¬ ShippedHopsBindPins kA hops pins :=
  fun h => hne (h.2.2.2 i predKey hsz hprogS)

/-- **Anti-Vacuity / Tamper Control 3I (`Valid l (.inner rootInner)` is enforced in
`OuterExtractedInnerFails`):**
an extracted inner root `rootInner` lacking `Valid l (.inner rootInner)` immediately triggers
`OuterExtractedInnerFails`. -/
theorem outerExtractedInnerFails_of_not_valid_inner
    {progA : Aiur.Modules.Program Fp}
    {preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {Valid : Log ByteAns → OuterExtractNode → Prop}
    {ch : Log ByteAns → OuterExtractNode → List OuterExtractNode}
    {ko : Digest} {cp : ByteArray × ByteArray} {rootInner : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hch : ch l (.outer ko cp) = [.inner rootInner])
    (hNotVal : ¬ Valid l (.inner rootInner)) :
    OuterExtractedInnerFails preambleOf preparedA argsOf execChildren kA kV InnerFails
      Valid ch (.outer ko cp) d l := by
  rintro ⟨r', hch', hVal', -, -, -⟩
  rw [hch] at hch'
  cases hch'
  exact hNotVal hVal'

/-- **Anti-Vacuity / Tamper Control 3J (Vacuous `¬ IsAggrNode` escape is blocked in
`OuterExtractedInnerFails`):**
whenever the outer proof claims `encodeKey kA` and no target-scoped 256-bit BLAKE3 second preimage
of `encodeKey kA` exists, an extracted inner root with `¬ IsAggrNode kA kV rootInner` (attempting
to exploit `AggrWitnessedRelFor`'s vacuous `¬ IsAggrNode` disjunct) triggers
`OuterExtractedInnerFails`! -/
theorem outerExtractedInnerFails_of_not_isAggrNode
    {progA : Aiur.Modules.Program Fp}
    {preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {Valid : Log ByteAns → OuterExtractNode → Prop}
    {ch : Log ByteAns → OuterExtractNode → List OuterExtractNode}
    {ko : Digest} {cp : ByteArray × ByteArray} {rootInner : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hch : ch l (.outer ko cp) = [.inner rootInner])
    {b : Digest8}
    (hcl : batchClaimsFp (preambleOf cp) =
      [(1 : Fp) :: (recursionEntryIndex : Fp) ::
        (List.ofFn (packDigest8V05 (_root_.AddressV05.blake3Pure (encodeKey kA))) ++
         List.ofFn b)])
    (hNotAggr : ¬ IsAggrNode kA kV rootInner)
    (hNoCol : ¬ ∃ x : ByteArray, x ≠ encodeKey kA ∧
      _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure (encodeKey kA)) :
    OuterExtractedInnerFails preambleOf preparedA argsOf execChildren kA kV InnerFails
      Valid ch (.outer ko cp) d l := by
  rintro ⟨r', hch', -, -, hAct, -⟩
  rw [hch] at hch'
  cases hch'
  rcases hAct b hcl with ⟨_, hAggr, _, _⟩ | hCol
  · exact hNotAggr hAggr
  · exact hNoCol hCol

/-- **Anti-Vacuity / Tamper Control 3K (`Valid l (.inner rootInner)` is enforced in
`MultiHopExtractedChainValid`):**
an extracted inner root lacking `Valid l (.inner rootInner)` refutes
`MultiHopExtractedChainValid`. -/
theorem not_multiHopExtractedChainValid_of_not_valid_inner {m : ℕ}
    {progA : Aiur.Modules.Program Fp}
    {hops : Fin (m + 1) → ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key} {vkDig cb : Fin (m + 1) → ByteArray}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {Valid : Log ByteAns → MultiHopExtractNode m → Prop}
    {ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {n₀ : MultiHopExtractNode m} {rootInner : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hpath : nodeAt ch l n₀ (List.replicate (m + 1) 0) = some (.inner rootInner))
    (hNotVal : ¬ Valid l (.inner rootInner)) :
    ¬ MultiHopExtractedChainValid hops pins preparedA argsOf execChildren kA kV vkDig cb
        InnerFails Valid ch n₀ d l := by
  rintro ⟨-, -, -, -, -, -, r', hpath', hVal', -, -⟩
  rw [hpath] at hpath'
  cases hpath'
  exact hNotVal hVal'

/-- **Anti-Vacuity / Tamper Control 3L (Vacuous `¬ IsAggrNode` escape is blocked in
`MultiHopExtractedChainValid`):**
absent a target-scoped 256-bit BLAKE3 second-preimage collision
(`MultiHopExtractSecondPreimage hops kA vkDig cb`), an extracted inner root with
`¬ IsAggrNode kA kV rootInner` refutes `MultiHopExtractedChainValid`! -/
theorem not_multiHopExtractedChainValid_of_not_isAggrNode {m : ℕ}
    {progA : Aiur.Modules.Program Fp}
    {hops : Fin (m + 1) → ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key} {vkDig cb : Fin (m + 1) → ByteArray}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {Valid : Log ByteAns → MultiHopExtractNode m → Prop}
    {ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {n₀ : MultiHopExtractNode m} {rootInner : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hpath : nodeAt ch l n₀ (List.replicate (m + 1) 0) = some (.inner rootInner))
    (hNotAggr : ¬ IsAggrNode kA kV rootInner)
    (hNoCol : ¬ MultiHopExtractSecondPreimage hops kA vkDig cb) :
    ¬ MultiHopExtractedChainValid hops pins preparedA argsOf execChildren kA kV vkDig cb
        InnerFails Valid ch n₀ d l := by
  rintro ⟨-, -, -, -, -, -, r', hpath', -, hBranch, -⟩
  rw [hpath] at hpath'
  cases hpath'
  rcases hBranch with ⟨-, -, -, -, hAggr, -, -⟩ | hCol
  · exact hNotAggr hAggr
  · exact hNoCol hCol

/-- **Anti-Vacuity / Tamper Control 3M (`kA` is live in `MultiHopExtractedChainValid`):**
tampering with `kA` so `vkDig 0 ≠ (AddressV05.blake3Pure (encodeKey kA)).hash` refutes
`MultiHopExtractedChainValid`. -/
theorem not_multiHopExtractedChainValid_of_tampered_kA {m : ℕ}
    {progA : Aiur.Modules.Program Fp}
    {hops : Fin (m + 1) → ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key} {vkDig cb : Fin (m + 1) → ByteArray}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {Valid : Log ByteAns → MultiHopExtractNode m → Prop}
    {ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {n₀ : MultiHopExtractNode m} {d : ℕ} {l : Log ByteAns}
    (hne : vkDig 0 ≠ (_root_.AddressV05.blake3Pure (encodeKey kA)).hash) :
    ¬ MultiHopExtractedChainValid hops pins preparedA argsOf execChildren kA kV vkDig cb
        InnerFails Valid ch n₀ d l :=
  fun h => hne h.2.1

end AntiVacuityControls

section AxiomAuditFences

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.experiment_outerOnly_eq_byteExperiment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms experiment_outerOnly_eq_byteExperiment

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.experiment_multiHopFinalOnly_eq_byteExperiment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms experiment_multiHopFinalOnly_eq_byteExperiment

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.outer_div_bits_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outer_div_bits_chain

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.exists_finalHopStepWitnessed_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_finalHopStepWitnessed_of_unique

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.exists_midHopStepWitnessed_of_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_midHopStepWitnessed_of_lenient

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.nodeAt_projectInnerCh_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nodeAt_projectInnerCh_lift

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.nodeAt_projectMultiHopInnerCh_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nodeAt_projectMultiHopInnerCh_lift

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedFinalOnlyClaimWitness.batchClaimsFp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShippedFinalOnlyClaimWitness.batchClaimsFp_eq

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.outerTransparent_outcome_accepts_implies_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTransparent_outcome_accepts_implies_true

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.outerZk_outcome_accepts_implies_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerZk_outcome_accepts_implies_true

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.outer_extract_depth_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outer_extract_depth_core

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.outer_extract_concrete_kappa_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outer_extract_concrete_kappa_123

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.exists_outerCompactStepWitnessed_of_mirrorLenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_outerCompactStepWitnessed_of_mirrorLenient

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.outerCompactStepWitnessed_knownTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompactStepWitnessed_knownTarget

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compressWrapNodeWitnesses_iff_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapNodeWitnesses_iff_lenient

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compressWrapNodeWitnesses_knownTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapNodeWitnesses_knownTarget

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.not_outerExtractedInnerFails_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_outerExtractedInnerFails_of_valid

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.not_multiHopExtractedFails_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_multiHopExtractedFails_of_valid

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.outerCompact_transparent_extract_innerFails_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompact_transparent_extract_innerFails_core

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.outerCompact_zk_extract_innerFails_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompact_zk_extract_innerFails_core

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_vset_no_False_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_handwritten_aggr_vset_no_False_e2e

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHop_toExtractPackage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedNarrowHop_toExtractPackage

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.shipped_multihop_extract_innerFails_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_multihop_extract_innerFails_core

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.shipped_multihop_zk_extract_of_conclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_multihop_zk_extract_of_conclusion

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_handwritten_aggr_vset_no_False_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_handwritten_aggr_vset_no_False_e2e

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_vset_no_False_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_vset_no_False_e2e

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_4hop_extract_fixed_ixvm_aggr_vset_no_False_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_4hop_extract_fixed_ixvm_aggr_vset_no_False_e2e

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_catalog_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_catalog_vset_e2e

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.outerExtract_childKnowledge_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerExtract_childKnowledge_of_closed

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.multiHopExtract_childKnowledge_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiHopExtract_childKnowledge_of_closed

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.not_outerExtract_childKnowledge_of_falseLeaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_outerExtract_childKnowledge_of_falseLeaf

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.isAggrNode_of_eq_encodeKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isAggrNode_of_eq_encodeKey

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound.preprocessedCommit_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms InnerAggrKeyBound.preprocessedCommit_exists

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound.isAggrNode_of_eq_encodeKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms InnerAggrKeyBound.isAggrNode_of_eq_encodeKey

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.not_innerAggrKeyBound_of_no_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_innerAggrKeyBound_of_no_commit

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.not_innerAggrKeyBound_empty_progA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_innerAggrKeyBound_empty_progA

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.outerExtractedInnerFails_of_not_isAggrNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerExtractedInnerFails_of_not_isAggrNode

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.not_multiHopExtractedChainValid_of_not_isAggrNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_multiHopExtractedChainValid_of_not_isAggrNode

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.outerCompact_transparent_extract_innerFails_core_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompact_transparent_extract_innerFails_core_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.outerCompact_zk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompact_zk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.outerCompact_zk_pinnedVk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompact_zk_pinnedVk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_1hop_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_1hop_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_1hop_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip

end AxiomAuditFences

/-! ## Section 6: Unconditional Dead-Binder Discharge (`hWf`/`hStep`/`hDLTrace`) & Pinned-Dimension Per-Chip Capstones (`W7` / `R19` K2 / G7)

1. `PcdCatalogVSetFails`, `PcdDynamicLinkVSetFails`, and `PcdLinkedCheckEnvVSetFails` are
   definitionally `PcdCompiledLeafShardedTopoFails`, so `hWf`, `hStep`, and `hDLTrace` are
   discharged unconditionally without dead binders.
2. At the shipped `ixvm-c` dimensions (`rowCap = 2 ^ 39`, `inlined.functions.length = 1706`,
   `maxExpandDepth = 5`, `fuelEraseMin = 4611686018427387903`, `constFold = true`,
   `ptrSlope = 1`, `ptrSlack = 54`, `romDepth = 29279994647674880`), `hClock`, `hDepthCap`, and
   `hHfuel` are discharged directly by `by decide`, mirroring `StreamDriverFixedE2E`.
3. Every theorem below states all hypotheses explicitly (zero section `variable`s). -/

section PinnedAndUncondPerChipCapstones

/-- Unconditional Shape-16 `Catalog` bridge: discharges dead `hWf` / `hStep` binders. -/
theorem not_pcdCatalogVSetFails_of_not_fullFails_uncond
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l) :
    ¬ PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch n₀ d l := by
  rintro (hFull | ⟨bindRef, b, shardSpecs, hPart, hTopo, hNotGlue⟩)
  · exact hNotFails hFull
  · exact hNotGlue (shardedPartitionGluedOutcome_of_not_fullFails_topoOrdered hΩ hNotFails hPart hTopo)

/-- Unconditional Shape-17 `DynamicLink` bridge: discharges dead `hDLTrace` binder. -/
theorem not_pcdDynamicLinkVSetFails_of_not_fullFails_uncond
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l) :
    ¬ PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV ch n₀ d l := by
  rintro (hFull | ⟨bindRef, b, shardSpecs, hPart, hTopo, hNotGlue⟩)
  · exact hNotFails hFull
  · exact hNotGlue (shardedPartitionGluedOutcome_of_not_fullFails_topoOrdered hΩ hNotFails hPart hTopo)

/-- Unconditional Shape-18 `LinkedCheckEnv` bridge: discharges dead `hWf` / `hStep` binders. -/
theorem not_pcdLinkedCheckEnvVSetFails_of_not_fullFails_uncond
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l) :
    ¬ PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV ch n₀ d l := by
  rintro (hFull | ⟨bindRef, b, shardSpecs, hPart, hTopo, hNotGlue⟩)
  · exact hNotFails hFull
  · exact hNotGlue (shardedPartitionGluedOutcome_of_not_fullFails_topoOrdered hΩ hNotFails hPart hTopo)

/-- **Pinned-Dimension Transparent 1-Hop `OuterCompact` Per-Chip Extraction Core** (`R19` K2 / G7):
discharges `hClock`, `hDepthCap`, and `hHfuel` by `by decide` at the shipped `ixvm-c` dimensions
(`rowCap = 2 ^ 39`, `2335`, `3`, `4611686018427387903`, `1`, `54`, `36338859297996800`). -/
theorem outerCompact_transparent_extract_innerFails_core_pinned_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp} {kA : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO progA
      kA kV sysV TV idxV (2 ^ 39) InnerFails :=
  outerCompact_transparent_extract_innerFails_core_withCap_fused_stream_fromExport_perChip hΩ
    (rowCap := 2 ^ 39) (bindSlope := 63) (bindSlack := 256)
    (maxDepth := IxCC.AiurBackend.Lower.natLimit)
    hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked (by decide)
    hbV hkV hsV hdecV hfixedV hrootV hpinV
    (by rw [hCount, hExpand]; decide)
    (by rw [hFuel, hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hFold]; decide)
    InnerFails hImp

/-- **Pinned-Dimension Hiding (`--stark-zk`) 1-Hop `OuterCompact` Per-Chip Extraction Core** (`R19` K2 / G7):
discharges `hClock`, `hDepthCap`, and `hHfuel` by `by decide` at the shipped `ixvm-c` dimensions. -/
theorem outerCompact_zk_pinnedVk_extract_innerFails_core_pinned_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO)
    (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {progA : Aiur.Modules.Program Fp} {kA : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO progA
        kA kV sysV TV idxV (2 ^ 39) InnerFails :=
  outerCompact_zk_pinnedVk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip hΩ
    (rowCap := 2 ^ 39) (bindSlope := 63) (bindSlack := 256)
    (maxDepth := IxCC.AiurBackend.Lower.natLimit)
    LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked (by decide)
    hbV hkV hsV hdecV hfixedV hrootV hpinV
    (by rw [hCount, hExpand]; decide)
    (by rw [hFuel, hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hFold]; decide)
    InnerFails hImp

/-- **Pinned-Dimension Multi-Hop (`m + 1`, incl. `--1hop`) `ShippedNarrowHop` Per-Chip Extraction Core** (`R19` K2 / G7):
discharges `hClock`, `hDepthCap`, and `hHfuel` by `by decide` at the shipped `ixvm-c` dimensions. -/
theorem shipped_multihop_extract_innerFails_core_pinned_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    {progA : Aiur.Modules.Program Fp} {kA : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV (2 ^ 39) InnerFails :=
  shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip hΩ hops pins
    (rowCap := 2 ^ 39) (bindSlope := 63) (bindSlack := 256)
    (maxDepth := IxCC.AiurBackend.Lower.natLimit)
    hAggrKey hHopsPins
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked (by decide)
    hbV hkV hsV hdecV hfixedV hrootV hpinV
    (by rw [hCount, hExpand]; decide)
    (by rw [hFuel, hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hFold]; decide)
    InnerFails hImp

/-- **Pinned Transparent 1-Hop `OuterCompact` → `fixed_ixvm_aggr` → Shape-16 `Catalog` (zero dead `hWf`/`hStep`, `hDepthCap`/`hHfuel` decided).** -/
theorem compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_pinned_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO progA
      kA kV sysV TV idxV (2 ^ 39) (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_transparent_extract_innerFails_core_pinned_perChip hΩ
     hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
     hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked
     hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
     (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
     (fun _ _ _ _ h => not_pcdCatalogVSetFails_of_not_fullFails_uncond hΩ h)⟩

/-- **Pinned Hiding (`--stark-zk`) 1-Hop `OuterCompact` → `fixed_ixvm_aggr` → Shape-17 `DynamicLink` (zero dead `hDLTrace`, `hDepthCap`/`hHfuel` decided).** -/
theorem compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_pinned_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO)
    (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO progA
        kA kV sysV TV idxV (2 ^ 39) (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_zk_pinnedVk_extract_innerFails_core_pinned_perChip hΩ
     LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
     hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked
     hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
     (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV)
     (fun _ _ _ _ h => not_pcdDynamicLinkVSetFails_of_not_fullFails_uncond hΩ h)⟩

/-- **Pinned Multi-Hop (`m + 1`, incl. `--1hop` and `8`-hop) `ShippedNarrowHop` → `fixed_ixvm_aggr` → Shape-18 `LinkedCheckEnv` (zero dead `hWf`/`hStep`, `hDepthCap`/`hHfuel` decided).** -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_pinned_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV (2 ^ 39) (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_pinned_perChip hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked
     hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
     (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV)
     (fun _ _ _ _ h => not_pcdLinkedCheckEnvVSetFails_of_not_fullFails_uncond hΩ h)⟩

/-- **Pinned `--1hop` `ShippedNarrowHop` → `fixed_ixvm_aggr` → `VSet.{u}` `no-False` (`hDepthCap`/`hHfuel` decided).** -/
theorem compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA : Key}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin 1 → ShippedNarrowHop) (pins : Fin 0 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV (2 ^ 39) (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_pinned_perChip hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked
     hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
     (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) (fun _ _ _ _ h => h)⟩

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.not_pcdCatalogVSetFails_of_not_fullFails_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdCatalogVSetFails_of_not_fullFails_uncond

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.not_pcdDynamicLinkVSetFails_of_not_fullFails_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdDynamicLinkVSetFails_of_not_fullFails_uncond

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.not_pcdLinkedCheckEnvVSetFails_of_not_fullFails_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdLinkedCheckEnvVSetFails_of_not_fullFails_uncond

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.outerCompact_transparent_extract_innerFails_core_pinned_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompact_transparent_extract_innerFails_core_pinned_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.outerCompact_zk_pinnedVk_extract_innerFails_core_pinned_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompact_zk_pinnedVk_extract_innerFails_core_pinned_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.shipped_multihop_extract_innerFails_core_pinned_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_multihop_extract_innerFails_core_pinned_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_pinned_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_pinned_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_pinned_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_pinned_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_pinned_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_pinned_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_perChip

end PinnedAndUncondPerChipCapstones

end Refine.EndToEnd.CompiledIxVMOuterExtract
