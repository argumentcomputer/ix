import IxCCAiur.Compression.Refine.StarkVerifier.BatchShardMirror
import IxCCAiur.Compression.Refine.StarkVerifier.BatchLeafProofs
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsList
import IxCCAiur.Compression.Refine.StarkVerifier.OodWf
import IxCCAiur.Compression.Refine.Transcript.FiatShamir
import IxCCAiur.Compression.Refine.Pcs.OpenRep
import Ix.Cert.MultiStarkSource.Obs.Sv4Shard

/-! # The callees of the shard verifier (`Refine.StarkVerifier.BatchShardCallees`)

`StarkVerifier::verify_shard` calls, besides library functions and the checks proved in this
directory, five functions proved elsewhere. Their refinements enter the shard verifier's proof as
the fields of `ShardCallees PS`:

* `SelectCircsLeaf`, `SelectPrepLeaf`: `select_active_circuits` / `select_active_prep` are
  `selectActiveCircuits` / `selectActivePrep` on bit flags as many as the key's circuits;
* `ClaimsAccLeaf`: `claims_acc` is `claimsAcc` on a header's claims;
* `OodLoopLeaf`: `ood_loop` is `oodLoop` (the statement of `ood_loop_refines`);
* `PcsFriLeaf PS`: `Pcs::pcs_fri_verify` refines `pcsFriVerify` on the rounds with the pins
  appended (`pinStage1`, `pinPrep`) at the deployed parameters `logFinalPolyLen = 0`,
  `maxLogArity = 1`, under a mirror-side condition `PS` on its arguments (the statement of
  `Refine.Pcs.pcs_fri_verify_refines`, whose side conditions are collected in `PS`).

`shardQ PS` is the shard verifier's mirror-side condition: the key's circuits are those the
out-of-domain loop walks (`OodKeyOk`, established by the key reader), the shard index is below
`2^32`, the shard transcript's input is hashable and its samples succeed, and `PS` holds at the
arguments the deployed verifier passes to the PCS. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Refine.Pcs (pinStage1 pinPrep PinsFit RepU8List)

/-! ## The leaves -/

/-- `StarkVerifier::select_active_circuits(circuits, active)` on bit flags, one per circuit. -/
def SelectCircsLeaf : Prop :=
  ∀ {C : SysCircuitList} {A : NatList} {cv av r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    Refine.RepSysCircuitList h C cv → RepNatList h A av → assertBits A = 1 →
    A.toL.length = C.toL.length →
    ObsFn W "StarkVerifier::select_active_circuits" [cv, av] h r h' cs → Bounded cs →
    Heap.Extends h h' ∧ (selectActiveCircuits C A).ok = 1 ∧
      Refine.RepSysCircuitList h' (selectActiveCircuits C A).circuits r

/-- `StarkVerifier::select_active_prep(prep_indices, active)` on bit flags, one per index. -/
def SelectPrepLeaf : Prop :=
  ∀ {I : OptIdxList} {A : NatList} {iv av r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    Refine.RepOptIdxList h I iv → RepNatList h A av → assertBits A = 1 →
    A.toL.length = I.toL.length →
    ObsFn W "StarkVerifier::select_active_prep" [iv, av] h r h' cs → Bounded cs →
    Heap.Extends h h' ∧ (selectActivePrep I A).ok = 1 ∧
      Refine.RepOptIdxList h' (selectActivePrep I A).prepIndices r

/-- `StarkVerifier::claims_acc(acc, claims, β, γ)` on a header's claims (words below `p`). -/
def ClaimsAccLeaf : Prop :=
  ∀ {acc lch fch : ExtGl} {C : U64ListList} {av cv lv fv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    Refine.RepExt h acc av → RepU64ListList h C cv → Refine.RepExt h lch lv →
    Refine.RepExt h fch fv → ProofDes.U64ListListWf ProofDes.countBound C →
    (∀ xs ∈ C.toL, ProofDes.AllLtP xs) →
    ObsFn W "StarkVerifier::claims_acc" [av, cv, lv, fv] h r h' cs → Bounded cs →
    Heap.Extends h h' ∧ (claimsAcc acc C lch fch).ok = 1 ∧
      Refine.RepExt h' (claimsAcc acc C lch fch).lastAcc r

/-- `StarkVerifier::ood_loop` is `oodLoop` (the statement of `ood_loop_refines`). -/
def OodLoopLeaf : Prop :=
  ∀ {circs : SysCircuitList} {pis : OptIdxList} {lds : NatList} {accs : ExtGlList}
    {s1 s2 q : OpenedRound} {po : PreprocessedOpt} {accp lch fch alpha zeta : ExtGl}
    {vc vp vl va v1 v2 vpo vq vaccp vlch vfch valpha vzeta r : SourceValue F} {h h' : Heap F},
    Refine.RepSysCircuitList h circs vc → Refine.RepOptIdxList h pis vp → RepNatList h lds vl →
    Refine.RepExtList h accs va → Refine.RepOpenedRound h s1 v1 →
    Refine.RepOpenedRound h s2 v2 → Refine.RepPrepOpt h po vpo →
    Refine.RepOpenedRound h q vq → Refine.RepExt h accp vaccp → Refine.RepExt h lch vlch →
    Refine.RepExt h fch vfch → Refine.RepExt h alpha valpha → Refine.RepExt h zeta vzeta →
    OodKeyOk circs pis → (RoundShort s1 ∧ RoundShort s2 ∧ RoundShort q ∧ PrepShort po) →
    EvalFn W "StarkVerifier::ood_loop"
      [vc, vp, vl, va, v1, v2, vpo, vq, vaccp, vlch, vfch, valpha, vzeta] h r h' →
    Heap.Extends h h' ∧ oodLoop circs pis lds accs s1 s2 po q accp lch fch alpha zeta = 1 ∧
      r = .field 1

/-- A mirror-side condition on a run of the PCS, at its arguments `(input after ζ, stage 1,
stage 2, quotient, fixed round, FRI proof, log degrees, log blowup, fixed indices, pinning, commit
PoW bits, main pins, fixed pins)`. -/
abbrev PcsSide : Type :=
  ByteList → OpenedRound → OpenedRound → OpenedRound → PreprocessedOpt → FriProof → NatList →
    Nat → OptIdxList → Nat → Nat → ExtGlListList → ExtGlListList → Prop

/-- `Pcs::pcs_fri_verify` refines `pcsFriVerify` under `PS` (the statement of
`Refine.Pcs.pcs_fri_verify_refines`, with its side conditions collected in `PS`). -/
def PcsFriLeaf (PS : PcsSide) : Prop :=
  ∀ {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {opening : FriProof} {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta z0 : ExtGl}
    {numCircuits logBlowup numQueries commitPowBits queryPowBits pinning : Nat}
    {mainPins fixedPins : ExtGlListList}
    {vin vs1 vs2 vq vpo vop vs1c vs2c vqc vpc vpi vld vmp vfp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepBytes h postZetaInput vin → Refine.RepOpenedRound h stage1 vs1 →
    Refine.RepOpenedRound h stage2 vs2 → Refine.RepOpenedRound h qOpened vq →
    Refine.RepPrepOpt h prepOpt vpo → Refine.RepFriProof h opening vop →
    Refine.RepMerkleCap h s1c vs1c → Refine.RepMerkleCap h s2c vs2c →
    Refine.RepMerkleCap h qc vqc → Refine.RepMerkleCap h prepCommit vpc →
    Refine.RepOptIdxList h prepIndices vpi → RepU8List h logDegrees vld → ExtOk zeta →
    ExtOk z0 → Refine.RepExtListList h mainPins vmp → Refine.RepExtListList h fixedPins vfp →
    numCircuits = natListLen logDegrees → logBlowup < 2 ^ 32 → Canon numQueries →
    commitPowBits ≤ 32 → queryPowBits ≤ 32 → Canon pinning →
    PS postZetaInput stage1 stage2 qOpened prepOpt opening logDegrees logBlowup prepIndices
      pinning commitPowBits mainPins fixedPins →
    Bounded cs →
    ObsFn W "Pcs::pcs_fri_verify"
      [vin, vs1, vs2, vq, vpo, vop, vs1c, vs2c, vqc, vpc, vpi, vld, extV zeta, natV numCircuits,
        natV logBlowup, natV numQueries, natV commitPowBits, natV queryPowBits, natV pinning,
        extV z0, vmp, vfp] h r h' cs →
    Heap.Extends h h' ∧ (pinning = 0 ∨ pinning = 1) ∧
      (pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins) ∧
      (r = .field 1 →
        pcsFriVerify postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices logDegrees
          zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0 = 1)

/-- **The callees of `StarkVerifier::verify_shard` proved outside this directory.** -/
structure ShardCallees (PS : PcsSide) : Prop where
  selectCircs : SelectCircsLeaf
  selectPrep : SelectPrepLeaf
  claimsAcc : ClaimsAccLeaf
  oodLoop : OodLoopLeaf
  pcsFri : PcsFriLeaf PS

/-! ## The mirror-side condition -/

/-- The circuits a shard proof activates. -/
def shardACirc (S : SysKey) (p : ShardProof) : SysCircuitList :=
  (selectActiveCircuits S.circuits p.active).circuits

/-- The fixed-trace indices of the circuits a shard proof activates. -/
def shardAPrep (S : SysKey) (p : ShardProof) : OptIdxList :=
  (selectActivePrep S.prepIndices p.active).prepIndices

/-- The main pins the deployed verifier passes to the PCS: none without pinning. -/
def shardMainPins (S : SysKey) (p : ShardProof) (pins : ExtGlListList) : ExtGlListList :=
  if S.params.pinning = 1 then (splitPins (shardACirc S p) (shardAPrep S p) pins).mains else .nil

/-- The fixed pins the deployed verifier passes to the PCS: none without pinning. -/
def shardFixedPins (S : SysKey) (p : ShardProof) (pins : ExtGlListList) : ExtGlListList :=
  if S.params.pinning = 1 then (splitPins (shardACirc S p) (shardAPrep S p) pins).fixeds else .nil

/-- The shard transcript. -/
def shardFs (inp : ByteList) (shard : Nat) (p : ShardProof) : ShardFsOut :=
  shardFiatShamir inp shard p.commitments.stage2 p.commitments.quotient p.intermediateAccs

/-- **The shard verifier's mirror-side condition** under the PCS condition `PS`. -/
def shardQ (PS : PcsSide) : ShardSide := fun S _hd shard p inp _lch _fch _z0 pins =>
  OodKeyOk S.circuits S.prepIndices ∧ shard < 2 ^ 32 ∧
    Refine.Transcript.ShardInputOk inp shard p.commitments.stage2 p.intermediateAccs ∧
    (shardFs inp shard p).ok = 1 ∧
    PS (shardFs inp shard p).postZetaInput p.stage1Opened p.stage2Opened p.quotientOpened
      p.preprocessedOpened p.openingProof p.logDegrees S.params.logBlowup (shardAPrep S p)
      S.params.pinning S.params.commitPowBits (shardMainPins S p pins) (shardFixedPins S p pins)

/-! ## Opened rows are short -/

theorem roundShort_of_wf {r : OpenedRound} (w : ProofDes.OpenedRoundWf ProofDes.countBound r) :
    RoundShort r := by
  intro m hm row hrow
  rw [← roundL_toL] at hm
  have w1 := w.2 m hm
  rw [← extssL_toL] at hrow
  have w2 := w1.2 row hrow
  rw [extGlListLen_toL']
  have : ProofDes.countBound < p := by decide
  exact lt_trans w2.1 this

theorem prepShort_of_wf {po : PreprocessedOpt} (w : ProofDes.PrepWf ProofDes.countBound po) :
    PrepShort po := by
  cases po with
  | noPreprocessed => trivial
  | somePreprocessed r => exact roundShort_of_wf w

/-! ## `opt_commit_cap` in `Rep`'s layout -/

/-- **`StarkVerifier::opt_commit_cap(commit)`** is `optCommitCap`, as a Merkle cap of
`Refine.Rep`. -/
theorem opt_commit_cap_rep {oc : OptCommit} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hO : Refine.RepOptCommit h oc v)
    (ob : ObsFn W "StarkVerifier::opt_commit_cap" [v] h r h' cs) :
    Heap.Extends h h' ∧ Refine.RepMerkleCap h' (optCommitCap oc) r := by
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::opt_commit_cap».obs ob with
    ⟨hc, hr, hh, -⟩ | ⟨xc, -, hc, hr, hh, -⟩
  · cases oc with
    | noCommit =>
      subst hr hh
      refine ⟨Heap.Extends.snoc _ _, ?_⟩
      show Aiur.Library.List.RepList Refine.digestPNodeEnum Refine.RepDigestP _ [] _
      rw [Refine.digestPNodeEnum_eq]
      exact .nil (by simp)
    | someCommit cap =>
      obtain ⟨cv, rfl, -⟩ := hO
      simp at hc
  · cases oc with
    | noCommit =>
      rw [show v = _ from hO] at hc
      simp at hc
    | someCommit cap =>
      obtain ⟨cv, rfl, hcv⟩ := hO
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hc
      subst hc hr hh
      exact ⟨Heap.Extends.refl _, hcv⟩

end Refine.StarkVerifier
