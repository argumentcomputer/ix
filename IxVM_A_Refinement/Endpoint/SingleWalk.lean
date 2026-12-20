import Ix.Cert.IxVMBridge.Final
import IxVM_A_Refinement.Endpoint.RecursorDispatch
import IxVM_A_Refinement.Claim.TopReach
import Ix.IxVM_A.Consistency.CircuitToSource

/-! # Operational guarantee for one displayed typing proof

A single typing observation gives a checked dependency walk under the
admitted table named in the claim. Covered roles may be supplied by that
table. A model for the resulting environment requires the separate
binding proof of the two-run theorem.
-/

set_option autoImplicit false

namespace IxVM.Refinement.Endpoint

open IxVM.Consistency
open Aiur.Generic.SourceSemantics (Call ObsFn)
open IxVM_A (F)

/-- Every reachable record in the self-hashed view that the typing
walk also visited has exactly the bytes the run hashed. -/
private theorem reached_bytes {V : View} {E : Ixon.Env} {binding : Address}
    {t : Ix.Kernel.RoleTable} {seeds : List Address} {lim : Option Nat}
    {rank : Address → Nat} {calls : List (Call F)} {extra : List ByteArray}
    (auth : SelfHashed V) (nc : ¬ GenuineCollision V extra calls)
    (walk : Claim.TopWalkCore calls binding t seeds E lim (Claim.TopReach t E seeds) rank)
    (x : Address) (reached : Claim.TopReach t E seeds x)
    (lc : Ixon.LazyConstant) (held : V.env.consts.get? x = some lc) :
    Hashed calls lc.rawBytes ∧ ∃ c, Ixon.deConstantExact lc.rawBytes = .ok c ∧
      recordOf E x = some c := by
  obtain ⟨c, record⟩ := walk.record x reached
  obtain ⟨loaded, find, decode⟩ := Typing.recordOf_some record
  obtain ⟨seen, hash⟩ := walk.runStore.loaded.1 _ _ find
  have canonical := auth.1 x lc held
  have eq : loaded.rawBytes = lc.rawBytes := by
    by_contra different
    exact nc (.inl ⟨lc.rawBytes, loaded.rawBytes, .inl (.inl ⟨lc, canonical.symm ▸ held, rfl⟩),
      seen, different, hash.trans canonical.symm⟩)
  rw [← eq]
  exact ⟨seen, c, decode, record⟩

/-- A single verification establishes execution properties only. A step to
a covered role stops at that role. Ordinary used references and projection
owners are followed transitively. -/
def WalkAt (calls : List (Call F)) (bytes : ByteArray) (c : Ix.Claim) : Prop :=
  ∀ (V : View) (seeds : List Address), ClaimSeeds c V seeds → SelfHashed V →
  ∀ ctx, c.context? = some ctx → ∀ tb t,
    Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨ctx.binding, tb⟩ = .ok t →
    GenuineCollision V (bytes :: tb :: committedFootprint) calls ∨
    ∃ lim E rank, LoadedBy calls E ∧
      Claim.TopWalkCore calls ctx.binding t seeds E lim (Claim.TopReach t E seeds) rank ∧
      RecursorGuards calls ctx.binding t lim E (Claim.TopReach t E seeds) ∧
      ∀ x, Claim.TopReach t E seeds x → Claim.SourceSafe E x ∧
        ∀ lc, V.env.consts.get? x = some lc → Hashed calls lc.rawBytes ∧
          ∃ record, Ixon.deConstantExact lc.rawBytes = .ok record ∧ recordOf E x = some record

def SingleWalk (calls : List (Call F)) (d : Digest) : Prop :=
  Bounded calls ∧ NativeReplay.ReconstructionTrace calls d ∧
    ∀ (bytes : ByteArray) (c : Ix.Claim), Ix.Claim.de bytes = .ok c →
      packDigest (Address.blake3Pure bytes) = d → InScopeTyping c →
      WalkAt calls bytes c

theorem circuit_single_walk : CircuitSound SingleWalk := by
  refine circuitSound_of_bounded circuitToSource ?_
  intro d value heap calls run bound
  refine ⟨bound, NativeReplay.native_reconstruction_source d value heap calls run bound, ?_⟩
  intro bytes c decoded digest scope V seeds roots auth ctx context tb t admitted
  apply Classical.or_iff_not_imp_left.mpr
  intro nc
  obtain ⟨lim, E, rank, walk⟩ :=
    (Claim.claimPhase_typing_reachable run decoded digest scope roots context admitted).resolve_left
      (fun col => nc (hashedCollision_genuine auth col))
  exact ⟨lim, E, rank, walk.runStore.loaded, walk, recursor_guards bound walk,
    fun x reached => ⟨walk.reach_safe walk.safeRefs reached, reached_bytes auth nc walk x reached⟩⟩

end IxVM.Refinement.Endpoint

namespace Ix.Cert.IxVMBridge

open CertiFri CertiFri.P3
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.TranscriptSim CertiFri.P3.TightBound
open CertiFri.Stark (System Profile)
open CertiFri.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger trimZeros)
open Aiur.Tiling.Bridge (checkChipEnables encode Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames)
open Aiur.Generic.SourceSemantics (Call ObsFn)
open IxVM.Refinement (CircuitSound digestValue verifyClaim)

open IxVM.Refinement (packDigest)
open IxVM.Refinement.Endpoint (SingleWalk WalkAt circuit_single_walk)

/-- The call trace corresponding to the displayed claim frame. -/
def SingleWalkConsumer (c : Ix.Claim) : Prop :=
  let d := packDigest (Address.blake3Pure c.ser)
  ∃ value heap calls, ObsFn IxVM_A.source.world verifyClaim [digestValue d] [] value heap calls ∧
    SingleWalk calls d ∧ WalkAt calls c.ser c

/-- Single-batch soundness for the operational typing walk on a displayed
claim. No claim about the validity of all roles is made from one batch. -/
theorem ixvm_single_run_walk {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    (L : IxVMLink key sys T idx)
    (hdec : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hplain : keyedPlainOk key = true)
    (hfix : noFixedOk key = false) (hks : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedIn key l r.1.1 (out r.1.2) ∧
              ∃ c : Ix.Claim, c.WF ∧ IxVM.Consistency.InScopeTyping c ∧
                (out r.1.2).1 = Ix.Cli.FormalAiur.ixvmClaimsBytes idx c ∧
                ¬ SingleWalkConsumer c)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfix hks hT hroot
      hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hfam : familySystem key = some (sys.withFixedCommit default) := by
    simp [familySystem, hfix, templateKey_eq, hsysT]
  simp only [keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec hw)
      (by simpa [templateKey_eq] using hckT)
  have hfixed : sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
  refine ⟨verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine le_min (prob_le_one _ _ _) ?_
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨⟨⟨G, hG, hacc⟩, hpol⟩, claim, wf, scope, frame, hnot⟩ := hE
  let d := packDigest (Address.blake3Pure claim.ser)
  have hc : ClaimsFor idx d (out r.1.2).1 := frame.symm ▸ claimsFor_ixvmClaimsBytes idx claim
  refine ⟨⟨G, hG, hacc⟩, fun hS => ?_⟩
  obtain ⟨hm, hr, hh, ht, hl, hcl⟩ := facts_of_accepted hks hroot hdecK hfixed hacc hpol
  obtain ⟨value, heap, calls, run, walk⟩ :=
    consumer_of_fieldPlainBase L hS hm hr hh ht hl (hcl idx d hc) SingleWalk circuit_single_walk
  exact hnot ⟨value, heap, calls, run, walk, walk.2.2 _ claim (Ix.Claim.de_ser _ wf) rfl scope⟩

end Ix.Cert.IxVMBridge

#guard_kernel_axioms IxVM.Refinement.Endpoint.circuit_single_walk [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Cert.IxVMBridge.ixvm_single_run_walk [propext, Classical.choice, Quot.sound]
