import IxCCAiur.Compression.Refine.StarkVerifier.BatchMain
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier1
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier2

/-! # The key's small projections (`Refine.StarkVerifier.BatchSmall`)

`StarkVerifier::sys_pinning` reads the pinning flag off the key and
`StarkVerifier::opt_commit_cap` the fixed-trace commitment (a fresh empty cap without one);
with them `verify_batch_refines` needs only the leaves of `VerifyBatchLeaves`. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Refine.ProofDes (headersL countBound digestsL)

theorem digNodeEnum_eq :
    digNodeEnum = MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&[[Field; 8]; 4]>» := by
  decide +kernel

/-- **`StarkVerifier::sys_pinning(sys)`** is the key's pinning flag. -/
theorem sys_pinning_refines : SysPinningLeaf := by
  intro S sv r h h' cs hS ob
  obtain ⟨pv, tv, cv, ov, iv, rfl, hp, -⟩ := hS
  obtain ⟨rfl, -⟩ := hp
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::sys_pinning».obs ob with
    ⟨_, _, _, _, _, _, _, _, _, _, _, xpin, hsys, hr, hh, -⟩
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hsys
  obtain ⟨⟨_, _, _, _, _, _, _, rfl⟩, -⟩ := hsys
  exact ⟨hh, hr⟩

/-- **`StarkVerifier::sys_pinning(sys)`** on a key in the layout of `Refine.Rep`, for a
derivation (`EvalFn`). -/
theorem sys_pinning_refines_eval {S : SysKey} {sv r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkVerifier::sys_pinning" [sv] h r h') (hS : Refine.RepSys h S sv) :
    h' = h ∧ r = natV S.params.pinning := by
  obtain ⟨cs, ob⟩ := ev.observe
  exact sys_pinning_refines (repSys_of_rep hS) ob

/-- **`StarkVerifier::opt_commit_cap(commit)`** is `optCommitCap`. -/
theorem opt_commit_cap_refines : OptCommitCapLeaf := by
  intro oc ov r h h' cs hO ob
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::opt_commit_cap».obs ob with
    ⟨hc, hr, hh, -⟩ | ⟨xc, -, hc, hr, hh, -⟩
  · cases oc with
    | noCommit =>
      subst hr hh
      refine ⟨Heap.Extends.snoc _ _, ?_⟩
      show Aiur.Library.List.RepList digNodeEnum RepDigestP _ (digestsL .nil) _
      rw [digNodeEnum_eq]
      exact .nil (by simp)
    | someCommit cap =>
      obtain ⟨cv, rfl, -⟩ := hO
      simp at hc
  · cases oc with
    | noCommit =>
      rw [hO] at hc
      simp at hc
    | someCommit cap =>
      obtain ⟨cv, rfl, hcv⟩ := hO
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hc
      subst hc hr hh
      exact ⟨Heap.Extends.refl _, hcv⟩

/-- **`StarkVerifier::verify_batch(sys, batch)` refines `verifyBatchWithFloor 1`** given the
leaves of `VerifyBatchLeaves Q` and the length of an extension list: on a key `S` and a batch
proof `B` the proof reader yields (layouts of `Refine.Rep`), where the mirror's challenger samples
succeed (`BatchSide Q S B`), an accepting derivation whose calls satisfy the execution bound makes
the mirror accept, and its result holds the mirror's claims. -/
theorem verify_batch_refines {Q : ShardSide} (L : VerifyBatchLeaves Q)
    (Llen3 : LengthLeaf MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 3]>»
      extNodeEnum)
    {S : SysKey} {B : BatchProof} {sv bv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (hS : Refine.RepSys h S sv) (hSok : SysOk S) (hB : Refine.RepBatch h B bv)
    (hBok : ProofDes.BatchProofOk S.params.pinning B) (hside : BatchSide Q S B)
    (ob : ObsFn W "StarkVerifier::verify_batch" [sv, bv] h r h' cs) (hb : Bounded cs) :
    Heap.Extends h h' ∧ (verifyBatchWithFloor 1 S B).ok = 1 ∧
      RepU64ListList h' (verifyBatchWithFloor 1 S B).claims r :=
  verify_batch_refines_of L sys_pinning_refines opt_commit_cap_refines Llen3 hS hSok hB hBok
    hside ob hb

end Refine.StarkVerifier
