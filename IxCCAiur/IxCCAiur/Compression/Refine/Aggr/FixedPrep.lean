import IxCCAiur.Compression.Refine.Aggr.FixedChallenge
import IxCCAiur.Compression.Refine.Aggr.FixedLimbs

/-! # The preprocessed commitment in the fixed transcript

The key supplies either no commitment or one digest. When the flag is
set, the verifier assembles the digest from four ordered table reads.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedPrep

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure
open Refine.StarkVerifier
open FixedDispatch (matchesFunction lookup_of_match)
open private FixedLimbs.byteWord from IxCCAiur.Compression.Refine.Aggr.FixedLimbs

private def flag (s : Source F) (x : F) : Bool :=
  isLiteral (s.world.constant "FixedIxvmKey::HAS_COMMIT" (Generic.Ty.subst [] .field)) x

private def words (d : DigestBytes) : Array U64Bytes := #[d.d0, d.d1, d.d2, d.d3]

def check (s : Source F) (c : DigestBytesList) : Bool :=
  matchesFunction s "FixedIxvmKey::fixed_prep_cap" FixedChallenge.Code.FixedIxvmKey.fixed_prep_cap &&
  match c with
  | .nil => flag s 0
  | .cons d .nil => flag s 1 && FixedLimbs.conversion s &&
      FixedLimbs.byteWord d.d0 && FixedLimbs.byteWord d.d1 &&
      FixedLimbs.byteWord d.d2 && FixedLimbs.byteWord d.d3 &&
      FixedMaps.checkMap s "FixedIxvmKey::key_prep_cap" (words d) u64V
  | _ => false

variable {s : Source F} {h t : Heap F} {v : SourceValue F} {cs : List (Call F)}

/-- The returned cap is a list of pointers to cells with the PCS digest type. -/
theorem merkle {c : DigestBytesList} (ok : check s c = true)
    (ob : ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t cs) :
    Refine.RepMerkleCap t c v := by
  obtain ⟨code, ck⟩ := Bool.and_eq_true_iff.mp ok
  unfold Refine.RepMerkleCap
  rw [digestPNodeEnum_eq]
  cases c with
  | nil =>
    cases FixedChallenge.Paths.«FixedIxvmKey::fixed_prep_cap».obs
        (eq_of_isLiteral (show flag s 0 = true from ck)) (lookup_of_match code) ob with
    | n0 _ hr ht _ =>
      rw [hr, ht]
      exact SysDes.repList_nil_snoc _ _ _
    | other nz => exact absurd rfl nz
  | cons d tail =>
    cases tail with
    | cons => contradiction
    | nil =>
      simp only [Bool.and_eq_true, and_assoc] at ck
      obtain ⟨lit, conv, b0, b1, b2, b3, table⟩ := ck
      simp only [FixedLimbs.byteWord, decide_eq_true_eq] at b0 b1 b2 b3
      cases FixedChallenge.Paths.«FixedIxvmKey::fixed_prep_cap».obs
          (eq_of_isLiteral lit) (lookup_of_match code) ob with
      | n0 eq => simp at eq
      | other =>
        rename_i read0 conv0 read1 conv1 read2 conv2 read3 conv3 hr ht hd hn _
        obtain ⟨rfl, w0, found0, rfl⟩ := FixedMaps.read (i := 0) table (by unfold Canon; decide) read0
        have e0 : w0 = d.d0 := Option.some.inj found0.symm
        subst w0
        obtain ⟨rfl, rfl⟩ := FixedLimbs.u64_from_fields conv conv0
        obtain ⟨rfl, w1, found1, rfl⟩ := FixedMaps.read (i := 1) table (by unfold Canon; decide) read1
        have e1 : w1 = d.d1 := Option.some.inj found1.symm
        subst w1
        obtain ⟨rfl, rfl⟩ := FixedLimbs.u64_from_fields conv conv1
        obtain ⟨rfl, w2, found2, rfl⟩ := FixedMaps.read (i := 2) table (by unfold Canon; decide) read2
        have e2 : w2 = d.d2 := Option.some.inj found2.symm
        subst w2
        obtain ⟨rfl, rfl⟩ := FixedLimbs.u64_from_fields conv conv2
        obtain ⟨rfl, w3, found3, rfl⟩ := FixedMaps.read (i := 3) table (by unfold Canon; decide) read3
        have e3 : w3 = d.d3 := Option.some.inj found3.symm
        subst w3
        obtain ⟨rfl, rfl⟩ := FixedLimbs.u64_from_fields conv conv3
        rw [hr, ht, hn, hd]
        refine SysDes.repList_cons_snoc Refine.repDigestP_mono ?_
          (SysDes.repList_nil_snoc _ _ _)
        have typed : Aiur.Ty.tuple [(u64V d.d0 : SourceValue F).type, (u64V d.d1 : SourceValue F).type,
            (u64V d.d2 : SourceValue F).type, (u64V d.d3 : SourceValue F).type] = digestValTy := by
          simpa [digestV, Value.type] using digestV_type d
        rw [typed]
        exact ⟨_, rfl, by simp [digestV], b0, b1, b2, b3⟩

theorem result {c : DigestBytesList} (ok : check s c = true)
    (ob : ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t cs) :
    StarkVerifier.RepDigestList t c v :=
  repDigestList_of_rep (merkle ok ob)

/-- info: 'Refine.Aggr.FixedPrep.merkle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms merkle

/-- info: 'Refine.Aggr.FixedPrep.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedPrep
