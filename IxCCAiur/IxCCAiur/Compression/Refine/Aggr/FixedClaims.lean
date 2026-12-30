import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedGate
import IxCCAiur.Compression.Refine.Aggr.FixedRecursive
import IxCCAiur.Compression.Refine.Transcript.Header
import IxCCAiur.Compression.Refine.StarkVerifier.OodLists
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsWidths

/-! # Recovering the claim from the fixed controller's shared calls

The single-claim check loads the head and the end of the list. The byte
stream bound rules out wrapping the length in the field. The width read
by the controller therefore determines the byte count exactly.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open StarkWire CompressWrapPure AggregatePure
open Refine.StarkVerifier (gl_val_nat glValBytes_lt natV_glValBytes lookup_obs)

variable {c : U64List} {cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {i : Nat}

private theorem claim_lookup (lt : i < c.toL.length) : c.toL[i] = u64ListLookup c i := by
  induction i generalizing c with
  | zero => cases c with
    | nil => simp [U64List.toL] at lt
    | cons x xs => rfl
  | succ i ih => cases c with
    | nil => simp [U64List.toL] at lt
    | cons x xs =>
      have hi : i < xs.toL.length := by simpa [U64List.toL] using lt
      exact ih hi

private theorem claim_field_spec (hi : Canon i) (row : RepU64List h c cv)
    (obs : ObsFn W "Aggregation::aggr_claim_field" [cv, natV i] h r h' cs) :
    (h' = h ∧ r = natV (aggrClaimField c i) ∧ Canon (aggrClaimField c i)) ∧ i < u64ListLen c := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_claim_field».obs obs
  rename_i lookup value _
  have name : MultiStarkSource.Aggregate.Obs.Names.«Lists::lookup<[Field; 8]>» =
      (Instance.mk "Lists::lookup" [.array .field 8]).symbol := by decide +kernel
  rw [name] at lookup
  obtain ⟨rfl, lt, hv, ok⟩ := lookup_obs (.array .field 8) hi row lookup
  rw [hv] at value
  obtain ⟨hh, hr⟩ := gl_val_nat ok value
  rw [natV_glValBytes, claim_lookup lt] at hr
  rw [Refine.ProofDes.u64ListLen_eq]
  exact ⟨⟨hh, hr, glValBytes_lt _⟩, lt⟩

/-- The observed lookup reads the represented word, retaining the heap.
Its value is a canonical field representative even before any comparison. -/
theorem claim_field (hi : Canon i) (row : RepU64List h c cv)
    (obs : ObsFn W "Aggregation::aggr_claim_field" [cv, natV i] h r h' cs) :
    h' = h ∧ r = natV (aggrClaimField c i) ∧ Canon (aggrClaimField c i) := by
  exact (claim_field_spec hi row obs).1

/-- A successful observation rules out the total model's default word. -/
theorem claim_field_bound (hi : Canon i) (row : RepU64List h c cv)
    (obs : ObsFn W "Aggregation::aggr_claim_field" [cv, natV i] h r h' cs) :
    i < u64ListLen c :=
  (claim_field_spec hi row obs).2

/-- info: 'Refine.Aggr.claim_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms claim_field

/-- info: 'Refine.Aggr.claim_field_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms claim_field_bound

end Refine.Aggr

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open StarkWire CompressWrapPure AggregatePure

/-- Each of the eight field reads uses the original heap. The index bound
prevents a field addition from wrapping when the start is incremented. -/
theorem claim_digest
    {c : U64List} {cv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {i : Nat} (hi : Canon (i + 7)) (row : RepU64List h c cv)
    (obs : ObsFn W "Aggregation::aggr_claim_digest" [cv, natV i] h r h' cs) :
    h' = h ∧ r = wordsV (aggrClaimDigest c i) ∧ WordsCanon (aggrClaimDigest c i) := by
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_claim_digest».obs obs with
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, m0, cs0, m1, cs1, j1, m2, cs2, j2, m3, cs3, j3,
      m4, cs4, j4, m5, cs5, j5, m6, cs6, j6, m7, cs7, j7, rfl,
      e0, a1, e1, a2, e2, a3, e3, a4, e4, a5, e5, a6, e6, a7, e7, rfl, -⟩
  have hc : ∀ j ≤ i + 7, Canon j := fun _ hj => lt_of_le_of_lt hj hi
  obtain ⟨rfl, rfl, h0⟩ := claim_field (hc i (by omega)) row e0
  rw [SysDes.natV_add (a := i) (b := 1) a1] at e1
  obtain ⟨rfl, rfl, h1⟩ := claim_field (hc (i + 1) (by omega)) row e1
  rw [SysDes.natV_add (a := i) (b := 2) a2] at e2
  obtain ⟨rfl, rfl, h2⟩ := claim_field (hc (i + 2) (by omega)) row e2
  rw [SysDes.natV_add (a := i) (b := 3) a3] at e3
  obtain ⟨rfl, rfl, h3⟩ := claim_field (hc (i + 3) (by omega)) row e3
  rw [SysDes.natV_add (a := i) (b := 4) a4] at e4
  obtain ⟨rfl, rfl, h4⟩ := claim_field (hc (i + 4) (by omega)) row e4
  rw [SysDes.natV_add (a := i) (b := 5) a5] at e5
  obtain ⟨rfl, rfl, h5⟩ := claim_field (hc (i + 5) (by omega)) row e5
  rw [SysDes.natV_add (a := i) (b := 6) a6] at e6
  obtain ⟨rfl, rfl, h6⟩ := claim_field (hc (i + 6) (by omega)) row e6
  rw [SysDes.natV_add (a := i) (b := 7) a7] at e7
  obtain ⟨rfl, rfl, h7⟩ := claim_field (hc (i + 7) (by omega)) row e7
  exact ⟨rfl, rfl, h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- info: 'Refine.Aggr.claim_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms claim_digest

end Refine.Aggr

namespace Refine.Aggr.FixedClaims

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open StarkWire CompressWrapPure WireBridge Refine.Lenient Refine.StarkVerifier

variable {h m n h' : Heap F} {cs ls : List (Call F)} {r v : SourceValue F}

private theorem u64ListList_eq_single {xss : U64ListList} {x : U64List} (h : xss.toL = [x]) :
    xss = .cons x .nil := by
  cases xss with
  | nil => simp [U64ListList.toL] at h
  | cons y ys =>
    simp only [U64ListList.toL, List.cons.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    cases ys with
    | nil => rfl
    | cons _ _ => simp [U64ListList.toL] at h2

theorem only_claim {xss : U64ListList} (rows : RepU64ListList h xss r)
    (one : ObsFn W "Aggregation::aggr_only_claim" [r] h v m cs) :
    m = h ∧ ∃ c, xss = .cons c .nil ∧ RepU64List h c v := by
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_only_claim».obs one with
    ⟨claim, rest, ld1, ld2, e1, e2, _⟩
  rw [claimsNode_eq] at ld1 ld2
  obtain ⟨c, xs, eq, hc, tail⟩ := repList_cons_inv rows ld1
  obtain rfl := repList_nil_inv tail ld2
  exact ⟨by assumption, c, u64ListList_eq_single eq, by subst_vars; exact hc⟩

open Refine.SysDes (readClaimsLax)

/-- A field-sized length check suffices here because the original claim
stream is bounded by the trace. The strict and lax parsers agree. -/
theorem observed_width {cb : ByteArray} {width : Nat}
    (bound : cb.size ≤ 8 * callBound + 7)
    (ok : (readClaimsLax (ofBytes cb.data.toList)).ok = 1)
    (rest : (readClaimsLax (ofBytes cb.data.toList)).rest = .nil)
    (rows : RepU64ListList h (readClaimsLax (ofBytes cb.data.toList)).val r)
    (one : ObsFn W "Aggregation::aggr_only_claim" [r] h v m cs)
    (ext : Heap.Extends m n)
    (len : ObsFn W «Lists::length<[Field; 8]>» [v] n (natV width) h' ls)
    (small : width ≤ 18) :
    h' = n ∧ ∃ c, RepU64ListList h (.cons c .nil) r ∧ RepU64List m c v ∧
      u64ListLen c = width ∧ cb.size = 16 + 8 * width ∧
      FixedChild.claims cb = .cons c .nil := by
  obtain ⟨rfl, c, eq, rep⟩ := only_claim rows one
  have size := single_claim_length ok rest eq
  have short : u64ListLen c ≤ callBound := by
    simp only [Array.length_toList, ByteArray.size] at size bound
    omega
  have hr := repU64List_mono ext rep
  rw [len_u64] at len
  obtain ⟨rfl, hw⟩ := length_refines c.toL hr len
  rw [← Refine.ProofDes.u64ListLen_eq] at hw
  have h₁ := congrArg ZMod.val (Value.field.inj hw)
  rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt small (by decide)),
      ZMod.val_natCast_of_lt (lt_of_le_of_lt short (by decide))] at h₁
  subst width
  have shortBytes : cb.data.toList.length < 2 ^ 35 := by omega
  rw [eq] at rows
  refine ⟨rfl, c, rows, rep, rfl, ?_, ?_⟩
  · simpa only [Array.length_toList, ByteArray.size] using size
  · unfold FixedChild.claims
    rw [Refine.SysDes.readClaims_of_lax ok rest shortBytes, eq]

open MultiStarkSource.Transfer
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource
open private digest_proj from IxCCAiur.Compression.Refine.Aggr.FixedLoader

/-- Additional shared helpers used after either child verifier returns. -/
def helpers : List String := [
  "Aggregation::aggr_only_claim", "Aggregation::aggr_claim_field",
  «Lists::length<[Field; 8]>», "Aggregation::aggr_claim_digest", "Aggregation::aggr_assert_digest"]

def check (s : Source F) : Bool :=
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)

private theorem transfer {s : Source F} {name : String} {args : List (SourceValue F)}
    (hs : check s = true) (mem : name ∈ helpers)
    (ob : ObsFn s.world name args h r h' cs) : ObsFn W name args h r h' cs :=
  obs_of_sharedCalls hs (List.mem_append_left _ mem) ob

/-- A successful single-claim call rules out an empty return list. -/
theorem reject_empty {s : Source F} (shared : check s = true)
    (rows : RepU64ListList h .nil r) :
    ¬ ObsFn s.world "Aggregation::aggr_only_claim" [r] h v m cs := by
  intro obs
  obtain ⟨_, _, bad, _⟩ := only_claim rows (transfer shared (by decide +kernel) obs)
  contradiction

open AggregatePure CompressWrapSpec
open Ix.Cert.ProgramBridge
open Ix.Cert.MultiStark.Pinned (verifyBatchBytesPinnedWeak)
open Refine.Aggr.B2M16 (RepAddr64 AllowedParams64 b2m16Addr)
open Refine.EndToEnd.CompiledIxVMAggrExtract
open Refine.EndToEnd.CompiledIxVMAggrExecution (checkChildKey)
open Refine.EndToEnd.CompiledIxVMOuterAggrExtract
open RecursionEntryPure

/-- A fixed IxVM leaf has exactly 96 claim bytes. Its loaded channel
and entry pass the public claim check used by the imported key gate,
and its returned digest comes from those same bytes. -/
theorem leaf {s : Source F} {idx : Nat} {cb : ByteArray} {out : SourceValue F}
    {a b : Heap F} {chCalls entryCalls outCalls : List (Call F)}
    (claims : check s = true) (index : Canon idx)
    (bound : cb.size ≤ 8 * callBound + 7)
    (ok : (readClaimsLax (ofBytes cb.data.toList)).ok = 1)
    (rest : (readClaimsLax (ofBytes cb.data.toList)).rest = .nil)
    (rows : RepU64ListList h (readClaimsLax (ofBytes cb.data.toList)).val r)
    (one : ObsFn s.world "Aggregation::aggr_only_claim" [r] h v m cs)
    (channel : ObsFn s.world "Aggregation::aggr_claim_field" [v, natV 0] m (natV 1) n chCalls)
    (len : ObsFn s.world «Lists::length<[Field; 8]>» [v] n (natV 10) a ls)
    (entry : ObsFn s.world "Aggregation::aggr_claim_field" [v, natV 1] a (natV idx) b entryCalls)
    (output : ObsFn s.world "Aggregation::aggr_claim_digest" [v, natV 2] b out h' outCalls) :
    cb.size = 96 ∧ Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim idx cb = true ∧
      ∃ c, FixedChild.claims cb = .cons c .nil ∧ u64ListLen c = 10 ∧
        out = wordsV (aggrClaimDigest c 2) ∧ WordsCanon (aggrClaimDigest c 2) := by
  obtain ⟨rfl, c, _, hc, width, size, eq⟩ := observed_width bound ok rest rows
    (transfer claims (by decide +kernel) one) channel.heap_extends
    (transfer claims (by decide +kernel) len) (by decide)
  obtain ⟨rfl, hch, cch⟩ := claim_field (by unfold Canon; decide) hc
    (transfer claims (by decide +kernel) channel)
  obtain ⟨rfl, hent, cent⟩ := claim_field (by unfold Canon; decide) hc
    (transfer claims (by decide +kernel) entry)
  obtain ⟨_, hout, co⟩ := claim_digest (by unfold Canon; decide) hc
    (transfer claims (by decide +kernel) output)
  refine ⟨size, ?_, c, eq, width, hout, co⟩
  simp only [Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim, eq, Bool.and_eq_true, beq_iff_eq]
  exact ⟨natCast_inj cch (by unfold Canon; decide) (Value.field.inj hch.symm),
    natCast_inj cent index (Value.field.inj hent.symm)⟩

/-- info: 'Refine.Aggr.FixedClaims.leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leaf

/-- The controller calls on one recursive slot determine the public digest
and the single 18-word claim. No representation of the returned list or
equality between the decoded fields and the public inputs is assumed. -/
theorem recursive {s : Source F} {ap : AllowedParams64} {ad : Digest32Words}
    {dv da sys key allowed unit out : SourceValue F} {mid child a b d e : Heap F}
    {loadCalls childCalls chCalls entryCalls digestCalls assertCalls outCalls : List (Call F)}
    (shared : FixedSource.check s = true) (claims : check s = true)
    (hda : RepAddr64 h ap.selfVkAddr da) (idx : Canon ap.aggrIdx) (adOk : WordsCanon ad)
    (load : ObsFn s.world "Aggregation::aggr_load_sys"
      [.field 1, dv, da] h sys mid loadCalls)
    (verify : ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r child childCalls)
    (one : ObsFn s.world "Aggregation::aggr_only_claim" [r] child v m cs)
    (channel : ObsFn s.world "Aggregation::aggr_claim_field" [v, natV 0] m (natV 1) n chCalls)
    (len : ObsFn s.world «Lists::length<[Field; 8]>» [v] n (natV 18) a ls)
    (entry : ObsFn s.world "Aggregation::aggr_claim_field" [v, natV 1] a (natV ap.aggrIdx) b entryCalls)
    (allowedRead : ObsFn s.world "Aggregation::aggr_claim_digest" [v, natV 2] b allowed d digestCalls)
    (compare : ObsFn s.world "Aggregation::aggr_assert_digest" [allowed, wordsV ad] d unit e assertCalls)
    (output : ObsFn s.world "Aggregation::aggr_claim_digest" [v, natV 10] e out h' outCalls)
    (loads : FieldArgsBounded loadCalls callBound) (calls : FieldArgsBounded childCalls callBound)
    (sample : SampleBound 64 childCalls) :
    ∃ digest, out = wordsV digest ∧ WordsCanon digest ∧
      ∃ kb cb pb : ByteArray, b2m16Addr kb.data.toList = ap.selfVkAddr ∧ cb.size = 160 ∧
      BoundClaim ap.aggrIdx (kb, cb, pb) ad digest ∧
      (kb.size < 2 ^ 40 → pb.size < 2 ^ 40 → checkChildKey kb 18 = true →
        verifyBatchBytesPinnedWeak kb cb pb = true) := by
  obtain ⟨_, kb, _, ok, rep, _⟩ := FixedLoader.load_sys_one hda
    (FixedSource.transfer shared (by decide +kernel) load) loads
  obtain ⟨_, seen⟩ := verify_child_observedF (kb := kb)
    (FixedSource.transfer shared (by decide +kernel) verify) calls ok rep sample
  obtain ⟨_, bound, good, rest, rows, _⟩ := seen
  obtain ⟨rfl, c, row, hc, width, _, _⟩ := observed_width bound good rest rows
    (transfer claims (by decide +kernel) one) channel.heap_extends
    (transfer claims (by decide +kernel) len) (by decide)
  obtain ⟨rfl, hch, cch⟩ := claim_field (by unfold Canon; decide) hc
    (transfer claims (by decide +kernel) channel)
  obtain ⟨rfl, hent, cent⟩ := claim_field (by unfold Canon; decide) hc
    (transfer claims (by decide +kernel) entry)
  obtain ⟨rfl, rfl, can⟩ := claim_digest (by unfold Canon; decide) hc
    (transfer claims (by decide +kernel) allowedRead)
  obtain ⟨eq, rfl, _⟩ := digest_proj
    (transfer claims (by decide +kernel) compare)
  obtain ⟨_, hout, co⟩ := claim_digest (by unfold Canon; decide) hc
    (transfer claims (by decide +kernel) output)
  exact ⟨_, hout, co, FixedRecursive.result shared hda load verify loads calls sample row width
    (natCast_inj cch (by unfold Canon; decide) (Value.field.inj hch.symm))
    (natCast_inj cent idx (Value.field.inj hent.symm)) (proj8_wordsV can adOk eq)⟩

/-- info: 'Refine.Aggr.FixedClaims.recursive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recursive

end Refine.Aggr.FixedClaims
