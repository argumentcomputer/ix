import IxCCAiur.Compression.Refine.Aggr.Slice
import IxCCAiur.Compression.Refine.Aggr.Core
import IxCCAiur.Compression.Refine.Aggr.Closure
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier1
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier2
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier3
import Aiur.Generic.Refinement.ObsExt
import IxCCAiur.Compression.Refine.Rep.Names

/-! # The child check: `verify_batch_at` and `aggr_verify_child` (`Refine.Aggr.Seg`)

* `verify_batch_at_seg`: `StarkVerifier::verify_batch_at(sys, idx, len, claims)` on a system the
  key bytes decode to and claims representing `y`. Its first `verify_batch` call verifies a batch
  `B` that the reader returns at the key's pinning flag, `verifyBatchWithFloor 1` accepts `B`,
  and the batch's claims are `y` (`assertSameClaims`).
* `verify_child_seg`: `Aggregation::aggr_verify_child(sys, key)`. Its first `read_claims` call
  reads claims bytes `cb` that `readClaims` accepts with nothing left over, it returns them, and
  its first `verify_batch` call is as above.

Positions are read with `List.find?`: the calls before the located one are below a reader whose
calls stay in `leafNames` (`Refine.Aggr.Closure`), which holds none of the located names. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)

/-! ## Loads of represented lists -/

theorem loadValue_ok {h : Heap F} {v u : SourceValue F} (hl : loadValue h v = .ok u) :
    ∃ t a, v = .ptr t a ∧ h[a]? = some u := by
  cases v with
  | ptr t a =>
    unfold Aiur.loadValue at hl
    cases hc : h[a]? with
    | none => simp [hc, throw, throwThe, MonadExceptOf.throw] at hl
    | some w =>
      simp only [hc] at hl
      by_cases ht : w.type ≠ t
      · simp [ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hl
      · simp only [ht, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hl
        cases hl
        exact ⟨t, a, rfl, hc⟩
  | _ => simp [Aiur.loadValue, throw, throwThe, MonadExceptOf.throw] at hl

/-- A load of a represented list is its first node. -/
theorem repLinked_load {α : Type} {E : String} {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {v : SourceValue F}
    (rep : RepLinkedList E "Nil" "Cons" R h xs v) {e c : String} {vs : List (SourceValue F)}
    (hl : loadValue h v = .ok (.construct e c vs)) :
    (c = "Nil" ∧ xs = []) ∨
      (c = "Cons" ∧ ∃ x xs' a b, xs = x :: xs' ∧ vs = [a, b] ∧ R h x a ∧
        RepLinkedList E "Nil" "Cons" R h xs' b) := by
  obtain ⟨t, a, hv, ha⟩ := loadValue_ok hl
  cases rep with
  | nil cell =>
    simp only [Value.ptr.injEq] at hv
    obtain ⟨-, rfl⟩ := hv
    rw [cell] at ha
    simp only [Option.some.injEq, Value.construct.injEq] at ha
    exact Or.inl ⟨ha.2.1.symm, rfl⟩
  | cons cell headRep tailRep =>
    simp only [Value.ptr.injEq] at hv
    obtain ⟨-, rfl⟩ := hv
    rw [cell] at ha
    simp only [Option.some.injEq, Value.construct.injEq] at ha
    obtain ⟨-, hc, hvs⟩ := ha
    exact Or.inr ⟨hc.symm, _, _, _, _, rfl, hvs.symm, headRep, tailRep⟩

/-- A represented byte stream that loads to a `Nil` node is empty. -/
theorem repBytes_nil {h : Heap F} {rb : ByteList} {v : SourceValue F} (r : RepBytes h rb v)
    {e : String} {vs : List (SourceValue F)} (hl : loadValue h v = .ok (.construct e "Nil" vs)) :
    rb = .nil := by
  obtain ⟨l, rfl, hs⟩ := r
  rcases repLinked_load hs hl with ⟨-, rfl⟩ | ⟨h1, -⟩
  · rfl
  · simp at h1

/-! ## Locating calls -/

theorem find?_append_of_none {p : Call F → Bool} {l r : List (Call F)}
    (h : ∀ c ∈ l, p c = false) : (l ++ r).find? p = r.find? p := by
  rw [List.find?_append, List.find?_eq_none.2 (fun c hc => by simp [h c hc])]
  rfl

/-- The calls below a function whose body has call sites in `leafNames` have no located name. -/
theorem leaf_calls {name : String} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} (ob : ObsFn W name args h r h' cs)
    (hbody : ∀ types locals expr, W.prepare name args = .ok (types, locals, expr) →
      AllIn (· ∈ leafNames) (sourceCalls types expr)) :
    ∀ c ∈ cs, c.name ∈ leafNames :=
  obs_calls_mem_of_body leafNames_closed ob hbody

/-- The located names are not leaf names. -/
theorem ne_of_leaf {c : Call F} (hc : c.name ∈ leafNames) :
    c.name ≠ avcName ∧ c.name ≠ readSystemName ∧ c.name ≠ readClaimsName ∧
      c.name ≠ verifyBatchName ∧ c.name ≠ loadSysName ∧ c.name ≠ dynLinkName := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := not_mem_leafNames
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro he <;> rw [he] at hc
  · exact h1 hc
  · exact h2 hc
  · exact h3 hc
  · exact h4 hc
  · exact h5 hc
  · exact h6 hc

/-- The calls below a leaf function have no located name. -/
theorem leaf_calls_mem {name : String} (hn : name ∈ leafNames) {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} (ob : ObsFn W name args h r h' cs) :
    ∀ c ∈ cs, c.name ∈ leafNames :=
  obs_calls_mem_of_closed leafNames_closed ob hn

/-! ## `verify_batch_at` -/

/-- **`StarkVerifier::verify_batch_at(sys, idx, len, claims)`** on a system the key bytes `kb`
decode to and claims representing `y`. Its first `verify_batch` call has the system and a batch
`B` the reader returns at the key's pinning flag as arguments, `verifyBatchWithFloor 1` accepts
`B`, and `B`'s claims are `y`. -/
theorem verify_batch_at_seg {R : RepIface} (L : SliceLeaves R)
    {sysV idx len claimsV r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {kb : ByteList}
    {y : U64ListList}
    (ob : ObsFn W "StarkVerifier::verify_batch_at" [sysV, idx, len, claimsV] h r h' cs)
    (hb : FieldArgsBounded cs callBound) (hsys : (readSystem kb).ok = 1)
    (hrs : R.RepSys h (readSystem kb).val sysV) (hy : RepU64ListList h y claimsV) :
    Heap.Extends h h' ∧ ∃ (cB : Call F) (B : BatchProof),
      cs.find? (·.name == verifyBatchName) = some cB ∧ batchArg R cB = some B ∧
      R.BatchOk (readSystem kb).val.params.pinning B ∧
      (verifyBatchWithFloor 1 (readSystem kb).val B).ok = 1 ∧
      assertSameClaims (verifyBatchWithFloor 1 (readSystem kb).val B).claims y = 1 ∧
      ∃ (bv r' : SourceValue F) (h'' : Heap F) (cs' : List (Call F)),
        cB.args = [sysV, bv] ∧ R.RepSys cB.heap (readSystem kb).val sysV ∧
        R.RepBatch cB.heap B bv ∧ ObsFn W verifyBatchName cB.args cB.heap r' h'' cs' ∧
        FieldArgsBounded cs' callBound := by
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch_at».obs ob with
    ⟨m3, cs2, vpin, m1, cs1, batch, stop, vsum, found, m4, cs3, vas, m5, cs4,
      evp, evr, -, -, evv, eva, -, -, rfl, hcalls⟩
  subst hcalls
  obtain ⟨rfl, rfl⟩ := L.sys_pinning evp.erase hrs
  obtain ⟨e2, bv, stop', B, hbt, hok, hrb⟩ :=
    L.read_batch evr (hb.mono fun x hx => by simp [hx]) hsys
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hbt
  obtain ⟨rfl, rfl⟩ := hbt
  have hrs2 := L.repSys_mono e2 hrs
  obtain ⟨e3, hvok, hrc⟩ := L.verify_batch evv (hb.mono fun x hx => by simp [hx]) hsys hrs2 hok hrb
  obtain ⟨-, hasc, -⟩ := L.assert_same_claims eva.erase hrc (repU64ListList_mono (e2.trans e3) hy)
  have hl1 := leaf_calls_mem (by decide +kernel) evp
  have hl2 := leaf_calls_mem (by decide +kernel) evr
  refine ⟨e2.trans (e3.trans (eva.heap_extends)), ⟨"StarkVerifier::verify_batch", [sysV, batch], m3⟩, B, ?_, ?_, hok,
    hvok, hasc, batch, _, _, _, rfl, hrs2, hrb, evv, hb.mono fun x hx => by simp [hx]⟩
  · rw [List.find?_cons_of_neg (by simp [verifyBatchName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl1 c hc)).2.2.2.1),
      List.find?_cons_of_neg (by simp [verifyBatchName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl2 c hc)).2.2.2.1),
      List.find?_cons_of_pos (by simp [verifyBatchName])]
  · simp [batchArg, L.absBatch_of_rep hrb]

end Refine.Aggr
