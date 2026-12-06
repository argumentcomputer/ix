import IxCCAiur.Compression.RecursionEntryPure
import IxCCAiur.Compression.AggregatePure
import Ix.Cert.MultiStarkSource.Source
import IxCCAiur.Compression.Refine.Aggr.Decode

/-! # The children of an `ix_aggr` execution, read off its recorded calls (`Refine.Aggr.Dec`)

An observed derivation of `MultiStark::ix_aggr` records its calls in pre-order: a call's record
is followed by the records of its own body. The child checks are the calls of
`Aggregation::aggr_verify_child(sys, key)`. Each is made, with the system `sys` just read, by
`Aggregation::aggr_child_check_env_digest` (through `aggr_load_sys`) or by
`Aggregation::aggr_dynamic_link`; in both, the last `SystemDeserialize::read_system` before the
check is the one that produced `sys`. The body of `aggr_verify_child` reads the claims stream
from channel `2` and calls `StarkVerifier::read_claims` on it, then `verify_batch_at`, which
calls `ProofDeserialize::read_batch` and `StarkVerifier::verify_batch(sys, batch)`. So, for the
check recorded at position `j`:

* the **key bytes** are the stream argument of the last `read_system` call before `j`
  (`keyCall`);
* the **claims bytes** are the stream argument of the first `read_claims` call after `j`
  (`claimsCall`);
* the **proof bytes** are, by definition, the canonical encoding (`RepIface.encodeProof`, at the
  pinning flag of the system the key bytes decode to) of the batch `absBatch` reads off the
  batch argument of the first `verify_batch` call after `j` (`batchCall`).

The circuit binds the key and claims bytes as stream arguments of those calls, and the parsed
batch as the argument of `verify_batch`; it never holds the proof bytes as a stream
(`read_batch` reads them through hints), so the bytes it verified are only determined up to
the parse. The canonical encoding is the representative: it decodes to the verified batch.

The statements about positions (`CheckOk`, `Good`) only ever look at the calls between the check
and the calls it reads, so they are preserved by appending calls on either side
(`Good.append`): this is how they are assembled along a derivation.

`RepIface` collects the compound representations this needs (systems, batches, the batch
decoder and the proof encoder), and is provisional: it is instantiated with the definitions of
`Refine.Rep`. -/

set_option autoImplicit false

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure RecursionEntryPure

/-! ## Names -/

def avcName : String := "Aggregation::aggr_verify_child"
def readSystemName : String := "SystemDeserialize::read_system"
def readClaimsName : String := "StarkVerifier::read_claims"
def verifyBatchName : String := "StarkVerifier::verify_batch"
def loadSysName : String := "Aggregation::aggr_load_sys"
def dynLinkName : String := "Aggregation::aggr_dynamic_link"

/-! ## The compound representations (provisional interface) -/

/-- **The compound representations** the child decoder and the leaf statements use: a deployed
`SystemDeserialize::Sys` holding a mirror `SysKey` (`RepSys`), a deployed
`ProofDeserialize::Batch` holding a mirror `BatchProof` (`RepBatch`), the batches the reader can
return at a pinning flag (`BatchOk`), the decoder of batches (`absBatch`) and the canonical
encoder of batch proofs (`encodeProof`). Provisional: instantiated with `Refine.Rep`. -/
structure RepIface where
  RepSys : Heap F → SysKey → SourceValue F → Prop
  RepBatch : Heap F → BatchProof → SourceValue F → Prop
  BatchOk : Nat → BatchProof → Prop
  absBatch : Heap F → SourceValue F → Option BatchProof
  encodeProof : Nat → BatchProof → List UInt8

/-! ## Reading a call -/

/-- The first call named `n` after position `j`. -/
def nextCall (n : String) (cs : List (Call F)) (j : Nat) : Option (Call F) :=
  (cs.drop (j + 1)).find? (·.name == n)

/-- The last call named `n` before position `j`. -/
def lastCall (p : Call F → Bool) (cs : List (Call F)) (j : Nat) : Option (Call F) :=
  (cs.take j).reverse.find? p

/-- The bytes of the stream that is a call's first argument. -/
def streamArg (c : Call F) : Option (List UInt8) :=
  match c.args with
  | s :: _ => streamBytes c.heap s
  | [] => none

/-- The batch that is a call's second argument. -/
def batchArg (R : RepIface) (c : Call F) : Option BatchProof :=
  match c.args with
  | _ :: b :: _ => R.absBatch c.heap b
  | _ => none

/-- The pinning flag of the system the key bytes decode to. -/
def pinOf (kb : List UInt8) : Nat := (readSystem (WireBridge.ofBytes kb)).val.params.pinning

/-- **The child read off the check at position `j`**, as `(key, claims, proof)` bytes; empty
where a call is missing. -/
def childAt (R : RepIface) (cs : List (Call F)) (j : Nat) : List UInt8 × List UInt8 × List UInt8 :=
  let kb := ((lastCall (·.name == readSystemName) cs j).bind streamArg).getD []
  let cb := ((nextCall readClaimsName cs j).bind streamArg).getD []
  let pb := (((nextCall verifyBatchName cs j).bind (batchArg R)).map
    (R.encodeProof (pinOf kb))).getD []
  (kb, cb, pb)

/-- The index of the `i`-th element satisfying `p`. -/
def idxOf {α : Type} (p : α → Bool) : List α → Nat → Option Nat
  | [], _ => none
  | x :: xs, i =>
    if p x then (if i = 0 then some 0 else (idxOf p xs (i - 1)).map (· + 1))
    else (idxOf p xs i).map (· + 1)

/-- The position of the `i`-th child check. -/
def checkIdx (cs : List (Call F)) (i : Nat) : Option Nat := idxOf (·.name == avcName) cs i

/-- **The `i`-th child of an `ix_aggr` execution with calls `cs`**: the child read off its
`i`-th child check (`childAt`), as a byte node. -/
def childDec (R : RepIface) (cs : List (Call F)) (i : Nat) : ByteArray × ByteArray × ByteArray :=
  match checkIdx cs i with
  | some j =>
    let n := childAt R cs j
    (⟨n.1.toArray⟩, ⟨n.2.1.toArray⟩, ⟨n.2.2.toArray⟩)
  | none => (ByteArray.empty, ByteArray.empty, ByteArray.empty)

theorem idxOf_spec {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i : Nat), i < (l.filter p).length →
      ∃ j x, idxOf p l i = some j ∧ l[j]? = some x ∧ p x = true
  | [], i, h => by simp at h
  | x :: xs, i, h => by
    by_cases hp : p x
    · rw [List.filter_cons_of_pos hp, List.length_cons] at h
      by_cases hi : i = 0
      · exact ⟨0, x, by simp [idxOf, hp, hi], rfl, hp⟩
      · obtain ⟨j, y, h1, h2, h3⟩ := idxOf_spec p xs (i - 1) (by omega)
        exact ⟨j + 1, y, by simp [idxOf, hp, hi, h1], by simpa using h2, h3⟩
    · rw [List.filter_cons_of_neg hp] at h
      obtain ⟨j, y, h1, h2, h3⟩ := idxOf_spec p xs i h
      exact ⟨j + 1, y, by simp [idxOf, hp, h1], by simpa using h2, h3⟩

/-! ## What a check establishes -/

/-- The packed key digest as the deployed `[Field; 8]`. -/
def wordsV (d : Digest32Words) : SourceValue F :=
  .tuple [natV d.w0, natV d.w1, natV d.w2, natV d.w3, natV d.w4, natV d.w5, natV d.w6,
    natV d.w7]

/-- The packed BLAKE3 digest of bytes. -/
def keyDigest (kb : List UInt8) : Digest32Words :=
  packDigest (blake3HashBytes (WireBridge.ofBytes kb))

/-- The value `v` agrees with the packed digest `d` at each of its eight positions (as the deployed
`aggr_assert_digest` checks). -/
def Proj8 (d : Digest32Words) (v : SourceValue F) : Prop :=
  ∀ i, i < 8 → projectValue v i = projectValue (wordsV d) i

/-- **What a child check establishes about its child** `(kb, cb, canonical proof of B)`, with
`cB` the `verify_batch` call that verified `B`: the decode/verify core of the mirror accepts it;
the claims are exactly one claim (`aggr_only_claim`); the key decodes (`readSystem`) and `B` is a
batch the reader returns at the key's pinning flag; and `cB` is an observed `verify_batch`
derivation within the execution bound on values representing the decoded system and `B`, so
further facts about `verify_batch` apply to it. -/
def ChildFacts (R : RepIface) (kb cb : List UInt8) (B : BatchProof) (cB : Call F) : Prop :=
  verifyBatchBytesCore 1 (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
      (WireBridge.ofBytes (R.encodeProof (pinOf kb) B)) = 1 ∧
    (AggregatePure.aggrOnlyClaim (readClaims (WireBridge.ofBytes cb)).val).ok = 1 ∧
    (readSystem (WireBridge.ofBytes kb)).ok = 1 ∧ R.BatchOk (pinOf kb) B ∧
    ∃ (sysV bv r : SourceValue F) (h' : Heap F) (cs' : List (Call F)),
      cB.args = [sysV, bv] ∧ R.RepSys cB.heap (readSystem (WireBridge.ofBytes kb)).val sysV ∧
      R.RepBatch cB.heap B bv ∧
      ObsFn MultiStarkSource.Aggregate.W verifyBatchName cB.args cB.heap r h' cs' ∧
      FieldArgsBounded cs' callBound

/-- **The check at position `j` accepts its child**: the key, claims and batch calls exist and
decode; the decode/verify core of the mirror accepts `(key, claims, canonical proof)`; and the
key digest is one of the two digests `dV`, `dA` the aggregator pins (as deployed values), or the
check is the external one of `aggr_dynamic_link` (the last of `aggr_load_sys` and
`aggr_dynamic_link` before it is the latter). -/
def CheckOk (R : RepIface) (dV dA : SourceValue F) (cs : List (Call F)) (j : Nat) : Prop :=
  ∃ (cK cC cB : Call F) (kb cb : List UInt8) (B : BatchProof),
    lastCall (·.name == readSystemName) cs j = some cK ∧ streamArg cK = some kb ∧
    nextCall readClaimsName cs j = some cC ∧ streamArg cC = some cb ∧
    nextCall verifyBatchName cs j = some cB ∧ batchArg R cB = some B ∧
    ChildFacts R kb cb B cB ∧
    (Proj8 (keyDigest kb) dV ∨ Proj8 (keyDigest kb) dA ∨
      ∃ cE, lastCall (fun c => c.name == loadSysName || c.name == dynLinkName) cs j = some cE ∧
        cE.name = dynLinkName)

/-- **Every child check in `cs` accepts its child.** -/
def Good (R : RepIface) (dV dA : SourceValue F) (cs : List (Call F)) : Prop :=
  ∀ j c, cs[j]? = some c → c.name = avcName → CheckOk R dV dA cs j

theorem CheckOk.childAt {R : RepIface} {dV dA : SourceValue F} {cs : List (Call F)} {j : Nat}
    (h : CheckOk R dV dA cs j) :
    ∃ (kb cb : List UInt8) (B : BatchProof),
      childAt R cs j = (kb, cb, R.encodeProof (pinOf kb) B) ∧
      verifyBatchBytesCore 1 (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
        (WireBridge.ofBytes (R.encodeProof (pinOf kb) B)) = 1 ∧
      (Proj8 (keyDigest kb) dV ∨ Proj8 (keyDigest kb) dA ∨
        ∃ cE, lastCall (fun c => c.name == loadSysName || c.name == dynLinkName) cs j = some cE ∧
          cE.name = dynLinkName) := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨kb, cb, B, by simp [Refine.Aggr.childAt, h1, h2, h3, h4, h5, h6], h7.1, h8⟩

/-! ## Locality -/

theorem nextCall_append_left {n : String} {l r : List (Call F)} {j : Nat} {c : Call F}
    (hj : j < l.length) (h : nextCall n l j = some c) : nextCall n (l ++ r) j = some c := by
  unfold nextCall at *
  rw [List.drop_append_of_le_length (by omega), List.find?_append, h]
  rfl

theorem nextCall_append_right {n : String} {l r : List (Call F)} {j : Nat} :
    nextCall n (l ++ r) (l.length + j) = nextCall n r j := by
  unfold nextCall
  rw [show l.length + j + 1 = l.length + (j + 1) by omega, List.drop_append]
  simp [List.drop_eq_nil_of_le (show l.length ≤ l.length + (j + 1) by omega)]

theorem lastCall_append_left {p : Call F → Bool} {l r : List (Call F)} {j : Nat}
    (hj : j ≤ l.length) : lastCall p (l ++ r) j = lastCall p l j := by
  unfold lastCall
  rw [List.take_append_of_le_length hj]

theorem lastCall_append_right {p : Call F → Bool} {l r : List (Call F)} {j : Nat} {c : Call F}
    (h : lastCall p r j = some c) : lastCall p (l ++ r) (l.length + j) = some c := by
  unfold lastCall at *
  rw [List.take_append, List.take_of_length_le (by omega), show l.length + j - l.length = j by omega,
    List.reverse_append, List.find?_append, h]
  rfl

theorem CheckOk.append_left {R : RepIface} {dV dA : SourceValue F} {l r : List (Call F)}
    {j : Nat} (hj : j < l.length) (h : CheckOk R dV dA l j) : CheckOk R dV dA (l ++ r) j := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨cK, cC, cB, kb, cb, B, ?_, h2, nextCall_append_left hj h3, h4,
    nextCall_append_left hj h5, h6, h7, ?_⟩
  · rw [lastCall_append_left hj.le]; exact h1
  · rcases h8 with h8 | h8 | ⟨cE, hE, hn⟩
    · exact Or.inl h8
    · exact Or.inr (Or.inl h8)
    · exact Or.inr (Or.inr ⟨cE, by rw [lastCall_append_left hj.le]; exact hE, hn⟩)

theorem CheckOk.append_right {R : RepIface} {dV dA : SourceValue F} {l r : List (Call F)}
    {j : Nat} (h : CheckOk R dV dA r j) : CheckOk R dV dA (l ++ r) (l.length + j) := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨cK, cC, cB, kb, cb, B, lastCall_append_right h1, h2,
    by rw [nextCall_append_right]; exact h3, h4, by rw [nextCall_append_right]; exact h5, h6, h7, ?_⟩
  rcases h8 with h8 | h8 | ⟨cE, hE, hn⟩
  · exact Or.inl h8
  · exact Or.inr (Or.inl h8)
  · exact Or.inr (Or.inr ⟨cE, lastCall_append_right hE, hn⟩)

theorem Good.append {R : RepIface} {dV dA : SourceValue F} {l r : List (Call F)}
    (hl : Good R dV dA l) (hr : Good R dV dA r) : Good R dV dA (l ++ r) := by
  intro j c hc hn
  by_cases hj : j < l.length
  · rw [List.getElem?_append_left hj] at hc
    exact (hl j c hc hn).append_left hj
  · obtain ⟨k, rfl⟩ : ∃ k, j = l.length + k := ⟨j - l.length, by omega⟩
    rw [List.getElem?_append_right (by omega), show l.length + k - l.length = k by omega] at hc
    exact (hr k c hc hn).append_right

theorem Good.nil (R : RepIface) (dV dA : SourceValue F) : Good R dV dA [] :=
  fun _ _ hc _ => by simp at hc

/-- Calls without a child check are good. -/
theorem Good.of_forall {R : RepIface} {dV dA : SourceValue F} {cs : List (Call F)}
    (h : ∀ c ∈ cs, c.name ≠ avcName) : Good R dV dA cs :=
  fun _ c hc hn => absurd hn (h c (List.mem_of_getElem? hc))

/-- A record that is not a child check, followed by good calls. -/
theorem Good.cons {R : RepIface} {dV dA : SourceValue F} {c : Call F} {cs : List (Call F)}
    (hc : c.name ≠ avcName) (h : Good R dV dA cs) : Good R dV dA (c :: cs) := by
  have : c :: cs = [c] ++ cs := rfl
  rw [this]
  exact Good.append (Good.of_forall (by simpa using hc)) h

end Refine.Aggr
