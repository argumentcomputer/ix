import IxCCAiur.Compression.Refine.SysDes.Lib
import Ix.Cert.MultiStarkSource.Obs.MProofDeserialize
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier3

/-! # The stream readers of words and claims (`Refine.SysDes.Claims`)

`ProofDeserialize::read_u8`, `read_u64` and `read_count` read a byte, a word and a count from
the front of a byte stream; `StarkVerifier::read_claims` reads the claims: a count of claims,
each a count of words, every word below the Goldilocks order. Their mirrors are `readU8`,
`readU64LE`, `readCountLax` (`readCount` with the deployed range, `Refine.SysDes.Mirror`) and
`readClaimsLax`.

The lemmas are stated on the bytes `l` a stream holds (`Leaf.Stream`): every derivation consumes
a prefix of `l`, the mirror on `ofBytes l` succeeds with the value the derivation returns, and
the derivation's rest stream holds the bytes the mirror leaves. The refinement lemmas
(`ProofDeserialize.read_u8_refines`, …, `StarkVerifier.read_claims_refines`) restate them on
`RepBytes`.

The deployed count reader accepts every word below `2^56`, the mirror's `readCount` only counts
below `2^32` that are at most the number of remaining bytes. A derivation of `read_claims`
reads at least `8 c` bytes after a count `c`, so on a stream of fewer than `2^35` bytes every
count it accepts is one the mirror accepts (`readClaims_of_lax`). `read_claims_refines` takes
that length bound. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.SysDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (byteV Stream)
open Aiur.Library.List (RepList repList_heapMono₂)


theorem stream_mono {h h' : Heap F} {l : List UInt8} {p : SourceValue F}
    (ext : Heap.Extends h h') (hs : Stream h l p) : Stream h' l p :=
  Aiur.Library.Bytes.repByteStream_heapMono₂ _ ext hs

theorem natCast_eq_zero {c : Nat} (hc : Canon c) (h : (c : F) = 0) : c = 0 :=
  natCast_inj hc (by unfold Canon; decide) (by simpa using h)

/-! ## Bytes and words -/

theorem read_u8_obs {l : List UInt8} {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hs : Stream h l s) (ev : ObsFn W "ProofDeserialize::read_u8" [s] h r h' cs) :
    h' = h ∧ ∃ b l' q, l = b :: l' ∧ r = .tuple [byteV b, q] ∧ Stream h l' q := by
  obtain ⟨x, q, hl, hr, hh, _⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_u8».obs ev
  obtain ⟨b, l', rfl, rfl, hq⟩ := stream_load hs hl
  exact ⟨hh, b, l', q, rfl, hr, hq⟩

/-- One step of a chain of byte reads: the read leaves the heap, consumes a byte. -/
theorem read_u8_step {l : List UInt8} {s x s' : SourceValue F} {h m : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "ProofDeserialize::read_u8" [s] h (.tuple [x, s']) m cs) :
    m = h ∧ ∃ b l', l = b :: l' ∧ x = byteV b ∧ Stream h l' s' := by
  obtain ⟨rfl, b, l', q, rfl, he, hq⟩ := read_u8_obs hs ev
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨rfl, b, l', rfl, rfl, hq⟩

theorem read_u64_obs {l : List UInt8} {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hs : Stream h l s) (ev : ObsFn W "ProofDeserialize::read_u64" [s] h r h' cs) :
    h' = h ∧ ∃ b0 b1 b2 b3 b4 b5 b6 b7 l' q,
      l = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l' ∧
      r = .tuple [.tuple [byteV b0, byteV b1, byteV b2, byteV b3, byteV b4, byteV b5, byteV b6,
        byteV b7], q] ∧ Stream h l' q := by
  obtain ⟨m0, _, x0, s0, m1, _, x1, s1, m2, _, x2, s2, m3, _, x3, s3, m4, _, x4, s4, m5, _, x5,
    s5, m6, _, x6, s6, m7, _, x7, s7, e0, e1, e2, e3, e4, e5, e6, e7, hr, hh, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_u64».obs ev
  obtain ⟨rfl, b0, l0, rfl, rfl, h0⟩ := read_u8_step hs e0
  obtain ⟨rfl, b1, l1, rfl, rfl, h1⟩ := read_u8_step h0 e1
  obtain ⟨rfl, b2, l2, rfl, rfl, h2⟩ := read_u8_step h1 e2
  obtain ⟨rfl, b3, l3, rfl, rfl, h3⟩ := read_u8_step h2 e3
  obtain ⟨rfl, b4, l4, rfl, rfl, h4⟩ := read_u8_step h3 e4
  obtain ⟨rfl, b5, l5, rfl, rfl, h5⟩ := read_u8_step h4 e5
  obtain ⟨rfl, b6, l6, rfl, rfl, h6⟩ := read_u8_step h5 e6
  obtain ⟨rfl, b7, l7, rfl, rfl, h7⟩ := read_u8_step h6 e7
  exact ⟨hh, b0, b1, b2, b3, b4, b5, b6, b7, l7, s7, rfl, hr, h7⟩

theorem read_count_obs {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "ProofDeserialize::read_count" [s] h r h' cs) :
    h' = h ∧ ∃ b0 b1 b2 b3 b4 b5 b6 b7 l' q,
      l = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l' ∧ b7.toNat = 0 ∧
      r = .tuple [natV (le8 b0 b1 b2 b3 b4 b5 b6 b7), q] ∧ Stream h l' q := by
  obtain ⟨m, _, xv, xs, v, m', _, e64, hr, etf, hh, _⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_count».obs ev
  obtain ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, l', q, rfl, he, hq⟩ := read_u64_obs hs e64
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨h7, rfl, rfl⟩ := u64ToField_obs etf
  exact ⟨hh, b0, b1, b2, b3, b4, b5, b6, b7, l', _, rfl, h7, hr, hq⟩

/-- A count the deployed reader accepts is a canonical field element. -/
theorem le8_canon {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8} (h7 : b7.toNat = 0) :
    Canon (le8 b0 b1 b2 b3 b4 b5 b6 b7) ∧ le8 b0 b1 b2 b3 b4 b5 b6 b7 < 2 ^ 56 := by
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  have := b4.toNat_lt; have := b5.toNat_lt; have := b6.toNat_lt
  refine ⟨?_, ?_⟩
  · show _ < 18446744069414584321
    simp only [le8]; omega
  · simp only [le8]; omega

theorem readCountLax_of_bytes {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8} (h7 : b7.toNat = 0)
    (l : List UInt8) :
    readCountLax (ofBytes (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l)) =
      { ok := 1, val := le8 b0 b1 b2 b3 b4 b5 b6 b7, rest := ofBytes l } := by
  simp only [readCountLax_cons, h7, ↓reduceIte, le8_eq_u64Val]

/-- The mirror word of eight bytes is represented by their value. -/
theorem repU64_wordOf (h : Heap F) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    RepU64 h (wordOf b0 b1 b2 b3 b4 b5 b6 b7)
      (.tuple [byteV b0, byteV b1, byteV b2, byteV b3, byteV b4, byteV b5, byteV b6,
        byteV b7]) :=
  ⟨rfl, b0.toNat_lt, b1.toNat_lt, b2.toNat_lt, b3.toNat_lt, b4.toNat_lt, b5.toNat_lt,
    b6.toNat_lt, b7.toNat_lt⟩

theorem glLtPBytes_wordOf {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8}
    (hlt : le8 b0 b1 b2 b3 b4 b5 b6 b7 < Cryptix.CertiFRI.P3.Goldilocks.order) :
    glLtPBytes (wordOf b0 b1 b2 b3 b4 b5 b6 b7) = 1 := by
  rw [glLtPBytes_eq_one_iff b0.toNat_lt b1.toNat_lt b2.toNat_lt b3.toNat_lt b4.toNat_lt
    b5.toNat_lt b6.toNat_lt b7.toNat_lt, ← le8_eq_u64Val]
  exact hlt

/-! ## Claims -/

theorem canon_zero : Canon 0 := by
  show 0 < 18446744069414584321
  omega

theorem natV_succ_ne_zero {c : Nat} (hc : Canon (c + 1)) : natV (c + 1) ≠ (.field 0 : SourceValue F) := by
  intro h
  have := natCast_inj hc canon_zero (by simpa using Value.field.inj h)
  omega

theorem natV_sub_one {c : Nat} {v : SourceValue F}
    (h : evalBinOp .sub (natV (c + 1)) (.field 1 : SourceValue F) = .ok v) : v = natV c := by
  simp only [natV, sub_field, Except.ok.injEq] at h
  rw [← h]
  congr 1
  push_cast
  ring

/-- **`StarkVerifier::read_claim_vals_n(s, c)`** reads `c` canonical words: the mirror's
`readCanonicalU64VecN`. -/
theorem read_claim_vals_n_obs : ∀ (c : Nat) {l : List UInt8} {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon c → Stream h l s →
    ObsFn W "StarkVerifier::read_claim_vals_n" [s, natV c] h r h' cs →
    Heap.Extends h h' ∧ ∃ vs l' cv q,
      readCanonicalU64VecN (ofBytes l) c = { ok := 1, val := vs, rest := ofBytes l' } ∧
      r = .tuple [cv, q] ∧ RepU64List h' vs cv ∧ Stream h' l' q := by
  intro c
  induction c with
  | zero =>
    intro l s r h h' cs _ hs ev
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::read_claim_vals_n».obs ev with
      ⟨m, _, hr, hm, hh, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hne, _, _, _, _, _, _, _, _, _⟩
    · subst hm hh
      refine ⟨Heap.Extends.snoc h _, .nil, l, _, s, by simp [readCanonicalU64VecN], hr, ?_,
        stream_mono (Heap.Extends.snoc h _) hs⟩
      unfold RepU64List
      rw [u64NodeEnum_eq]
      exact repList_nil_snoc _ _ h
    · exact absurd (by simp) hne
  | succ c ih =>
    intro l s r h h' cs hc hs ev
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::read_claim_vals_n».obs ev with
      ⟨m, hx, _, _, _, _⟩ |
      ⟨m1, _, xx, xs, vlt, m2, _, m3, _, vsub, xrest, xs2, m4, _, e64, elt, hvlt, hsub, erec,
        hr, hm4, hh, _⟩
    · exact absurd hx (natV_succ_ne_zero hc)
    · obtain ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, l1, q1, rfl, he, hq1⟩ := read_u64_obs hs e64
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hlt, rfl⟩ := glLtP_one elt hvlt
      obtain rfl := natV_sub_one hsub
      obtain ⟨ext, vs, l', cv, q, hmir, hrr, hrep, hq⟩ := ih (Nat.lt_of_succ_lt hc) hq1 erec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
      obtain ⟨rfl, rfl⟩ := hrr
      subst hm4 hh hr
      refine ⟨ext.trans (Heap.Extends.snoc _ _), .cons (wordOf b0 b1 b2 b3 b4 b5 b6 b7) vs, l', _,
        _, ?_, rfl, ?_, stream_mono (Heap.Extends.snoc _ _) hq⟩
      · simp [readCanonicalU64VecN, readU64LE_cons, glLtPBytes_wordOf hlt, hmir]
      · unfold RepU64List at hrep ⊢
        rw [u64NodeEnum_eq] at hrep ⊢
        exact repList_cons_snoc repU64_mono (repU64_wordOf _ _ _ _ _ _ _ _ _) hrep

/-- **`StarkVerifier::read_one_claim(s)`** reads a count and that many canonical words. -/
theorem read_one_claim_obs {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "StarkVerifier::read_one_claim" [s] h r h' cs) :
    Heap.Extends h h' ∧ ∃ b0 b1 b2 b3 b4 b5 b6 b7 l1 vs l' cv q,
      l = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l1 ∧ b7.toNat = 0 ∧
      readCanonicalU64VecN (ofBytes l1) (le8 b0 b1 b2 b3 b4 b5 b6 b7) =
        { ok := 1, val := vs, rest := ofBytes l' } ∧
      r = .tuple [cv, q] ∧ RepU64List h' vs cv ∧ Stream h' l' q := by
  obtain ⟨m, _, xm, xs, _, ec, evals, _⟩ := MultiStarkSource.Aggregate.Obs.«StarkVerifier::read_one_claim».obs ev
  obtain ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, l1, q1, rfl, h7, he, hq1⟩ := read_count_obs hs ec
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨ext, vs, l', cv, q, hmir, hr, hrep, hq⟩ :=
    read_claim_vals_n_obs _ (le8_canon h7).1 hq1 evals
  exact ⟨ext, b0, b1, b2, b3, b4, b5, b6, b7, l1, vs, l', cv, q, rfl, h7, hmir, hr, hrep, hq⟩

/-- **`StarkVerifier::read_claims_n(s, c)`** reads `c` claims: the mirror's `readClaimsNLax`. -/
theorem read_claims_n_obs : ∀ (c : Nat) {l : List UInt8} {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon c → Stream h l s →
    ObsFn W "StarkVerifier::read_claims_n" [s, natV c] h r h' cs →
    Heap.Extends h h' ∧ ∃ vss l' cv q,
      readClaimsNLax (ofBytes l) c = { ok := 1, val := vss, rest := ofBytes l' } ∧
      r = .tuple [cv, q] ∧ RepU64ListList h' vss cv ∧ Stream h' l' q := by
  intro c
  induction c with
  | zero =>
    intro l s r h h' cs _ hs ev
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::read_claims_n».obs ev with
      ⟨m, _, hr, hm, hh, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hne, _, _, _, _, _, _, _⟩
    · subst hm hh
      refine ⟨Heap.Extends.snoc h _, .nil, l, _, s, by simp [readClaimsNLax], hr, ?_,
        stream_mono (Heap.Extends.snoc h _) hs⟩
      unfold RepU64ListList
      rw [u64ListNodeEnum_eq]
      exact repList_nil_snoc _ _ h
    · exact absurd (by simp) hne
  | succ c ih =>
    intro l s r h h' cs hc hs ev
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::read_claims_n».obs ev with
      ⟨m, hx, _, _, _, _⟩ |
      ⟨m1, _, xc, xs, m2, _, vsub, xrest, xs2, m3, _, eone, hsub, erec, hr, hm3, hh, _⟩
    · exact absurd hx (natV_succ_ne_zero hc)
    · obtain ⟨ext1, b0, b1, b2, b3, b4, b5, b6, b7, l1, vs, l2, cv1, q1, rfl, h7, hmir1, he,
        hrep1, hq1⟩ := read_one_claim_obs hs eone
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain rfl := natV_sub_one hsub
      obtain ⟨ext2, vss, l', cv, q, hmir, hrr, hrep, hq⟩ := ih (Nat.lt_of_succ_lt hc) hq1 erec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
      obtain ⟨rfl, rfl⟩ := hrr
      subst hm3 hh hr
      refine ⟨ext1.trans (ext2.trans (Heap.Extends.snoc _ _)), .cons vs vss, l', _, _, ?_, rfl,
        ?_, stream_mono (Heap.Extends.snoc _ _) hq⟩
      · simp [readClaimsNLax, readCountLax_of_bytes h7, hmir1, hmir]
      · unfold RepU64ListList at hrep ⊢
        rw [u64ListNodeEnum_eq] at hrep ⊢
        exact repList_cons_snoc repU64List_mono (repU64List_mono ext2 hrep1) hrep

/-- **`StarkVerifier::read_claims(s)`** reads a count and that many claims: the mirror's
`readClaimsLax`, leaving the bytes after the claims. -/
theorem read_claims_obs {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "StarkVerifier::read_claims" [s] h r h' cs) :
    Heap.Extends h h' ∧ ∃ vss l' cv q,
      readClaimsLax (ofBytes l) = { ok := 1, val := vss, rest := ofBytes l' } ∧
      r = .tuple [cv, q] ∧ RepU64ListList h' vss cv ∧ Stream h' l' q := by
  obtain ⟨m, _, xn, xs, _, ec, en, _⟩ := MultiStarkSource.Aggregate.Obs.«StarkVerifier::read_claims».obs ev
  obtain ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, l1, q1, rfl, h7, he, hq1⟩ := read_count_obs hs ec
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨ext, vss, l', cv, q, hmir, hr, hrep, hq⟩ := read_claims_n_obs _ (le8_canon h7).1 hq1 en
  refine ⟨ext, vss, l', cv, q, ?_, hr, hrep, hq⟩
  simp [readClaimsLax, readCountLax_of_bytes h7, hmir]

end Refine.SysDes

/-! ## The refinement lemmas -/

namespace Refine.ProofDeserialize

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (byteV Stream)
open Refine.SysDes

/-- **`ProofDeserialize::read_u8` refines `readU8`.** -/
theorem read_u8_refines {s : ByteList} {sp r : SourceValue F} {h h' : Heap F}
    (hs : RepBytes h s sp) (ev : EvalFn W "ProofDeserialize::read_u8" [sp] h r h') :
    h' = h ∧ (readU8 s).ok = 1 ∧ ∃ restV, r = .tuple [natV (readU8 s).val, restV] ∧
      (readU8 s).val < 256 ∧ RepBytes h' (readU8 s).rest restV := by
  obtain ⟨l, rfl, hs⟩ := hs
  obtain ⟨cs, ob⟩ := ev.observe
  obtain ⟨rfl, b, l', q, rfl, rfl, hq⟩ := read_u8_obs hs ob
  rw [readU8_cons]
  exact ⟨rfl, rfl, q, rfl, b.toNat_lt, l', rfl, hq⟩

/-- **`ProofDeserialize::read_u64` refines `readU64LE`.** -/
theorem read_u64_refines {s : ByteList} {sp r : SourceValue F} {h h' : Heap F}
    (hs : RepBytes h s sp) (ev : EvalFn W "ProofDeserialize::read_u64" [sp] h r h') :
    h' = h ∧ (readU64LE s).ok = 1 ∧ ∃ restV, r = .tuple [u64V (readU64LE s).val, restV] ∧
      U64Ok (readU64LE s).val ∧ RepBytes h' (readU64LE s).rest restV := by
  obtain ⟨l, rfl, hs⟩ := hs
  obtain ⟨cs, ob⟩ := ev.observe
  obtain ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, l', q, rfl, rfl, hq⟩ := read_u64_obs hs ob
  rw [readU64LE_cons]
  exact ⟨rfl, rfl, q, rfl, (repU64_wordOf [] b0 b1 b2 b3 b4 b5 b6 b7).2, l', rfl, hq⟩

/-- **`ProofDeserialize::read_count` refines `readCountLax`**, the count reader with the
deployed range (`readCount_of_lax` relates it to `readCount`). -/
theorem read_count_refines {s : ByteList} {sp r : SourceValue F} {h h' : Heap F}
    (hs : RepBytes h s sp) (ev : EvalFn W "ProofDeserialize::read_count" [sp] h r h') :
    h' = h ∧ (readCountLax s).ok = 1 ∧ ∃ restV, r = .tuple [natV (readCountLax s).val, restV] ∧
      (readCountLax s).val < 2 ^ 56 ∧ RepBytes h' (readCountLax s).rest restV := by
  obtain ⟨l, rfl, hs⟩ := hs
  obtain ⟨cs, ob⟩ := ev.observe
  obtain ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, l', q, rfl, h7, rfl, hq⟩ := read_count_obs hs ob
  rw [readCountLax_of_bytes h7]
  exact ⟨rfl, rfl, q, rfl, (le8_canon h7).2, l', rfl, hq⟩

end Refine.ProofDeserialize

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Refine.SysDes

/-- **`StarkVerifier::read_claims` refines `readClaimsLax`**: the claims of the mirror with the
deployed count range, and the bytes after them. -/
theorem read_claims_refines_lax {cb : ByteList} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "StarkVerifier::read_claims" [s] h r h' cs)
    (hcb : RepBytes h cb s) :
    Heap.Extends h h' ∧ (readClaimsLax cb).ok = 1 ∧ ∃ cv restV, r = .tuple [cv, restV] ∧
      RepU64ListList h' (readClaimsLax cb).val cv ∧ RepBytes h' (readClaimsLax cb).rest restV := by
  obtain ⟨l, rfl, hs⟩ := hcb
  obtain ⟨ext, vss, l', cv, q, hmir, hr, hrep, hq⟩ := read_claims_obs hs ev
  rw [hmir]
  exact ⟨ext, rfl, cv, q, hr, hrep, l', rfl, hq⟩

/-- **`StarkVerifier::read_claims` refines `readClaims`** on a claims stream of fewer than
`2^35` bytes: when the deployed reader leaves no bytes, the mirror accepts and the result
represents its claims. -/
theorem read_claims_refines {cb : ByteList} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "StarkVerifier::read_claims" [s] h r h' cs)
    (hcb : RepBytes h cb s) (hlen : byteListLen cb < 2 ^ 35) :
    Heap.Extends h h' ∧ ∃ cv restV rb, r = .tuple [cv, restV] ∧ RepBytes h' rb restV ∧
      (rb = .nil → (readClaims cb).ok = 1 ∧ RepU64ListList h' (readClaims cb).val cv) := by
  obtain ⟨l, rfl, hs⟩ := hcb
  obtain ⟨ext, vss, l', cv, q, hmir, hr, hrep, hq⟩ := read_claims_obs hs ev
  refine ⟨ext, cv, q, ofBytes l', hr, ⟨l', rfl, hq⟩, fun hnil => ?_⟩
  rw [byteListLen_ofBytes] at hlen
  have heq := readClaims_of_lax (by rw [hmir]) (by rw [hmir]; exact hnil) hlen
  rw [heq, hmir]
  exact ⟨rfl, hrep⟩

end Refine.StarkVerifier
