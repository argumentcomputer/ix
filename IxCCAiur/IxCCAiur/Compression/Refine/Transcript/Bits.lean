import IxCCAiur.Compression.Refine.Transcript.Absorb
import Ix.Cert.MultiStarkSource.Obs.MTranscript
import Ix.Cert.MultiStarkSource.Blake3
import Ix.Cert.MultiStarkSource.LeafHash
import IxVM_A_Refinement.Lib.Words

/-! # Challenge bits against the mirror (`Refine.Transcript`)

`Transcript::ch_sample_bits(input, output, n)` samples eight bytes, decomposes the first four
into 32 bits, least significant first, and keeps the first `n`. The mirror's `chSampleBits` does
the same on a `BitList`; a deployed bit list is a `Lists::List<Field>` of `0`/`1` (`RepBitList`).

* `cons8_refines`: `StarkVerifier::cons8(d, tail)` pushes eight field elements.
* `take_bits_refines`: `StarkVerifier::take_bits(bits, n)` is `takeBits`. The deployed function
  fails when `n` exceeds the length; the mirror stops at the end of the list.
* `ch_sample_bits_refines`: `Transcript::ch_sample_bits` is `chSampleBits`. -/

set_option autoImplicit false

namespace Refine.Transcript

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Obs.Names
open Refine.StarkVerifier (repList_cons_inv repList_nil_inv proj_u64V natV_bv)

/-! ## Bit lists -/

/-- The bits of a mirror bit list. -/
def _root_.StarkWire.BitList.toL : BitList → List Nat
  | .nil => []
  | .cons b rest => b :: rest.toL

/-- **A deployed `Lists::List<Field>` of bits** holding the mirror's bit list. -/
def RepBitList (h : Heap F) (bs : BitList) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList fieldNodeEnum RepNat h bs.toL v

theorem fieldNode_eq : «Lists::Node<Field>» = fieldNodeEnum := by decide +kernel

theorem repList_cons_snoc {α : Type} {e : String} {R : Heap F → α → SourceValue F → Prop}
    (hR : HeapMono₂ R) {h : Heap F} {x : α} {xs : List α} {hv tv : SourceValue F}
    (hx : R h x hv) (ht : Aiur.Library.List.RepList e R h xs tv) :
    Aiur.Library.List.RepList e R (h ++ [.construct e "Cons" [hv, tv]]) (x :: xs)
      (.ptr (.enum e) h.length) :=
  .cons (by simp) (hR (Heap.Extends.snoc _ _) hx) (ht.mono hR (Heap.Extends.snoc _ _))

theorem repList_nil_snoc {α : Type} {e : String} {R : Heap F → α → SourceValue F → Prop}
    (h : Heap F) :
    Aiur.Library.List.RepList e R (h ++ [.construct e "Nil" []]) [] (.ptr (.enum e) h.length) :=
  .nil (by simp)

/-- The eight bits of a byte, as field elements. -/
def bitsV (b : Nat) : SourceValue F :=
  .tuple [natV (b % 2), natV (b / 2 % 2), natV (b / 4 % 2), natV (b / 8 % 2),
    natV (b / 16 % 2), natV (b / 32 % 2), natV (b / 64 % 2), natV (b / 128 % 2)]

theorem proj_bitsV (b : Nat) :
    projectValue (bitsV b) 0 = .ok (natV (b % 2)) ∧
      projectValue (bitsV b) 1 = .ok (natV (b / 2 % 2)) ∧
      projectValue (bitsV b) 2 = .ok (natV (b / 4 % 2)) ∧
      projectValue (bitsV b) 3 = .ok (natV (b / 8 % 2)) ∧
      projectValue (bitsV b) 4 = .ok (natV (b / 16 % 2)) ∧
      projectValue (bitsV b) 5 = .ok (natV (b / 32 % 2)) ∧
      projectValue (bitsV b) 6 = .ok (natV (b / 64 % 2)) ∧
      projectValue (bitsV b) 7 = .ok (natV (b / 128 % 2)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem canon_bit (n : Nat) : Canon (n % 2) := by show _ < 18446744069414584321; omega

/-- **`StarkVerifier::cons8(d, tail)`** pushes the eight bits of a byte in front of a bit list:
the mirror's `byteBitsOnto`. -/
theorem cons8_refines {b : Nat} {bs : BitList} {tp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ht : RepBitList h bs tp)
    (ob : ObsFn W "StarkVerifier::cons8" [bitsV b, tp] h r h' cs) :
    Heap.Extends h h' ∧ RepBitList h' (byteBitsOnto b bs) r := by
  obtain ⟨v0, m1, v1, m2, v2, m3, v3, m4, v4, m5, v5, m6, v6, m7, v7, hr, hh, p0, hm1, p1, hm2,
    p2, hm3, p3, hm4, p4, hm5, p5, hm6, p6, hm7, p7, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::cons8».obs ob
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := proj_bitsV b
  rw [q0] at p0; rw [q1] at p1; rw [q2] at p2; rw [q3] at p3
  rw [q4] at p4; rw [q5] at p5; rw [q6] at p6; rw [q7] at p7
  cases p0; cases p1; cases p2; cases p3; cases p4; cases p5; cases p6; cases p7
  rw [fieldNode_eq] at hr hh hm1 hm2 hm3 hm4 hm5 hm6 hm7
  subst hr hh hm1 hm2 hm3 hm4 hm5 hm6 hm7
  have hb : byteBitsOnto b bs =
      .cons (b % 2) (.cons (b / 2 % 2) (.cons (b / 4 % 2) (.cons (b / 8 % 2) (.cons (b / 16 % 2)
        (.cons (b / 32 % 2) (.cons (b / 64 % 2) (.cons (b / 128 % 2) bs))))))) := by
    unfold byteBitsOnto
    dsimp only
    refine congrArg₂ BitList.cons ?_ (congrArg₂ BitList.cons ?_ (congrArg₂ BitList.cons ?_
      (congrArg₂ BitList.cons ?_ (congrArg₂ BitList.cons ?_ (congrArg₂ BitList.cons ?_
      (congrArg₂ BitList.cons ?_ (congrArg₂ BitList.cons ?_ rfl))))))) <;> omega
  refine ⟨?_, ?_⟩
  · exact (Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans
      ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans
        ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)))))))
  · rw [RepBitList, hb]
    exact repList_cons_snoc repNat_mono ⟨rfl, canon_bit _⟩ (repList_cons_snoc repNat_mono
      ⟨rfl, canon_bit _⟩ (repList_cons_snoc repNat_mono ⟨rfl, canon_bit _⟩ (repList_cons_snoc
      repNat_mono ⟨rfl, canon_bit _⟩ (repList_cons_snoc repNat_mono ⟨rfl, canon_bit _⟩
      (repList_cons_snoc repNat_mono ⟨rfl, canon_bit _⟩ (repList_cons_snoc repNat_mono
      ⟨rfl, canon_bit _⟩ (repList_cons_snoc repNat_mono ⟨rfl, canon_bit _⟩ ht)))))))

/-- **`StarkVerifier::take_bits(bits, n)`** is the mirror's `takeBits`. -/
theorem take_bits_refines : ∀ (n : Nat) {bs : BitList} {bp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, Canon n → RepBitList h bs bp →
    ObsFn W "StarkVerifier::take_bits" [bp, natV n] h r h' cs →
    Heap.Extends h h' ∧ RepBitList h' (takeBits bs n) r
  | n, bs, bp, r, h, h', cs, hn, hb, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::take_bits».obs ob with
      ⟨h0, hr, hh, -⟩ | ⟨xb, xr, vp, m, cs1, vn, hne, ld, hr, hh, hsub, ev1, -⟩
    · injection h0 with h1
      have : n = 0 := natCast_inj hn (by show _ < 18446744069414584321; omega) (by rw [h1, Nat.cast_zero])
      subst this hr hh
      rw [fieldNode_eq]
      exact ⟨Heap.Extends.snoc _ _, repList_nil_snoc h⟩
    · cases n with
      | zero => exact absurd (by simp) hne
      | succ k =>
        rw [fieldNode_eq] at ld hr hh
        obtain ⟨x, xs', he, ⟨rfl, hx⟩, hrest⟩ := repList_cons_inv hb ld
        have hv := MultiStarkSource.Aggregate.LeafHash.sub_eval hsub
        have hk : vn = natV k := by rw [hv]; simp
        subst hk
        cases bs with
        | nil => simp [BitList.toL] at he
        | cons b rest =>
          simp only [BitList.toL, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨x1, r1⟩ := take_bits_refines k (by unfold Canon at hn ⊢; omega) hrest ev1
          subst hr hh
          exact ⟨x1.trans (Heap.Extends.snoc _ _),
            repList_cons_snoc repNat_mono ⟨rfl, hx⟩ r1⟩

/-! ## `UInt8::bit_decomposition`, through IxVM -/

def bitNames : List String := multistark_closure% "UInt8::bit_decomposition"

theorem bit_agree : MultiStarkSource.Transfer.Agree W IxVM_A.source.world (· ∈ bitNames) :=
  MultiStarkSource.Transfer.agree_of_sourceAgree (fuel := 2) (by decide +kernel) rfl

/-- **`UInt8::bit_decomposition(x)`** of a mirror byte is its eight bits. -/
theorem bit_decomposition_refines {b : Nat} (hb : b < 256) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::bit_decomposition" [natV b] h r h') :
    h' = h ∧ r = bitsV b := by
  obtain ⟨cs, ob⟩ := (MultiStarkSource.Transfer.EvalFn.transfer bit_agree ev
    (by decide +kernel)).observe
  have hx : Aiur.Library.RepU8 h (UInt8.ofNat b) (natV b) := by
    unfold Aiur.Library.RepU8
    rw [natV_bv hb]
  obtain ⟨rfl, rfl⟩ := IxVM.Refinement.Lib.u8_bit_decomposition_spec hx ob
  refine ⟨rfl, ?_⟩
  simp [bitsV, natV, Nat.mod_eq_of_lt hb]

/-! ## `Transcript::ch_sample_bits` -/

/-- **`Transcript::ch_sample_bits(input, output, n)`** is the mirror's `chSampleBits`: the first
`n` of the 32 bits of the first four sampled bytes, and streams holding the state after the
sample. -/
theorem ch_sample_bits_refines {st : ChallengerState} {n : Nat} {ip op r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hs : ChRep h st ip op) (hn : Canon n)
    (ob : ObsFn W "Transcript::ch_sample_bits" [ip, op, natV n] h r h' cs) :
    Heap.Extends h h' ∧ ∃ bp i' o', r = .tuple [bp, i', o'] ∧
      RepBitList h' (chSampleBits st n).bits bp ∧ ChRep h' (chSampleBits st n).state i' o' := by
  obtain ⟨m0, cs0, xb, i1, o1, vg, m1, cs1, d0, l1, m2, cs2, q0, m3, cs3, d1, l2, m4, cs4, q1,
    m5, cs5, d2, l3, m6, cs6, q2, m7, cs7, d3, m8, cs8, q3, m9, vt, m10, cs9, e8, p0, b0, p1, b1,
    p2, b2, p3, b3, hm9, c3, c2, c1, c0, hr, et, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_bits».obs ob
  obtain ⟨x0, hw, i', o', he, hc⟩ := ch_sample8_refines hs e8.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨q0', q1', q2', q3', -⟩ := proj_u64V (chSample8 st).word
  rw [q0'] at p0; rw [q1'] at p1; rw [q2'] at p2; rw [q3'] at p3
  cases p0; cases p1; cases p2; cases p3
  obtain ⟨w0, w1, w2, w3, -⟩ := hw
  obtain ⟨rfl, rfl⟩ := bit_decomposition_refines w0 b0.erase
  obtain ⟨rfl, rfl⟩ := bit_decomposition_refines w1 b1.erase
  obtain ⟨rfl, rfl⟩ := bit_decomposition_refines w2 b2.erase
  obtain ⟨rfl, rfl⟩ := bit_decomposition_refines w3 b3.erase
  subst hm9
  rw [fieldNode_eq] at c3
  obtain ⟨y3, r3⟩ := cons8_refines (bs := .nil) (repList_nil_snoc _) c3
  obtain ⟨y2, r2⟩ := cons8_refines r3 c2
  obtain ⟨y1, r1⟩ := cons8_refines r2 c1
  obtain ⟨y0, r0⟩ := cons8_refines r1 c0
  obtain ⟨yt, rt⟩ := take_bits_refines n hn r0 et
  subst hr hh
  have xall := x0.trans ((Heap.Extends.snoc _ _).trans (y3.trans (y2.trans (y1.trans (y0.trans
    yt)))))
  refine ⟨xall, _, _, _, rfl, rt, ?_⟩
  exact hc.mono ((Heap.Extends.snoc _ _).trans (y3.trans (y2.trans (y1.trans (y0.trans yt)))))

end Refine.Transcript
