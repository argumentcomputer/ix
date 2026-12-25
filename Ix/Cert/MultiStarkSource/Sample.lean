import Ix.Cert.MultiStarkSource.Blake3KeyedLoop
import Ix.Cert.MultiStarkSource.Mmcs
import Ix.Cert.MultiStarkSource.Obs.Gadgets
import Cryptix.CertiFRI.P3.Challenger

set_option autoImplicit false

/-! # The transcript's byte sampler `Transcript::ch_sample8`

`Transcript::ch_sample8(input, output)` holds the two buffers of CertiFRI's byte challenger
(`Cryptix.CertiFRI.P3.ChallengerState`): the input buffer `input`, first byte first, and the output
buffer `output`, the next byte to sample first. It samples eight bytes:

* with bytes left in `output`, the first eight of them;
* with `output` empty, it hashes `input` with `StarkHash::b3_dk_hash` under the context key
  `StarkHash::v6_transcript_batch_cv()`, lays the digest out as a byte stream
  (`StarkHash::b3_flatten_onto`), reverses it (`StarkVerifier::rev_onto`) and takes the first
  eight bytes of the reversal; the digest becomes the input buffer.

`ch_sample8_spec` states this as eight steps of CertiFRI's `ChallengerState.sampleByte` under
the `v6` batch transcript hash `blake3Transcript .v6Batch` (`Sample.sampleByteN`): the keyed
hash is joined to CertiFRI's through `Keyed.hash_obs`, `hashModelK_spec` and BLAKE3 parity
(`blake3Domain_hash_eq_digestWith`). -/

namespace MultiStarkSource.Sample

open Cryptix.CertiFRI.P3

theorem toList_loop (bs : ByteArray) :
    ∀ (k i : ℕ) (r : List UInt8), bs.size - i = k →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i
  | 0, i, r, h => by
    unfold ByteArray.toList.loop
    rw [ite_eq_right (show ¬ i < bs.size by omega), List.drop_eq_nil_of_le (by
      rw [Array.length_toList]; exact (show bs.size ≤ i by omega)), List.append_nil]
  | k + 1, i, r, h => by
    have hi : i < bs.size := by omega
    unfold ByteArray.toList.loop
    rw [ite_eq_left hi, toList_loop bs k (i + 1) _ (by omega),
      List.drop_eq_getElem_cons (i := i) (by rw [Array.length_toList]; exact hi)]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    congr 2
    simp [ByteArray.get!, getElem!_pos bs.data i hi]

theorem byteArray_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [toList_loop bs _ 0 [] rfl]
  simp

/-- `n` bytes sampled one at a time by `ChallengerState.sampleByte`, the first sampled first. -/
def sampleByteN (hash : ByteArray → ByteArray) : Nat → ChallengerState →
    List UInt8 × ChallengerState
  | 0, s => ([], s)
  | n + 1, s =>
    let p := s.sampleByte hash
    let q := sampleByteN hash n p.2
    (p.1 :: q.1, q.2)

/-- With `n` bytes left in the output buffer, sampling `n` bytes takes them and hashes nothing. -/
theorem sampleByteN_buffered (hash : ByteArray → ByteArray) :
    ∀ (n : Nat) (input : ByteArray) (out : List UInt8) (e : Bool), n ≤ out.length →
      sampleByteN hash n ⟨input, out, e⟩ = (out.take n, ⟨input, out.drop n, e⟩)
  | 0, input, out, e, _ => by simp [sampleByteN]
  | n + 1, input, [], e, hn => by simp at hn
  | n + 1, input, b :: out, e, hn => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hn
    simp only [sampleByteN, ChallengerState.sampleByte]
    rw [sampleByteN_buffered hash n input out e hn]
    simp

/-- With the output buffer empty, sampling `n + 1` bytes of a digest of at least `n + 1` bytes
hashes the input buffer and takes the digest's last `n + 1` bytes, last first; the digest
becomes the input buffer. -/
theorem sampleByteN_hash (hash : ByteArray → ByteArray) (n : Nat) (input : ByteArray) (e : Bool)
    (hn : n + 1 ≤ (hash input).size) :
    sampleByteN hash (n + 1) ⟨input, [], e⟩ =
      ((hash input).data.toList.reverse.take (n + 1),
        ⟨hash input, (hash input).data.toList.reverse.drop (n + 1), false⟩) := by
  simp only [sampleByteN, ChallengerState.sampleByte, byteArray_toList]
  generalize hd : (hash input) = d at hn ⊢
  have hl : n + 1 ≤ d.data.toList.reverse.length := by simpa using hn
  generalize d.data.toList.reverse = l at hl ⊢
  match l, hl with
  | b :: out, hl =>
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hl
    simp only
    rw [sampleByteN_buffered hash n d out false hl]
    simp

/-- The `v6` batch transcript hash is the transcript-batch domain's hash. -/
theorem blake3Transcript_v6Batch (b : ByteArray) :
    blake3Transcript .v6Batch b = (Blake3Domain.transcriptBatch.hash b).toBytes :=
  rfl


/-! ## Words and rejection

`ChallengerState.sampleWord` assembles eight sampled bytes into a word, the first the least
significant; `sampleBaseWith` accepts the word as a field element when it is below the order and
samples again otherwise. Both are stated here on the bytes of `sampleByteN`: the word is the
bytes ORed into place (`orBytes`), whose value is their little-endian value (`leNat`). -/

/-- The bytes ORed into a word on top of `acc`, the first at bit `shift`, each next one eight
bits higher. -/
def orBytes : List UInt8 → UInt64 → UInt64 → UInt64
  | [], _, acc => acc
  | b :: bs, shift, acc => orBytes bs (shift + 8) (acc ||| (b.toUInt64 <<< shift))

/-- The little-endian value of a byte string. -/
def leNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNat bs

theorem sampleByteN_length (hash : ByteArray → ByteArray) :
    ∀ (n : Nat) (s : ChallengerState), (sampleByteN hash n s).1.length = n
  | 0, _ => rfl
  | n + 1, s => by
    simp only [sampleByteN, List.length_cons]
    rw [sampleByteN_length hash n]

theorem sampleBytes_eq (hash : ByteArray → ByteArray) :
    ∀ (n : Nat) (shift acc : UInt64) (s : ChallengerState),
      ChallengerState.sampleBytes hash n shift acc s =
        (orBytes (sampleByteN hash n s).1 shift acc, (sampleByteN hash n s).2)
  | 0, _, _, _ => rfl
  | n + 1, shift, acc, s => by
    simp only [ChallengerState.sampleBytes, sampleByteN, orBytes]
    exact sampleBytes_eq hash n _ _ _

/-- **A sampled word is eight sampled bytes**, ORed into place, the first the least
significant. -/
theorem sampleWord_eq (hash : ByteArray → ByteArray) (s : ChallengerState) :
    ChallengerState.sampleWord hash s =
      (orBytes (sampleByteN hash 8 s).1 0 0, (sampleByteN hash 8 s).2) :=
  sampleBytes_eq hash 8 0 0 s

/-- One byte ORed above the bits of `acc` adds it at its place. -/
theorem or_shift_toNat {acc : UInt64} {b : UInt8} {shift : UInt64} {k : Nat}
    (hs : shift.toNat = 8 * k) (hk : k < 8) (ha : acc.toNat < 2 ^ (8 * k)) :
    (acc ||| (b.toUInt64 <<< shift)).toNat = acc.toNat + 2 ^ (8 * k) * b.toNat := by
  have hb : b.toNat < 256 := b.toNat_lt
  have hlt : b.toNat * 2 ^ (8 * k) < 2 ^ 64 :=
    calc b.toNat * 2 ^ (8 * k) < 256 * 2 ^ (8 * k) :=
          Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
      _ = 2 ^ (8 * k + 8) := by rw [Nat.pow_add, Nat.mul_comm]
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, hs, UInt8.toNat_toUInt64,
    Nat.mod_eq_of_lt (show 8 * k < 64 by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt,
    Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq,
    Nat.mul_comm, Nat.add_comm]

theorem orBytes_toNat : ∀ (bs : List UInt8) (k : Nat) (shift acc : UInt64),
    shift.toNat = 8 * k → k + bs.length ≤ 8 → acc.toNat < 2 ^ (8 * k) →
      (orBytes bs shift acc).toNat = acc.toNat + 2 ^ (8 * k) * leNat bs
  | [], _, _, _, _, _, _ => by simp [orBytes, leNat]
  | b :: bs, k, shift, acc, hs, hl, ha => by
    simp only [List.length_cons] at hl
    have hstep := or_shift_toNat (b := b) hs (by omega) ha
    have hs' : (shift + 8).toNat = 8 * (k + 1) := by
      rw [UInt64.toNat_add, hs]
      have : (8 : UInt64).toNat = 8 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
      omega
    have hb : b.toNat < 256 := b.toNat_lt
    have ha' : (acc ||| (b.toUInt64 <<< shift)).toNat < 2 ^ (8 * (k + 1)) := by
      rw [hstep, show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add]
      have : 2 ^ (8 * k) * b.toNat ≤ 2 ^ (8 * k) * 255 := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [orBytes, orBytes_toNat bs (k + 1) _ _ hs' (by omega) ha', hstep, leNat,
      show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add]
    simp only [Nat.mul_add, Nat.add_assoc]
    congr 1
    rw [Nat.mul_assoc]

/-- **The value of a sampled word** is the little-endian value of the eight sampled bytes. -/
theorem sampleWord_toNat (hash : ByteArray → ByteArray) (s : ChallengerState) :
    (ChallengerState.sampleWord hash s).1.toNat = leNat (sampleByteN hash 8 s).1 := by
  rw [sampleWord_eq, orBytes_toNat _ 0 0 0 rfl (by rw [sampleByteN_length]) (by decide)]
  simp

/-- **Rejection**: a word whose little-endian value is not below the order is rejected, and
sampling goes on from the state after its eight bytes. -/
theorem sampleBaseWith_reject (hash : ByteArray → ByteArray) (fuel : Nat) (s : ChallengerState)
    (he : s.exhausted = false) (hge : Goldilocks.order ≤ leNat (sampleByteN hash 8 s).1) :
    ChallengerState.sampleBaseWith hash (fuel + 1) s =
      ChallengerState.sampleBaseWith hash fuel (sampleByteN hash 8 s).2 := by
  have hw := sampleWord_toNat hash s
  rw [ChallengerState.sampleBaseWith]
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  have hn : ¬ (ChallengerState.sampleWord hash s).1 < 0xFFFFFFFF00000001 := by
    intro hlt
    have := UInt64.lt_iff_toNat_lt.mp hlt
    rw [hw] at this
    exact absurd hge (Nat.not_le.mpr this)
  simp only [Goldilocks.ofCanonical?, hn, ↓reduceDIte]
  rw [sampleWord_eq]

/-- **Acceptance**: a word whose little-endian value is below the order is the sampled element,
and sampling ends at the state after its eight bytes. -/
theorem sampleBaseWith_accept (hash : ByteArray → ByteArray) (fuel : Nat) (s : ChallengerState)
    (he : s.exhausted = false) (hlt : leNat (sampleByteN hash 8 s).1 < Goldilocks.order) :
    ∃ a : Goldilocks, a.toNat = leNat (sampleByteN hash 8 s).1 ∧
      ChallengerState.sampleBaseWith hash (fuel + 1) s = some (a, (sampleByteN hash 8 s).2) := by
  have hw := sampleWord_toNat hash s
  have hc : (ChallengerState.sampleWord hash s).1 < 0xFFFFFFFF00000001 := by
    rw [UInt64.lt_iff_toNat_lt, hw]
    exact hlt
  refine ⟨⟨_, hc⟩, hw, ?_⟩
  rw [ChallengerState.sampleBaseWith]
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  simp only [Goldilocks.ofCanonical?, hc, ↓reduceDIte]
  rw [show (ChallengerState.sampleWord hash s).2 = (sampleByteN hash 8 s).2 by
    rw [sampleWord_eq]]

end MultiStarkSource.Sample

namespace MultiStarkSource.Aggregate.Sample

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open _root_.Blake3.Pure (CV cvBytes wordBytes)
open IxVM.Refinement.Ingress (vecV wv bv stream_inv stream_cons_snoc stream_nil_snoc
  loadValue_snoc loadValue_extend proj_vecV)
open MultiStarkSource.Sample (sampleByteN sampleByteN_buffered sampleByteN_hash
  blake3Transcript_v6Batch)

theorem node_eq : MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» =
    IxVM.Refinement.byteStreamEnum := rfl

/-! ## Streams -/

theorem stream_mono {h h' : Heap F} (ext : Heap.Extends h h') {bytes : List UInt8}
    {ptr : SourceValue F} (hs : Leaf.Stream h bytes ptr) : Leaf.Stream h' bytes ptr :=
  Aiur.Library.Bytes.repByteStream_heapMono₂ _ ext hs

/-- A load of a stream node that is a `Cons`. -/
theorem stream_cons_inv {h : Heap F} {bytes : List UInt8} {p b q : SourceValue F}
    (hs : Leaf.Stream h bytes p)
    (hl : loadValue h p = .ok (.construct IxVM.Refinement.byteStreamEnum "Cons" [b, q])) :
    ∃ x rest, bytes = x :: rest ∧ b = bv x ∧ Leaf.Stream h rest q := by
  rcases stream_inv hs hl with ⟨-, he⟩ | ⟨x, xs, tail, rfl, he, ht⟩
  · simp at he
  · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨x, xs, rfl, rfl, ht⟩

/-- A load of a stream node that is `Nil`. -/
theorem stream_nil_inv {h : Heap F} {bytes : List UInt8} {p : SourceValue F}
    (hs : Leaf.Stream h bytes p)
    (hl : loadValue h p = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" [])) :
    bytes = [] := by
  rcases stream_inv hs hl with ⟨rfl, -⟩ | ⟨x, xs, tail, rfl, he, ht⟩
  · rfl
  · simp at he

/-- Eight `Cons` loads from a stream take its first eight bytes. -/
theorem stream_take8 {h : Heap F} {bytes : List UInt8} {p : SourceValue F}
    {b0 b1 b2 b3 b4 b5 b6 b7 r1 r2 r3 r4 r5 r6 r7 r8 : SourceValue F}
    (hs : Leaf.Stream h bytes p)
    (l0 : loadValue h p = .ok (.construct IxVM.Refinement.byteStreamEnum "Cons" [b0, r1]))
    (l1 : loadValue h r1 = .ok (.construct IxVM.Refinement.byteStreamEnum "Cons" [b1, r2]))
    (l2 : loadValue h r2 = .ok (.construct IxVM.Refinement.byteStreamEnum "Cons" [b2, r3]))
    (l3 : loadValue h r3 = .ok (.construct IxVM.Refinement.byteStreamEnum "Cons" [b3, r4]))
    (l4 : loadValue h r4 = .ok (.construct IxVM.Refinement.byteStreamEnum "Cons" [b4, r5]))
    (l5 : loadValue h r5 = .ok (.construct IxVM.Refinement.byteStreamEnum "Cons" [b5, r6]))
    (l6 : loadValue h r6 = .ok (.construct IxVM.Refinement.byteStreamEnum "Cons" [b6, r7]))
    (l7 : loadValue h r7 = .ok (.construct IxVM.Refinement.byteStreamEnum "Cons" [b7, r8])) :
    8 ≤ bytes.length ∧ [b0, b1, b2, b3, b4, b5, b6, b7] = (bytes.take 8).map bv ∧
      Leaf.Stream h (bytes.drop 8) r8 := by
  obtain ⟨x0, t0, rfl, rfl, s0⟩ := stream_cons_inv hs l0
  obtain ⟨x1, t1, rfl, rfl, s1⟩ := stream_cons_inv s0 l1
  obtain ⟨x2, t2, rfl, rfl, s2⟩ := stream_cons_inv s1 l2
  obtain ⟨x3, t3, rfl, rfl, s3⟩ := stream_cons_inv s2 l3
  obtain ⟨x4, t4, rfl, rfl, s4⟩ := stream_cons_inv s3 l4
  obtain ⟨x5, t5, rfl, rfl, s5⟩ := stream_cons_inv s4 l5
  obtain ⟨x6, t6, rfl, rfl, s6⟩ := stream_cons_inv s5 l6
  obtain ⟨x7, t7, rfl, rfl, s7⟩ := stream_cons_inv s6 l7
  exact ⟨by simp, by simp, by simpa using s7⟩

/-! ## `StarkHash::b3_w4_onto`, `StarkHash::b3_flatten_onto`, `StarkVerifier::rev_onto` -/

/-- **`StarkHash::b3_w4_onto(w, tail)`** pushes the four bytes of `w` in front of `tail`. -/
theorem w4_onto_spec {w : UInt32} {t : List UInt8} {tp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ht : Leaf.Stream h t tp)
    (ev : ObsFn W "StarkHash::b3_w4_onto" [wv w, tp] h r h' cs) :
    Heap.Extends h h' ∧
      Leaf.Stream h' ((wordBytes w)[0] :: (wordBytes w)[1] :: (wordBytes w)[2] ::
        (wordBytes w)[3] :: t) r := by
  obtain ⟨v, m0, cs0, x0, m1, x1, m2, x2, m3, x3, evb, hr, hh, p0, hm1, p1, hm2, p2, hm3, p3, -⟩ :=
    Obs.«StarkHash::b3_w4_onto».obs ev
  obtain ⟨rfl, rfl⟩ := Mmcs.u32_toBytes_spec evb.erase
  rw [IxVM.Refinement.Ingress.proj_wv_0] at p0
  rw [IxVM.Refinement.Ingress.proj_wv_1] at p1
  rw [IxVM.Refinement.Ingress.proj_wv_2] at p2
  rw [IxVM.Refinement.Ingress.proj_wv_3] at p3
  cases p0; cases p1; cases p2; cases p3
  subst hr hh hm1 hm2 hm3
  refine ⟨(Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans
    ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _))), ?_⟩
  exact stream_cons_snoc (stream_cons_snoc (stream_cons_snoc (stream_cons_snoc ht)))

/-- The bytes of a chaining value, word by word. -/
theorem cvBytes_list (cv : CV) :
    (cvBytes cv).toList =
      [(wordBytes cv[0])[0], (wordBytes cv[0])[1], (wordBytes cv[0])[2], (wordBytes cv[0])[3],
        (wordBytes cv[1])[0], (wordBytes cv[1])[1], (wordBytes cv[1])[2], (wordBytes cv[1])[3],
        (wordBytes cv[2])[0], (wordBytes cv[2])[1], (wordBytes cv[2])[2], (wordBytes cv[2])[3],
        (wordBytes cv[3])[0], (wordBytes cv[3])[1], (wordBytes cv[3])[2], (wordBytes cv[3])[3],
        (wordBytes cv[4])[0], (wordBytes cv[4])[1], (wordBytes cv[4])[2], (wordBytes cv[4])[3],
        (wordBytes cv[5])[0], (wordBytes cv[5])[1], (wordBytes cv[5])[2], (wordBytes cv[5])[3],
        (wordBytes cv[6])[0], (wordBytes cv[6])[1], (wordBytes cv[6])[2], (wordBytes cv[6])[3],
        (wordBytes cv[7])[0], (wordBytes cv[7])[1], (wordBytes cv[7])[2],
        (wordBytes cv[7])[3]] := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [Vector.length_toList] at h1
  simp only [Vector.getElem_toList, _root_.Blake3.Pure.cvBytes, Vector.getElem_ofFn]
  interval_cases i <;> rfl

/-- **`StarkHash::b3_flatten_onto(h, tail)`** pushes the 32 bytes of the chaining value `h` in
front of `tail`. -/
theorem flatten_onto_spec {cv : CV} {t : List UInt8} {tp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ht : Leaf.Stream h t tp)
    (ev : ObsFn W "StarkHash::b3_flatten_onto" [vecV cv, tp] h r h' cs) :
    Heap.Extends h h' ∧ Leaf.Stream h' ((cvBytes cv).toList ++ t) r := by
  obtain ⟨cs0, v0, s0, m0, cs1, v1, s1, m1, cs2, v2, s2, m2, cs3, v3, s3, m3, cs4, v4, s4, m4,
    cs5, v5, s5, m5, cs6, v6, s6, m6, cs7, v7, p0, p1, p2, p3, p4, p5, p6, p7, e7, e6, e5, e4,
    e3, e2, e1, e0, -⟩ := Obs.«StarkHash::b3_flatten_onto».obs ev
  rw [proj_vecV cv 0 (by omega)] at p0
  rw [proj_vecV cv 1 (by omega)] at p1
  rw [proj_vecV cv 2 (by omega)] at p2
  rw [proj_vecV cv 3 (by omega)] at p3
  rw [proj_vecV cv 4 (by omega)] at p4
  rw [proj_vecV cv 5 (by omega)] at p5
  rw [proj_vecV cv 6 (by omega)] at p6
  rw [proj_vecV cv 7 (by omega)] at p7
  cases p0; cases p1; cases p2; cases p3; cases p4; cases p5; cases p6; cases p7
  obtain ⟨x7, h7⟩ := w4_onto_spec ht e7
  obtain ⟨x6, h6⟩ := w4_onto_spec h7 e6
  obtain ⟨x5, h5⟩ := w4_onto_spec h6 e5
  obtain ⟨x4, h4⟩ := w4_onto_spec h5 e4
  obtain ⟨x3, h3⟩ := w4_onto_spec h4 e3
  obtain ⟨x2, h2⟩ := w4_onto_spec h3 e2
  obtain ⟨x1, h1⟩ := w4_onto_spec h2 e1
  obtain ⟨x0, h0⟩ := w4_onto_spec h1 e0
  refine ⟨x7.trans (x6.trans (x5.trans (x4.trans (x3.trans (x2.trans (x1.trans x0)))))), ?_⟩
  rw [cvBytes_list]
  simpa using h0

/-- **`StarkVerifier::rev_onto(l, acc)`** on streams holding `xs` and `acc` returns a stream
holding `xs.reverse ++ acc`, in an extension of the heap. -/
theorem rev_onto_obs : ∀ (xs : List UInt8) {acc : List UInt8} {lp ap r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Leaf.Stream h xs lp → Leaf.Stream h acc ap →
    ObsFn W "StarkVerifier::rev_onto" [lp, ap] h r h' cs →
    Heap.Extends h h' ∧ Leaf.Stream h' (xs.reverse ++ acc) r
  | xs, acc, lp, ap, r, h, h', cs, hl, ha, ev => by
    rcases Obs.«StarkVerifier::rev_onto».obs ev with ⟨ld, hr, hh, -⟩ |
      ⟨b, rest, cs1, m, ld, hm, ev1, -⟩
    · simp only [node_eq] at ld
      obtain rfl := stream_nil_inv hl ld
      subst hr hh
      exact ⟨Heap.Extends.refl _, by simpa using ha⟩
    · simp only [node_eq] at ld hm ev1
      obtain ⟨x, xs', rfl, rfl, hq⟩ := stream_cons_inv hl ld
      subst hm
      have ext0 := Heap.Extends.snoc h
        (.construct IxVM.Refinement.byteStreamEnum "Cons" [bv x, ap] : SourceValue F)
      obtain ⟨ext1, hr'⟩ := rev_onto_obs xs' (stream_mono ext0 hq) (stream_cons_snoc ha) ev1
      refine ⟨ext0.trans ext1, ?_⟩
      simpa using hr'

/-! ## `Transcript::ch_sample8` -/

/-- The keyed hash of the transcript's input is CertiFRI's `v6` batch transcript hash. -/
theorem transcript_hash_bytes (inp : List UInt8) (native : inp.length < 2 ^ 64) :
    Cryptix.CertiFRI.P3.blake3Transcript .v6Batch ⟨inp.toArray⟩ =
      ByteArray.mk (cvBytes (MultiStarkSource.Keyed.hashModelK
        (Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.Blake3Domain.transcriptBatch.keyWords)
        inp)).toArray := by
  rw [blake3Transcript_v6Batch, Ix.Cert.MultiStark.blake3Domain_hash_eq_digestWith,
    show Cryptix.CertiFRI.P3.Blake3Domain.transcriptBatch.domainFlags = 64 by decide,
    Ix.Cert.MultiStark.digestWith_eq_cvBytes_digestCVWith,
    MultiStarkSource.Keyed.hashModelK_spec _ _ native]

/-- **`Transcript::ch_sample8(input, output)`** on streams holding the challenger's buffers
`inp` (input, fewer than `2^64` bytes) and `out` (output) samples eight bytes as eight steps of
CertiFRI's `ChallengerState.sampleByte` under the `v6` batch transcript hash: the result holds
those bytes and streams holding the new input and output buffers, in an extension of the
heap. -/
theorem ch_sample8_spec {inp out : List UInt8} (e : Bool) {ip op r : SourceValue F}
    {h h' : Heap F} (ev : EvalFn W "Transcript::ch_sample8" [ip, op] h r h')
    (hi : Leaf.Stream h inp ip) (ho : Leaf.Stream h out op) (native : inp.length < 2 ^ 64) :
    Heap.Extends h h' ∧ ∃ i' o', r = .tuple [.tuple
        ((sampleByteN (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) 8 ⟨⟨inp.toArray⟩, out, e⟩).1.map bv),
        i', o'] ∧
      Leaf.Stream h'
        (sampleByteN (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) 8
          ⟨⟨inp.toArray⟩, out, e⟩).2.input.data.toList i' ∧
      Leaf.Stream h'
        (sampleByteN (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) 8
          ⟨⟨inp.toArray⟩, out, e⟩).2.output o' := by
  obtain ⟨_, ob⟩ := ev.observe
  rcases Obs.«Transcript::ch_sample8».obs ob with
    ⟨kv, m0, cs0, hv, m1, cs1, m2, fv, m3, cs2, m4, rv, m5, cs3, m6, b0, r1, b1, r2, b2, r3, b3,
      r4, b4, r5, b5, r6, b6, r7, b7, r8, lo, evk, hm2, evh, hm4, evf, hm6, evr, l0, l1, l2, l3,
      l4, l5, l6, l7, hr, hh, -⟩ |
    ⟨b0, r1, b1, r2, b2, r3, b3, r4, b4, r5, b5, r6, b6, r7, b7, r8, l0, l1, l2, l3, l4, l5, l6,
      l7, hr, hh, -⟩
  · -- the output buffer is empty: hash the input buffer
    simp only [node_eq] at lo l0 l1 l2 l3 l4 l5 l6 l7 hm4 hm6 evf evr
    obtain rfl := stream_nil_inv ho lo
    obtain ⟨rfl, rfl⟩ := Keyed.transcript_batch_cv_spec evk
    subst hm2
    obtain ⟨-, rfl⟩ := Keyed.hash_obs
      (Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.Blake3Domain.transcriptBatch.keyWords)
      (loadValue_snoc _ _) (stream_mono (Heap.Extends.snoc _ _) hi) evh
    subst hm4
    obtain ⟨-, hfwd⟩ := flatten_onto_spec (stream_nil_snoc _) evf
    rw [List.append_nil] at hfwd
    subst hm6
    have ext5 := evr.heap_extends
    obtain ⟨-, hrev⟩ := rev_onto_obs _ (stream_mono (Heap.Extends.snoc _ _) hfwd)
      (stream_nil_snoc _) evr
    rw [List.append_nil] at hrev
    obtain ⟨-, hbytes, htail⟩ := stream_take8 hrev l0 l1 l2 l3 l4 l5 l6 l7
    have hdig := transcript_hash_bytes inp native
    have hsize : 7 + 1 ≤ (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch ⟨inp.toArray⟩).size := by
      rw [hdig]
      simp [ByteArray.size]
    rw [show (8 : Nat) = 7 + 1 from rfl, sampleByteN_hash _ 7 _ e hsize, hdig]
    dsimp only
    have ext := ob.heap_extends
    subst hr hh
    refine ⟨ext, fv, r8, ?_, stream_mono ((Heap.Extends.snoc _ _).trans ext5) hfwd, htail⟩
    exact congrArg (fun l => Value.tuple [Value.tuple l, fv, r8]) hbytes
  · -- bytes are left in the output buffer
    simp only [node_eq] at l0 l1 l2 l3 l4 l5 l6 l7
    obtain ⟨h8, hbytes, htail⟩ := stream_take8 ho l0 l1 l2 l3 l4 l5 l6 l7
    rw [sampleByteN_buffered _ 8 _ out e h8]
    subst hr hh
    refine ⟨Heap.Extends.refl _, ip, r8, ?_, by simpa using hi, htail⟩
    exact congrArg (fun l => Value.tuple [Value.tuple l, ip, r8]) hbytes

end MultiStarkSource.Aggregate.Sample
