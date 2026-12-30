import Ix.Cert.MultiStarkSource.Sample
import Ix.Cert.MultiStarkSource.Rows
import Ix.Cert.MultiStarkSource.Obs.Sampling

set_option autoImplicit false

/-! # The transcript's field samplers `Transcript::ch_sample_field` and `ch_sample_ext`

`Transcript::ch_sample_field(input, output)` samples eight bytes with `ch_sample8`, checks with
`Goldilocks::gl_lt_p` whether their little-endian word is below the Goldilocks order, returns it
if so and samples again otherwise. This is CertiFRI's rejection sampler
`ChallengerState.sampleBaseWith` on the challenger state the two streams hold, under the `v6`
batch transcript hash, with one difference: the deployed function has no fuel. Its contract
(`ch_sample_field_spec`) therefore names the number `k` of words it rejected and states, for every
fuel, the result of `sampleBaseWith`: the returned element and state when `k < fuel`, and `none`
(CertiFRI failing closed) otherwise.

`Transcript::ch_sample_ext` samples three base elements in turn; `ch_sample_ext_spec` states it as
CertiFRI's `ChallengerState.sampleExt3?`, the cubic-extension sampler with CertiFRI's fuel
`rejectionFuel` per coordinate: the returned element when every coordinate rejected fewer than
`rejectionFuel` words, and `none` otherwise. -/

namespace MultiStarkSource.Sample

open Cryptix.CertiFRI.P3

/-- The transcript hash of the `v6` batch challenger. -/
abbrev tHash : ByteArray → ByteArray := blake3Transcript .v6Batch

/-- The transcript hash returns 32 bytes. -/
theorem tHash_size (b : ByteArray) : (tHash b).size = 32 := by
  show (blake3Transcript .v6Batch b).data.size = 32
  rw [blake3Transcript_v6Batch, Ix.Cert.MultiStark.digest_toBytes_eq_cvBytes]
  simp

/-- A sampled byte leaves the challenger not exhausted, its input buffer either unchanged or a
digest of the transcript hash. -/
theorem sampleByte_state (s : ChallengerState) (he : s.exhausted = false)
    (hn : s.input.size < 2 ^ 64) :
    (s.sampleByte tHash).2.exhausted = false ∧ (s.sampleByte tHash).2.input.size < 2 ^ 64 := by
  unfold ChallengerState.sampleByte
  rcases s with ⟨input, output, e⟩
  cases output with
  | cons b out => exact ⟨he, hn⟩
  | nil =>
    simp only
    have h32 := tHash_size input
    split <;> exact ⟨rfl, by simp only at h32 ⊢; omega⟩

theorem sampleByteN_state : ∀ (n : Nat) (s : ChallengerState), s.exhausted = false →
    s.input.size < 2 ^ 64 →
    (sampleByteN tHash n s).2.exhausted = false ∧ (sampleByteN tHash n s).2.input.size < 2 ^ 64
  | 0, _, he, hn => ⟨he, hn⟩
  | n + 1, s, he, hn => by
    obtain ⟨he', hn'⟩ := sampleByte_state s he hn
    exact sampleByteN_state n _ he' hn'

/-- Byte `i` of the little-endian value of a byte string is its byte `i`. -/
theorem leNat_byte : ∀ (l : List UInt8) (i : Nat) (hi : i < l.length),
    (leNat l / 256 ^ i).toUInt8 = l[i]
  | b :: bs, 0, _ => by
    apply UInt8.toNat_inj.mp
    have hb := b.toNat_lt
    simp only [leNat, pow_zero, Nat.div_one, Nat.toUInt8_eq, UInt8.toNat_ofNat',
      List.getElem_cons_zero]
    omega
  | b :: bs, i + 1, hi => by
    have hb := b.toNat_lt
    have hd : (b.toNat + 256 * leNat bs) / 256 = leNat bs := by omega
    rw [leNat, pow_succ, Nat.mul_comm (256 ^ i), ← Nat.div_div_eq_div_mul, hd,
      leNat_byte bs i (by simpa using hi)]
    rfl

open IxVM.Refinement.Ingress (u64v u64b bv) in
/-- Eight bytes as a word value: the word whose value is their little-endian value. -/
theorem u64v_of_leNat {l : List UInt8} (hl : l.length = 8) {w : UInt64}
    (hw : w.toNat = leNat l) :
    (u64v w : Aiur.SourceValue MultiStark.F) = .tuple (l.map bv) := by
  unfold u64v
  congr 1
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.getElem_ofFn, List.getElem_map]
  congr 1
  rw [u64b, hw]
  exact leNat_byte l i (by simp at h2; exact h2)

/-- The word of a sampled word, as a value, is the tuple of its eight sampled bytes. -/
theorem u64v_sampleWord (hash : ByteArray → ByteArray) (s : ChallengerState) :
    (IxVM.Refinement.Ingress.u64v (ChallengerState.sampleWord hash s).1 :
        Aiur.SourceValue MultiStark.F) =
      .tuple ((sampleByteN hash 8 s).1.map IxVM.Refinement.Ingress.bv) :=
  u64v_of_leNat (sampleByteN_length hash 8 s) (sampleWord_toNat hash s)

end MultiStarkSource.Sample

namespace MultiStarkSource.Aggregate.Sample

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open Cryptix.CertiFRI.P3
open IxVM.Refinement.Ingress (u64v u64b bv)
open MultiStarkSource.Sample (sampleByteN tHash sampleByteN_state u64v_sampleWord sampleWord_toNat
  sampleBaseWith_accept sampleBaseWith_reject leNat)

/-- The challenger state with its input buffer read off as a list is the state. -/
theorem state_eta (s : ChallengerState) (he : s.exhausted = false) :
    (⟨⟨s.input.data.toList.toArray⟩, s.output, false⟩ : ChallengerState) = s := by
  rcases s with ⟨⟨d⟩, out, e⟩
  simp only at he
  subst he
  simp

/-- What `ch_sample_field` returns from the state `s` in the heap `h'`: the element `a` CertiFRI's
`sampleBaseWith` samples after rejecting `k` words, laid out as its eight bytes, and streams
holding the state `s'` after it, which is not exhausted and has an input buffer of fewer than
`2^64` bytes. -/
def FieldSample (s : ChallengerState) (r : SourceValue F) (h' : Heap F) : Prop :=
  ∃ (k : Nat) (a : Goldilocks) (s' : ChallengerState) (i' o' : SourceValue F),
    (∀ fuel, ChallengerState.sampleBaseWith tHash fuel s =
      if k < fuel then some (a, s') else none) ∧
    r = .tuple [u64v a.val, i', o'] ∧
    Leaf.Stream h' s'.input.data.toList i' ∧ Leaf.Stream h' s'.output o' ∧
    s'.exhausted = false ∧ s'.input.size < 2 ^ 64

/-- One call of `ch_sample8` and `gl_lt_p` from the state `s`: the bytes are those of the
sampled word, `gl_lt_p` returns `1` exactly when the word is below the order, and the streams
after it hold the state after the word. -/
theorem sample_step {s : ChallengerState} {ip op raw i1 o1 v : SourceValue F}
    {h m m' : Heap F} {cs1 cs2 : List (Call F)}
    (ev8 : ObsFn W "Transcript::ch_sample8" [ip, op] h (.tuple [raw, i1, o1]) m cs1)
    (evp : ObsFn W "Goldilocks::gl_lt_p" [raw] m v m' cs2)
    (hi : Leaf.Stream h s.input.data.toList ip) (ho : Leaf.Stream h s.output op)
    (he : s.exhausted = false) (hn : s.input.size < 2 ^ 64) :
    Heap.Extends h m ∧ m' = m ∧ raw = u64v (ChallengerState.sampleWord tHash s).1 ∧
      (v = .field 1 ↔ leNat (sampleByteN tHash 8 s).1 < Goldilocks.order) ∧
      Leaf.Stream m (sampleByteN tHash 8 s).2.input.data.toList i1 ∧
      Leaf.Stream m (sampleByteN tHash 8 s).2.output o1 := by
  have hlen : s.input.data.toList.length < 2 ^ 64 := by simpa using hn
  obtain ⟨ext, i', o', hr, hi', ho'⟩ := ch_sample8_spec false ev8.erase hi ho hlen
  rw [state_eta s he] at hr hi' ho'
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  rw [← u64v_sampleWord] at evp ⊢
  obtain ⟨rfl, rfl⟩ := Rows.gl_lt_p_spec evp.erase
  refine ⟨ext, rfl, rfl, ?_, hi', ho'⟩
  rw [← sampleWord_toNat, ← Rows.leBytes8Nat_u64b,
    ← Ix.Cert.MultiStarkRefinement.glLtPModel_eq_one_iff]
  exact ⟨fun h1 => Value.field.inj h1, fun h1 => by rw [h1]⟩

/-- An accepted word: `ch_sample_field` returns it after rejecting none. -/
theorem field_accept {s : ChallengerState} {raw i1 o1 : SourceValue F} {h m : Heap F}
    (ext : Heap.Extends h m) (hraw : raw = u64v (ChallengerState.sampleWord tHash s).1)
    (hlt : leNat (sampleByteN tHash 8 s).1 < Goldilocks.order)
    (hi1 : Leaf.Stream m (sampleByteN tHash 8 s).2.input.data.toList i1)
    (ho1 : Leaf.Stream m (sampleByteN tHash 8 s).2.output o1)
    (he : s.exhausted = false) (hn : s.input.size < 2 ^ 64) :
    Heap.Extends h m ∧ FieldSample s (.tuple [raw, i1, o1]) m := by
  obtain ⟨he1, hn1⟩ := sampleByteN_state 8 s he hn
  obtain ⟨a, ha, -⟩ := sampleBaseWith_accept tHash 0 s he hlt
  have hav : a.val = (ChallengerState.sampleWord tHash s).1 :=
    UInt64.toNat_inj.mp (ha.trans (sampleWord_toNat tHash s).symm)
  refine ⟨ext, 0, a, _, i1, o1, ?_, by rw [hraw, hav], hi1, ho1, he1, hn1⟩
  intro fuel
  cases fuel with
  | zero => rfl
  | succ f =>
    obtain ⟨a', ha', hsa'⟩ := sampleBaseWith_accept tHash f s he hlt
    have : a' = a := by
      rcases a with ⟨av, _⟩
      rcases a' with ⟨av', _⟩
      congr
      exact UInt64.toNat_inj.mp (ha'.trans ha.symm)
    subst this
    rw [hsa']
    simp

/-- A rejected word: `ch_sample_field` goes on from the state after it, rejecting one more. -/
theorem field_reject {s : ChallengerState} {r : SourceValue F} {h m h' : Heap F}
    (ext : Heap.Extends h m) (hge : Goldilocks.order ≤ leNat (sampleByteN tHash 8 s).1)
    (he : s.exhausted = false)
    (rest : Heap.Extends m h' ∧ FieldSample (sampleByteN tHash 8 s).2 r h') :
    Heap.Extends h h' ∧ FieldSample s r h' := by
  obtain ⟨ext1, k, a, s', i', o', hk, hrest⟩ := rest
  refine ⟨ext.trans ext1, k + 1, a, s', i', o', ?_, hrest⟩
  intro fuel
  cases fuel with
  | zero => rfl
  | succ f =>
    rw [sampleBaseWith_reject tHash f s he hge, hk f]
    simp

theorem ch_sample_field_le (n : Nat) : ∀ {s : ChallengerState} {ip op r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, cs.length ≤ n →
    ObsFn W "Transcript::ch_sample_field" [ip, op] h r h' cs →
    Leaf.Stream h s.input.data.toList ip → Leaf.Stream h s.output op →
    s.exhausted = false → s.input.size < 2 ^ 64 →
    Heap.Extends h h' ∧ FieldSample s r h' := by
  induction n with
  | zero =>
    intro s ip op r h h' cs hcs ev hi ho he hn
    rcases Obs.«Transcript::ch_sample_field».obs ev with
      ⟨m, cs1, raw, i1, o1, m', cs2, ev8, evp, hr, hh, hcalls⟩ |
      ⟨m, cs1, raw, i1, o1, v, m', cs2, cs3, ev8, evp, hv, evr, hcalls⟩ <;>
    · subst hcalls
      simp at hcs
  | succ n ih =>
    intro s ip op r h h' cs hcs ev hi ho he hn
    rcases Obs.«Transcript::ch_sample_field».obs ev with
      ⟨m, cs1, raw, i1, o1, m', cs2, ev8, evp, hr, hh, -⟩ |
      ⟨m, cs1, raw, i1, o1, v, m', cs2, cs3, ev8, evp, hv, evr, hcalls⟩
    · obtain ⟨ext, rfl, hraw, hacc, hi1, ho1⟩ := sample_step ev8 evp hi ho he hn
      subst hr hh
      exact field_accept ext hraw (hacc.mp rfl) hi1 ho1 he hn
    · obtain ⟨ext, rfl, -, hacc, hi1, ho1⟩ := sample_step ev8 evp hi ho he hn
      obtain ⟨he1, hn1⟩ := sampleByteN_state 8 s he hn
      have hge : Goldilocks.order ≤ leNat (sampleByteN tHash 8 s).1 :=
        Nat.le_of_not_lt (fun hlt => hv (hacc.mpr hlt))
      have hlt : cs3.length ≤ n := by
        rw [hcalls] at hcs
        simp only [List.length_cons, List.length_append] at hcs
        omega
      exact field_reject ext hge he (ih hlt evr hi1 ho1 he1 hn1)

/-- **`Transcript::ch_sample_field(input, output)`** on a challenger state `s` that is not
exhausted, with streams holding its input buffer (fewer than `2^64` bytes) and its output
buffer, samples a base element as CertiFRI's rejection sampler `sampleBaseWith` under the `v6`
batch transcript hash: for the number `k` of words it rejected, `sampleBaseWith` with any fuel
above `k` returns the element `a` it returns (as the eight bytes of `a`) and the state `s'` its
streams hold, and with fuel at most `k` returns `none`. The heap is extended. -/
theorem ch_sample_field_state {s : ChallengerState} {ip op r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Transcript::ch_sample_field" [ip, op] h r h')
    (hi : Leaf.Stream h s.input.data.toList ip) (ho : Leaf.Stream h s.output op)
    (he : s.exhausted = false) (native : s.input.size < 2 ^ 64) :
    Heap.Extends h h' ∧ FieldSample s r h' := by
  obtain ⟨cs, ob⟩ := ev.observe
  exact ch_sample_field_le cs.length (le_refl _) ob hi ho he native

/-- **`Transcript::ch_sample_field(input, output)`** on streams holding the challenger's buffers
`inp` (input, fewer than `2^64` bytes) and `out` (output) samples a base element as CertiFRI's
`ChallengerState.sampleBaseWith` under the `v6` batch transcript hash: there are a number `k` of
rejected words, an element `a` and a state `s'` such that, for every fuel, `sampleBaseWith` on
the state `⟨inp, out⟩` returns `(a, s')` if `k < fuel` and `none` otherwise; the result is the
eight bytes of `a` and streams holding the buffers of `s'`, in an extension of the heap. -/
theorem ch_sample_field_spec {inp out : List UInt8} {ip op r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Transcript::ch_sample_field" [ip, op] h r h')
    (hi : Leaf.Stream h inp ip) (ho : Leaf.Stream h out op) (native : inp.length < 2 ^ 64) :
    Heap.Extends h h' ∧ ∃ (k : Nat) (a : Goldilocks) (s' : ChallengerState) (i' o' : SourceValue F),
      (∀ fuel, ChallengerState.sampleBaseWith (blake3Transcript .v6Batch) fuel
          ⟨⟨inp.toArray⟩, out, false⟩ = if k < fuel then some (a, s') else none) ∧
      r = .tuple [u64v a.val, i', o'] ∧
      Leaf.Stream h' s'.input.data.toList i' ∧ Leaf.Stream h' s'.output o' := by
  obtain ⟨ext, k, a, s', i', o', hk, hr, hi', ho', -⟩ :=
    ch_sample_field_state (s := ⟨⟨inp.toArray⟩, out, false⟩) ev (by simpa using hi) ho rfl
      (by show inp.toArray.size < 2 ^ 64; simpa using native)
  exact ⟨ext, k, a, s', i', o', hk, hr, hi', ho'⟩

/-- **`ch_sample_field` is CertiFRI's `sampleBase`** when it rejects fewer than `rejectionFuel`
words: then `sampleBase` returns the element and state it returns. -/
theorem sampleBase_of_fieldSample {s : ChallengerState} {k : Nat} {a : Goldilocks}
    {s' : ChallengerState}
    (hk : ∀ fuel, ChallengerState.sampleBaseWith tHash fuel s =
      if k < fuel then some (a, s') else none) (hlt : k < ChallengerState.rejectionFuel) :
    ChallengerState.sampleBase tHash s = some (a, s') := by
  rw [ChallengerState.sampleBase, hk]
  simp [hlt]

open ChallengerState (rejectionFuel) in
/-- **`Transcript::ch_sample_ext(input, output)`** on streams holding the challenger's buffers
`inp` (input, fewer than `2^64` bytes) and `out` (output) samples a cubic-extension element as
CertiFRI's `ChallengerState.sampleExt3?` under the `v6` batch transcript hash: its coordinates
are sampled after rejecting `k0`, `k1`, `k2` words; when each is below `rejectionFuel`,
`sampleExt3?` returns the element `a` it returns (as the eight bytes of each coordinate) and the
state `s'` its streams hold, and otherwise `none`. The heap is extended. -/
theorem ch_sample_ext_spec {inp out : List UInt8} {ip op r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Transcript::ch_sample_ext" [ip, op] h r h')
    (hi : Leaf.Stream h inp ip) (ho : Leaf.Stream h out op) (native : inp.length < 2 ^ 64) :
    Heap.Extends h h' ∧ ∃ (k0 k1 k2 : Nat) (a : GoldilocksExt3) (s' : ChallengerState)
      (i' o' : SourceValue F),
      ChallengerState.sampleExt3? (blake3Transcript .v6Batch) ⟨⟨inp.toArray⟩, out, false⟩ =
        (if k0 < rejectionFuel ∧ k1 < rejectionFuel ∧ k2 < rejectionFuel then some (a, s')
          else none) ∧
      r = .tuple [u64v a.c0.val, u64v a.c1.val, u64v a.c2.val, i', o'] ∧
      Leaf.Stream h' s'.input.data.toList i' ∧ Leaf.Stream h' s'.output o' := by
  obtain ⟨cs, ob⟩ := ev.observe
  obtain ⟨m0, cs0, c0, i0, o0, m1, cs1, c1, i1, o1, m2, cs2, c2, i2, o2, e0, e1, e2, hr, hh, -⟩ :=
    Obs.«Transcript::ch_sample_ext».obs ob
  obtain ⟨x0, k0, a0, s1, i0', o0', hk0, hr0, hi0, ho0, he0, hn0⟩ :=
    ch_sample_field_state (s := ⟨⟨inp.toArray⟩, out, false⟩) e0.erase (by simpa using hi) ho rfl
      (by show inp.toArray.size < 2 ^ 64; simpa using native)
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr0
  obtain ⟨rfl, rfl, rfl⟩ := hr0
  obtain ⟨x1, k1, a1, s2, i1', o1', hk1, hr1, hi1, ho1, he1, hn1⟩ :=
    ch_sample_field_state e1.erase hi0 ho0 he0 hn0
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr1
  obtain ⟨rfl, rfl, rfl⟩ := hr1
  obtain ⟨x2, k2, a2, s3, i2', o2', hk2, hr2, hi2, ho2, -, -⟩ :=
    ch_sample_field_state e2.erase hi1 ho1 he1 hn1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr2
  obtain ⟨rfl, rfl, rfl⟩ := hr2
  subst hr hh
  refine ⟨x0.trans (x1.trans x2), k0, k1, k2, ⟨a0, a1, a2⟩, s3, i2, o2, ?_, rfl, hi2, ho2⟩
  unfold ChallengerState.sampleExt3?
  simp only [ChallengerState.sampleBase]
  rw [hk0 rejectionFuel]
  by_cases c0 : k0 < rejectionFuel
  · simp only [c0, ↓reduceIte]
    rw [hk1 rejectionFuel]
    by_cases c1 : k1 < rejectionFuel
    · simp only [c1, ↓reduceIte]
      rw [hk2 rejectionFuel]
      by_cases c2 : k2 < rejectionFuel
      · simp [c2]
      · simp [c2]
    · simp [c1]
  · simp [c0]

end MultiStarkSource.Aggregate.Sample
