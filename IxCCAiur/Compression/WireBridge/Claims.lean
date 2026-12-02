import IxCCAiur.Compression.WireBridge.Prim

/-! # The claims decoders (`WireBridge.Claims`)

`StarkWire.readClaims` and CertiFRI's `Wire.decodeClaims` (the claims decoder of the pinned
verifier `Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned`) read the same format, a bincode
`Vec<Vec<Val>>` of canonical Goldilocks elements with no trailing bytes.

* `readClaims_decodeClaims`: whenever the mirror accepts the bytes of `b`, CertiFRI decodes `b`
  to claims whose canonical values are the mirror's words (`ClaimsRel`).
The converse is not proved here; the mirror's length reader (`readCount`) also rejects lengths
of `2 ^ 32` or more, which CertiFRI's `u64` accepts.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire
open CertiFri.P3 CertiFri.P3.Wire CertiFri.P3.Wire.Decoder

/-! ## Unfolding equations of CertiFRI's decoders -/

theorem vec_eq {α : Type} (p : Decoder α) (bs : List UInt8) :
    vec p bs =
      match u64 bs with
      | some (n, rest) => many p n rest
      | none => none := by
  show Decoder.bind u64 _ bs = _
  unfold Decoder.bind
  cases u64 bs <;> rfl

theorem toList_singleton_append {α : Type} (a : α) (xs : Array α) :
    (#[a] ++ xs).toList = a :: xs.toList := by
  simp

/-! ## Relations between the decoded values -/

/-- A word of `StarkWire` and a Goldilocks element with the same canonical value. -/
def U64Rel (x : U64Bytes) (a : Goldilocks) : Prop := u64Val x = a.toNat

/-- Elementwise `U64Rel`. -/
def U64ListRel : U64List → List Goldilocks → Prop
  | .nil, [] => True
  | .cons x xs, a :: as => U64Rel x a ∧ U64ListRel xs as
  | _, _ => False

/-- Claims of `StarkWire` and of CertiFRI, row by row (`U64ListRel`). -/
def ClaimsRel : U64ListList → List (Array Goldilocks) → Prop
  | .nil, [] => True
  | .cons x xs, a :: as => U64ListRel x a.toList ∧ ClaimsRel xs as
  | _, _ => False

/-! ## Steps -/

theorem ofBytes_eq_nil {r : List UInt8} (h : ofBytes r = .nil) : r = [] := by
  cases r with
  | nil => rfl
  | cons _ _ => cases h

/-- An accepted length read is a `u64` read below `2 ^ 32` and the remaining length. -/
theorem readCount_ok_ofBytes {bs : List UInt8} (h : (readCount (ofBytes bs)).ok = 1) :
    ∃ r, u64 bs = some ((readCount (ofBytes bs)).val, r) ∧
      (readCount (ofBytes bs)).rest = ofBytes r ∧
      (readCount (ofBytes bs)).val < 2 ^ 32 ∧ (readCount (ofBytes bs)).val ≤ r.length := by
  have hc := readCount_ofBytes bs
  cases hu : u64 bs with
  | none => simp only [hu] at hc; simp [hc] at h
  | some p =>
    obtain ⟨n, r⟩ := p
    simp only [hu] at hc
    split at hc
    · rename_i hb
      obtain ⟨_, hv, hr⟩ := hc
      exact ⟨r, by rw [hv], hr, hv ▸ hb.1, hv ▸ hb.2⟩
    · simp [hc] at h

/-- The mirror's canonical word check is `felt`. -/
theorem readU64LE_canonical_ofBytes {bs : List UInt8}
    (hc : ((readU64LE (ofBytes bs)).ok == 0 || glLtPBytes (readU64LE (ofBytes bs)).val == 0)
      = false) :
    ∃ a r, felt bs = some (a, r) ∧ U64Rel (readU64LE (ofBytes bs)).val a ∧
      (readU64LE (ofBytes bs)).rest = ofBytes r := by
  have hu := readU64LE_ofBytes bs
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
  rw [felt_eq]
  cases h : u64 bs with
  | none => simp only [h] at hu; exact absurd hu hc.1
  | some p =>
    obtain ⟨n, r⟩ := p
    rw [h] at hu
    obtain ⟨_, hval, hrest, hpair⟩ := hu
    have hn64 := uLEAux_lt 8 bs n r h
    have hlo : n % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hhi : n / 2 ^ 32 < 2 ^ 32 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; exact hn64
    have hsplit : n % 2 ^ 32 + 2 ^ 32 * (n / 2 ^ 32) = n := Nat.mod_add_div n _
    have hlt1 : glLtPBytes (readU64LE (ofBytes bs)).val = 1 := by
      exact (glLtPBytes_zero_or_one _).resolve_left hc.2
    have hp : n < Goldilocks.order := by
      rw [hpair, glLtPBytes_u64BytesOfPair hlo hhi, hsplit] at hlt1; exact hlt1
    obtain ⟨a, ha, hav⟩ := feltOfNat?_eq_some hp
    exact ⟨a, r, by simp only [ha], by rw [U64Rel, hval, hav], hrest⟩

theorem readCanonicalU64VecN_ofBytes :
    ∀ (n : Nat) (bs : List UInt8), (readCanonicalU64VecN (ofBytes bs) n).ok = 1 →
      ∃ xs r, many felt n bs = some (xs, r) ∧
        (readCanonicalU64VecN (ofBytes bs) n).rest = ofBytes r ∧
        U64ListRel (readCanonicalU64VecN (ofBytes bs) n).val xs.toList
  | 0, bs, _ => ⟨#[], bs, rfl, rfl, trivial⟩
  | n + 1, bs, h => by
    simp only [readCanonicalU64VecN] at h ⊢
    cases hc : ((readU64LE (ofBytes bs)).ok == 0 ||
        glLtPBytes (readU64LE (ofBytes bs)).val == 0) with
    | true => simp [hc] at h
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨a, r1, hf, hrel, hrest⟩ := readU64LE_canonical_ofBytes hc
      rw [hrest] at h ⊢
      obtain ⟨xs, r, hm, hr, hxs⟩ := readCanonicalU64VecN_ofBytes n r1 h
      refine ⟨#[a] ++ xs, r, ?_, hr, ?_⟩
      · rw [many_succ, hf]; simp only [hm, Option.map_some]
      · simp only [U64ListRel, toList_singleton_append]
        exact ⟨hrel, hxs⟩

theorem readClaimsN_ofBytes :
    ∀ (n : Nat) (bs : List UInt8), (readClaimsN (ofBytes bs) n).ok = 1 →
      ∃ cs r, many (vec felt) n bs = some (cs, r) ∧
        (readClaimsN (ofBytes bs) n).rest = ofBytes r ∧
        ClaimsRel (readClaimsN (ofBytes bs) n).val cs.toList
  | 0, bs, _ => ⟨#[], bs, rfl, rfl, trivial⟩
  | n + 1, bs, h => by
    simp only [readClaimsN] at h ⊢
    cases hm0 : ((readCount (ofBytes bs)).ok == 0) with
    | true => simp [hm0] at h
    | false =>
      simp only [hm0, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hm1 : (readCount (ofBytes bs)).ok = 1 := by
        have := readCount_ofBytes bs
        simp only [beq_eq_false_iff_ne] at hm0
        split at this
        · split at this
          · exact this.1
          · exact absurd this hm0
        · exact absurd this hm0
      obtain ⟨r1, hu, hrest1, _, _⟩ := readCount_ok_ofBytes hm1
      rw [hrest1] at h ⊢
      cases hv0 : ((readCanonicalU64VecN (ofBytes r1) (readCount (ofBytes bs)).val).ok == 0) with
      | true => simp [hv0] at h
      | false =>
        simp only [hv0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        have hv1 : (readCanonicalU64VecN (ofBytes r1) (readCount (ofBytes bs)).val).ok = 1 := by
          simp only [beq_eq_false_iff_ne] at hv0
          rcases readCanonicalU64VecN_ok01 (ofBytes r1) (readCount (ofBytes bs)).val with
            h0 | h0
          · exact absurd h0 hv0
          · exact h0
        obtain ⟨xs, r2, hm, hr2, hxs⟩ := readCanonicalU64VecN_ofBytes _ r1 hv1
        rw [hr2] at h ⊢
        obtain ⟨cs, r, hmc, hr, hcs⟩ := readClaimsN_ofBytes n r2 h
        refine ⟨#[xs] ++ cs, r, ?_, hr, ?_⟩
        · rw [many_succ, vec_eq, hu]; simp only [hm, hmc, Option.map_some]
        · simp only [ClaimsRel, toList_singleton_append]
          exact ⟨hxs, hcs⟩
where
  readCanonicalU64VecN_ok01 : ∀ (s : ByteList) (n : Nat),
      (readCanonicalU64VecN s n).ok = 0 ∨ (readCanonicalU64VecN s n).ok = 1
    | _, 0 => Or.inr rfl
    | s, n + 1 => by
      simp only [readCanonicalU64VecN]
      split
      · exact Or.inl rfl
      · exact readCanonicalU64VecN_ok01 _ n

/-- **Claims decoder agreement**: bytes the mirror's `readClaims` accepts are claims CertiFRI's
`Wire.decodeClaims` decodes, to the same canonical values. -/
theorem readClaims_decodeClaims (b : ByteArray)
    (h : (readClaims (ofBytes b.data.toList)).ok = 1) :
    ∃ cs, Wire.decodeClaims b = some cs ∧
      ClaimsRel (readClaims (ofBytes b.data.toList)).val cs.toList := by
  generalize hbs : b.data.toList = bs at h ⊢
  have hdec : Wire.decodeClaims b = runList claims bs := by
    rw [← hbs]; rfl
  rw [hdec]
  simp only [readClaims] at h ⊢
  cases hm0 : ((readCount (ofBytes bs)).ok == 0) with
  | true => simp [hm0] at h
  | false =>
    simp only [hm0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hm1 : (readCount (ofBytes bs)).ok = 1 := by
      have := readCount_ofBytes bs
      simp only [beq_eq_false_iff_ne] at hm0
      split at this
      · split at this
        · exact this.1
        · exact absurd this hm0
      · exact absurd this hm0
    obtain ⟨r1, hu, hrest1, _, _⟩ := readCount_ok_ofBytes hm1
    rw [hrest1] at h ⊢
    cases hc0 : ((readClaimsN (ofBytes r1) (readCount (ofBytes bs)).val).ok == 0) with
    | true => simp [hc0] at h
    | false =>
      simp only [hc0, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hrest : (readClaimsN (ofBytes r1) (readCount (ofBytes bs)).val).rest with
      | cons _ _ => simp [hrest] at h
      | nil =>
        rw [hrest] at h
        simp only at h ⊢
        obtain ⟨cs, r, hmc, hr, hcs⟩ := readClaimsN_ofBytes _ r1 h
        rw [hrest] at hr
        have hr0 : r = [] := ofBytes_eq_nil hr.symm
        subst hr0
        refine ⟨cs, ?_, hcs⟩
        unfold runList claims
        rw [vec_eq, hu]
        simp only [hmc]

end WireBridge
