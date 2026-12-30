import IxCCAiur.Compression.WireBridge.OodEval

/-! # Selectors, public values and the quotient at `ζ` (`WireBridge.OodSel`)

The scalar ingredients of one circuit's constraint check, in the field model:

* the generator of the trace domain: the mirror's `glTwoAdicGen k`, a power of the `2^32`-th
  root of unity, is Plonky3's table entry `twoAdicGenerator k` for `k ≤ 32`
  (`cast_glTwoAdicGen`);
* the selectors (`traceSelectors` and `selectorsAt`) agree (`traceSelectors_bridge`);
* the public values (`buildPublics` and `lookupPublics`) agree elementwise
  (`buildPublics_bridge`);
* the quotient reassembled from its chunks (`quotientEval` of `reconstructExtRowFuel`, and
  `quotientValue`) agrees for the same number of chunks (`quotient_bridge`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3

/-! ## The generator -/

theorem glTwoAdicGen_table : ∀ k : Fin 33,
    glTwoAdicGen k.val % glPrime = (Goldilocks.twoAdicGenerator k.val).toNat := by
  decide

theorem cast_glTwoAdicGen {k : Nat} (hk : k < 33) :
    ((glTwoAdicGen k : Nat) : ZP) = Goldilocks.toZMod (Goldilocks.twoAdicGenerator k) := by
  rw [← cast_mod, glTwoAdicGen_table ⟨k, hk⟩]
  rfl

/-- `fieldOfNatBits bits n` is `n` modulo `2 ^ bits`. -/
theorem toZMod_fieldOfNatBits : ∀ (bits n : Nat),
    Goldilocks.toZMod (fieldOfNatBits bits n) = ((n % 2 ^ bits : Nat) : ZP)
  | 0, n => by simp [fieldOfNatBits, Goldilocks.toZMod_zero, Nat.mod_one]
  | bits + 1, n => by
    have hmod : n % 2 ^ (bits + 1) = n % 2 + 2 * (n / 2 % 2 ^ bits) := by
      rw [pow_succ', Nat.mod_mul]
    simp only [fieldOfNatBits]
    split
    · rename_i h
      rw [Goldilocks.toZMod_add, toZMod_fieldOfNatBits bits (n / 2), hmod, h]
      push_cast; ring
    · rename_i h
      have h1 : n % 2 = 1 := by omega
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add, toZMod_fieldOfNatBits bits (n / 2),
        Goldilocks.toZMod_one, hmod, h1]
      push_cast; ring

theorem toZMod_fieldOfNat (n : Nat) :
    Goldilocks.toZMod (fieldOfNat (F := Goldilocks) n) = (n : ZP) := by
  unfold fieldOfNat
  rw [toZMod_fieldOfNatBits, Nat.mod_eq_of_lt (Nat.lt_log2_self)]

/-! ## Selectors -/

theorem embed_inv (x : ZP) : Fp3Model.embed x⁻¹ = (Fp3Model.embed x)⁻¹ := by
  rw [← Fp3Model.embedHom_apply, ← Fp3Model.embedHom_apply, map_inv₀]

/-- **The selectors**: the mirror's and CertiFRI's selectors of a trace domain of `2 ^ k` rows,
`k ≤ 32`, at related points. -/
theorem traceSelectors_bridge {zm : ExtGl} {z : GoldilocksExt3} (hz : toF3 zm = tm z) {k : Nat}
    (hk : k < 33) :
    toF3 (traceSelectors zm k).isFirst = tm (selectorsAt (F := Goldilocks) k z).isFirstRow ∧
      toF3 (traceSelectors zm k).isLast = tm (selectorsAt (F := Goldilocks) k z).isLastRow ∧
      toF3 (traceSelectors zm k).isTrans = tm (selectorsAt (F := Goldilocks) k z).isTransition ∧
      toF3 (traceSelectors zm k).invVan = tm (selectorsAt (F := Goldilocks) k z).invVanishing ∧
      toF3 (traceSelectors zm k).zetaPowN = tm (fieldPowTwo z k) ∧
      ((traceSelectors zm k).gen : ZP) = Goldilocks.toZMod (Goldilocks.twoAdicGenerator k) := by
  have hg := cast_glTwoAdicGen hk
  have hlast : toF3 (extOfBase (glInv (glTwoAdicGen k))) =
      tm (ExtensionOps.embed (F := Goldilocks) (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹
        : GoldilocksExt3) := by
    rw [toF3_extOfBase, cast_glInv, hg, tm_embed]
    show _ = Fp3Model.embed (Goldilocks.toZMod (Goldilocks.twoAdicGenerator k)⁻¹)
    rw [Goldilocks.toZMod_inv]
  have hpow : toF3 (extExpPow2 zm k) = tm (fieldPowTwo z k) := by
    rw [toF3_extExpPow2, tm_fieldPowTwo, hz]
  unfold traceSelectors selectorsAt
  simp only []
  refine ⟨?_, ?_, ?_, ?_, hpow, hg⟩
  · rw [toF3_extMul, toF3_extInvDirect, toF3_extSub, toF3_extSub, toF3_extOne, hpow, hz,
      tm_mul, tm_inv, tm_sub, tm_sub, tm_one]
  · rw [toF3_extMul, toF3_extInvDirect, toF3_extSub, toF3_extSub, toF3_extOne, hpow, hz, hlast,
      tm_mul, tm_inv, tm_sub, tm_sub, tm_one]
  · rw [toF3_extSub, hz, hlast, tm_sub]
  · rw [toF3_extInvDirect, toF3_extSub, toF3_extOne, hpow, tm_inv, tm_sub,
      tm_one]

/-! ## Public values -/

theorem extRel_extOfBase (a : Goldilocks) :
    ExtRel (extOfBase a.toNat) (ExtensionOps.embed (F := Goldilocks) a : GoldilocksExt3) := by
  show extOfBase a.toNat = extGlOf (GoldilocksExt3.embed a)
  rfl

/-- **The public values**: `β`, `γ` and the two lookup sums, coordinate by coordinate. -/
theorem buildPublics_bridge {lch fch accp naccp : ExtGl} {beta gamma acc nextAcc : GoldilocksExt3}
    (hb : ExtRel lch beta) (hg : ExtRel fch gamma) (ha : ExtRel accp acc)
    (hn : ExtRel naccp nextAcc) :
    ExtListRel (buildPublics lch fch accp naccp)
      (lookupPublics (F := Goldilocks) beta gamma acc nextAcc) := by
  subst hb hg ha hn
  show LRel ExtRel _ _
  simp only [buildPublics, lookupPublics, extGlListToList, extGlOf]
  refine ⟨extRel_extOfBase _, extRel_extOfBase _, extRel_extOfBase _, extRel_extOfBase _,
    extRel_extOfBase _, extRel_extOfBase _, extRel_extOfBase _, extRel_extOfBase _,
    extRel_extOfBase _, extRel_extOfBase _, extRel_extOfBase _, extRel_extOfBase _, trivial⟩

/-! ## The quotient -/

/-- The mirror's reassembly of a chunk: `c0 + c1 * X + c2 * X²`. -/
theorem toF3_fromExtBasis (c0 c1 c2 : ExtGl) :
    toF3 (CompressWrapPure.fromExtBasis c0 c1 c2) =
      toF3 c0 + toF3 c1 * ⟨0, 1, 0⟩ + toF3 c2 * ⟨0, 0, 1⟩ := by
  ext <;> simp [CompressWrapPure.fromExtBasis, cast_glAdd] <;> ring

theorem tm_basisElem3 :
    tm (basisElem Goldilocks (EF := GoldilocksExt3) 0) = 1 ∧
      tm (basisElem Goldilocks (EF := GoldilocksExt3) 1) = ⟨0, 1, 0⟩ ∧
      tm (basisElem Goldilocks (EF := GoldilocksExt3) 2) = ⟨0, 0, 1⟩ := by
  have e0 : basisElem Goldilocks (EF := GoldilocksExt3) 0 =
      ⟨Goldilocks.one, Goldilocks.zero, Goldilocks.zero⟩ := by decide
  have e1 : basisElem Goldilocks (EF := GoldilocksExt3) 1 =
      ⟨Goldilocks.zero, Goldilocks.one, Goldilocks.zero⟩ := by decide
  have e2 : basisElem Goldilocks (EF := GoldilocksExt3) 2 =
      ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.one⟩ := by decide
  have z : Goldilocks.toZMod Goldilocks.zero = 0 := Goldilocks.toZMod_zero
  have o : Goldilocks.toZMod Goldilocks.one = 1 := Goldilocks.toZMod_one
  refine ⟨?_, ?_, ?_⟩
  · rw [e0]; ext <;> simp [GoldilocksExt3.toModel, z, o]
  · rw [e1]; ext <;> simp [GoldilocksExt3.toModel, z, o]
  · rw [e2]; ext <;> simp [GoldilocksExt3.toModel, z, o]

/-- The model of chunk `i` of an opened quotient row. -/
def chunkM (row : Array GoldilocksExt3) (i : Nat) : Fp3Model :=
  tm (row.getD (3 * i) 0) + tm (row.getD (3 * i + 1) 0) * ⟨0, 1, 0⟩ +
    tm (row.getD (3 * i + 2) 0) * ⟨0, 0, 1⟩

theorem tm_fromExtBasis_extract (row : Array GoldilocksExt3) (i : Nat)
    (hi : 3 * i + 3 ≤ row.size) :
    tm (Cryptix.CertiFRI.Stark.fromExtBasis Goldilocks (row.extract (i * 3) ((i + 1) * 3))) =
      chunkM row i := by
  have hsz : (row.extract (i * 3) ((i + 1) * 3)).size = 3 := by
    rw [Array.size_extract]; omega
  have hget : ∀ j, j < 3 → (row.extract (i * 3) ((i + 1) * 3)).getD j 0 = row.getD (3 * i + j) 0 :=
    fun j hj => by
      rw [show 3 * i + j = i * 3 + j by ring]
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by rw [hsz]; exact hj), Array.getElem?_eq_getElem (by omega),
        Array.getElem_extract]
  obtain ⟨h0, h1, h2⟩ := tm_basisElem3
  unfold Cryptix.CertiFRI.Stark.fromExtBasis
  rw [hsz]
  show tm (((0 + _ * _) + _ * _) + _ * _) = _
  rw [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide)]
  simp only [tm_add, tm_mul, tm_zero, h0, h1, h2, chunkM, Nat.add_zero]
  ring

/-- CertiFRI's reassembly of `q` chunks, from the running pair `(a, p)`. -/
theorem quotientValue_fold (row : Array GoldilocksExt3) (z : GoldilocksExt3) :
    ∀ (q : Nat) (a p : GoldilocksExt3), 3 * q ≤ row.size →
      tm ((List.range q).foldl (fun (acc : GoldilocksExt3 × GoldilocksExt3) i =>
          (acc.1 + acc.2 * Cryptix.CertiFRI.Stark.fromExtBasis Goldilocks
            (row.extract (i * 3) ((i + 1) * 3)), acc.2 * z)) (a, p)).1 =
        tm a + tm p * ∑ i ∈ Finset.range q, tm z ^ i * chunkM row i ∧
      tm ((List.range q).foldl (fun (acc : GoldilocksExt3 × GoldilocksExt3) i =>
          (acc.1 + acc.2 * Cryptix.CertiFRI.Stark.fromExtBasis Goldilocks
            (row.extract (i * 3) ((i + 1) * 3)), acc.2 * z)) (a, p)).2 = tm p * tm z ^ q
  | 0, a, p, _ => by simp
  | q + 1, a, p, hq => by
    obtain ⟨ih1, ih2⟩ := quotientValue_fold row z q a p (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [tm_add, tm_mul, ih1, ih2, tm_fromExtBasis_extract row q (by omega),
      Finset.sum_range_succ, pow_succ]
    constructor <;> ring

/-- The mirror's reassembly of `q` chunks from offset `o` of the row, with running power `pow`. -/
theorem quotientEval_bridge (row : Array GoldilocksExt3) {zm : ExtGl} {z : GoldilocksExt3}
    (hz : toF3 zm = tm z) :
    ∀ (q o : Nat) (qrow : ExtGlList) (pow : ExtGl),
      LRel ExtRel (extGlListToList qrow) (row.toList.drop (3 * o)) →
      (extGlListToList qrow).length = 3 * q →
      toF3 (quotientEval (reconstructExtRowFuel q qrow) zm pow) =
        toF3 pow * ∑ i ∈ Finset.range q, tm z ^ i * chunkM row (o + i)
  | 0, o, qrow, pow, _, _ => by simp [reconstructExtRowFuel, quotientEval, toF3_extZero]
  | q + 1, o, qrow, pow, hr, hl => by
    match qrow, hr, hl with
    | .cons c0 (.cons c1 (.cons c2 rest)), hr, hl =>
      have hd := hr
      cases h0 : row.toList.drop (3 * o) with
      | nil => rw [h0] at hd; simp [extGlListToList, LRel] at hd
      | cons a0 r0 =>
      cases h1 : r0 with
      | nil => rw [h0, h1] at hd; simp [extGlListToList, LRel] at hd
      | cons a1 r1 =>
      cases h2 : r1 with
      | nil => rw [h0, h1, h2] at hd; simp [extGlListToList, LRel] at hd
      | cons a2 r2 =>
      rw [h0, h1, h2] at hd
      obtain ⟨e0, e1, e2, er⟩ := hd
      have g0 := drop_eq_cons (0 : GoldilocksExt3) h0
      have g1 := drop_eq_cons (0 : GoldilocksExt3) (h1 ▸ g0.2)
      have g2 := drop_eq_cons (0 : GoldilocksExt3) (h2 ▸ g1.2)
      have hrest : row.toList.drop (3 * (o + 1)) = r2 := by
        rw [show 3 * (o + 1) = 3 * o + 1 + 1 + 1 by ring]; exact g2.2
      have hchunk : toF3 (CompressWrapPure.fromExtBasis c0 c1 c2) = chunkM row o := by
        rw [toF3_fromExtBasis, toF3_of_extRel e0, toF3_of_extRel e1, toF3_of_extRel e2, chunkM]
        simp only [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
          ← List.getD_eq_getElem?_getD]
        rw [g0.1, show 3 * o + 1 = 3 * o + 1 from rfl, g1.1, show 3 * o + 2 = 3 * o + 1 + 1 by ring,
          g2.1]
      have ih := quotientEval_bridge row hz q (o + 1) rest (extMul pow zm)
        (by rw [hrest]; exact er) (by simp [extGlListToList] at hl; omega)
      simp only [reconstructExtRowFuel, quotientEval, toF3_extAdd, toF3_extMul, ih, hchunk, hz,
        Finset.sum_range_succ', pow_zero, one_mul, pow_succ]
      simp only [show ∀ i, o + 1 + i = o + (i + 1) from fun i => by ring, Nat.add_zero]
      have hs : ∑ x ∈ Finset.range q, tm z ^ x * tm z * chunkM row (o + (x + 1)) =
          tm z * ∑ x ∈ Finset.range q, tm z ^ x * chunkM row (o + (x + 1)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [hs]
      ring
    | .nil, _, hl => simp [extGlListToList] at hl
    | .cons _ .nil, _, hl => simp [extGlListToList] at hl; omega
    | .cons _ (.cons _ .nil), _, hl => simp [extGlListToList] at hl; omega

/-- **The quotient at `ζ`**: the mirror's and CertiFRI's reassembly of `q` chunks of a row of
`3 q` values. -/
theorem quotient_bridge {zpm : ExtGl} {zp : GoldilocksExt3} (hz : toF3 zpm = tm zp)
    {qrow : ExtGlList} {row : Array GoldilocksExt3} (hr : ExtListRel qrow row) {q : Nat}
    (hl : extGlListLen qrow = 3 * q) :
    toF3 (quotientEval (reconstructExtRowFuel q qrow) zpm extOne) =
      tm (quotientValue (F := Goldilocks) q zp row) := by
  have hsz : row.size = 3 * q := by rw [← extListRel_len hr, hl]
  have hm := quotientEval_bridge row hz q 0 qrow extOne (by rw [Nat.mul_zero, List.drop_zero]; exact hr)
    (by rw [extGlListToList_length, hl])
  rw [hm, toF3_extOne, one_mul]
  simp only [quotientValue, deg3]
  rw [(quotientValue_fold row zp q 0 1 (by omega)).1, tm_zero, tm_one, zero_add, one_mul]
  simp

end WireBridge
