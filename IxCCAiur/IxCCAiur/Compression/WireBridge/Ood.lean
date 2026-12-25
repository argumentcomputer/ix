import IxCCAiur.Compression.WireBridge.OodGroups
import IxCCAiur.Compression.WireBridge.OodSel

/-! # The out-of-domain check of one circuit (`WireBridge.Ood`)

`circuitOk_bridge`: when the mirror's quotient identity `comp · Z⁻¹ = quot` holds for a circuit,
as `oodLoop` checks it, CertiFRI's `circuitOk` accepts the related circuit with the related
challenges, lookup sums and opened rows. The two compute the same field elements:

* the selectors, the public values and the reassembled quotient (`WireBridge.OodSel`);
* the constraint graph and the fold of its roots (`WireBridge.OodEval`);
* the lookup constraints: the mirror one lookup at a time (`logupStepsFold_sim`), CertiFRI one
  group at a time (`logupConstraintValues_fold`), the same values (`runFromF_groups`);
* the last-row term: the mirror adds `isLast · (acc' - acc) · (2^k · g)⁻¹` to the next row's
  first triple, CertiFRI `isLastRow · deltaScaled` with `deltaScaled = (acc' - acc) ·
  lastRowValue⁻¹` and `lastRowValue = 2^k · g` (`toF3_inorm`, `wOf_eq`);
* the number of quotient chunks: the mirror's table `quotientDegreeOf` is CertiFRI's
  `Circuit.quotientDegree`, the least power of two at least `max(d, 2) - 1`, for every
  constraint degree `d ≤ 33` (`quotientDegreeOf_eq`).

`oodComposition_bridge` states the composition alone; `circuitOk_bridge` adds the quotient.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## The number of quotient chunks -/

theorem nextPowerOfTwo_of {n m : Nat} (hm : m.isPowerOfTwo) (h1 : n ≤ m)
    (h2 : m < 2 * n ∨ m = 1) : n.nextPowerOfTwo = m := by
  refine Nat.nextPowerOfTwo_eq_iff.mpr ⟨h1, hm, fun k hk hkp => ?_⟩
  obtain ⟨j, rfl⟩ := hm
  obtain ⟨i, rfl⟩ := hkp
  rcases h2 with h2 | h2
  · refine Nat.le_of_not_lt fun hlt => ?_
    have hij : i < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hij
    rw [Nat.pow_succ] at this
    omega
  · rw [h2]; exact Nat.one_le_two_pow

/-- **The number of quotient chunks**: the mirror's table is CertiFRI's `nextPowerOfTwo` rule
for every constraint degree up to `33`. -/
theorem quotientDegreeOf_eq {md : Nat} (h : md ≤ 33) :
    quotientDegreeOf md = (max md 2 - 1).nextPowerOfTwo := by
  unfold quotientDegreeOf
  by_cases h2 : md ≤ 2
  · rw [ite_eq_left h2, Nat.max_eq_right h2]
    exact (nextPowerOfTwo_of ⟨0, rfl⟩ (by omega) (Or.inr rfl)).symm
  · rw [ite_eq_right h2, Nat.max_eq_left (by omega)]
    by_cases h3 : md = 3
    · rw [ite_eq_left (by simp [h3])]
      exact (nextPowerOfTwo_of ⟨1, rfl⟩ (by omega) (by omega)).symm
    · rw [ite_eq_right (by simp [h3])]
      by_cases h5 : md ≤ 5
      · rw [ite_eq_left h5]; exact (nextPowerOfTwo_of ⟨2, rfl⟩ (by omega) (by omega)).symm
      · rw [ite_eq_right h5]
        by_cases h9 : md ≤ 9
        · rw [ite_eq_left h9]; exact (nextPowerOfTwo_of ⟨3, rfl⟩ (by omega) (by omega)).symm
        · rw [ite_eq_right h9]
          by_cases h17 : md ≤ 17
          · rw [ite_eq_left h17]; exact (nextPowerOfTwo_of ⟨4, rfl⟩ (by omega) (by omega)).symm
          · rw [ite_eq_right h17]; exact (nextPowerOfTwo_of ⟨5, rfl⟩ (by omega) (by omega)).symm

/-- A circuit with at most `32` quotient chunks has constraint degree at most `33`: the key check
`KeyCircuit.validate` bounds the chunks by `2 ^ logBlowup`, so a key with `logBlowup ≤ 5` meets the
bound of `quotientDegreeOf_eq`. -/
theorem le_33_of_quotientDegree_le {md : Nat} (h : (max md 2 - 1).nextPowerOfTwo ≤ 32) :
    md ≤ 33 := by
  have h1 := Nat.le_nextPowerOfTwo (max md 2 - 1)
  have h2 := le_max_left md 2
  omega

/-! ## The last-row term -/

/-- The mirror's normaliser `(2^k · g)⁻¹` is CertiFRI's `lastRowValue⁻¹`. -/
theorem toF3_inorm {ld : Nat} (hld : ld < 33) :
    toF3 (extOfBase (glInv (glMul (glPow2 ld) (glTwoAdicGen ld)))) =
      tm (ExtensionOps.embed (F := Goldilocks)
        (fieldOfNat (F := Goldilocks) (2 ^ ld) *
          TwoAdicOps.twoAdicGenerator (F := Goldilocks) ld)⁻¹ : GoldilocksExt3) := by
  rw [toF3_extOfBase, tm_embed, cast_glInv, cast_glMul, cast_glPow2, cast_glTwoAdicGen hld]
  show _ = Fp3Model.embed (Goldilocks.toZMod
    (fieldOfNat (F := Goldilocks) (2 ^ ld) * Goldilocks.twoAdicGenerator ld)⁻¹)
  rw [Goldilocks.toZMod_inv, Goldilocks.toZMod_mul, toZMod_fieldOfNat, Nat.cast_pow,
    Nat.cast_ofNat]

/-- The mirror's last-row term, as `oodComposition` builds it. -/
def injOf (isl accp naccp : ExtGl) (inorm : Nat) : ExtTriple :=
  { e0 := extMul isl (extMul (extSub (extOfBase naccp.c0) (extOfBase accp.c0)) (extOfBase inorm))
    e1 := extMul isl (extMul (extSub (extOfBase naccp.c1) (extOfBase accp.c1)) (extOfBase inorm))
    e2 := extMul isl (extMul (extSub (extOfBase naccp.c2) (extOfBase accp.c2)) (extOfBase inorm)) }

/-- The mirror's column triples are CertiFRI's. -/
theorem sOf_eq {ctx : EvalCtx} {v : RowValues GoldilocksExt3} (hv : ViewRel ctx v) :
    sOf ctx = certS v.stage2 := by
  funext g
  refine T3.ext ?_ ?_ ?_
  · show toF3 (extGlListLookup ctx.s2 (g + g + g)) = tm (v.stage2.getD (g * 3) 0)
    rw [hv.s2, show g + g + g = g * 3 by omega]
  · show toF3 (extGlListLookup ctx.s2 (g + g + g + 1)) = tm (v.stage2.getD (g * 3 + 1) 0)
    rw [hv.s2, show g + g + g = g * 3 by omega]
  · show toF3 (extGlListLookup ctx.s2 (g + g + g + 2)) = tm (v.stage2.getD (g * 3 + 2) 0)
    rw [hv.s2, show g + g + g = g * 3 by omega]

/-- **The wrapped triple**: the mirror's is CertiFRI's when the mirror's per-coordinate step
`(acc' - acc) · inorm` is CertiFRI's `deltaScaled`. -/
theorem wOf_eq {ctx : EvalCtx} {v : RowValues GoldilocksExt3} (hv : ViewRel ctx v)
    {accp naccp : ExtGl} {inorm : Nat} {deltaScaled : Array GoldilocksExt3}
    (hd0 : tm (deltaScaled.getD 0 0) =
      (toF3 (extOfBase naccp.c0) - toF3 (extOfBase accp.c0)) * toF3 (extOfBase inorm))
    (hd1 : tm (deltaScaled.getD 1 0) =
      (toF3 (extOfBase naccp.c1) - toF3 (extOfBase accp.c1)) * toF3 (extOfBase inorm))
    (hd2 : tm (deltaScaled.getD 2 0) =
      (toF3 (extOfBase naccp.c2) - toF3 (extOfBase accp.c2)) * toF3 (extOfBase inorm)) :
    wOf ctx (injOf ctx.isl accp naccp inorm) = certW v.stage2Next deltaScaled v.isLastRow := by
  refine T3.ext ?_ ?_ ?_
  · show toF3 (extAdd (extGlListLookup ctx.s2Next 0) (extMul ctx.isl (extMul (extSub
      (extOfBase naccp.c0) (extOfBase accp.c0)) (extOfBase inorm)))) =
        tm (v.stage2Next.getD 0 0 + v.isLastRow * deltaScaled.getD 0 0)
    rw [toF3_extAdd, toF3_extMul, toF3_extMul, toF3_extSub, hv.s2Next 0, hv.isl, tm_add, tm_mul,
      hd0]
  · show toF3 (extAdd (extGlListLookup ctx.s2Next 1) (extMul ctx.isl (extMul (extSub
      (extOfBase naccp.c1) (extOfBase accp.c1)) (extOfBase inorm)))) =
        tm (v.stage2Next.getD 1 0 + v.isLastRow * deltaScaled.getD 1 0)
    rw [toF3_extAdd, toF3_extMul, toF3_extMul, toF3_extSub, hv.s2Next 1, hv.isl, tm_add, tm_mul,
      hd1]
  · show toF3 (extAdd (extGlListLookup ctx.s2Next 2) (extMul ctx.isl (extMul (extSub
      (extOfBase naccp.c2) (extOfBase accp.c2)) (extOfBase inorm)))) =
        tm (v.stage2Next.getD 2 0 + v.isLastRow * deltaScaled.getD 2 0)
    rw [toF3_extAdd, toF3_extMul, toF3_extMul, toF3_extSub, hv.s2Next 2, hv.isl, tm_add, tm_mul,
      hd2]

/-! ## Messages -/

theorem tOf_logupFingerprint (gv : ExtTriple) (ms : SysNodeList) (ctx : EvalCtx) (F : Nat) :
    ∀ args : NatList, tOf (logupFingerprint args gv ms ctx F) =
      (natListToList args).foldr
        (fun a acc => acc * tOf gv + T3.sc (toF3 (evalAtFuel ms ctx F a))) 0
  | .nil => by
    refine T3.ext ?_ ?_ ?_ <;> simp [logupFingerprint, natListToList, tOf, toF3_extZero]
  | .cons a rest => by
    simp only [logupFingerprint, natListToList, List.foldr_cons]
    rw [← tOf_logupFingerprint gv ms ctx F rest, ← tOf_tripleMul]
    refine T3.ext ?_ ?_ ?_ <;> simp [tOf, toF3_extAdd]

theorem tOf_mvOf (ms : SysNodeList) (ctx : EvalCtx) (F : Nat) (bv gv : ExtTriple)
    (lk : SysLookup) :
    tOf (mvOf ms ctx F bv gv lk) = tOf (logupFingerprint lk.args gv ms ctx F) + tOf bv := by
  refine T3.ext ?_ ?_ ?_ <;> simp [mvOf, tOf, toF3_extAdd]

theorem aOf_extract (a : Array GoldilocksExt3) (s e : Nat) (he : e = s + 3)
    (hs : s + 3 ≤ a.size) :
    aOf (a.extract s e) = ⟨tm (a.getD s 0), tm (a.getD (s + 1) 0), tm (a.getD (s + 2) 0)⟩ := by
  subst he
  have hsz : (a.extract s (s + 3)).size = 3 := by rw [Array.size_extract]; omega
  have hget : ∀ j, j < 3 → (a.extract s (s + 3)).getD j 0 = a.getD (s + j) 0 := fun j hj => by
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by rw [hsz]; exact hj), Array.getElem?_eq_getElem (by omega),
      Array.getElem_extract]
  simp only [aOf, hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), Nat.add_zero]

/-- The mirror's `β` triple is CertiFRI's first three public values. -/
theorem tOf_bv {lch fch accp naccp : ExtGl} {publics : Array GoldilocksExt3}
    (hp : LookRel (buildPublics lch fch accp naccp) publics) (hs : publics.size = 12) :
    tOf ⟨extOfBase lch.c0, extOfBase lch.c1, extOfBase lch.c2⟩ = aOf (publics.extract 0 3) := by
  rw [aOf_extract publics 0 3 rfl (by omega)]
  exact T3.ext (hp 0) (hp 1) (hp 2)

/-- The mirror's `γ` triple is CertiFRI's next three public values. -/
theorem tOf_gv {lch fch accp naccp : ExtGl} {publics : Array GoldilocksExt3}
    (hp : LookRel (buildPublics lch fch accp naccp) publics) (hs : publics.size = 12) :
    tOf ⟨extOfBase fch.c0, extOfBase fch.c1, extOfBase fch.c2⟩ = aOf (publics.extract 3 6) := by
  rw [aOf_extract publics 3 6 rfl (by omega)]
  exact T3.ext (hp 3) (hp 4) (hp 5)

/-- **A lookup message**: the mirror's message of a lookup is CertiFRI's. -/
theorem tOf_mvOf_eq {ms : SysNodeList} {ctx : EvalCtx} {F : Nat} {lch fch accp naccp : ExtGl}
    {publics buf : Array GoldilocksExt3}
    (hp : LookRel (buildPublics lch fch accp naccp) publics) (hs : publics.size = 12)
    (hbuf : ∀ z, toF3 (evalAtFuel ms ctx F z) = tm (buf.getD z 0)) {lk : SysLookup} {L : Lookup}
    (hL : LookupRel lk L) :
    tOf (mvOf ms ctx F ⟨extOfBase lch.c0, extOfBase lch.c1, extOfBase lch.c2⟩
        ⟨extOfBase fch.c0, extOfBase fch.c1, extOfBase fch.c2⟩ lk) =
      aOf (lookupMessage 3 (basisTable Goldilocks) (publics.extract 0 3) (publics.extract 3 6) buf
        L) := by
  rw [tOf_mvOf, tOf_logupFingerprint, aOf_lookupMessage rfl, hL.2, tOf_bv hp hs, tOf_gv hp hs]
  simp only [hbuf]

theorem lrel_getElem_some {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, LRel R as bs → ∀ {l : Nat} {a : α}, as[l]? = some a →
      ∃ b, bs[l]? = some b ∧ R a b
  | [], [], _, _, _, h => by simp at h
  | [], _ :: _, h, _, _, _ => absurd h id
  | _ :: _, [], h, _, _, _ => absurd h id
  | _ :: _, b :: _, h, 0, _, e => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e
    subst e
    exact ⟨b, rfl, h.1⟩
  | _ :: _, _ :: _, h, _ + 1, _, e => by
    simp only [List.getElem?_cons_succ] at e ⊢
    exact lrel_getElem_some h.2 e

theorem sysLookupListLen_eq : ∀ l : SysLookupList, sysLookupListLen l = (sysLookupListToList l).length
  | .nil => rfl
  | .cons _ rest => by
    simp only [sysLookupListLen, sysLookupListToList, List.length_cons, sysLookupListLen_eq rest]
    omega

theorem groupVal_zero (k : Nat) (M C S : Nat → T3) (W : T3) :
    groupVal 0 k M C S W 0 = W - S 0 := by
  unfold groupVal groupSize
  simp [incrN]

/-! ## The composition -/

/-- **The composition of one circuit**: the mirror's `oodComposition` is CertiFRI's fold with `α`
of the constraint values followed by the lookup constraint values, for a graph whose operations
read earlier nodes, a lookup group size `k ≥ 1`, related rows and public values, and a
`deltaScaled` whose coordinates are the mirror's `(acc' - acc) · inorm`. -/
theorem oodComposition_bridge {ms : SysNodeList} {g : Graph Goldilocks} {zeros : NatList}
    {lks : SysLookupList} {k : Nat} (hk : 1 ≤ k) {ctx : EvalCtx} {v : RowValues GoldilocksExt3}
    (hv : ViewRel ctx v) (hn : LRel NodeRel (sysNodeListToList ms) g.nodes.toList)
    (he : GraphEarlier g.nodes) (hz : natListToList zeros = g.zeros.toList)
    (hl : LRel LookupRel (sysLookupListToList lks) g.lookups.toList)
    {lch fch accp naccp alphaM : ExtGl} {alpha : GoldilocksExt3} (hal : toF3 alphaM = tm alpha)
    (hcp : ctx.publics = buildPublics lch fch accp naccp) (hps : v.publics.size = 12)
    {inorm : Nat} {deltaScaled : Array GoldilocksExt3}
    (hd0 : tm (deltaScaled.getD 0 0) =
      (toF3 (extOfBase naccp.c0) - toF3 (extOfBase accp.c0)) * toF3 (extOfBase inorm))
    (hd1 : tm (deltaScaled.getD 1 0) =
      (toF3 (extOfBase naccp.c1) - toF3 (extOfBase accp.c1)) * toF3 (extOfBase inorm))
    (hd2 : tm (deltaScaled.getD 2 0) =
      (toF3 (extOfBase naccp.c2) - toF3 (extOfBase accp.c2)) * toF3 (extOfBase inorm)) :
    toF3 (oodComposition ms g.nodes.size zeros lks k ctx lch fch accp naccp alphaM inorm) =
      tm ((g.constraintValues (g.sweep v) ++
        logupConstraintValues Goldilocks g.lookups (g.sweep v) v.stage2 v.stage2Next v.publics
          deltaScaled v.isLastRow k).foldl (fun folded x => folded * alpha + x) 0) := by
  have hbufM : ∀ z, tm ((g.sweep v).getD z 0) =
      toF3 (evalAtFuel ms ctx (g.nodes.size + 1) z) := sweep_getD hv hn he
  have hbufF : ∀ z, toF3 (evalAtFuel ms ctx (g.nodes.size + 1) z) = tm ((g.sweep v).getD z 0) :=
    fun z => (hbufM z).symm
  have hp : LookRel (buildPublics lch fch accp naccp) v.publics := hcp ▸ hv.publics
  have hbase : toF3 (foldRoots extZero alphaM zeros ms ctx (g.nodes.size + 1)) =
      tm ((g.constraintValues (g.sweep v)).foldl (fun folded x => folded * alpha + x) 0) := by
    rw [foldRoots_bridge hal hbufM zeros extZero 0 (by rw [toF3_extZero, tm_zero])]
    unfold foldAlpha Graph.constraintValues
    rw [← Array.foldl_toList, Array.toList_map, hz]
  rw [Array.foldl_append]
  generalize (g.constraintValues (g.sweep v)).foldl (fun folded x => folded * alpha + x) 0 = B
    at hbase ⊢
  rw [logupConstraintValues_fold hk alpha B, ← sOf_eq hv, ← wOf_eq hv hd0 hd1 hd2, ← hbase,
    ← hal]
  cases lks with
  | nil =>
    have hL0 : g.lookups.size = 0 := by
      have := hl.length_eq
      simp only [sysLookupListToList, List.length_nil, Array.length_toList] at this
      omega
    rw [hL0, lookupGroups_zero hk, show List.range 1 = [0] from rfl, List.foldl_cons,
      List.foldl_nil, groupVal_zero]
    dsimp only [oodComposition]
    rw [toF3_three_folds]
    refine congrArg (emit3 _ _) ?_
    refine T3.ext ?_ ?_ ?_ <;>
      simp only [wOf, sOf, injOf, T3.sub_y0, T3.sub_y1, T3.sub_y2, toF3_extAdd, toF3_extSub,
        Nat.add_zero, Nat.zero_add] <;> ring
  | cons lk0 rest =>
    have hlen : (sysLookupListToList (.cons lk0 rest)).length = g.lookups.size := by
      rw [hl.length_eq, Array.length_toList]
    have hnpos : 1 ≤ g.lookups.size := by
      rw [← hlen]; simp [sysLookupListToList]
    rw [lookupGroups_of_pos hk hnpos, List.range_eq_range']
    refine Eq.trans ?_ (runFromF_groups hk g.lookups.size 0 _ (by simp))
    have hMC : ∀ l lk, (sysLookupListToList (.cons lk0 rest))[l]? = some lk →
        tOf (mvOf ms ctx (g.nodes.size + 1) ⟨extOfBase lch.c0, extOfBase lch.c1, extOfBase lch.c2⟩
          ⟨extOfBase fch.c0, extOfBase fch.c1, extOfBase fch.c2⟩ lk) =
            certM g.lookups (g.sweep v) v.publics (0 + l) ∧
          T3.sc (toF3 (evalAtFuel ms ctx (g.nodes.size + 1) lk.multNode)) =
            certC g.lookups (g.sweep v) (0 + l) := by
      intro l lk h
      obtain ⟨L, hL, hR⟩ := lrel_getElem_some hl h
      have hget : g.lookups.getD l default = L := by
        rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hL, Option.getD_some]
      rw [Nat.zero_add]
      unfold certM certC
      rw [hget]
      exact ⟨tOf_mvOf_eq hp hps hbufF hR, by rw [hR.1, hbufF]⟩
    dsimp only [oodComposition]
    rw [sysLookupListLen_eq, hlen]
    refine (logupStepsFold_sim (.cons lk0 rest) g.lookups.size 0 0 0 k _ _ _ hlen (by simp) (by omega)
      (by omega) (by omega) hMC).trans ?_
    rw [tOf_one, tOf_zero]
    rfl

/-! ## One circuit -/

/-- The mirror's constraint-composition context for one circuit, as `oodLoop` builds it. -/
def oodCtx (main mainNext prep prepNext s2row s2next : ExtGlList) (lch fch accp naccp zeta : ExtGl)
    (ld : Nat) : EvalCtx :=
  { main := main, mainNext := mainNext, prep := prep, prepNext := prepNext
    s2 := s2row, s2Next := s2next, publics := buildPublics lch fch accp naccp
    isf := (traceSelectors zeta ld).isFirst, isl := (traceSelectors zeta ld).isLast
    ist := (traceSelectors zeta ld).isTrans }

theorem toF3_extOfBase_coords {x : ExtGl} {a : GoldilocksExt3} (h : toF3 x = tm a) :
    toF3 (extOfBase x.c0) = toF3 (extOfBase (extGlOf a).c0) ∧
      toF3 (extOfBase x.c1) = toF3 (extOfBase (extGlOf a).c1) ∧
      toF3 (extOfBase x.c2) = toF3 (extOfBase (extGlOf a).c2) := by
  have h' : toF3 x = toF3 (extGlOf a) := h.trans (toF3_extGlOf a).symm
  simp only [toF3_extOfBase]
  exact ⟨congrArg Fp3Model.embed (congrArg Fp3Model.c0 h'),
    congrArg Fp3Model.embed (congrArg Fp3Model.c1 h'),
    congrArg Fp3Model.embed (congrArg Fp3Model.c2 h')⟩

/-- **The public values** of elements related in the field model only: the mirror reads each
coordinate through `extOfBase`, which sees it modulo `p`. -/
theorem buildPublics_lookRel {lch fch accp naccp : ExtGl}
    {beta gamma acc nextAcc : GoldilocksExt3} (hb : toF3 lch = tm beta) (hg : toF3 fch = tm gamma)
    (ha : toF3 accp = tm acc) (hn : toF3 naccp = tm nextAcc) :
    LookRel (buildPublics lch fch accp naccp)
      (lookupPublics (F := Goldilocks) beta gamma acc nextAcc) := by
  have href := lookRel_of_extListRel (buildPublics_bridge (rfl : ExtRel (extGlOf beta) beta)
    (rfl : ExtRel (extGlOf gamma) gamma) (rfl : ExtRel (extGlOf acc) acc)
    (rfl : ExtRel (extGlOf nextAcc) nextAcc))
  obtain ⟨b0, b1, b2⟩ := toF3_extOfBase_coords hb
  obtain ⟨g0, g1, g2⟩ := toF3_extOfBase_coords hg
  obtain ⟨a0, a1, a2⟩ := toF3_extOfBase_coords ha
  obtain ⟨n0, n1, n2⟩ := toF3_extOfBase_coords hn
  intro i
  rw [← href i]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  exacts [b0, b1, b2, g0, g1, g2, a0, a1, a2, n0, n1, n2, by cases i <;> rfl]

/-- **One circuit's out-of-domain check.** If the mirror's quotient identity holds for a circuit
`circ` of the mirror's key (as `oodLoop` checks it, with a quotient row of `3 q` values for the
mirror's chunk count `q`), CertiFRI's `circuitOk` holds for the key's circuit `kc`, at related
challenges, lookup sums and opened rows. The circuit's operations read earlier nodes, its lookup
group size is at least `1` and its constraint degree at most `33`; its trace has at most `2^32`
rows. -/
theorem circuitOk_bridge {circ : StarkWire.SysCircuit} {kc : KeyCircuit} (hc : CircuitRel circ kc)
    (he : GraphEarlier kc.graph.nodes) (hk1 : 1 ≤ kc.lookupGroupSize)
    (hmd : kc.maxConstraintDegree ≤ 33) {ld : Nat} (hld : ld < 33)
    {lch fch accp naccp alphaM zetaM : ExtGl} {beta gamma acc nextAcc alpha zeta : GoldilocksExt3}
    (hb : ExtRel lch beta) (hg : ExtRel fch gamma) (ha : toF3 accp = tm acc)
    (hn : ExtRel naccp nextAcc) (hal : ExtRel alphaM alpha) (hz : ExtRel zetaM zeta)
    {main mainNext prep prepNext s2row s2next qrow : ExtGlList}
    {preprocessed mainA stage2 : Array (Array GoldilocksExt3)} {quotientRow : Array GoldilocksExt3}
    (hm0 : LookRel main (mainA.getD 0 #[])) (hm1 : LookRel mainNext (mainA.getD 1 #[]))
    (hp0 : LookRel prep (preprocessed.getD 0 #[])) (hp1 : LookRel prepNext (preprocessed.getD 1 #[]))
    (hs0 : LookRel s2row (stage2.getD 0 #[])) (hs1 : LookRel s2next (stage2.getD 1 #[]))
    (hq : ExtListRel qrow quotientRow)
    (hql : extGlListLen qrow = 3 * quotientDegreeOf circ.maxDegree)
    (hok : extEq (extMul (oodComposition circ.nodes circ.nodeCount circ.zeros circ.lookups
        circ.lookupGroupSize
        (oodCtx main mainNext prep prepNext s2row s2next lch fch accp naccp zetaM ld)
        lch fch accp naccp alphaM
        (glInv (glMul (glPow2 ld) (traceSelectors zetaM ld).gen)))
        (traceSelectors zetaM ld).invVan)
      (quotientEval (reconstructExtRowFuel (quotientDegreeOf circ.maxDegree) qrow)
        (traceSelectors zetaM ld).zetaPowN extOne) = 1) :
    circuitOk kc.toCircuit ld beta gamma acc nextAcc alpha zeta preprocessed mainA stage2
      quotientRow = true := by
  obtain ⟨-, -, -, hmdeg, hkk, hnc, hnodes, hzeros, hlks, -⟩ := hc
  have hzm := toF3_of_extRel hz
  have halm := toF3_of_extRel hal
  obtain ⟨hsf, hsl, hst, hsv, hsz, -⟩ := traceSelectors_bridge (k := ld) hzm hld
  have hpubR := buildPublics_lookRel (toF3_of_extRel hb) (toF3_of_extRel hg) ha (toF3_of_extRel hn)
  have hps : (lookupPublics (F := Goldilocks) beta gamma acc nextAcc).size = 12 := by
    rw [← extListRel_len (buildPublics_bridge (rfl : ExtRel (extGlOf beta) beta)
      (rfl : ExtRel (extGlOf gamma) gamma) (rfl : ExtRel (extGlOf acc) acc)
      (rfl : ExtRel (extGlOf nextAcc) nextAcc))]
    rfl
  let view : RowValues GoldilocksExt3 :=
    { preprocessed := preprocessed.getD 0 #[], preprocessedNext := preprocessed.getD 1 #[]
      main := mainA.getD 0 #[], mainNext := mainA.getD 1 #[]
      stage2 := stage2.getD 0 #[], stage2Next := stage2.getD 1 #[]
      publics := lookupPublics (F := Goldilocks) beta gamma acc nextAcc
      isFirstRow := (selectorsAt (F := Goldilocks) ld zeta).isFirstRow
      isLastRow := (selectorsAt (F := Goldilocks) ld zeta).isLastRow
      isTransition := (selectorsAt (F := Goldilocks) ld zeta).isTransition }
  have hv : ViewRel (oodCtx main mainNext prep prepNext s2row s2next lch fch accp naccp zetaM ld)
      view :=
    { prep := hp0, prepNext := hp1, main := hm0, mainNext := hm1, s2 := hs0, s2Next := hs1
      publics := hpubR, isf := hsf, isl := hsl, ist := hst }
  have hinorm : toF3 (extOfBase (glInv (glMul (glPow2 ld) (traceSelectors zetaM ld).gen))) =
      tm (ExtensionOps.embed (F := Goldilocks)
        (fieldOfNat (F := Goldilocks) (2 ^ ld) *
          TwoAdicOps.twoAdicGenerator (F := Goldilocks) ld)⁻¹ : GoldilocksExt3) :=
    toF3_inorm hld
  have hd : ∀ (j : Nat) (hj : j < 3) (cn ca : Nat),
      toF3 (extGlListLookup (buildPublics lch fch accp naccp) (9 + j)) = toF3 (extOfBase cn) →
      toF3 (extGlListLookup (buildPublics lch fch accp naccp) (6 + j)) = toF3 (extOfBase ca) →
      tm ((Array.ofFn (n := 3) fun i =>
          (view.publics.getD (3 * 3 + i.val) 0 - view.publics.getD (2 * 3 + i.val) 0) *
            ExtensionOps.embed (F := Goldilocks)
              (fieldOfNat (F := Goldilocks) (2 ^ ld) *
                TwoAdicOps.twoAdicGenerator (F := Goldilocks) ld)⁻¹).getD j 0) =
        (toF3 (extOfBase cn) - toF3 (extOfBase ca)) *
          toF3 (extOfBase (glInv (glMul (glPow2 ld) (traceSelectors zetaM ld).gen))) := by
    intro j hj cn ca h9 h6
    rw [getD_ofFn, dite_eq_left hj, tm_mul, tm_sub, hinorm, ← h9, ← h6, hpubR, hpubR]
  have hcomp := oodComposition_bridge (g := kc.graph) (zeros := circ.zeros) hk1 hv hnodes he
    hzeros hlks halm rfl hps
    (hd 0 (by decide) naccp.c0 accp.c0 rfl rfl) (hd 1 (by decide) naccp.c1 accp.c1 rfl rfl)
    (hd 2 (by decide) naccp.c2 accp.c2 rfl rfl)
  rw [hnc, hkk] at hok
  have hqv := quotient_bridge hsz hq hql
  have heq := (toF3_eq_iff _ _).mpr hok
  rw [toF3_extMul, hcomp, hsv, hqv, ← tm_mul] at heq
  have hqd : quotientDegreeOf circ.maxDegree = kc.toCircuit.quotientDegree := by
    rw [hmdeg]; exact quotientDegreeOf_eq hmd
  rw [hqd] at heq
  rw [circuitOk.eq_def]
  rw [GoldilocksExt3.beq_iff_toModel]
  exact heq

end WireBridge
