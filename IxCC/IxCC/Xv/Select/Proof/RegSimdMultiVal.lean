import IxCC.Xv.Select.RegSimdMulti
import IxCC.Xv.Select.Proof.RegSimdVal

/-!
# Translation-Validation Soundness for `Xv.Select.RegSimdMulti`

Proves:
1. Indexed prefix evaluation (`evalPrefix`) and two-region layout invariants
   (`lookupDstLane_spec`, `lookupDstRow_spec`, `lookupSrcWord_spec`, `lookupSrcRow_spec`).
2. Non-overlap wraparound arithmetic (`range_disjoint_of_guard`, `dstSrcDisjoint_of_guard`)
   and guard execution (`guardInsts_exec`, `guardTerm_exec`).
3. Symbolic scalar & vector execution soundness (`symStepScalarMulti_sound`,
   `symStepVecMulti_sound`, `validateMultiSlice_sound`).
4. Slow-path scalar congruence (`execSeq_slow_congr`) for the guarded fallback
   branch starting from `EnvEq D ρ₀ σ₀`.
-/

namespace IxCC.Xv.Select.Proof.RegSimdMulti

open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.X86 (Width Memory Vec128 XMM)
open IxCC.X86.Table (vecByte vecLane32 pack4U32 vecAdd32 vecSub32 vecShl32 vecShr32 vecShuf32)
open IxCC.Xv
open IxCC.Xv.Select
open IxCC.Xv.Select.Proof
open IxCC.Xv.Select.Proof.RegSimd
open IxCC.Xv.Select.RegSimd
open IxCC.Xv.Select.RegSimdMulti

/-! ## 1. Addressing prefixes, layout invariants & guard arithmetic -/

/-- Evaluate an `AddrPrefix` (`base + index * scale`, wrapping mod 2^64). -/
def evalPrefix (ρ : Env) (ctx : Word) (p : AddrPrefix) : Option Word := do
  let b ← evalBase ρ ctx p.base
  let idx ← match p.index with
    | none => some 0
    | some (r, sc) => (· * sc.word) <$> ρ[r]?
  some (b + idx)

theorem evalAmode_eq_evalPrefix (ρ : Env) (ctx : Word) (am : Amode VReg) :
    evalAmode ρ ctx am =
      (evalPrefix ρ ctx { base := am.base, index := am.index }).map
        (· + X86.signExtend32 am.disp.toUInt32) := by
  rcases am with ⟨base, index, disp⟩
  unfold evalAmode evalPrefix evalBase
  cases base with
  | none =>
      cases index with
      | none => rfl
      | some p => rcases p with ⟨r, sc⟩; cases hr : ρ[r]? <;> simp [hr]
  | some b =>
      cases b with
      | ctx =>
          cases index with
          | none => rfl
          | some p => rcases p with ⟨r, sc⟩; cases hr : ρ[r]? <;> simp [hr]
      | r reg =>
          cases hreg : ρ[reg]? with
          | none => simp [hreg]
          | some bv =>
              cases index with
              | none => simp [hreg]
              | some p => rcases p with ⟨r, sc⟩; cases hr : ρ[r]? <;> simp [hreg, hr]

theorem evalPrefix_of_amode {ρ : Env} {ctx : Word} {am : Amode VReg} {addr : Word}
    (h : evalAmode ρ ctx am = some addr) :
    ∃ pAddr, evalPrefix ρ ctx { base := am.base, index := am.index } = some pAddr ∧
      addr = pAddr + X86.signExtend32 am.disp.toUInt32 := by
  rw [evalAmode_eq_evalPrefix] at h
  cases hp : evalPrefix ρ ctx { base := am.base, index := am.index } with
  | none => simp [hp] at h
  | some pAddr => simp [hp] at h; exact ⟨pAddr, rfl, h.symm⟩

theorem evalPrefix_congr {ρ σ : Env} {ctx : Word} {p : AddrPrefix}
    (h : ∀ r ∈ p.uses, ρ[r]? = σ[r]?) :
    evalPrefix ρ ctx p = evalPrefix σ ctx p := by
  rcases p with ⟨base, index⟩
  unfold evalPrefix evalBase
  cases base with
  | none =>
      cases index with
      | none => rfl
      | some pr => rcases pr with ⟨r, sc⟩; simp only [h r (by simp [AddrPrefix.uses])]
  | some bv =>
      cases bv with
      | ctx =>
          cases index with
          | none => rfl
          | some pr => rcases pr with ⟨r, sc⟩; simp only [h r (by simp [AddrPrefix.uses])]
      | r reg =>
          dsimp only
          rw [h reg (by simp [AddrPrefix.uses])]
          cases index with
          | none => rfl
          | some pr => rcases pr with ⟨r, sc⟩; simp only [h r (by simp [AddrPrefix.uses])]

theorem evalPrefix_insert_ne {ρ : Env} {ctx : Word} {p : AddrPrefix} {x : VReg} {w : Word}
    (hne : x ∉ p.uses) :
    evalPrefix (ρ.insert x w) ctx p = evalPrefix ρ ctx p :=
  evalPrefix_congr fun _ hr => env_insert_ne (fun heq => hne (heq ▸ hr))

theorem evalAmode_prefix_amode {ρ : Env} {ctx : Word} {p : AddrPrefix} {pAddr : Word}
    (hp : evalPrefix ρ ctx p = some pAddr) (d : Int32) :
    evalAmode ρ ctx (p.amode d) = some (pAddr + X86.signExtend32 d.toUInt32) := by
  rw [evalAmode_eq_evalPrefix]
  change (evalPrefix ρ ctx p).map (· + X86.signExtend32 d.toUInt32) = _
  simp [hp]

theorem addrPrefix_eq {am : Amode VReg} {p : AddrPrefix}
    (hb : am.base = p.base) (hi : am.index = p.index) :
    ({ base := am.base, index := am.index } : AddrPrefix) = p := by
  cases p; simp only [AddrPrefix.mk.injEq]; exact ⟨hb, hi⟩

theorem signExtend32_add_nat_gen {d oi : Int32} {k : Nat}
    (hk : k < 2 ^ 32) (h : d.toInt = oi.toInt + (k : Int)) :
    X86.signExtend32 d.toUInt32 = X86.signExtend32 oi.toUInt32 + UInt64.ofNat k := by
  apply u64_eq
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', signExtend32_toNat d, signExtend32_toNat oi]
  have h1 : d.toInt ≤ 2147483647 := d.toInt_le
  have h2 : -2147483648 ≤ d.toInt := d.le_toInt
  have h3 : oi.toInt ≤ 2147483647 := oi.toInt_le
  have h4 : -2147483648 ≤ oi.toInt := oi.le_toInt
  split <;> split <;> omega

theorem int32_ofInt_toInt {z : Int} (hlo : -2147483648 ≤ z) (hhi : z ≤ 2147483647) :
    (Int32.ofInt z).toInt = z := by
  rw [Int32.toInt_ofInt, Int.bmod_eq_of_le]
  · change -2147483648 ≤ z; exact hlo
  · change z < 2147483648; omega

/-- Pure `UInt64` wraparound non-overlap check: if `(A + (lenA - 1) - B).toNat ≥ lenA + lenB - 1`
(with `0 < lenA`, `0 < lenB`, `lenA + lenB < 2^64`), then `[A, A + lenA)` and `[B, B + lenB)`
share no byte addresses modulo `2^64`. -/
theorem range_disjoint_of_guard {A B : Word} {lenA lenB : Nat}
    (hA : 0 < lenA) (hB : 0 < lenB) (_hsum : lenA + lenB < 2 ^ 64)
    (hguard : lenA + lenB - 1 ≤ (A + UInt64.ofNat (lenA - 1) - B).toNat) :
    ∀ i < lenA, ∀ j < lenB, A + UInt64.ofNat i ≠ B + UInt64.ofNat j := by
  intro i hi j hj heq
  have htoNat := congrArg UInt64.toNat heq
  have hltA : A.toNat < 2 ^ 64 := u64_lt A
  have hltB : B.toNat < 2 ^ 64 := u64_lt B
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at htoNat
  rw [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat'] at hguard
  omega

/-- Byte-disjointness of `L.dst` rows and `L.src` word window. -/
def DstSrcDisjoint (L : MultiLayout) (dstP srcP : Word) : Prop :=
  ∀ r < L.dstRows.size, ∀ b < 16, ∀ k < L.srcCount, ∀ j < 4,
    dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b ≠
      srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (4 * k + j)

theorem MultiLayout.ok_props {L : MultiLayout} (hok : L.ok = true) :
    rowOffsOk L.dstRows = true ∧
    0 < L.dstSpan ∧
    L.dstDisp0.toInt + L.dstSpan - 1 ≤ 2147483647 ∧
    (L.srcCount = 0 ∨
      (4 ≤ L.srcCount ∧ L.srcCount ≤ 32 ∧
       L.srcDisp0.toInt + 4 * L.srcCount ≤ 2147483647 ∧
       L.dstSpan + L.srcSpan < 2147483648)) := by
  unfold MultiLayout.ok at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hr, hsp⟩, hhi⟩, hsrc⟩ := hok
  refine ⟨hr, hsp, hhi, ?_⟩
  rcases hsrc with h0 | ⟨⟨⟨h4, h32⟩, hshi⟩, hsum⟩
  · exact .inl h0
  · exact .inr ⟨h4, h32, hshi, hsum⟩

theorem dstRow_offset_in_span {L : MultiLayout} (hok : L.ok = true)
    {r : Nat} (hr : r < L.dstRows.size) :
    L.dstDisp0.toInt ≤ (L.dstRows[r]!).toInt ∧
    (L.dstRows[r]!).toInt - L.dstDisp0.toInt + 16 ≤ L.dstSpan ∧
    L.dstSpan ≤ 2147483647 + 16 := by
  obtain ⟨hro, _, _, _⟩ := MultiLayout.ok_props hok
  obtain ⟨hpos, _, _, hspan⟩ := rowOffsOk_step hro
  have h0lt : 0 < L.dstRows.size := hpos
  have hlastLt : L.dstRows.size - 1 < L.dstRows.size := by omega
  have hd0 : L.dstDisp0 = L.dstRows[0]! := by
    simp [MultiLayout.dstDisp0, Array.getD, h0lt]
  have hdspan : L.dstSpan = ((L.dstRows[L.dstRows.size - 1]!).toInt - (L.dstRows[0]!).toInt).toNat + 16 := by
    simp [MultiLayout.dstSpan, h0lt, hlastLt]
  have h0r : (L.dstRows[0]!).toInt ≤ (L.dstRows[r]!).toInt := by
    by_cases h : r = 0
    · subst h; exact Int.le_refl _
    · have := (rowOffsOk_mono hro (i := 0) (j := r) (by omega) hr).1; omega
  have hrl : (L.dstRows[r]!).toInt ≤ (L.dstRows[L.dstRows.size - 1]!).toInt := by
    by_cases h : r = L.dstRows.size - 1
    · subst h; exact Int.le_refl _
    · have := (rowOffsOk_mono hro (i := r) (j := L.dstRows.size - 1) (by omega) hlastLt).1; omega
  rw [hd0, hdspan]
  omega

theorem dstSrcDisjoint_of_guard {L : MultiLayout} (hok : L.ok = true)
    (hsrcPos : L.srcCount ≠ 0) {dstP srcP : Word}
    (hguard : L.dstSpan + L.srcSpan - 1 ≤
      (dstP + X86.signExtend32 L.guardDstEndAmode.disp.toUInt32 -
        (srcP + X86.signExtend32 L.guardSrcStartAmode.disp.toUInt32)).toNat) :
    DstSrcDisjoint L dstP srcP := by
  obtain ⟨hro, hdstPos, hdstHi, hsrcCase⟩ := MultiLayout.ok_props hok
  rcases hsrcCase with h0 | ⟨h4, h32, hsrcHi, hsum⟩
  · exact absurd h0 hsrcPos
  have hsrcSpanPos : 0 < L.srcSpan := by simp [MultiLayout.srcSpan]; omega
  have hdispEnd : L.guardDstEndAmode.disp.toInt = L.dstDisp0.toInt + L.dstSpan - 1 := by
    simp only [MultiLayout.guardDstEndAmode, AddrPrefix.amode]
    have hlo : -2147483648 ≤ L.dstDisp0.toInt := L.dstDisp0.le_toInt
    exact int32_ofInt_toInt (by omega) (by omega)
  have hseEnd : X86.signExtend32 L.guardDstEndAmode.disp.toUInt32 =
      X86.signExtend32 L.dstDisp0.toUInt32 + UInt64.ofNat (L.dstSpan - 1) := by
    apply signExtend32_add_nat_gen (k := L.dstSpan - 1) (by omega)
    omega
  have hguard' : L.dstSpan + L.srcSpan - 1 ≤
      ((dstP + X86.signExtend32 L.dstDisp0.toUInt32) + UInt64.ofNat (L.dstSpan - 1) -
        (srcP + X86.signExtend32 L.srcDisp0.toUInt32)).toNat := by
    have hsrcG : L.guardSrcStartAmode.disp = L.srcDisp0 := rfl
    rw [hseEnd, hsrcG, ← UInt64.add_assoc] at hguard
    exact hguard
  have hdisj := range_disjoint_of_guard hdstPos hsrcSpanPos (by omega) hguard'
  intro r hr b hb k hk j hj
  obtain ⟨hloR, hhiR, hspLe⟩ := dstRow_offset_in_span hok hr
  have hdiff : ((L.dstRows[r]!).toInt - L.dstDisp0.toInt).toNat < 2 ^ 32 := by omega
  have hseR : X86.signExtend32 (L.dstRows[r]!).toUInt32 =
      X86.signExtend32 L.dstDisp0.toUInt32 + UInt64.ofNat ((L.dstRows[r]!).toInt - L.dstDisp0.toInt).toNat :=
    signExtend32_add_nat_gen hdiff (by omega)
  rw [hseR, ← UInt64.add_assoc, UInt64.add_assoc (dstP + _), ← UInt64.ofNat_add]
  exact hdisj (((L.dstRows[r]!).toInt - L.dstDisp0.toInt).toNat + b) (by omega) (4 * k + j)
    (by simp [MultiLayout.srcSpan]; omega)

theorem lookupDstLane_spec {L : MultiLayout} {am : Amode VReg} {r : Nat} {l : Fin 4}
    (h : L.lookupDstLane am = some (r, l)) :
    am.base = L.dst.base ∧ am.index = L.dst.index ∧ r < L.dstRows.size ∧
    am.disp.toInt = (L.dstRows[r]!).toInt + (4 * l.val : Int) := by
  unfold MultiLayout.lookupDstLane at h
  by_cases hbi : am.base != L.dst.base || am.index != L.dst.index
  · simp [hbi] at h
  · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at h
    have hbi' : am.base = L.dst.base ∧ am.index = L.dst.index := by
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hbi
      exact hbi
    refine ⟨hbi'.1, hbi'.2, ?_⟩
    suffices ∀ n ≤ L.dstRows.size,
        MultiLayout.lookupDstLane.go L am n = some (r, l) →
        r < L.dstRows.size ∧ am.disp.toInt = (L.dstRows[r]!).toInt + (4 * l.val : Int) from
      this L.dstRows.size (Nat.le_refl _) h
    intro n hn hgo
    induction n with
    | zero => simp [MultiLayout.lookupDstLane.go] at hgo
    | succ m ih =>
        unfold MultiLayout.lookupDstLane.go at hgo
        have hidx : L.dstRows.size - (m + 1) < L.dstRows.size := by omega
        simp only [Array.getElem?_eq_getElem hidx] at hgo
        have hbang : L.dstRows[L.dstRows.size - (m + 1)]! = L.dstRows[L.dstRows.size - (m + 1)] := by
          simp [hidx]
        by_cases h0 : am.disp.toInt - (L.dstRows[L.dstRows.size - (m + 1)]).toInt == 0
        · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hgo
          obtain ⟨rfl, rfl⟩ := hgo; simp only [beq_iff_eq] at h0
          exact ⟨hidx, by rw [hbang]; show am.disp.toInt = _ + (4 * (0 : Nat) : Int); omega⟩
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hgo
          by_cases h4 : am.disp.toInt - (L.dstRows[L.dstRows.size - (m + 1)]).toInt == 4
          · simp only [h4, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hgo
            obtain ⟨rfl, rfl⟩ := hgo; simp only [beq_iff_eq] at h4
            exact ⟨hidx, by rw [hbang]; show am.disp.toInt = _ + (4 * (1 : Nat) : Int); omega⟩
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hgo
            by_cases h8 : am.disp.toInt - (L.dstRows[L.dstRows.size - (m + 1)]).toInt == 8
            · simp only [h8, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hgo
              obtain ⟨rfl, rfl⟩ := hgo; simp only [beq_iff_eq] at h8
              exact ⟨hidx, by rw [hbang]; show am.disp.toInt = _ + (4 * (2 : Nat) : Int); omega⟩
            · simp only [h8, Bool.false_eq_true, ↓reduceIte] at hgo
              by_cases h12 : am.disp.toInt - (L.dstRows[L.dstRows.size - (m + 1)]).toInt == 12
              · simp only [h12, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hgo
                obtain ⟨rfl, rfl⟩ := hgo; simp only [beq_iff_eq] at h12
                exact ⟨hidx, by rw [hbang]; show am.disp.toInt = _ + (4 * (3 : Nat) : Int); omega⟩
              · simp only [h12, Bool.false_eq_true, ↓reduceIte] at hgo
                exact ih (by omega) hgo

theorem lookupDstRow_spec {L : MultiLayout} {am : Amode VReg} {r : Nat}
    (h : L.lookupDstRow am = some r) :
    am.base = L.dst.base ∧ am.index = L.dst.index ∧ r < L.dstRows.size ∧ am.disp = L.dstRows[r]! := by
  unfold MultiLayout.lookupDstRow at h
  by_cases hbi : am.base != L.dst.base || am.index != L.dst.index
  · simp [hbi] at h
  · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at h
    have hbi' : am.base = L.dst.base ∧ am.index = L.dst.index := by
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hbi
      exact hbi
    refine ⟨hbi'.1, hbi'.2, ?_⟩
    suffices ∀ n ≤ L.dstRows.size,
        MultiLayout.lookupDstRow.go L am n = some r →
        r < L.dstRows.size ∧ am.disp = L.dstRows[r]! from
      this L.dstRows.size (Nat.le_refl _) h
    intro n hn hgo
    induction n with
    | zero => simp [MultiLayout.lookupDstRow.go] at hgo
    | succ m ih =>
        unfold MultiLayout.lookupDstRow.go at hgo
        have hidx : L.dstRows.size - (m + 1) < L.dstRows.size := by omega
        simp only [Array.getElem?_eq_getElem hidx] at hgo
        by_cases he : am.disp == L.dstRows[L.dstRows.size - (m + 1)]
        · simp only [he, ↓reduceIte, Option.some.injEq] at hgo
          subst hgo; simp only [beq_iff_eq] at he
          exact ⟨hidx, by simpa [hidx] using he⟩
        · simp only [he, Bool.false_eq_true, ↓reduceIte] at hgo
          exact ih (by omega) hgo

theorem lookupSrcWord_spec {L : MultiLayout} {am : Amode VReg} {k : Nat}
    (h : L.lookupSrcWord am = some k) :
    L.srcCount ≠ 0 ∧ am.base = L.src.base ∧ am.index = L.src.index ∧ k < L.srcCount ∧
    am.disp.toInt = L.srcDisp0.toInt + (4 * k : Int) := by
  unfold MultiLayout.lookupSrcWord at h
  by_cases hbi : (L.srcCount == 0) || (am.base != L.src.base) || (am.index != L.src.index)
  · simp [hbi] at h
  · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at h
    have hbi' : L.srcCount ≠ 0 ∧ am.base = L.src.base ∧ am.index = L.src.index := by
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, Decidable.not_not] at hbi
      exact ⟨hbi.1.1, hbi.1.2, hbi.2⟩
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      split at h
      · rename_i hlt
        simp only [Option.some.injEq] at h; subst h
        exact ⟨hbi'.1, hbi'.2.1, hbi'.2.2, hlt, by omega⟩
      · cases h
    · cases h

theorem lookupSrcRow_spec {L : MultiLayout} {am : Amode VReg} {k : Nat}
    (h : L.lookupSrcRow am = some k) :
    L.srcCount ≠ 0 ∧ am.base = L.src.base ∧ am.index = L.src.index ∧ k + 4 ≤ L.srcCount ∧
    am.disp.toInt = L.srcDisp0.toInt + (4 * k : Int) := by
  unfold MultiLayout.lookupSrcRow at h
  cases hw : L.lookupSrcWord am with
  | none => simp [hw] at h
  | some k0 =>
      simp only [hw] at h
      split at h
      · rename_i hle
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨h1, h2, h3, _, h5⟩ := lookupSrcWord_spec hw
        exact ⟨h1, h2, h3, hle, h5⟩
      · cases h

/-! ## 2. Guard instruction & terminator execution -/

theorem guardInsts_exec {L : MultiLayout} {t1 t2 t3 : VReg}
    {ρ : Env} {mem : Memory} {ctx : Word} {dstP srcP : Word}
    (hdst : evalPrefix ρ ctx L.dst = some dstP)
    (hsrc : evalPrefix ρ ctx L.src = some srcP)
    (ht1Src : t1 ∉ L.src.uses) (ht12 : t1 ≠ t2) :
    let dstEnd := dstP + X86.signExtend32 L.guardDstEndAmode.disp.toUInt32
    let srcStart := srcP + X86.signExtend32 L.guardSrcStartAmode.disp.toUInt32
    execSeq ρ mem ctx (guardInsts L t1 t2 t3) =
      some (((ρ.insert t1 dstEnd).insert t2 srcStart).insert t3 (dstEnd - srcStart), mem) := by
  intro dstEnd srcStart
  have h1 : evalAmode ρ ctx L.guardDstEndAmode = some dstEnd :=
    evalAmode_prefix_amode hdst L.guardDstEndAmode.disp
  have hlea1 : Inst.exec ρ mem ctx (.op leaRow [t1] [.m L.guardDstEndAmode]) =
      some (ρ.insert t1 dstEnd, mem) := exec_lea h1
  have hsrc1 : evalPrefix (ρ.insert t1 dstEnd) ctx L.src = some srcP := by
    rw [evalPrefix_insert_ne ht1Src]; exact hsrc
  have h2 : evalAmode (ρ.insert t1 dstEnd) ctx L.guardSrcStartAmode = some srcStart :=
    evalAmode_prefix_amode hsrc1 L.guardSrcStartAmode.disp
  have hlea2 : Inst.exec (ρ.insert t1 dstEnd) mem ctx (.op leaRow [t2] [.m L.guardSrcStartAmode]) =
      some ((ρ.insert t1 dstEnd).insert t2 srcStart, mem) := exec_lea h2
  have ht1v : ((ρ.insert t1 dstEnd).insert t2 srcStart)[t1]? = some dstEnd := by
    rw [env_insert_ne (Ne.symm ht12)]; simp
  have ht2v : ((ρ.insert t1 dstEnd).insert t2 srcStart)[t2]? = some srcStart := by simp
  have hsub : Inst.exec ((ρ.insert t1 dstEnd).insert t2 srcStart) mem ctx
      (.op (row .sub .w64 .MR) [t3] [.r t1, .r t2]) =
      some (((ρ.insert t1 dstEnd).insert t2 srcStart).insert t3 (dstEnd - srcStart), mem) := by
    have htr : Width.w64.truncate (dstEnd - srcStart) = dstEnd - srcStart := by
      apply u64_eq
      simp only [Width.truncate, Width.mask, UInt64.toNat_and]
      rw [show (0xffffffffffffffff : Word).toNat = 2 ^ 64 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (u64_lt _)]
    have h := exec_aluR .sub (w := .w64) (.inr rfl) (x := t3) (mem := mem) (ctx := ctx) ht1v ht2v
    simpa [X86.AluOp.eval, X86.AluOp.mnemonic, row, htr] using h
  simp [guardInsts, execSeq, hlea1, hlea2, hsub]

theorem guardTerm_exec {L : MultiLayout} {t3 : VReg}
    {ρ : Env} {mem : Memory} {ctx : Word} {diff : Word}
    (hok : L.ok = true) (hsrcPos : L.srcCount ≠ 0)
    (ht3 : ρ[t3]? = some diff) :
    execJcc (row .cmp .w64 .MI) [.r t3, .i (UInt64.ofNat (L.dstSpan + L.srcSpan - 1))] []
      .unsignedGe ρ mem ctx =
      some (ρ, mem, decide (L.dstSpan + L.srcSpan - 1 ≤ diff.toNat)) := by
  obtain ⟨_, hdstPos, _, hsrcCase⟩ := MultiLayout.ok_props hok
  rcases hsrcCase with h0 | ⟨h4, h32, _, hsum⟩
  · exact absurd h0 hsrcPos
  have hcf : (X86.ByteEval.aluFlags .sub .w64 diff (UInt64.ofNat (L.dstSpan + L.srcSpan - 1))).carry =
      some (decide (diff.toNat < L.dstSpan + L.srcSpan - 1)) := by
    have h : (X86.ByteEval.aluFlags .sub .w64 diff (UInt64.ofNat (L.dstSpan + L.srcSpan - 1))).carry =
        some (decide (diff.toNat < (UInt64.ofNat (L.dstSpan + L.srcSpan - 1)).toNat)) := by
      simp [X86.ByteEval.aluFlags, X86.ByteEval.subFlags, X86.ByteEval.resultFlags, X86.Width.bits,
        BitVec.usubOverflow]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : L.dstSpan + L.srcSpan - 1 < 2 ^ 64)] at h
    exact h
  have hfl : (Prod.cmp.flags .w64 diff (UInt64.ofNat (L.dstSpan + L.srcSpan - 1))).test .unsignedGe =
      some (decide (L.dstSpan + L.srcSpan - 1 ≤ diff.toNat)) := by
    simp only [Prod.flags, X86.ByteEval.Flags.test, hcf, Option.map_some, Option.some.injEq]
    by_cases h : L.dstSpan + L.srcSpan - 1 ≤ diff.toNat
    · have hlt : ¬(diff.toNat < L.dstSpan + L.srcSpan - 1) := by omega
      simp [h, hlt]
    · have hlt : diff.toNat < L.dstSpan + L.srcSpan - 1 := by omega
      simp [h, hlt]
  exact execJcc_prod .cmp (w := .w64) (form := .MI) (.inr (.inr rfl))
    (a₁ := .r t3) (a₂ := .i (UInt64.ofNat (L.dstSpan + L.srcSpan - 1)))
    (v₁ := diff) (v₂ := UInt64.ofNat (L.dstSpan + L.srcSpan - 1))
    (by simp [XArg.valIn, ht3]) rfl hfl

/-! ## 3. Multi-region DAG initialization & symbolic scalar soundness -/

theorem initMultiDag_spec (numDst srcCount : Nat) (init : Nat → Fin 4 → UInt32) :
    let (dag, dstRows, srcNodes) := initMultiDag numDst srcCount
    DagWF dag ∧
    dstRows.size = numDst ∧
    srcNodes.size = srcCount ∧
    (∀ r < numDst, ∀ l : Fin 4,
      let id := (dstRows[r]!).get l
      id < dag.size ∧ (LaneDag.eval dag init).getD id 0 = init r l) ∧
    (∀ k < srcCount,
      let id := srcNodes[k]!
      id < dag.size ∧ (LaneDag.eval dag init).getD id 0 = init (numDst + k) ⟨0, by decide⟩) := by
  unfold initMultiDag
  obtain ⟨hwf0, hsz0, hrows0⟩ := initRowsDag_spec numDst init
  generalize hinit0 : initRowsDag numDst = p0 at hwf0 hsz0 hrows0 ⊢
  rcases p0 with ⟨dag0, dstRows0⟩
  simp only at hwf0 hsz0 hrows0 ⊢
  suffices ∀ n,
      let (dag, sw) := (List.range n).foldl (init := (dag0, #[])) fun (dag, sw) k =>
        let (nid, dag') := dag.mkRow (numDst + k) ⟨0, by decide⟩
        (dag', sw.push nid)
      DagWF dag ∧ DagExtends dag0 dag ∧ sw.size = n ∧
      (∀ k < n, sw[k]! < dag.size ∧
        (LaneDag.eval dag init).getD sw[k]! 0 = init (numDst + k) ⟨0, by decide⟩) by
    obtain ⟨hwf, hext, hswSz, hsw⟩ := this srcCount
    refine ⟨hwf, hsz0, hswSz, ?_, hsw⟩
    intro r hr l
    obtain ⟨hlt, hev⟩ := hrows0 r hr l
    exact ⟨Nat.lt_of_lt_of_le hlt hext.1, by rw [eval_getD_extends hext init hlt]; exact hev⟩
  intro n
  induction n with
  | zero => exact ⟨hwf0, DagExtends.refl _, rfl, fun k hk => by omega⟩
  | succ m ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hwfM, hextM, hszM, hswM⟩ := ih
      generalize hfm : List.foldl _ (dag0, #[]) (List.range m) = pm at hwfM hextM hszM hswM ⊢
      rcases pm with ⟨dagM, swM⟩
      simp only at hwfM hextM hszM hswM ⊢
      obtain ⟨hid, hwf', hext', hev'⟩ := mkRow_spec hwfM (numDst + m) ⟨0, by decide⟩ init
      generalize hmk : dagM.mkRow (numDst + m) ⟨0, by decide⟩ = res at hid hwf' hext' hev' ⊢
      rcases res with ⟨nid, dag'⟩
      simp only at hid hwf' hext' hev' ⊢
      refine ⟨hwf', hextM.trans hext', by simp [hszM], ?_⟩
      intro k hk
      by_cases hkm : k = m
      · subst hkm
        have hget : (swM.push nid)[k]! = nid := by
          rw [← hszM]; simp
        rw [hget]; exact ⟨hid, hev'⟩
      · have hltm : k < m := by omega
        have hget : (swM.push nid)[k]! = swM[k]! := by
          have hlt : k < swM.size := hszM ▸ hltm
          have hlt' : k < (swM.push nid).size := by simp; omega
          rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getD, Array.getD,
            dite_eq_left hlt', dite_eq_left hlt]
          exact Array.getElem_push_lt hlt
        rw [hget]
        obtain ⟨hklt, hkev⟩ := hswM k hltm
        exact ⟨Nat.lt_of_lt_of_le hklt hext'.1, by rw [eval_getD_extends hext' init hklt]; exact hkev⟩

/-- Symbolic-to-concrete scalar invariant for `symExecScalarMulti`. -/
structure ScalarInvMulti (L : MultiLayout) (dead : List VReg) (ρ₀ : Env) (mem₀ : Memory)
    (ctx : Word) (init : Nat → Fin 4 → UInt32) (dstP srcP : Word)
    (ρ : Env) (mem : Memory) (st : SymScalarMulti) : Prop where
  wf : DagWF st.dag
  dstMemSize : st.dstMem.size = L.dstRows.size
  srcNodesSize : st.srcNodes.size = L.srcCount
  dstRmSize : st.dstReadMask.size = L.dstRows.size
  dstWmSize : st.dstWriteMask.size = L.dstRows.size
  srcRmSize : st.srcReadMask.size = L.srcCount
  perms : mem.readable = mem₀.readable ∧ mem.writable = mem₀.writable
  dstPres : evalPrefix ρ ctx L.dst = some dstP
  srcPres : L.srcCount ≠ 0 → evalPrefix ρ ctx L.src = some srcP
  outside : ∀ p : Word,
    (∀ r < L.dstRows.size, ∀ b < 16,
      p ≠ dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) →
    mem.bytes p = mem₀.bytes p
  unwritten : st.seenDstWrite = false → mem = mem₀
  dstRows : ∀ r < L.dstRows.size, ∀ l : Fin 4,
    let id := (st.dstMem[r]!).get l
    id < st.dag.size ∧
    (mem.read .w32 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (4 * l.val))).toUInt32 =
      (LaneDag.eval st.dag init).getD id 0
  srcNodesOk : ∀ k < L.srcCount,
    let id := st.srcNodes[k]!
    id < st.dag.size ∧
    (mem₀.read .w32 (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (4 * k))).toUInt32 =
      (LaneDag.eval st.dag init).getD id 0
  regs : ∀ v id, st.regs.get? v = some id →
    id < st.dag.size ∧ ∃ w, ρ[v]? = some w ∧ w.toUInt32 = (LaneDag.eval st.dag init).getD id 0
  dstRmOk : ∀ r < L.dstRows.size, ∀ l : Fin 4,
    (st.dstReadMask[r]!).get l = true →
    Memory.rangeAllowed mem₀.readable
      (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (4 * l.val)) 4 = true
  dstWmOk : ∀ r < L.dstRows.size, ∀ l : Fin 4,
    (st.dstWriteMask[r]!).get l = true →
    Memory.rangeAllowed mem₀.writable
      (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (4 * l.val)) 4 = true
  srcRmOk : ∀ k < L.srcCount,
    st.srcReadMask[k]! = true →
    Memory.rangeAllowed mem₀.readable
      (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (4 * k)) 4 = true
  envDead : ∀ u, u ∉ dead → ρ[u]? = ρ₀[u]?

private theorem mem_read32_of_read_ok {mem : Memory} {addr v : Word}
    (h : mem.read? .w32 addr = .ok v) :
    Memory.rangeAllowed mem.readable addr 4 = true ∧ v = mem.read .w32 addr := by
  unfold Memory.read? at h
  split at h
  · rename_i hr; cases h; exact ⟨hr, rfl⟩
  · cases h

private theorem mem_write32_of_write_ok {mem mem' : Memory} {addr v : Word}
    (h : mem.write? .w32 addr v = .ok mem') :
    Memory.rangeAllowed mem.writable addr 4 = true ∧ mem' = mem.write .w32 addr v := by
  unfold Memory.write? at h
  split at h
  · rename_i hw; cases h; exact ⟨hw, rfl⟩
  · cases h

private theorem symReadMem32_sound {L : MultiLayout} {dead : List VReg} {ρ₀ : Env} {mem₀ : Memory}
    {ctx : Word} {init : Nat → Fin 4 → UInt32} {dstP srcP : Word}
    {ρ : Env} {mem : Memory} {st st1 : SymScalarMulti}
    {am : Amode VReg} {addr v : Word} {nid : Nat}
    (hok : L.ok = true)
    (hDisj : st1.srcReadAfterDstWrite = true → DstSrcDisjoint L dstP srcP)
    (hinv : ScalarInvMulti L dead ρ₀ mem₀ ctx init dstP srcP ρ mem st)
    (hsr : symReadMem32 L st am = some (nid, st1))
    (ha : evalAmode ρ ctx am = some addr)
    (hr : mem.read? .w32 addr = .ok v) :
    nid < st1.dag.size ∧ v.toUInt32 = (LaneDag.eval st1.dag init).getD nid 0 ∧
    st1.dag = st.dag ∧ st1.regs = st.regs ∧
    ScalarInvMulti L dead ρ₀ mem₀ ctx init dstP srcP ρ mem st1 := by
  obtain ⟨hPerm, rfl⟩ := mem_read32_of_read_ok hr
  unfold symReadMem32 at hsr
  cases hdl : L.lookupDstLane am with
  | some rl =>
      rcases rl with ⟨r, l⟩
      simp only [hdl, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsr
      obtain ⟨id', hgm, hEq⟩ := hsr
      obtain ⟨h1, rfl⟩ := Prod.mk.inj hEq; subst h1
      obtain ⟨hb, hi, hrLt, hdisp⟩ := lookupDstLane_spec hdl
      have hgmEq : id' = (st.dstMem[r]!).get l := by
        unfold getRowMem? at hgm
        have hlt : r < st.dstMem.size := hinv.dstMemSize ▸ hrLt
        simp only [Array.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at hgm
        simpa [Array.getElem!_eq_getD, Array.getD, hlt] using hgm.symm
      have hltL := l.isLt
      have haddr : addr = dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (4 * l.val) := by
        obtain ⟨pAddr, hp, rfl⟩ := evalPrefix_of_amode ha
        have hpEq : pAddr = dstP := by
          have : evalPrefix ρ ctx L.dst = some pAddr := by rw [← addrPrefix_eq hb hi]; exact hp
          rw [hinv.dstPres] at this; exact Option.some.inj this.symm
        subst hpEq
        rw [signExtend32_add_nat (k := 4 * l.val) (by omega) hdisp, UInt64.add_assoc]
      obtain ⟨hid, hval⟩ := hinv.dstRows r hrLt l
      rw [← hgmEq] at hid hval
      have hrmSz := hinv.dstRmSize
      refine ⟨hid, by rw [haddr]; exact hval, rfl, rfl, ?_⟩
      exact {
        wf := hinv.wf
        dstMemSize := hinv.dstMemSize
        srcNodesSize := hinv.srcNodesSize
        dstRmSize := by simp [markMask, Array.getElem?_eq_getElem (by omega : r < st.dstReadMask.size), hrmSz]
        dstWmSize := hinv.dstWmSize
        srcRmSize := hinv.srcRmSize
        perms := hinv.perms
        dstPres := hinv.dstPres
        srcPres := hinv.srcPres
        outside := hinv.outside
        unwritten := hinv.unwritten
        dstRows := hinv.dstRows
        srcNodesOk := hinv.srcNodesOk
        regs := hinv.regs
        dstRmOk := fun r' hr' l' hm' => by
          by_cases hrr : r' = r
          · subst hrr
            have hget : (markMask st.dstReadMask r' l)[r']! = (st.dstReadMask[r']!).set l true := by
              simp [markMask, hrmSz, hr']
            rw [hget, row4_get_set] at hm'
            by_cases hl : l' = l
            · subst hl; rw [← haddr, ← hinv.perms.1]; exact hPerm
            · simp only [hl, ↓reduceIte] at hm'; exact hinv.dstRmOk r' hr' l' hm'
          · have hlt1 : r < st.dstReadMask.size := by omega
            have hlt2 : r' < st.dstReadMask.size := by omega
            have hget : (markMask st.dstReadMask r l)[r']! = st.dstReadMask[r']! := by
              simp [markMask, Array.getElem?_eq_getElem hlt1, hlt2, Array.set!_eq_setIfInBounds,
                Array.getElem_setIfInBounds_ne (h := Ne.symm hrr)]
            rw [hget] at hm'; exact hinv.dstRmOk r' hr' l' hm'
        dstWmOk := hinv.dstWmOk
        srcRmOk := hinv.srcRmOk
        envDead := hinv.envDead
      }
  | none =>
      simp only [hdl] at hsr
      cases hsl : L.lookupSrcWord am with
      | none => simp [hsl] at hsr
      | some k =>
          simp only [hsl, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsr
          obtain ⟨id', hsn, hEq⟩ := hsr
          obtain ⟨h1, rfl⟩ := Prod.mk.inj hEq; subst h1
          obtain ⟨hsrcPos, hb, hi, hkLt, hdisp⟩ := lookupSrcWord_spec hsl
          have hsnEq : id' = st.srcNodes[k]! := by
            have hlt : k < st.srcNodes.size := hinv.srcNodesSize ▸ hkLt
            simp only [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hsn
            simpa [Array.getElem!_eq_getD, Array.getD, hlt] using hsn.symm
          obtain ⟨_, _, _, hsrcCase⟩ := MultiLayout.ok_props hok
          rcases hsrcCase with h0 | ⟨_, h32, _, _⟩
          · exact absurd h0 hsrcPos
          have haddr : addr = srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (4 * k) := by
            obtain ⟨pAddr, hp, rfl⟩ := evalPrefix_of_amode ha
            have hpEq : pAddr = srcP := by
              have : evalPrefix ρ ctx L.src = some pAddr := by rw [← addrPrefix_eq hb hi]; exact hp
              rw [hinv.srcPres hsrcPos] at this; exact Option.some.inj this.symm
            subst hpEq
            rw [signExtend32_add_nat_gen (k := 4 * k) (by omega) hdisp, UInt64.add_assoc]
          obtain ⟨hid, hval0⟩ := hinv.srcNodesOk k hkLt
          rw [← hsnEq] at hid hval0
          have hmemEq : (mem.read .w32 addr).toUInt32 = (mem₀.read .w32 addr).toUInt32 := by
            cases hseen : st.seenDstWrite with
            | false => rw [hinv.unwritten hseen]
            | true =>
                have hdsj := hDisj (by simp [hseen])
                congr 1
                apply readLittle_congr
                intro j hj
                apply hinv.outside
                intro r hr b hb
                rw [haddr, UInt64.add_assoc, ← UInt64.ofNat_add]
                exact (hdsj r hr b hb k hkLt j hj).symm
          have hsrSz := hinv.srcRmSize
          refine ⟨hid, by rw [hmemEq, haddr]; exact hval0, rfl, rfl, ?_⟩
          exact {
            wf := hinv.wf
            dstMemSize := hinv.dstMemSize
            srcNodesSize := hinv.srcNodesSize
            dstRmSize := hinv.dstRmSize
            dstWmSize := hinv.dstWmSize
            srcRmSize := by simp [hsrSz]
            perms := hinv.perms
            dstPres := hinv.dstPres
            srcPres := hinv.srcPres
            outside := hinv.outside
            unwritten := hinv.unwritten
            dstRows := hinv.dstRows
            srcNodesOk := hinv.srcNodesOk
            regs := hinv.regs
            dstRmOk := hinv.dstRmOk
            dstWmOk := hinv.dstWmOk
            srcRmOk := fun k' hk' hm' => by
              by_cases hkk : k' = k
              · subst hkk; rw [← haddr, ← hinv.perms.1]; exact hPerm
              · have hlt : k' < st.srcReadMask.size := hsrSz ▸ hk'
                have hget : (st.srcReadMask.set! k true)[k']! = st.srcReadMask[k']! := by
                  simp [hlt, Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_ne (h := Ne.symm hkk)]
                rw [hget] at hm'; exact hinv.srcRmOk k' hk' hm'
            envDead := hinv.envDead
          }

theorem symStepScalarMulti_sound {L : MultiLayout} {dead : List VReg} {ρ₀ : Env} {mem₀ : Memory}
    {ctx : Word} {init : Nat → Fin 4 → UInt32} {dstP srcP : Word}
    (hok : L.ok = true)
    {i : Inst VReg}
    (hdstSafe : ∀ r ∈ L.dst.uses, r ∉ i.defs)
    (hsrcSafe : L.srcCount ≠ 0 → ∀ r ∈ L.src.uses, r ∉ i.defs)
    (hdIn : ∀ d ∈ i.defs, d ∈ dead)
    {ρ ρ' : Env} {mem mem' : Memory} {st st' : SymScalarMulti}
    (hDisj : st'.srcReadAfterDstWrite = true → DstSrcDisjoint L dstP srcP)
    (hinv : ScalarInvMulti L dead ρ₀ mem₀ ctx init dstP srcP ρ mem st)
    (hsym : symStepScalarMulti L st i = some st')
    (hex : Inst.exec ρ mem ctx i = some (ρ', mem')) :
    ScalarInvMulti L dead ρ₀ mem₀ ctx init dstP srcP ρ' mem' st' ∧
      DagExtends st.dag st'.dag := by
  have mkRegStep : ∀ {dst : VReg} {nid : Nat} {dag' : LaneDag} {w : Word} {stBase : SymScalarMulti},
      dst ∈ i.defs →
      ScalarInvMulti L dead ρ₀ mem₀ ctx init dstP srcP ρ mem stBase →
      stBase.dag = st.dag →
      nid < dag'.size → DagWF dag' → DagExtends stBase.dag dag' →
      w.toUInt32 = (LaneDag.eval dag' init).getD nid 0 →
      ρ' = ρ.insert dst w → mem' = mem →
      st' = { stBase with dag := dag', regs := stBase.regs.set dst nid } →
      ScalarInvMulti L dead ρ₀ mem₀ ctx init dstP srcP ρ' mem' st' ∧
        DagExtends st.dag st'.dag := by
    intro dst nid dag' w stBase hdst hinvB hdagEq hid hwf' hext hw hρ' hm' hst'
    subst hρ' hm' hst'
    refine ⟨?_, hdagEq ▸ hext⟩
    exact {
      wf := hwf'
      dstMemSize := hinvB.dstMemSize
      srcNodesSize := hinvB.srcNodesSize
      dstRmSize := hinvB.dstRmSize
      dstWmSize := hinvB.dstWmSize
      srcRmSize := hinvB.srcRmSize
      perms := hinvB.perms
      dstPres := by rw [evalPrefix_insert_ne (fun h => hdstSafe dst h hdst)]; exact hinvB.dstPres
      srcPres := fun hs => by rw [evalPrefix_insert_ne (fun h => hsrcSafe hs dst h hdst)]; exact hinvB.srcPres hs
      outside := hinvB.outside
      unwritten := hinvB.unwritten
      dstRows := fun r hr l => by
        obtain ⟨hlt, hev⟩ := hinvB.dstRows r hr l
        exact ⟨Nat.lt_of_lt_of_le hlt hext.1, by rw [eval_getD_extends hext init hlt]; exact hev⟩
      srcNodesOk := fun k hk => by
        obtain ⟨hlt, hev⟩ := hinvB.srcNodesOk k hk
        exact ⟨Nat.lt_of_lt_of_le hlt hext.1, by rw [eval_getD_extends hext init hlt]; exact hev⟩
      regs := fun v id' hv => by
        rw [symRegs_get_set] at hv
        by_cases hveq : dst = v
        · subst hveq; simp only [↓reduceIte, Option.some.injEq] at hv; subst hv
          exact ⟨hid, w, by simp, hw⟩
        · simp only [hveq, ↓reduceIte] at hv
          obtain ⟨hlt, w0, hw0, hw0v⟩ := hinvB.regs v id' hv
          exact ⟨Nat.lt_of_lt_of_le hlt hext.1, w0, by rw [env_insert_ne hveq]; exact hw0,
            by rw [eval_getD_extends hext init hlt]; exact hw0v⟩
      dstRmOk := hinvB.dstRmOk
      dstWmOk := hinvB.dstWmOk
      srcRmOk := hinvB.srcRmOk
      envDead := envDead_insert hinvB.envDead (hdIn dst hdst)
    }
  have mkStoreStep : ∀ {am : Amode VReg} {r : Nat} {l : Fin 4} {nid : Nat} {dag' : LaneDag}
      {addr v : Word},
      L.lookupDstLane am = some (r, l) →
      evalAmode ρ ctx am = some addr →
      mem.write? .w32 addr v = .ok mem' →
      nid < dag'.size → DagWF dag' → DagExtends st.dag dag' →
      v.toUInt32 = (LaneDag.eval dag' init).getD nid 0 →
      st' = { st with dag := dag', dstMem := setRowMem st.dstMem r l nid,
                      dstWriteMask := markMask st.dstWriteMask r l, seenDstWrite := true } →
      ScalarInvMulti L dead ρ₀ mem₀ ctx init dstP srcP ρ mem' st' ∧
        DagExtends st.dag st'.dag := by
    intro am r l nid dag' addr v hdl ha hw hid hwf' hext hv hst'
    subst hst'
    obtain ⟨hPerm, rfl⟩ := mem_write32_of_write_ok hw
    obtain ⟨hb, hi, hrLt, hdisp⟩ := lookupDstLane_spec hdl
    obtain ⟨hro, _, _, _⟩ := MultiLayout.ok_props hok
    have hltL := l.isLt
    have haddr : addr = dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (4 * l.val) := by
      obtain ⟨pAddr, hp, rfl⟩ := evalPrefix_of_amode ha
      have hpEq : pAddr = dstP := by
        have : evalPrefix ρ ctx L.dst = some pAddr := by rw [← addrPrefix_eq hb hi]; exact hp
        rw [hinv.dstPres] at this; exact Option.some.inj this.symm
      subst hpEq
      rw [signExtend32_add_nat (k := 4 * l.val) (by omega) hdisp, UInt64.add_assoc]
    have hdmSz := hinv.dstMemSize
    have hwmSz := hinv.dstWmSize
    refine ⟨?_, hext⟩
    exact {
      wf := hwf'
      dstMemSize := by simp [setRowMem, Array.getElem?_eq_getElem (by omega : r < st.dstMem.size), hdmSz]
      srcNodesSize := hinv.srcNodesSize
      dstRmSize := hinv.dstRmSize
      dstWmSize := by simp [markMask, Array.getElem?_eq_getElem (by omega : r < st.dstWriteMask.size), hwmSz]
      srcRmSize := hinv.srcRmSize
      perms := by
        have hp := writeLittle_perms mem addr v 4
        exact ⟨hp.1.trans hinv.perms.1, hp.2.trans hinv.perms.2⟩
      dstPres := hinv.dstPres
      srcPres := hinv.srcPres
      outside := fun p hout => by
        rw [Memory.write, Width.bytes, writeLittle_bytes_other]
        · exact hinv.outside p hout
        · intro j hj
          rw [haddr, UInt64.add_assoc, ← UInt64.ofNat_add]
          exact hout r hrLt (4 * l.val + j) (by omega)
      unwritten := fun h => by cases h
      dstRows := fun r' hr' l' => by
        have hltL' := l'.isLt
        by_cases hrr : r' = r
        · subst hrr
          have hget : (setRowMem st.dstMem r' l nid)[r']! = (st.dstMem[r']!).set l nid := by
            simp [setRowMem, hdmSz, hr']
          rw [hget, row4_get_set]
          by_cases hl : l' = l
          · subst hl; simp only [↓reduceIte]
            exact ⟨hid, by rw [← haddr, read32_write32_self, hv]⟩
          · simp only [hl, ↓reduceIte]
            obtain ⟨hltId, hvalOld⟩ := hinv.dstRows r' hr' l'
            refine ⟨Nat.lt_of_lt_of_le hltId hext.1, ?_⟩
            rw [haddr, read32_write32_disjoint]
            · rw [eval_getD_extends hext init hltId]; exact hvalOld
            · intro j1 hj1 j2 hj2 heq
              have hne : l'.val ≠ l.val := fun h => hl (Fin.ext h)
              have ha1 : dstP + X86.signExtend32 (L.dstRows[r']!).toUInt32 + UInt64.ofNat (4 * l'.val) + UInt64.ofNat j2 =
                  dstP + X86.signExtend32 (L.dstRows[r']!).toUInt32 + UInt64.ofNat (4 * l'.val + j2) := by
                rw [UInt64.add_assoc, ← UInt64.ofNat_add]
              have ha2 : dstP + X86.signExtend32 (L.dstRows[r']!).toUInt32 + UInt64.ofNat (4 * l.val) + UInt64.ofNat j1 =
                  dstP + X86.signExtend32 (L.dstRows[r']!).toUInt32 + UInt64.ofNat (4 * l.val + j1) := by
                rw [UInt64.add_assoc, ← UInt64.ofNat_add]
              rw [ha1, ha2] at heq
              have hto := congrArg UInt64.toNat heq
              simp only [UInt64.toNat_add, UInt64.toNat_ofNat'] at hto
              have hltB := u64_lt (dstP + X86.signExtend32 (L.dstRows[r']!).toUInt32)
              omega
        · have hget : (setRowMem st.dstMem r l nid)[r']! = st.dstMem[r']! := by
            have hlt1 : r < st.dstMem.size := by omega
            have hlt2 : r' < st.dstMem.size := by omega
            simp [setRowMem, Array.getElem?_eq_getElem hlt1, hlt2, Array.set!_eq_setIfInBounds,
              Array.getElem_setIfInBounds_ne (h := Ne.symm hrr)]
          rw [hget]
          obtain ⟨hltId, hvalOld⟩ := hinv.dstRows r' hr' l'
          refine ⟨Nat.lt_of_lt_of_le hltId hext.1, ?_⟩
          rw [haddr, read32_write32_disjoint]
          · rw [eval_getD_extends hext init hltId]; exact hvalOld
          · intro j1 hj1 j2 hj2
            have ha1 : dstP + X86.signExtend32 (L.dstRows[r']!).toUInt32 + UInt64.ofNat (4 * l'.val) + UInt64.ofNat j2 =
                dstP + X86.signExtend32 (L.dstRows[r']!).toUInt32 + UInt64.ofNat (4 * l'.val + j2) := by
              rw [UInt64.add_assoc, ← UInt64.ofNat_add]
            have ha2 : dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (4 * l.val) + UInt64.ofNat j1 =
                dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (4 * l.val + j1) := by
              rw [UInt64.add_assoc, ← UInt64.ofNat_add]
            rw [ha1, ha2]
            exact rowOffsOk_disjoint hro dstP hr' hrLt hrr (by omega) (by omega)
      srcNodesOk := fun k hk => by
        obtain ⟨hlt, hev⟩ := hinv.srcNodesOk k hk
        exact ⟨Nat.lt_of_lt_of_le hlt hext.1, by rw [eval_getD_extends hext init hlt]; exact hev⟩
      regs := fun v id' hv' => by
        obtain ⟨hlt, w0, hw0, hw0v⟩ := hinv.regs v id' hv'
        exact ⟨Nat.lt_of_lt_of_le hlt hext.1, w0, hw0, by rw [eval_getD_extends hext init hlt]; exact hw0v⟩
      dstRmOk := hinv.dstRmOk
      dstWmOk := fun r' hr' l' hm' => by
        by_cases hrr : r' = r
        · subst hrr
          have hget : (markMask st.dstWriteMask r' l)[r']! = (st.dstWriteMask[r']!).set l true := by
            simp [markMask, hwmSz, hr']
          rw [hget, row4_get_set] at hm'
          by_cases hl : l' = l
          · subst hl; rw [← haddr, ← hinv.perms.2]; exact hPerm
          · simp only [hl, ↓reduceIte] at hm'; exact hinv.dstWmOk r' hr' l' hm'
        · have hget : (markMask st.dstWriteMask r l)[r']! = st.dstWriteMask[r']! := by
            have hlt1 : r < st.dstWriteMask.size := by omega
            have hlt2 : r' < st.dstWriteMask.size := by omega
            simp [markMask, Array.getElem?_eq_getElem hlt1, hlt2, Array.set!_eq_setIfInBounds,
              Array.getElem_setIfInBounds_ne (h := Ne.symm hrr)]
          rw [hget] at hm'; exact hinv.dstWmOk r' hr' l' hm'
      srcRmOk := hinv.srcRmOk
      envDead := hinv.envDead
    }
  cases i with
  | zero dst =>
      simp only [symStepScalarMulti, Option.some.injEq] at hsym
      rw [exec_zero] at hex; cases hex
      obtain ⟨hid, hwf', hext, hev⟩ := mkConst_spec hinv.wf 0 init
      exact mkRegStep (by simp [Inst.defs]) hinv rfl hid hwf' hext (by simp [hev]) rfl rfl hsym.symm
  | move dst src =>
      simp only [symStepScalarMulti, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
      obtain ⟨nid, hget, rfl⟩ := hsym
      obtain ⟨hid, w, hw, hwu⟩ := hinv.regs src nid hget
      rw [exec_move hw] at hex; cases hex
      exact mkRegStep (by simp [Inst.defs]) hinv rfl hid hinv.wf (DagExtends.refl _) hwu rfl rfl rfl
  | op o defs args =>
      cases defs with
      | nil =>
          cases args with
          | cons a1 rest =>
              cases rest with
              | cons a2 rest2 =>
                  cases rest2 with
                  | nil =>
                      cases a1 with
                      | m am =>
                          cases a2 with
                          | r src =>
                              simp only [symStepScalarMulti] at hsym; split at hsym
                              · rename_i ho; simp only [beq_iff_eq] at ho; subst ho
                                simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                obtain ⟨⟨r, l⟩, hdl, nid, hget, rfl⟩ := hsym
                                obtain ⟨addr, vy, ha, hy, hw, rfl⟩ := exec_mov32MR_store_inv hex
                                obtain ⟨hid, w, hwy, hwu⟩ := hinv.regs src nid hget
                                rw [hy] at hwy; cases hwy
                                exact mkStoreStep hdl ha hw hid hinv.wf (DagExtends.refl _) hwu rfl
                              · cases hsym
                          | i c =>
                              simp only [symStepScalarMulti] at hsym; split at hsym
                              · rename_i ho; simp only [beq_iff_eq] at ho; subst ho
                                simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                obtain ⟨⟨r, l⟩, hdl, hst⟩ := hsym
                                obtain ⟨addr, ha, hw, rfl⟩ := exec_mov32MI_store_inv hex
                                obtain ⟨hid, hwf', hext, hev⟩ := mkConst_spec hinv.wf c.toUInt32 init
                                exact mkStoreStep hdl ha hw hid hwf' hext hev.symm hst.symm
                              · cases hsym
                          | m _ => simp [symStepScalarMulti] at hsym
                      | _ => simp [symStepScalarMulti] at hsym
                  | cons _ _ => simp [symStepScalarMulti] at hsym
              | nil => simp [symStepScalarMulti] at hsym
          | nil => simp [symStepScalarMulti] at hsym
      | cons dst drest =>
          cases drest with
          | cons _ _ => simp [symStepScalarMulti] at hsym
          | nil =>
              cases args with
              | nil => simp [symStepScalarMulti] at hsym
              | cons a1 rest =>
                  cases rest with
                  | nil =>
                      cases a1 with
                      | r src =>
                          simp only [symStepScalarMulti] at hsym; split at hsym
                          · rename_i ho
                            simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                            obtain ⟨nid, hget, rfl⟩ := hsym
                            obtain ⟨hid, w, hw, hwu⟩ := hinv.regs src nid hget
                            simp only [Bool.or_eq_true, beq_iff_eq] at ho
                            rcases ho with rfl | rfl
                            · have hrun := exec_mov32R (x := dst) (mem := mem) (ctx := ctx) hw
                              rw [hrun] at hex; cases hex
                              exact mkRegStep (by simp [Inst.defs]) hinv rfl hid hinv.wf (DagExtends.refl _)
                                (by rw [truncate_w32_toUInt32, hwu]) rfl rfl rfl
                            · have hrun : Inst.exec ρ mem ctx (.op { mn := .mov, w := .w32, form := .MR, src := .w32 } [dst] [.r src]) =
                                  some (ρ.insert dst (Width.w32.truncate w), mem) := by
                                obtain ⟨rx, ry, core, hmem, hry, hr⟩ := out_in_reg (o := { mn := .mov, w := .w32, form := .MR, src := .w32 })
                                  (ctx := ctx) (x := dst) (y := src) (s₁ := X86.Table.rmSlot .w32 .write)
                                  (s₂ := X86.Table.regSlot .w32 .read) rfl hw
                                rw [hr]; row_simp [hmem, hry]
                              rw [hrun] at hex; cases hex
                              exact mkRegStep (by simp [Inst.defs]) hinv rfl hid hinv.wf (DagExtends.refl _)
                                (by rw [truncate_w32_toUInt32, hwu]) rfl rfl rfl
                          · cases hsym
                      | i c =>
                          simp only [symStepScalarMulti] at hsym; split at hsym
                          · rename_i ho
                            simp only [Option.some.injEq] at hsym
                            obtain ⟨hid, hwf', hext, hev⟩ := mkConst_spec hinv.wf c.toUInt32 init
                            simp only [Bool.or_eq_true, beq_iff_eq] at ho
                            have hrun : Inst.exec ρ mem ctx (.op o [dst] [.i c]) =
                                some (ρ.insert dst (Width.w32.truncate c), mem) := by
                              rcases ho with rfl | rfl
                              · exact exec_movImm (w := .w32) (form := .OI) (.inl ⟨rfl, rfl⟩) dst c
                              · have hbMI : bindRow { mn := .mov, w := .w32, form := .MI, src := .w32 } [dst] [.i c] =
                                    some [.output (X86.Table.rmSlot .w32 .write) dst,
                                          .input (X86.Table.immSlot .imm32 .w32) (.i c)] := rfl
                                obtain ⟨bR, margs, core, hmap, hass, hsl, hmem, hctx, htk, htkm, huse, hout, hr⟩ :=
                                  op_run (o := { mn := .mov, w := .w32, form := .MI, src := .w32 }) (defs := [dst]) (args := [.i c])
                                    (ρ := ρ) (mem := mem) (ctx := ctx) hbMI
                                    (by simp [Bound.need, Bound.fixed?, scratch, XArg.regs])
                                    (by simp [Bound.uses, XArg.regs]) List.nodup_nil (by simp [Bound.fixed?])
                                simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, Bound.map_fst_eq_output, Bound.map_fst_eq_input_i] at hmap
                                obtain ⟨_, _, rfl, ⟨rx, rfl⟩, _, _, rfl, rfl, rfl⟩ := hmap
                                simp [slotArgs, Bound.isSlot, Bound.map, Bound.machine, XArg.map, List.filter_cons, List.mapM_cons] at hsl
                                subst hsl
                                rw [hr]; row_simp [hmem, X86.Table.moveImm, X86.Table.fullImm, X86.Table.ImmKind.argKind]
                            rw [hrun] at hex; cases hex
                            exact mkRegStep (by simp [Inst.defs]) hinv rfl hid hwf' hext
                              (by rw [truncate_w32_toUInt32, hev]) rfl rfl hsym.symm
                          · cases hsym
                      | m am =>
                          simp only [symStepScalarMulti] at hsym; split at hsym
                          · rename_i ho; simp only [beq_iff_eq] at ho; subst ho
                            simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                            obtain ⟨⟨nid, st1⟩, hsr, rfl⟩ := hsym
                            obtain ⟨addr, v, ha, hr, rfl, rfl⟩ := exec_mov32RM_load_inv hex
                            have hDisj1 : st1.srcReadAfterDstWrite = true → DstSrcDisjoint L dstP srcP := hDisj
                            obtain ⟨hid, hv, hdag1, _, hinv1⟩ :=
                              symReadMem32_sound hok hDisj1 hinv hsr ha hr
                            exact mkRegStep (by simp [Inst.defs]) hinv1 hdag1 hid hinv1.wf
                              (DagExtends.refl _) (by rw [truncate_w32_toUInt32, hv]) rfl rfl rfl
                          · cases hsym
                  | cons a2 rest2 =>
                      cases rest2 with
                      | cons _ _ => simp [symStepScalarMulti] at hsym
                      | nil =>
                          cases a1 with
                          | r a =>
                              cases a2 with
                              | r b =>
                                  simp only [symStepScalarMulti] at hsym; split at hsym
                                  · rename_i ho
                                    simp only [Bool.and_eq_true, beq_iff_eq] at ho
                                    rcases o with ⟨mn, w, form, src⟩
                                    simp only at ho; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ho
                                    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                    obtain ⟨bop, hbop, ia, hia, ib, hib, hst⟩ := hsym
                                    have hmn : mn = (toAluOp bop).mnemonic := ofMnemonic_eq hbop
                                    subst hmn
                                    obtain ⟨hiaLt, wa, hwa, hwau⟩ := hinv.regs a ia hia
                                    obtain ⟨hibLt, wb, hwb, hwbu⟩ := hinv.regs b ib hib
                                    have hrun := exec_aluR (toAluOp bop) (w := .w32) (.inl rfl) (x := dst)
                                      hwa hwb (mem := mem) (ctx := ctx)
                                    rw [hrun] at hex; cases hex
                                    obtain ⟨hid, hwf', hext, hev⟩ := mkBin_spec hinv.wf bop hiaLt hibLt init
                                    exact mkRegStep (by simp [Inst.defs]) hinv rfl hid hwf' hext
                                      (by rw [aluOp_w32_toUInt32, hwau, hwbu, hev]) rfl rfl hst.symm
                                  · cases hsym
                              | m am =>
                                  simp only [symStepScalarMulti] at hsym; split at hsym
                                  · rename_i ho
                                    simp only [Bool.and_eq_true, beq_iff_eq] at ho
                                    rcases o with ⟨mn, w, form, src⟩
                                    simp only at ho; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ho
                                    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                    obtain ⟨bop, hbop, ia, hia, ⟨ib, st1⟩, hsr, hst⟩ := hsym
                                    obtain ⟨addr, va, vm, hva, ha, hr, res, hres, rfl, rfl⟩ :=
                                      exec_alu32RM_inv hbop hex
                                    obtain ⟨hiaLt, wa, hwa, hwau⟩ := hinv.regs a ia hia
                                    rw [hva] at hwa; cases hwa
                                    have hDisj1 : st1.srcReadAfterDstWrite = true → DstSrcDisjoint L dstP srcP := by
                                      intro h; apply hDisj; rw [← hst]; exact h
                                    obtain ⟨hibLt, hvm, hdag1, _, hinv1⟩ :=
                                      symReadMem32_sound hok hDisj1 hinv hsr ha hr
                                    have hiaLt1 : ia < st1.dag.size := hdag1 ▸ hiaLt
                                    obtain ⟨hid, hwf', hext, hev⟩ := mkBin_spec hinv1.wf bop hiaLt1 hibLt init
                                    exact mkRegStep (by simp [Inst.defs]) hinv1 hdag1 hid hwf' hext
                                      (by rw [hres, hwau, hvm, ← hdag1, hev]) rfl rfl hst.symm
                                  · cases hsym
                              | i c =>
                                  simp only [symStepScalarMulti] at hsym; split at hsym
                                  · rename_i ho
                                    simp only [Bool.and_eq_true, beq_iff_eq] at ho
                                    rcases o with ⟨mn, w, form, src⟩
                                    simp only at ho; obtain ⟨rfl, rfl⟩ := ho
                                    split at hsym
                                    · rename_i hform
                                      simp only [Bool.or_eq_true, beq_iff_eq] at hform
                                      cases hbop : U32BinOp.ofMnemonic? mn with
                                      | some bop =>
                                          simp only [hbop, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                          obtain ⟨ia, hia, hst⟩ := hsym
                                          have hmn : mn = (toAluOp bop).mnemonic := ofMnemonic_eq hbop
                                          subst hmn
                                          obtain ⟨hiaLt, wa, hwa, hwau⟩ := hinv.regs a ia hia
                                          have hrun := exec_aluI (toAluOp bop) (w := .w32) (.inl rfl) (form := form) hform (x := dst) c (mem := mem) (ctx := ctx) hwa
                                          rw [hrun] at hex; cases hex
                                          obtain ⟨hic, hwf1, hext1, hevc⟩ := mkConst_spec hinv.wf c.toUInt32 init
                                          obtain ⟨hid, hwf2, hext2, hev2⟩ :=
                                            mkBin_spec hwf1 bop (Nat.lt_of_lt_of_le hiaLt hext1.1) hic init
                                          have hresEq : (Width.w32.truncate ((toAluOp bop).eval wa c)).toUInt32 =
                                              (LaneDag.eval ((st.dag.mkConst c.toUInt32).2.mkBin bop ia (st.dag.mkConst c.toUInt32).1).2 init).getD
                                                ((st.dag.mkConst c.toUInt32).2.mkBin bop ia (st.dag.mkConst c.toUInt32).1).1 0 := by
                                            rw [aluOp_w32_toUInt32, hwau, hev2, eval_getD_extends hext1 init hiaLt, hevc]
                                          exact mkRegStep (by simp [Inst.defs]) hinv rfl hid hwf2
                                            (hext1.trans hext2) hresEq rfl rfl hst.symm
                                      | none =>
                                          simp only [hbop] at hsym; split at hsym
                                          · rename_i hmi; simp only [beq_iff_eq] at hmi; subst hmi
                                            split at hsym
                                            · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                              obtain ⟨ia, hia, hst⟩ := hsym
                                              obtain ⟨hiaLt, wa, hwa, hwau⟩ := hinv.regs a ia hia
                                              have hrun := exec_shiftI .shl .w32 (x := dst) c (mem := mem) (ctx := ctx) hwa
                                              change Inst.exec ρ mem ctx (.op { mn := .shl, w := .w32, form := .MI, src := .w32 } [dst] [.r a, .i c]) = _ at hrun
                                              rw [hrun] at hex; cases hex
                                              obtain ⟨hid, hwf', hext, hev⟩ := mkShl_spec hinv.wf hiaLt (c.toNat % 32) init
                                              have hmod : (c.toNat % 32) % 32 = c.toNat % 32 := Nat.mod_mod _ _
                                              exact mkRegStep (by simp [Inst.defs]) hinv rfl hid hwf' hext
                                                (by rw [hev, hmod, ← hwau]; exact shiftResult_shl_w32 wa c) rfl rfl hst.symm
                                            · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                              obtain ⟨ia, hia, hst⟩ := hsym
                                              obtain ⟨hiaLt, wa, hwa, hwau⟩ := hinv.regs a ia hia
                                              have hrun := exec_shiftI .shr .w32 (x := dst) c (mem := mem) (ctx := ctx) hwa
                                              change Inst.exec ρ mem ctx (.op { mn := .shr, w := .w32, form := .MI, src := .w32 } [dst] [.r a, .i c]) = _ at hrun
                                              rw [hrun] at hex; cases hex
                                              obtain ⟨hid, hwf', hext, hev⟩ := mkShr_spec hinv.wf hiaLt (c.toNat % 32) init
                                              have hmod : (c.toNat % 32) % 32 = c.toNat % 32 := Nat.mod_mod _ _
                                              exact mkRegStep (by simp [Inst.defs]) hinv rfl hid hwf' hext
                                                (by rw [hev, hmod, ← hwau]; exact shiftResult_shr_w32 wa c) rfl rfl hst.symm
                                            · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                              obtain ⟨ia, hia, hst⟩ := hsym
                                              obtain ⟨hiaLt, wa, hwa, hwau⟩ := hinv.regs a ia hia
                                              have hrun := exec_rotateI .ror .w32 (x := dst) c (mem := mem) (ctx := ctx) hwa
                                              change Inst.exec ρ mem ctx (.op { mn := .ror, w := .w32, form := .MI, src := .w32 } [dst] [.r a, .i c]) = _ at hrun
                                              rw [hrun] at hex; cases hex
                                              obtain ⟨hid, hwf', hext, hev⟩ := mkRor_spec hinv.wf hiaLt (c.toNat % 32) init
                                              have hmod : (c.toNat % 32) % 32 = c.toNat % 32 := Nat.mod_mod _ _
                                              exact mkRegStep (by simp [Inst.defs]) hinv rfl hid hwf' hext
                                                (by rw [hev, hmod, ← hwau]; exact rotateResult_ror_w32 wa c) rfl rfl hst.symm
                                            · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
                                              obtain ⟨ia, hia, hst⟩ := hsym
                                              obtain ⟨hiaLt, wa, hwa, hwau⟩ := hinv.regs a ia hia
                                              have hrun := exec_rotateI .rol .w32 (x := dst) c (mem := mem) (ctx := ctx) hwa
                                              change Inst.exec ρ mem ctx (.op { mn := .rol, w := .w32, form := .MI, src := .w32 } [dst] [.r a, .i c]) = _ at hrun
                                              rw [hrun] at hex; cases hex
                                              by_cases hs0 : c.toNat % 32 = 0
                                              · simp only [hs0, beq_self_eq_true, ↓reduceIte] at hst
                                                exact mkRegStep (by simp [Inst.defs]) hinv rfl hiaLt hinv.wf
                                                  (DagExtends.refl _)
                                                  (by rw [rotateResult_rol_w32, hs0]; simp [hwau]) rfl rfl hst.symm
                                              · have hne : (c.toNat % 32 == 0) = false := beq_false_of_ne hs0
                                                simp only [hne, Bool.false_eq_true, ↓reduceIte] at hst
                                                obtain ⟨hid, hwf', hext, hev⟩ := mkRor_spec hinv.wf hiaLt (32 - c.toNat % 32) init
                                                have hmod : (32 - c.toNat % 32) % 32 = 32 - c.toNat % 32 := by
                                                  have := Nat.mod_lt c.toNat (by decide : 0 < 32); omega
                                                exact mkRegStep (by simp [Inst.defs]) hinv rfl hid hwf' hext
                                                  (by rw [rotateResult_rol_w32]; simp [hs0, hwau, hev, hmod]) rfl rfl hst.symm
                                            · cases hsym
                                          · cases hsym
                                    · cases hsym
                                  · cases hsym
                          | _ => simp [symStepScalarMulti] at hsym
  | _ => simp [symStepScalarMulti] at hsym

private theorem symReadMem32_props {L : MultiLayout} {st st1 : SymScalarMulti}
    {am : Amode VReg} {nid : Nat} {ρ : Env} {ctx : Word} {addr : Word}
    (hsr : symReadMem32 L st am = some (nid, st1))
    (ha : evalAmode ρ ctx am = some addr) :
    (st.srcReadAfterDstWrite = true → st1.srcReadAfterDstWrite = true) ∧
    st1.dstWriteMask = st.dstWriteMask ∧
    (st1.dstReadMask ≠ st.dstReadMask → (evalPrefix ρ ctx L.dst).isSome) ∧
    (st1.srcReadMask ≠ st.srcReadMask → (evalPrefix ρ ctx L.src).isSome) := by
  obtain ⟨pAddr, hp, _⟩ := evalPrefix_of_amode ha
  unfold symReadMem32 at hsr
  cases hdl : L.lookupDstLane am with
  | some rl =>
      simp only [hdl, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsr
      obtain ⟨_, _, hEq⟩ := hsr; obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
      obtain ⟨hb, hi, _, _⟩ := lookupDstLane_spec hdl
      rw [addrPrefix_eq hb hi] at hp
      exact ⟨fun h => h, rfl, fun _ => by simp [hp], fun h => absurd rfl h⟩
  | none =>
      simp only [hdl] at hsr
      cases hsl : L.lookupSrcWord am with
      | none => simp [hsl] at hsr
      | some k =>
          simp only [hsl, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsr
          obtain ⟨_, _, hEq⟩ := hsr; obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
          obtain ⟨_, hb, hi, _, _⟩ := lookupSrcWord_spec hsl
          rw [addrPrefix_eq hb hi] at hp
          exact ⟨fun ht => by simp [ht], rfl, fun h => absurd rfl h, fun _ => by simp [hp]⟩

private theorem symStepScalarMulti_mono {L : MultiLayout} {st st' : SymScalarMulti} {i : Inst VReg}
    (h : symStepScalarMulti L st i = some st') :
    st.srcReadAfterDstWrite = true → st'.srcReadAfterDstWrite = true := by
  have hsr : ∀ am nid st1, symReadMem32 L st am = some (nid, st1) →
      st.srcReadAfterDstWrite = true → st1.srcReadAfterDstWrite = true := by
    intro am nid st1 hread ht
    unfold symReadMem32 at hread
    cases hdl : L.lookupDstLane am with
    | some _ =>
        simp only [hdl, bind, Option.bind_eq_some_iff, Option.some.injEq] at hread
        obtain ⟨_, _, hEq⟩ := hread; obtain ⟨_, rfl⟩ := Prod.mk.inj hEq; exact ht
    | none =>
        simp only [hdl] at hread
        cases hsl : L.lookupSrcWord am with
        | none => simp [hsl] at hread
        | some _ =>
            simp only [hsl, bind, Option.bind_eq_some_iff, Option.some.injEq] at hread
            obtain ⟨_, _, hEq⟩ := hread; obtain ⟨_, rfl⟩ := Prod.mk.inj hEq; simp [ht]
  cases i with
  | zero _ => simp only [symStepScalarMulti, Option.some.injEq] at h; subst h; exact id
  | move _ _ =>
      simp only [symStepScalarMulti, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, rfl⟩ := h; exact id
  | op o defs args =>
      cases defs with
      | nil =>
          cases args with
          | cons a1 rest =>
              cases rest with
              | cons a2 rest2 =>
                  cases rest2 with
                  | nil =>
                      cases a1 with
                      | m _ =>
                          cases a2 with
                          | r _ =>
                              simp only [symStepScalarMulti] at h; split at h
                              · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                                obtain ⟨_, _, _, _, rfl⟩ := h; exact id
                              · cases h
                          | i _ =>
                              simp only [symStepScalarMulti] at h; split at h
                              · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                                obtain ⟨_, _, hEq⟩ := h; subst hEq; exact id
                              · cases h
                          | m _ => simp [symStepScalarMulti] at h
                      | _ => simp [symStepScalarMulti] at h
                  | cons _ _ => simp [symStepScalarMulti] at h
              | nil => simp [symStepScalarMulti] at h
          | nil => simp [symStepScalarMulti] at h
      | cons dst drest =>
          cases drest with
          | cons _ _ => simp [symStepScalarMulti] at h
          | nil =>
              cases args with
              | nil => simp [symStepScalarMulti] at h
              | cons a1 rest =>
                  cases rest with
                  | nil =>
                      cases a1 with
                      | r _ =>
                          simp only [symStepScalarMulti] at h; split at h
                          · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                            obtain ⟨_, _, rfl⟩ := h; exact id
                          · cases h
                      | i _ =>
                          simp only [symStepScalarMulti] at h; split at h
                          · simp only [Option.some.injEq] at h; subst h; exact id
                          · cases h
                      | m am =>
                          simp only [symStepScalarMulti] at h; split at h
                          · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                            obtain ⟨⟨nid, st1⟩, hread, rfl⟩ := h; exact hsr am nid st1 hread
                          · cases h
                  | cons a2 rest2 =>
                      cases rest2 with
                      | cons _ _ => simp [symStepScalarMulti] at h
                      | nil =>
                          cases a1 with
                          | r _ =>
                              cases a2 with
                              | r _ =>
                                  simp only [symStepScalarMulti] at h; split at h
                                  · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                                    obtain ⟨_, _, _, _, _, _, hEq⟩ := h; subst hEq; exact id
                                  · cases h
                              | m am =>
                                  simp only [symStepScalarMulti] at h; split at h
                                  · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                                    obtain ⟨_, _, _, _, ⟨nid, st1⟩, hread, hEq⟩ := h; subst hEq
                                    exact hsr am nid st1 hread
                                  · cases h
                              | i _ =>
                                  simp only [symStepScalarMulti] at h; split at h
                                  · split at h
                                    · cases hbop : U32BinOp.ofMnemonic? o.mn with
                                      | some _ =>
                                          simp only [hbop, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                                          obtain ⟨_, _, hEq⟩ := h; subst hEq; exact id
                                      | none =>
                                          simp only [hbop] at h; split at h
                                          · split at h <;> try cases h
                                            all_goals
                                              simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                                              obtain ⟨_, _, hEq⟩ := h; subst hEq; exact id
                                          · cases h
                                    · cases h
                                  · cases h
                          | _ => simp [symStepScalarMulti] at h
  | _ => simp [symStepScalarMulti] at h

/-! ### Placer & `execBound` outside-def preservation -/

private theorem readBack_not_mem {core : X86.Core} :
    ∀ {reads : List (VReg × X86.GPR)} {ρ : Env} {u : VReg},
      u ∉ reads.map Prod.fst → (readBack core ρ reads)[u]? = ρ[u]?
  | [], _, _, _ => rfl
  | (x, r) :: rest, ρ, u, hu => by
      simp only [List.map_cons, List.mem_cons, not_or] at hu
      change (readBack core (ρ.insert x (core.readReg r)) rest)[u]? = ρ[u]?
      rw [readBack_not_mem hu.2, env_insert_ne (Ne.symm hu.1)]

private theorem placer_reads_not_mem {r : VReg} :
    ∀ {ps : List (X86.Op × List (Bound VReg))} {ms ms' : List (X86.Op × List X86.Arg)} {q0 q1 : Placer},
      (∀ p ∈ q0.reads, p.1 ≠ r) →
      (∀ pt ∈ ps, ∀ b ∈ pt.2, r ∉ b.defs) →
      ps.foldlM placePart (ms, q0) = some (ms', q1) →
      ∀ p ∈ q1.reads, p.1 ≠ r := by
  have htake : ∀ {q0 : Placer} {g : X86.GPR} {q1 : Placer}, q0.take = some (g, q1) → q1.reads = q0.reads := by
    intro q0 g q1 ht; unfold Placer.take at ht; split at ht <;> cases ht; rfl
  have huse : ∀ {q0 : Placer} {x : VReg} {g : X86.GPR} {q1 : Placer}, q0.use x = some (g, q1) → q1.reads = q0.reads := by
    intro q0 x g q1 hu
    simp only [Placer.use, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨⟨g', q'⟩, ht, _, rfl⟩ := hu
    exact htake (q1 := q') ht
  have ham : ∀ {q0 : Placer} {am : Amode VReg} {m : X86.MemAddr} {q1 : Placer}, q0.amode am = some (m, q1) → q1.reads = q0.reads := by
    intro q0 am m q1 ha; rcases am with ⟨base, index, disp⟩
    cases base with
    | none =>
        cases index with
        | none => simp only [Placer.amode, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at ha; exact ha.2 ▸ rfl
        | some iv =>
            rcases iv with ⟨_, _⟩
            simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ha
            obtain ⟨⟨_, _⟩, hu, _, _, _, rfl⟩ := ha; exact huse hu
    | some bv =>
        cases bv with
        | ctx =>
            cases index with
            | none => simp only [Placer.amode, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at ha; exact ha.2 ▸ rfl
            | some iv =>
                rcases iv with ⟨_, _⟩
                simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ha
                obtain ⟨⟨_, _⟩, hu, _, _, _, rfl⟩ := ha; exact huse hu
        | r _ =>
            cases index with
            | none =>
                simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ha
                obtain ⟨⟨_, _⟩, hu, _, rfl⟩ := ha; exact huse hu
            | some iv =>
                rcases iv with ⟨_, _⟩
                simp only [Placer.amode, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ha
                obtain ⟨⟨_, _⟩, hu1, ⟨_, _⟩, hu2, _, _, _, rfl⟩ := ha; exact (huse hu2).trans (huse hu1)
  have hbnd : ∀ {q0 : Placer} {b : Bound VReg} {a : Option X86.Arg} {q1 : Placer},
      (∀ p ∈ q0.reads, p.1 ≠ r) → r ∉ b.defs → q0.bound b = some (a, q1) → ∀ p ∈ q1.reads, p.1 ≠ r := by
    intro q0 b a q1 hq hnd hpb
    cases b with
    | input _ x =>
        cases x with
        | r _ =>
            simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hpb
            obtain ⟨⟨_, _⟩, hu, _, rfl⟩ := hpb; rw [huse hu]; exact hq
        | m _ =>
            simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hpb
            obtain ⟨⟨_, _⟩, ha, _, rfl⟩ := hpb; rw [ham ha]; exact hq
        | i _ =>
            simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at hpb; obtain ⟨_, rfl⟩ := hpb; exact hq
    | output _ y =>
        have hne : y ≠ r := fun h => hnd (by simp [Bound.defs, h])
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hpb
        obtain ⟨⟨_, _⟩, ht, _, rfl⟩ := hpb
        intro p hp; rcases List.mem_cons.1 hp with rfl | hp
        · exact hne
        · exact hq p (htake ht ▸ hp)
    | tied _ _ y =>
        have hne : y ≠ r := fun h => hnd (by simp [Bound.defs, h])
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hpb
        obtain ⟨⟨_, _⟩, hu, _, rfl⟩ := hpb
        intro p hp; rcases List.mem_cons.1 hp with rfl | hp
        · exact hne
        · exact hq p (huse hu ▸ hp)
    | memory _ _ =>
        simp only [Placer.bound, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hpb
        obtain ⟨⟨_, _⟩, ha, _, rfl⟩ := hpb; rw [ham ha]; exact hq
    | fixedUse _ _ =>
        simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at hpb; obtain ⟨_, rfl⟩ := hpb; exact hq
    | fixedDef _ y =>
        have hne : y ≠ r := fun h => hnd (by simp [Bound.defs, h])
        simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at hpb; obtain ⟨_, rfl⟩ := hpb
        intro p hp; rcases List.mem_cons.1 hp with rfl | hp
        · exact hne
        · exact hq p hp
    | fixedTied _ _ y =>
        have hne : y ≠ r := fun h => hnd (by simp [Bound.defs, h])
        simp only [Placer.bound, pure, Option.some.injEq, Prod.mk.injEq] at hpb; obtain ⟨_, rfl⟩ := hpb
        intro p hp; rcases List.mem_cons.1 hp with rfl | hp
        · exact hne
        · exact hq p hp
  have hbnds : ∀ (bs : List (Bound VReg)) (q0 q1 : Placer) (as1 : List X86.Arg),
      (∀ p ∈ q0.reads, p.1 ≠ r) → (∀ b ∈ bs, r ∉ b.defs) →
      q0.bounds bs = some (as1, q1) → ∀ p ∈ q1.reads, p.1 ≠ r := by
    intro bs; induction bs with
    | nil =>
        intro q0 q1 _ hq _ h; simp only [Placer.bounds, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h; exact hq
    | cons b bs ih =>
        intro q0 q1 _ hq hnd h
        simp only [Placer.bounds, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, qm⟩, hpb, ⟨_, q2⟩, hpbs, _, rfl⟩ := h
        exact ih qm q2 _ (hbnd hq (hnd b List.mem_cons_self) hpb)
          (fun b' hb' => hnd b' (List.mem_cons_of_mem _ hb')) hpbs
  intro ps; induction ps with
  | nil =>
      intro _ _ q0 q1 hq _ hf
      simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨_, rfl⟩ := hf; exact hq
  | cons pt pts ih =>
      intro ms ms' q0 q1 hq hnp hf
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
      obtain ⟨⟨ms1, qm⟩, hp1, hfr⟩ := hf
      simp only [placePart, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hp1
      obtain ⟨⟨as1, qm'⟩, hbf, _, rfl⟩ := hp1
      exact ih (hbnds pt.2 q0 qm' as1 hq (hnp pt List.mem_cons_self) hbf)
        (fun p hp => hnp p (List.mem_cons_of_mem _ hp)) hfr

private theorem bindRow_defs_sub {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
    {bs : List (Bound VReg)} (hb : bindRow o defs args = some bs) :
    ∀ b ∈ bs, ∀ d ∈ b.defs, d ∈ defs := by
  have hslots : ∀ (ss : List X86.Slot) (ds : List VReg) (as : List (XArg VReg))
      (out : List (Bound VReg)) (ds' : List VReg) (as' : List (XArg VReg)),
      bindSlots ss ds as = some (out, ds', as') →
      (∀ b ∈ out, ∀ d ∈ b.defs, d ∈ ds) ∧ (∀ d ∈ ds', d ∈ ds) := by
    intro ss; induction ss with
    | nil =>
        intro ds as out ds' as' h; simp [bindSlots] at h; obtain ⟨rfl, rfl, _⟩ := h
        exact ⟨(fun _ hb' => by cases hb'), fun _ hd => hd⟩
    | cons s ss ih =>
        intro ds as out ds' as' h
        unfold bindSlots at h
        cases hrole : s.role <;> simp only [hrole] at h
        · cases as with
          | nil => cases h
          | cons _ as1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨rest, ds1, as2⟩, hr, h'⟩ := h; cases h'
              obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
              refine ⟨fun b hb' d hd => ?_, h2⟩
              rcases List.mem_cons.1 hb' with rfl | hb'
              · simp [Bound.defs] at hd
              · exact h1 b hb' d hd
        · cases as with
          | nil =>
              cases ds with
              | nil => cases h
              | cons d0 ds1 =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                  obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                  refine ⟨fun b hb' d hd => ?_, fun d hd => List.mem_cons_of_mem _ (h2 d hd)⟩
                  rcases List.mem_cons.1 hb' with rfl | hb'
                  · simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (h1 b hb' d hd)
          | cons a as1 =>
              cases a with
              | m _ =>
                  by_cases hmem : s.kinds.contains .mem
                  · simp only [hmem, ↓reduceIte, Functor.map, Option.map_eq_some_iff] at h
                    obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                    obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                    refine ⟨fun b hb' d hd => ?_, h2⟩
                    rcases List.mem_cons.1 hb' with rfl | hb'
                    · simp [Bound.defs] at hd
                    · exact h1 b hb' d hd
                  · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at h
                    cases ds with
                    | nil => cases h
                    | cons d0 ds1 =>
                        simp only [Functor.map, Option.map_eq_some_iff] at h
                        obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                        obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                        refine ⟨fun b hb' d hd => ?_, fun d hd => List.mem_cons_of_mem _ (h2 d hd)⟩
                        rcases List.mem_cons.1 hb' with rfl | hb'
                        · simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (h1 b hb' d hd)
              | _ =>
                  cases ds with
                  | nil => cases h
                  | cons d0 ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                      obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                      refine ⟨fun b hb' d hd => ?_, fun d hd => List.mem_cons_of_mem _ (h2 d hd)⟩
                      rcases List.mem_cons.1 hb' with rfl | hb'
                      · simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (h1 b hb' d hd)
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r _ =>
                  cases ds with
                  | nil => cases h
                  | cons d0 ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                      obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                      refine ⟨fun b hb' d hd => ?_, fun d hd => List.mem_cons_of_mem _ (h2 d hd)⟩
                      rcases List.mem_cons.1 hb' with rfl | hb'
                      · simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (h1 b hb' d hd)
              | m _ =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨rest, ds2, as2⟩, hr, h'⟩ := h; cases h'
                  obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
                  refine ⟨fun b hb' d hd => ?_, h2⟩
                  rcases List.mem_cons.1 hb' with rfl | hb'
                  · simp [Bound.defs] at hd
                  · exact h1 b hb' d hd
              | i _ => cases h
        · cases as with
          | nil => cases h
          | cons _ as1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨rest, ds1, as2⟩, hr, h'⟩ := h; cases h'
              obtain ⟨h1, h2⟩ := ih _ _ _ _ _ hr
              refine ⟨fun b hb' d hd => ?_, h2⟩
              rcases List.mem_cons.1 hb' with rfl | hb'
              · simp [Bound.defs] at hd
              · exact h1 b hb' d hd
  have himp : ∀ (is : List X86.Implicit) (ds : List VReg) (as : List (XArg VReg))
      (out : List (Bound VReg)),
      bindImplicits is ds as = some out → ∀ b ∈ out, ∀ d ∈ b.defs, d ∈ ds := by
    intro is; induction is with
    | nil =>
        intro ds as out h; cases ds <;> cases as <;> simp [bindImplicits] at h
        subst h; intro _ hb'; cases hb'
    | cons imp is ih =>
        intro ds as out h
        unfold bindImplicits at h
        cases hr : imp.role.reads <;> cases hw : imp.role.writes <;> simp only [hr, hw] at h
        · cases h
        · cases ds with
          | nil => cases h
          | cons d0 ds1 =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨rest, h1, rfl⟩ := h
              intro b hb' d hd; rcases List.mem_cons.1 hb' with rfl | hb'
              · simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ih _ _ _ h1 b hb' d hd)
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r _ =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨rest, h1, rfl⟩ := h
                  intro b hb' d hd; rcases List.mem_cons.1 hb' with rfl | hb'
                  · simp [Bound.defs] at hd
                  · exact ih _ _ _ h1 b hb' d hd
              | _ => cases h
        · cases as with
          | nil => cases h
          | cons a as1 =>
              cases a with
              | r _ =>
                  cases ds with
                  | nil => cases h
                  | cons d0 ds1 =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨rest, h1, rfl⟩ := h
                      intro b hb' d hd; rcases List.mem_cons.1 hb' with rfl | hb'
                      · simp only [Bound.defs, List.mem_singleton] at hd; subst hd; exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (ih _ _ _ h1 b hb' d hd)
              | _ => cases h
  simp only [bindRow, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
  obtain ⟨⟨bs1, ds', as'⟩, hs, bs2, hi, rfl⟩ := hb
  obtain ⟨h1, h2⟩ := hslots _ _ _ _ _ _ hs
  have h3 := himp _ _ _ _ hi
  intro b hb' d hd
  rcases List.mem_append.1 hb' with hb1 | hb2
  · exact h1 b hb1 d hd
  · exact h2 d (h3 b hb2 d hd)

private theorem exec_env_outside_sym {L : MultiLayout} {st st' : SymScalarMulti} {i : Inst VReg}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (hsym : symStepScalarMulti L st i = some st')
    (hex : Inst.exec ρ mem ctx i = some (ρ', mem')) {r : VReg} (hr : r ∉ i.defs) :
    ρ'[r]? = ρ[r]? := by
  cases i with
  | zero dst =>
      rw [exec_zero] at hex; cases hex
      exact env_insert_ne fun h => hr (by simp [Inst.defs, h])
  | move dst src =>
      cases hw : ρ[src]? with
      | none => simp [Inst.exec, hw] at hex
      | some w =>
          rw [exec_move hw] at hex; cases hex
          exact env_insert_ne fun h => hr (by simp [Inst.defs, h])
  | op o defs args =>
      simp only [Inst.exec, bind, Option.bind_eq_some_iff] at hex
      obtain ⟨bs, hbs, ⟨_, _, _⟩, hxb, rfl, rfl⟩ := hex
      unfold execBound at hxb
      simp only [bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hxb
      obtain ⟨⟨margs, pl⟩, hfold, vals, _, _, _, ⟨core, fl⟩, _, rfl, _, _⟩ := hxb
      apply readBack_not_mem
      intro hmem
      simp only [List.mem_map] at hmem
      obtain ⟨p, hp, hpr⟩ := hmem
      have hne := placer_reads_not_mem (r := r) (fun _ h => by cases h)
        (fun pt hpt b hb hr' => by
          simp only [List.mem_singleton] at hpt; subst hpt
          exact hr (by simpa [Inst.defs] using bindRow_defs_sub hbs b hb r hr'))
        hfold p (List.mem_reverse.1 hp)
      exact hne hpr
  | _ => simp [symStepScalarMulti] at hsym

/-- From `symExecScalarMulti` + `execSeq`, prove `L.dst` (and `L.src` when used) are
evaluated cleanly in `ρ₀`. -/
theorem prefixes_defined_of_scalar {L : MultiLayout} {slice : List (Inst VReg)}
    {sc : SymScalarMulti} {ρ₀ ρ₁ : Env} {mem₀ mem₁ : Memory} {ctx : Word}
    (hdstSafe : ∀ i ∈ slice, ∀ r ∈ L.dst.uses, r ∉ i.defs)
    (hsrcSafe : L.srcCount ≠ 0 → ∀ i ∈ slice, ∀ r ∈ L.src.uses, r ∉ i.defs)
    (hsym : symExecScalarMulti L slice = some sc)
    (hex : execSeq ρ₀ mem₀ ctx slice = some (ρ₁, mem₁))
    (hdstUsed : ∃ r < L.dstRows.size, ∃ l : Fin 4,
      (sc.dstReadMask[r]!).get l = true ∨ (sc.dstWriteMask[r]!).get l = true)
    (hsrcUsed : L.srcCount ≠ 0 → ∃ k < L.srcCount, sc.srcReadMask[k]! = true) :
    (∃ dstP, evalPrefix ρ₀ ctx L.dst = some dstP) ∧
    (L.srcCount ≠ 0 → ∃ srcP, evalPrefix ρ₀ ctx L.src = some srcP) := by
  have hstepDef : ∀ (i : Inst VReg) (st st' : SymScalarMulti) (ρ ρ' : Env) (mem mem' : Memory),
      (∀ r ∈ L.dst.uses, r ∉ i.defs) →
      (L.srcCount ≠ 0 → ∀ r ∈ L.src.uses, r ∉ i.defs) →
      symStepScalarMulti L st i = some st' →
      Inst.exec ρ mem ctx i = some (ρ', mem') →
      evalPrefix ρ' ctx L.dst = evalPrefix ρ ctx L.dst ∧
      (L.srcCount ≠ 0 → evalPrefix ρ' ctx L.src = evalPrefix ρ ctx L.src) ∧
      ((st'.dstReadMask ≠ st.dstReadMask ∨ st'.dstWriteMask ≠ st.dstWriteMask) →
        (evalPrefix ρ ctx L.dst).isSome) ∧
      (st'.srcReadMask ≠ st.srcReadMask → (evalPrefix ρ ctx L.src).isSome) := by
    intro i st st' ρ ρ' mem mem' hds hss hst hexI
    have hpres : ∀ p : AddrPrefix, (∀ r ∈ p.uses, r ∉ i.defs) →
        evalPrefix ρ' ctx p = evalPrefix ρ ctx p := fun p hp =>
      evalPrefix_congr fun r hr => exec_env_outside_sym hst hexI (hp r hr)
    have hsameMasks : st'.dstReadMask = st.dstReadMask → st'.dstWriteMask = st.dstWriteMask →
        st'.srcReadMask = st.srcReadMask →
        ((st'.dstReadMask ≠ st.dstReadMask ∨ st'.dstWriteMask ≠ st.dstWriteMask) → (evalPrefix ρ ctx L.dst).isSome) ∧
        (st'.srcReadMask ≠ st.srcReadMask → (evalPrefix ρ ctx L.src).isSome) :=
      fun h1 h2 h3 => ⟨fun h => by simp [h1, h2] at h, fun h => absurd h3 h⟩
    refine ⟨hpres L.dst hds, fun hnz => hpres L.src (hss hnz), ?_⟩
    cases i with
    | zero _ =>
        simp only [symStepScalarMulti, Option.some.injEq] at hst; subst hst
        exact hsameMasks rfl rfl rfl
    | move _ _ =>
        simp only [symStepScalarMulti, bind, Option.bind_eq_some_iff, Option.some.injEq] at hst
        obtain ⟨_, _, rfl⟩ := hst; exact hsameMasks rfl rfl rfl
    | op o defs args =>
        cases defs with
        | nil =>
            cases args with
            | cons a1 rest =>
                cases rest with
                | cons a2 rest2 =>
                    cases rest2 with
                    | nil =>
                        cases a1 with
                        | m am =>
                            cases a2 with
                            | r src =>
                                simp only [symStepScalarMulti] at hst; split at hst
                                · rename_i ho; simp only [beq_iff_eq] at ho; subst ho
                                  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hst
                                  obtain ⟨⟨r, l⟩, hdl, _, _, rfl⟩ := hst
                                  obtain ⟨addr, _, ha, _, _, _⟩ := exec_mov32MR_store_inv hexI
                                  obtain ⟨pAddr, hp, _⟩ := evalPrefix_of_amode ha
                                  obtain ⟨hb, hi, _, _⟩ := lookupDstLane_spec hdl
                                  rw [addrPrefix_eq hb hi] at hp
                                  exact ⟨fun _ => by simp [hp], fun h => absurd rfl h⟩
                                · cases hst
                            | i c =>
                                simp only [symStepScalarMulti] at hst; split at hst
                                · rename_i ho; simp only [beq_iff_eq] at ho; subst ho
                                  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hst
                                  obtain ⟨⟨r, l⟩, hdl, hEq⟩ := hst; subst hEq
                                  obtain ⟨addr, ha, _, _⟩ := exec_mov32MI_store_inv hexI
                                  obtain ⟨pAddr, hp, _⟩ := evalPrefix_of_amode ha
                                  obtain ⟨hb, hi, _, _⟩ := lookupDstLane_spec hdl
                                  rw [addrPrefix_eq hb hi] at hp
                                  exact ⟨fun _ => by simp [hp], fun h => absurd rfl h⟩
                                · cases hst
                            | m _ => simp [symStepScalarMulti] at hst
                        | _ => simp [symStepScalarMulti] at hst
                    | cons _ _ => simp [symStepScalarMulti] at hst
                | nil => simp [symStepScalarMulti] at hst
            | nil => simp [symStepScalarMulti] at hst
        | cons dst drest =>
            cases drest with
            | cons _ _ => simp [symStepScalarMulti] at hst
            | nil =>
                cases args with
                | nil => simp [symStepScalarMulti] at hst
                | cons a1 rest =>
                    cases rest with
                    | nil =>
                        cases a1 with
                        | r _ =>
                            simp only [symStepScalarMulti] at hst; split at hst
                            · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hst
                              obtain ⟨_, _, rfl⟩ := hst; exact hsameMasks rfl rfl rfl
                            · cases hst
                        | i _ =>
                            simp only [symStepScalarMulti] at hst; split at hst
                            · simp only [Option.some.injEq] at hst; subst hst; exact hsameMasks rfl rfl rfl
                            · cases hst
                        | m am =>
                            simp only [symStepScalarMulti] at hst; split at hst
                            · rename_i ho; simp only [beq_iff_eq] at ho; subst ho
                              simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hst
                              obtain ⟨⟨nid, st1⟩, hsr, rfl⟩ := hst
                              obtain ⟨addr, _, ha, _, _, _⟩ := exec_mov32RM_load_inv hexI
                              obtain ⟨_, hwm, hD, hS⟩ := symReadMem32_props hsr ha
                              exact ⟨fun h => h.elim hD (fun h2 => absurd hwm h2), hS⟩
                            · cases hst
                    | cons a2 rest2 =>
                        cases rest2 with
                        | cons _ _ => simp [symStepScalarMulti] at hst
                        | nil =>
                            cases a1 with
                            | r _ =>
                                cases a2 with
                                | r _ =>
                                    simp only [symStepScalarMulti] at hst; split at hst
                                    · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hst
                                      obtain ⟨_, _, _, _, _, _, hEq⟩ := hst; subst hEq; exact hsameMasks rfl rfl rfl
                                    · cases hst
                                | m am =>
                                    simp only [symStepScalarMulti] at hst; split at hst
                                    · rename_i ho; simp only [Bool.and_eq_true, beq_iff_eq] at ho
                                      rcases o with ⟨mn, w, form, src⟩; simp only at ho; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ho
                                      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hst
                                      obtain ⟨bop, hbop, _, _, ⟨nid, st1⟩, hsr, hEq⟩ := hst; subst hEq
                                      obtain ⟨addr, _, _, _, ha, _, _, _, _, _⟩ := exec_alu32RM_inv hbop hexI
                                      obtain ⟨_, hwm, hD, hS⟩ := symReadMem32_props hsr ha
                                      exact ⟨fun h => h.elim hD (fun h2 => absurd hwm h2), hS⟩
                                    · cases hst
                                | i _ =>
                                    simp only [symStepScalarMulti] at hst; split at hst
                                    · split at hst
                                      · cases hbop : U32BinOp.ofMnemonic? o.mn with
                                        | some _ =>
                                            simp only [hbop, bind, Option.bind_eq_some_iff, Option.some.injEq] at hst
                                            obtain ⟨_, _, hEq⟩ := hst; subst hEq; exact hsameMasks rfl rfl rfl
                                        | none =>
                                            simp only [hbop] at hst; split at hst
                                            · split at hst <;> try cases hst
                                              all_goals
                                                simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hst
                                                obtain ⟨_, _, hEq⟩ := hst; subst hEq; exact hsameMasks rfl rfl rfl
                                            · cases hst
                                      · cases hst
                                    · cases hst
                            | _ => simp [symStepScalarMulti] at hst
    | _ => simp [symStepScalarMulti] at hst
  have hfold : ∀ (is : List (Inst VReg)) (st st' : SymScalarMulti) (ρ ρ' : Env) (mem mem' : Memory),
      (∀ i ∈ is, ∀ r ∈ L.dst.uses, r ∉ i.defs) →
      (L.srcCount ≠ 0 → ∀ i ∈ is, ∀ r ∈ L.src.uses, r ∉ i.defs) →
      is.foldlM (symStepScalarMulti L) st = some st' →
      execSeq ρ mem ctx is = some (ρ', mem') →
      ((st'.dstReadMask ≠ st.dstReadMask ∨ st'.dstWriteMask ≠ st.dstWriteMask) → (evalPrefix ρ ctx L.dst).isSome) ∧
      (L.srcCount ≠ 0 → st'.srcReadMask ≠ st.srcReadMask → (evalPrefix ρ ctx L.src).isSome) := by
    intro is
    induction is with
    | nil =>
        intro st st' ρ ρ' mem mem' _ _ hs _
        simp only [List.foldlM_nil, pure, Option.some.injEq] at hs; subst hs
        exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩
    | cons x xs ih =>
        intro st st' ρ ρ' mem mem' hds hss hs he
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hs
        obtain ⟨stm, hstep, hrest⟩ := hs
        simp only [execSeq, bind, Option.bind_eq_some_iff] at he
        obtain ⟨⟨ρm, mm⟩, hex1, hexRest⟩ := he
        obtain ⟨hpD, hpS, hchgD, hchgS⟩ :=
          hstepDef x st stm ρ ρm mem mm
            (hds x List.mem_cons_self)
            (fun hnz => hss hnz x List.mem_cons_self) hstep hex1
        obtain ⟨ihD, ihS⟩ :=
          ih stm st' ρm ρ' mm mem'
            (fun i hi => hds i (List.mem_cons_of_mem _ hi))
            (fun hnz i hi => hss hnz i (List.mem_cons_of_mem _ hi)) hrest hexRest
        refine ⟨?_, ?_⟩
        · intro hchg
          by_cases hm : stm.dstReadMask ≠ st.dstReadMask ∨ stm.dstWriteMask ≠ st.dstWriteMask
          · exact hchgD hm
          · simp only [not_or, Decidable.not_not] at hm
            rw [← hpD]
            exact ihD (by cases hchg with | inl h => exact .inl (hm.1 ▸ h) | inr h => exact .inr (hm.2 ▸ h))
        · intro hnz hchg
          by_cases hm : stm.srcReadMask ≠ st.srcReadMask
          · exact hchgS hm
          · simp only [Decidable.not_not] at hm
            rw [← hpS hnz]; exact ihS hnz (hm ▸ hchg)
  unfold symExecScalarMulti at hsym
  obtain ⟨hD, hS⟩ := hfold slice _ sc ρ₀ ρ₁ mem₀ mem₁ hdstSafe hsrcSafe hsym hex
  have hrepRow : ∀ (n r : Nat) (l : Fin 4), r < n →
      ((Array.replicate n (Row4.mk false false false false))[r]!).get l = false := by
    intro n r l hr
    have heq : (Array.replicate n (Row4.mk false false false false))[r]! = Row4.mk false false false false := by
      simp [hr]
    rw [heq]; rcases l with ⟨l, hl⟩; match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have hrepBool : ∀ (n k : Nat), k < n → (Array.replicate n false)[k]! = false := by
    intro n k hk
    simp [hk]
  refine ⟨?_, ?_⟩
  · have hchg : sc.dstReadMask ≠ Array.replicate L.dstRows.size (Row4.mk false false false false) ∨
        sc.dstWriteMask ≠ Array.replicate L.dstRows.size (Row4.mk false false false false) := by
      obtain ⟨r, hr, l, htr⟩ := hdstUsed
      rcases htr with h1 | h2
      · left; intro heq; rw [heq, hrepRow _ r l hr] at h1; cases h1
      · right; intro heq; rw [heq, hrepRow _ r l hr] at h2; cases h2
    have hsome := hD hchg
    cases hp : evalPrefix ρ₀ ctx L.dst with
    | none => simp [hp] at hsome
    | some p => exact ⟨p, rfl⟩
  · intro hnz
    obtain ⟨k, hk, htr⟩ := hsrcUsed hnz
    have hchg : sc.srcReadMask ≠ Array.replicate L.srcCount false := by
      intro heq; rw [heq, hrepBool _ k hk] at htr; cases htr
    have hsome := hS hnz hchg
    cases hp : evalPrefix ρ₀ ctx L.src with
    | none => simp [hp] at hsome
    | some p => exact ⟨p, rfl⟩

/-! ## 4. Symbolic vector execution soundness & `validateMultiSlice_sound` -/

private structure VecInvMulti (L : MultiLayout) (mem₀ : Memory)
    (init : Nat → Fin 4 → UInt32) (dstP srcP : Word)
    (xmms : X86.Xmms) (mem : Memory) (st : SymVecMulti) : Prop where
  wf : DagWF st.dag
  xmmsSize : xmms.size = 16
  symXmmsSize : st.xmms.size = 16
  dstMemSize : st.dstMem.size = L.dstRows.size
  srcNodesSize : st.srcNodes.size = L.srcCount
  dstRrSize : st.dstReadRows.size = L.dstRows.size
  dstWrSize : st.dstWriteRows.size = L.dstRows.size
  srcRmSize : st.srcReadMask.size = L.srcCount
  perms : mem.readable = mem₀.readable ∧ mem.writable = mem₀.writable
  outside : ∀ p : Word,
    (∀ r < L.dstRows.size, ∀ b < 16,
      p ≠ dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat b) →
    mem.bytes p = mem₀.bytes p
  unwritten : st.seenDstStore = false → mem = mem₀
  dstRows : ∀ r < L.dstRows.size, ∀ l : Fin 4,
    let id := (st.dstMem[r]!).get l
    id < st.dag.size ∧
    (mem.read .w32 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (4 * l.val))).toUInt32 =
      (LaneDag.eval st.dag init).getD id 0
  srcNodesOk : ∀ k < L.srcCount,
    let id := st.srcNodes[k]!
    id < st.dag.size ∧
    (mem₀.read .w32 (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (4 * k))).toUInt32 =
      (LaneDag.eval st.dag init).getD id 0
  xmmsMatch : ∀ x : XMM, ∀ row : Row4 Nat,
    symXmmGet st.xmms x = some row →
    (∀ l : Fin 4, row.get l < st.dag.size) ∧
    xmms.get x = some (pack4U32
      ((LaneDag.eval st.dag init).getD row.l0 0)
      ((LaneDag.eval st.dag init).getD row.l1 0)
      ((LaneDag.eval st.dag init).getD row.l2 0)
      ((LaneDag.eval st.dag init).getD row.l3 0))

private theorem symXmmGet_set' {xmms : Array (Option (Row4 Nat))} (hsz : xmms.size = 16)
    (x y : XMM) (v : Row4 Nat) :
    symXmmGet (symXmmSet xmms x v) y = if y = x then some v else symXmmGet xmms y := by
  have hx : X86.xmmIndex x < xmms.size := hsz ▸ X86.xmmIndex_lt x
  have hy : X86.xmmIndex y < xmms.size := hsz ▸ X86.xmmIndex_lt y
  simp only [symXmmGet, symXmmSet, Array.set!_eq_setIfInBounds]
  by_cases h : y = x
  · subst h
    have hlt : X86.xmmIndex y < (xmms.setIfInBounds (X86.xmmIndex y) (some v)).size := by simpa using hy
    rw [Array.getElem?_eq_getElem hlt, Array.getElem_setIfInBounds_self]; simp
  · have hne : X86.xmmIndex x ≠ X86.xmmIndex y := fun e => h (X86.xmmIndex_inj e).symm
    have hlt : X86.xmmIndex y < (xmms.setIfInBounds (X86.xmmIndex x) (some v)).size := by simpa using hy
    rw [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem hy,
        Array.getElem_setIfInBounds_ne (hj := hy) (h := hne)]
    simp [h]

private theorem arr_set_bang_self {a : Array Bool} {idx : Nat} (h : idx < a.size) :
    (a.set! idx true)[idx]! = true := by
  simp [Array.set!_eq_setIfInBounds, h]

private theorem arr_set_bang_ne {a : Array Bool} {idx i : Nat} (hi : i < a.size) (hne : i ≠ idx) :
    (a.set! idx true)[i]! = a[i]! := by
  simp [Array.set!_eq_setIfInBounds, hi, Array.getElem_setIfInBounds_ne (h := Ne.symm hne)]

private theorem symStepVecMulti_sound {L : MultiLayout} {ρ : Env} {mem₀ : Memory} {ctx : Word}
    {init : Nat → Fin 4 → UInt32} {dstP srcP : Word}
    (hok : L.ok = true)
    (hdstP : evalPrefix ρ ctx L.dst = some dstP)
    (hsrcP : L.srcCount ≠ 0 → evalPrefix ρ ctx L.src = some srcP)
    {vi : VecInst VReg} {xmms : X86.Xmms} {mem : Memory} {st st' : SymVecMulti}
    (hDisj : st'.srcLoadAfterDstStore = true → DstSrcDisjoint L dstP srcP)
    (hinv : VecInvMulti L mem₀ init dstP srcP xmms mem st)
    (hsym : symStepVecMulti L st vi = some st')
    (hDstReadP : ∀ r < L.dstRows.size, st'.dstReadRows[r]! = true →
      Memory.rangeAllowed mem₀.readable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) 16 = true)
    (hDstWriteP : ∀ r < L.dstRows.size, st'.dstWriteRows[r]! = true →
      Memory.rangeAllowed mem₀.writable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) 16 = true)
    (hSrcReadP : ∀ k < L.srcCount, st'.srcReadMask[k]! = true →
      Memory.rangeAllowed mem₀.readable
        (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (4 * k)) 4 = true) :
    ∃ xmms' mem', vi.exec ρ xmms mem ctx = some (ρ, xmms', mem') ∧
      VecInvMulti L mem₀ init dstP srcP xmms' mem' st' ∧
      DagExtends st.dag st'.dag := by
  obtain ⟨hro, _, _, hsrcCase⟩ := MultiLayout.ok_props hok
  have mkXmmStep : ∀ {dst : XMM} {row : Row4 Nat} {dag' : LaneDag} {v : Vec128}
      {dstRR : Array Bool} {srcRM : Array Bool} {sla : Bool},
      vi.exec ρ xmms mem ctx = some (ρ, xmms.set dst (some v), mem) →
      DagWF dag' → DagExtends st.dag dag' →
      (∀ l : Fin 4, row.get l < dag'.size) →
      v = pack4U32
        ((LaneDag.eval dag' init).getD row.l0 0)
        ((LaneDag.eval dag' init).getD row.l1 0)
        ((LaneDag.eval dag' init).getD row.l2 0)
        ((LaneDag.eval dag' init).getD row.l3 0) →
      dstRR.size = L.dstRows.size → srcRM.size = L.srcCount →
      st' = { st with dag := dag', xmms := symXmmSet st.xmms dst row,
                      dstReadRows := dstRR, srcReadMask := srcRM, srcLoadAfterDstStore := sla } →
      ∃ xmms' mem', vi.exec ρ xmms mem ctx = some (ρ, xmms', mem') ∧
        VecInvMulti L mem₀ init dstP srcP xmms' mem' st' ∧ DagExtends st.dag st'.dag := by
    intro dst row dag' v dstRR srcRM sla hex hwf' hext hrowLt hv hrrSz hsrmSz hst'
    subst hst'
    refine ⟨xmms.set dst (some v), mem, hex, ?_, hext⟩
    exact {
      wf := hwf'
      xmmsSize := by rw [X86.Xmms.size_set]; exact hinv.xmmsSize
      symXmmsSize := by simp [symXmmSet, hinv.symXmmsSize]
      dstMemSize := hinv.dstMemSize
      srcNodesSize := hinv.srcNodesSize
      dstRrSize := hrrSz
      dstWrSize := hinv.dstWrSize
      srcRmSize := hsrmSz
      perms := hinv.perms
      outside := hinv.outside
      unwritten := hinv.unwritten
      dstRows := fun r hr l => by
        obtain ⟨hlt, hev⟩ := hinv.dstRows r hr l
        exact ⟨Nat.lt_of_lt_of_le hlt hext.1, by rw [eval_getD_extends hext init hlt]; exact hev⟩
      srcNodesOk := fun k hk => by
        obtain ⟨hlt, hev⟩ := hinv.srcNodesOk k hk
        exact ⟨Nat.lt_of_lt_of_le hlt hext.1, by rw [eval_getD_extends hext init hlt]; exact hev⟩
      xmmsMatch := fun x r' hx => by
        rw [symXmmGet_set' hinv.symXmmsSize] at hx
        rw [X86.Xmms.get_set _ hinv.xmmsSize]
        by_cases hxeq : x = dst
        · subst hxeq; simp only [↓reduceIte, Option.some.injEq] at hx ⊢; subst hx
          exact ⟨hrowLt, hv⟩
        · simp only [hxeq, ↓reduceIte] at hx ⊢
          obtain ⟨hOldLt, hOldV⟩ := hinv.xmmsMatch x r' hx
          refine ⟨fun l => Nat.lt_of_lt_of_le (hOldLt l) hext.1, ?_⟩
          have h0lt : r'.l0 < st.dag.size := hOldLt ⟨0, by decide⟩
          have h1lt : r'.l1 < st.dag.size := hOldLt ⟨1, by decide⟩
          have h2lt : r'.l2 < st.dag.size := hOldLt ⟨2, by decide⟩
          have h3lt : r'.l3 < st.dag.size := hOldLt ⟨3, by decide⟩
          rw [hOldV, eval_getD_extends hext init h0lt, eval_getD_extends hext init h1lt,
            eval_getD_extends hext init h2lt, eval_getD_extends hext init h3lt]
    }
  cases vi with
  | vload128 dst src =>
      unfold symStepVecMulti at hsym
      cases hdr : L.lookupDstRow src with
      | some r =>
          simp only [hdr, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
          obtain ⟨row, hget, rfl⟩ := hsym
          obtain ⟨hb, hi, hrLt, hdisp⟩ := lookupDstRow_spec hdr
          have hrowEq : row = st.dstMem[r]! := by
            have hlt : r < st.dstMem.size := hinv.dstMemSize ▸ hrLt
            simp only [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hget
            simpa [Array.getElem!_eq_getD, Array.getD, hlt] using hget.symm
          have hpe : ({ base := src.base, index := src.index } : AddrPrefix) = L.dst := addrPrefix_eq hb hi
          have ha : evalAmode ρ ctx src = some (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) := by
            rw [evalAmode_eq_evalPrefix, hpe, hdstP, hdisp]; rfl
          have hperm := hDstReadP r hrLt (arr_set_bang_self (hinv.dstRrSize ▸ hrLt))
          have hread : mem.read128? (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) =
              .ok (mem.read128 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32)) := by
            simp [Memory.read128?, hinv.perms.1, hperm]
          have hex : VecInst.exec ρ xmms mem ctx (.vload128 dst src) =
              some (ρ, xmms.set dst (some (mem.read128 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32))), mem) := by
            simp [VecInst.exec, ha, hread]
          have hpack : mem.read128 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) =
              pack4U32
                ((LaneDag.eval st.dag init).getD row.l0 0)
                ((LaneDag.eval st.dag init).getD row.l1 0)
                ((LaneDag.eval st.dag init).getD row.l2 0)
                ((LaneDag.eval st.dag init).getD row.l3 0) := by
            rw [read128_eq_pack4U32, hrowEq]
            have h0 := (hinv.dstRows r hrLt ⟨0, by decide⟩).2
            have h1 := (hinv.dstRows r hrLt ⟨1, by decide⟩).2
            have h2 := (hinv.dstRows r hrLt ⟨2, by decide⟩).2
            have h3 := (hinv.dstRows r hrLt ⟨3, by decide⟩).2
            simp only [Row4.get, Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h0
            simp only [Row4.get] at h1 h2 h3
            rw [← h0, ← h1, ← h2, ← h3]; rfl
          exact mkXmmStep hex hinv.wf (DagExtends.refl _)
            (fun l => hrowEq ▸ (hinv.dstRows r hrLt l).1) hpack
            (by simp [hinv.dstRrSize]) hinv.srcRmSize rfl
      | none =>
          simp only [hdr] at hsym
          cases hsr : L.lookupSrcRow src with
          | none => simp [hsr] at hsym
          | some k =>
              simp only [hsr, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
              obtain ⟨n0, hn0, n1, hn1, n2, hn2, n3, hn3, rfl⟩ := hsym
              obtain ⟨hsrcPos, hb, hi, hk4, hdisp⟩ := lookupSrcRow_spec hsr
              rcases hsrcCase with h0 | ⟨_, h32, _, _⟩
              · exact absurd h0 hsrcPos
              have hpe : ({ base := src.base, index := src.index } : AddrPrefix) = L.src := addrPrefix_eq hb hi
              have haddr : evalAmode ρ ctx src =
                  some (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (4 * k)) := by
                rw [evalAmode_eq_evalPrefix, hpe, hsrcP hsrcPos,
                  signExtend32_add_nat_gen (k := 4 * k) (by omega) hdisp, UInt64.add_assoc]; rfl
              have hszS := hinv.srcRmSize
              have hperm16 : Memory.rangeAllowed mem₀.readable
                  (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (4 * k)) 16 = true := by
                apply rangeAllowed_16_of_4x4
                intro l
                have hltL := l.isLt
                have hk' : k + l.val < L.srcCount := by omega
                have hs0 : k < st.srcReadMask.size := by omega
                have hs1 : k + 1 < st.srcReadMask.size := by omega
                have hs2 : k + 2 < st.srcReadMask.size := by omega
                have hs3 : k + 3 < st.srcReadMask.size := by omega
                have hsetTrue : ((((st.srcReadMask.set! k true).set! (k + 1) true).set! (k + 2) true).set! (k + 3) true)[k + l.val]! = true := by
                  rcases l with ⟨lv, hlv⟩
                  match lv, hlv with
                  | 3, _ => exact arr_set_bang_self (by simpa using hs3)
                  | 2, _ =>
                      change ((((st.srcReadMask.set! k true).set! (k + 1) true).set! (k + 2) true).set! (k + 3) true)[k + 2]! = true
                      rw [arr_set_bang_ne (by simpa using hs2) (by omega)]
                      exact arr_set_bang_self (by simpa using hs2)
                  | 1, _ =>
                      change ((((st.srcReadMask.set! k true).set! (k + 1) true).set! (k + 2) true).set! (k + 3) true)[k + 1]! = true
                      rw [arr_set_bang_ne (by simpa using hs1) (by omega),
                          arr_set_bang_ne (by simpa using hs1) (by omega)]
                      exact arr_set_bang_self (by simpa using hs1)
                  | 0, _ =>
                      change ((((st.srcReadMask.set! k true).set! (k + 1) true).set! (k + 2) true).set! (k + 3) true)[k + 0]! = true
                      rw [Nat.add_zero, arr_set_bang_ne (by simpa using hs0) (by omega),
                          arr_set_bang_ne (by simpa using hs0) (by omega),
                          arr_set_bang_ne (by simpa using hs0) (by omega)]
                      exact arr_set_bang_self hs0
                have hpw := hSrcReadP (k + l.val) hk' hsetTrue
                rw [UInt64.add_assoc, ← UInt64.ofNat_add, show 4 * k + 4 * l.val = 4 * (k + l.val) by omega]
                exact hpw
              have hread : mem.read128? (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (4 * k)) =
                  .ok (mem.read128 (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (4 * k))) := by
                simp only [Memory.read128?, hinv.perms.1, hperm16, ↓reduceIte]
              have hex : VecInst.exec ρ xmms mem ctx (.vload128 dst src) =
                  some (ρ, xmms.set dst (some (mem.read128 (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (4 * k)))), mem) := by
                simp only [VecInst.exec, bind, Option.bind_some, haddr, hread, pure]
              have hnodeEq : ∀ j (hj : j < 4) n, st.srcNodes[k + j]? = some n →
                  n < st.dag.size ∧
                  (mem.read .w32 (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (4 * k) + UInt64.ofNat (4 * j))).toUInt32 =
                    (LaneDag.eval st.dag init).getD n 0 := by
                intro j hj n hn
                have hkj : k + j < L.srcCount := by omega
                have hlt : k + j < st.srcNodes.size := hinv.srcNodesSize ▸ hkj
                simp only [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hn
                have hbang : n = st.srcNodes[k + j]! := by
                  simpa [Array.getElem!_eq_getD, Array.getD, hlt] using hn.symm
                obtain ⟨hid, hval0⟩ := hinv.srcNodesOk (k + j) hkj
                rw [← hbang] at hid hval0
                refine ⟨hid, ?_⟩
                rw [UInt64.add_assoc, ← UInt64.ofNat_add, show 4 * k + 4 * j = 4 * (k + j) by omega]
                cases hseen : st.seenDstStore with
                | false => rw [hinv.unwritten hseen]; exact hval0
                | true =>
                    have hdsj := hDisj (by simp [hseen])
                    rw [← hval0]; congr 1
                    apply readLittle_congr
                    intro b hb
                    apply hinv.outside
                    intro r hr br hbr
                    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
                    exact (hdsj r hr br hbr (k + j) hkj b hb).symm
              obtain ⟨h0Lt, h0V⟩ := hnodeEq 0 (by omega) n0 hn0
              obtain ⟨h1Lt, h1V⟩ := hnodeEq 1 (by omega) n1 hn1
              obtain ⟨h2Lt, h2V⟩ := hnodeEq 2 (by omega) n2 hn2
              obtain ⟨h3Lt, h3V⟩ := hnodeEq 3 (by omega) n3 hn3
              have hpack : mem.read128 (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (4 * k)) =
                  pack4U32
                    ((LaneDag.eval st.dag init).getD n0 0)
                    ((LaneDag.eval st.dag init).getD n1 0)
                    ((LaneDag.eval st.dag init).getD n2 0)
                    ((LaneDag.eval st.dag init).getD n3 0) := by
                rw [read128_eq_pack4U32]
                simp only [Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h0V
                rw [← h0V, ← h1V, ← h2V, ← h3V]; rfl
              have hsrmSz' : ((((st.srcReadMask.set! k true).set! (k + 1) true).set! (k + 2) true).set! (k + 3) true).size = L.srcCount := by
                simp [hszS]
              exact mkXmmStep (row := ⟨n0, n1, n2, n3⟩)
                (dstRR := st.dstReadRows)
                (srcRM := (((st.srcReadMask.set! k true).set! (k + 1) true).set! (k + 2) true).set! (k + 3) true)
                (sla := st.srcLoadAfterDstStore || st.seenDstStore)
                hex hinv.wf (DagExtends.refl _)
                (fun l => by rcases l with ⟨l, hl⟩; match l, hl with | 0, _ => exact h0Lt | 1, _ => exact h1Lt | 2, _ => exact h2Lt | 3, _ => exact h3Lt)
                hpack hinv.dstRrSize hsrmSz' rfl
  | vstore128 dst src =>
      simp only [symStepVecMulti, bind, Option.bind_eq_some_iff, Option.some.injEq, guard, pure] at hsym
      obtain ⟨_, hprot, r, hdr, row, hgx, rfl⟩ := hsym
      obtain ⟨hb, hi, hrLt, hdisp⟩ := lookupDstRow_spec hdr
      obtain ⟨hrowLt, hxv⟩ := hinv.xmmsMatch src row hgx
      have hpe : ({ base := dst.base, index := dst.index } : AddrPrefix) = L.dst := addrPrefix_eq hb hi
      have ha : evalAmode ρ ctx dst = some (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) := by
        rw [evalAmode_eq_evalPrefix, hpe, hdstP, hdisp]; rfl
      have hperm := hDstWriteP r hrLt (arr_set_bang_self (hinv.dstWrSize ▸ hrLt))
      let v : Vec128 := pack4U32
        ((LaneDag.eval st.dag init).getD row.l0 0)
        ((LaneDag.eval st.dag init).getD row.l1 0)
        ((LaneDag.eval st.dag init).getD row.l2 0)
        ((LaneDag.eval st.dag init).getD row.l3 0)
      have hwr : mem.write128? (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) v =
          .ok (mem.write128 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) v) := by
        simp [Memory.write128?, hinv.perms.2, hperm]
      have hxv' : xmms.get src = some v := hxv
      have hex : VecInst.exec ρ xmms mem ctx (.vstore128 dst src) =
          some (ρ, xmms, mem.write128 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) v) := by
        simp only [VecInst.exec, bind, Option.bind_some, pure, ha, hxv', hwr]
      refine ⟨xmms, mem.write128 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) v, hex, ?_, DagExtends.refl _⟩
      exact {
        wf := hinv.wf
        xmmsSize := hinv.xmmsSize
        symXmmsSize := hinv.symXmmsSize
        dstMemSize := by simp [hinv.dstMemSize]
        srcNodesSize := hinv.srcNodesSize
        dstRrSize := hinv.dstRrSize
        dstWrSize := by simp [hinv.dstWrSize]
        srcRmSize := hinv.srcRmSize
        perms := by
          have hp := write128_perms mem (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) v
          exact ⟨hp.1.trans hinv.perms.1, hp.2.trans hinv.perms.2⟩
        outside := fun p hout => by
          rw [write128_bytes_other]
          · exact hinv.outside p hout
          · intro b hb; exact hout r hrLt b hb
        unwritten := fun h => by cases h
        dstRows := fun r' hr' l => by
          have hlt : r' < st.dstMem.size := hinv.dstMemSize ▸ hr'
          by_cases hrr : r' = r
          · subst hrr
            have hget : (st.dstMem.set! r' row)[r']! = row := by
              simp [Array.set!_eq_setIfInBounds, hlt]
            rw [hget]
            refine ⟨hrowLt l, ?_⟩
            let vRow : Row4 UInt32 :=
              ⟨(LaneDag.eval st.dag init).getD row.l0 0, (LaneDag.eval st.dag init).getD row.l1 0,
               (LaneDag.eval st.dag init).getD row.l2 0, (LaneDag.eval st.dag init).getD row.l3 0⟩
            have hvEq : v = pack4U32 vRow.l0 vRow.l1 vRow.l2 vRow.l3 := rfl
            rw [hvEq, write128_read32_lane mem (dstP + X86.signExtend32 (L.dstRows[r']!).toUInt32) vRow l]
            rcases l with ⟨_ | _ | _ | _ | _, hl⟩ <;> first | rfl | omega
          · have hget : (st.dstMem.set! r row)[r']! = st.dstMem[r']! := by
              simp [Array.set!_eq_setIfInBounds, hlt,
                Array.getElem_setIfInBounds_ne (h := Ne.symm hrr)]
            rw [hget]
            obtain ⟨hid, hvalOld⟩ := hinv.dstRows r' hr' l
            refine ⟨hid, ?_⟩
            rw [write128_read32_disjoint]
            · exact hvalOld
            · intro i hi j hj
              have hltL := l.isLt
              rw [UInt64.add_assoc, ← UInt64.ofNat_add]
              exact rowOffsOk_disjoint hro dstP hr' hrLt hrr (by omega) hi
        srcNodesOk := hinv.srcNodesOk
        xmmsMatch := hinv.xmmsMatch
      }
  | vmov dst src =>
      simp only [symStepVecMulti, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
      obtain ⟨row, hgx, rfl⟩ := hsym
      obtain ⟨hrowLt, hxv⟩ := hinv.xmmsMatch src row hgx
      exact mkXmmStep (by simp [VecInst.exec, hxv]) hinv.wf (DagExtends.refl _) hrowLt rfl
        hinv.dstRrSize hinv.srcRmSize rfl
  | vzero dst =>
      simp only [symStepVecMulti, Option.some.injEq] at hsym
      obtain ⟨hz, hwf', hext, hevz⟩ := mkConst_spec hinv.wf 0 init
      exact mkXmmStep (v := (0 : Vec128)) (by simp [VecInst.exec]) hwf' hext
        (fun l => by rcases l with ⟨l, hl⟩; match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ => exact hz)
        (by rw [hevz, pack4U32_zero]) hinv.dstRrSize hinv.srcRmSize hsym.symm
  | vbin op dst src =>
      simp only [symStepVecMulti, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
      obtain ⟨bop, hbop, a, hga, b, hgb, hst⟩ := hsym
      obtain ⟨haLt, hxa⟩ := hinv.xmmsMatch dst a hga
      obtain ⟨hbLt, hxb⟩ := hinv.xmmsMatch src b hgb
      have ha0 : a.l0 < st.dag.size := haLt ⟨0, by decide⟩
      have ha1 : a.l1 < st.dag.size := haLt ⟨1, by decide⟩
      have ha2 : a.l2 < st.dag.size := haLt ⟨2, by decide⟩
      have ha3 : a.l3 < st.dag.size := haLt ⟨3, by decide⟩
      have hb0 : b.l0 < st.dag.size := hbLt ⟨0, by decide⟩
      have hb1 : b.l1 < st.dag.size := hbLt ⟨1, by decide⟩
      have hb2 : b.l2 < st.dag.size := hbLt ⟨2, by decide⟩
      have hb3 : b.l3 < st.dag.size := hbLt ⟨3, by decide⟩
      obtain ⟨h0Lt, hwf0, hext0, hev0⟩ := mkBin_spec hinv.wf bop ha0 hb0 init
      generalize hmk0 : st.dag.mkBin bop a.l0 b.l0 = r0 at hst h0Lt hwf0 hext0 hev0
      rcases r0 with ⟨n0, dag0⟩
      dsimp only at hst h0Lt hwf0 hext0 hev0
      obtain ⟨h1Lt, hwf1, hext1, hev1⟩ := mkBin_spec hwf0 bop
        (Nat.lt_of_lt_of_le ha1 hext0.1) (Nat.lt_of_lt_of_le hb1 hext0.1) init
      generalize hmk1 : dag0.mkBin bop a.l1 b.l1 = r1 at hst h1Lt hwf1 hext1 hev1
      rcases r1 with ⟨n1, dag1⟩
      dsimp only at hst h1Lt hwf1 hext1 hev1
      obtain ⟨h2Lt, hwf2, hext2, hev2⟩ := mkBin_spec hwf1 bop
        (Nat.lt_of_lt_of_le ha2 (hext0.trans hext1).1) (Nat.lt_of_lt_of_le hb2 (hext0.trans hext1).1) init
      generalize hmk2 : dag1.mkBin bop a.l2 b.l2 = r2 at hst h2Lt hwf2 hext2 hev2
      rcases r2 with ⟨n2, dag2⟩
      dsimp only at hst h2Lt hwf2 hext2 hev2
      obtain ⟨h3Lt, hwf3, hext3, hev3⟩ := mkBin_spec hwf2 bop
        (Nat.lt_of_lt_of_le ha3 ((hext0.trans hext1).trans hext2).1)
        (Nat.lt_of_lt_of_le hb3 ((hext0.trans hext1).trans hext2).1) init
      generalize hmk3 : dag2.mkBin bop a.l3 b.l3 = r3 at hst h3Lt hwf3 hext3 hev3
      rcases r3 with ⟨n3, dag3⟩
      dsimp only at hst h3Lt hwf3 hext3 hev3
      have hextAll : DagExtends st.dag dag3 := ((hext0.trans hext1).trans hext2).trans hext3
      have hvb := vecBinOp_pack4U32 hbop
        ⟨(LaneDag.eval st.dag init).getD a.l0 0, (LaneDag.eval st.dag init).getD a.l1 0,
         (LaneDag.eval st.dag init).getD a.l2 0, (LaneDag.eval st.dag init).getD a.l3 0⟩
        ⟨(LaneDag.eval st.dag init).getD b.l0 0, (LaneDag.eval st.dag init).getD b.l1 0,
         (LaneDag.eval st.dag init).getD b.l2 0, (LaneDag.eval st.dag init).getD b.l3 0⟩
      dsimp only at hvb
      have hpack : op.apply
          (pack4U32 ((LaneDag.eval st.dag init).getD a.l0 0) ((LaneDag.eval st.dag init).getD a.l1 0)
            ((LaneDag.eval st.dag init).getD a.l2 0) ((LaneDag.eval st.dag init).getD a.l3 0))
          (pack4U32 ((LaneDag.eval st.dag init).getD b.l0 0) ((LaneDag.eval st.dag init).getD b.l1 0)
            ((LaneDag.eval st.dag init).getD b.l2 0) ((LaneDag.eval st.dag init).getD b.l3 0)) =
          pack4U32
            ((LaneDag.eval dag3 init).getD n0 0) ((LaneDag.eval dag3 init).getD n1 0)
            ((LaneDag.eval dag3 init).getD n2 0) ((LaneDag.eval dag3 init).getD n3 0) := by
        rw [hvb]
        congr 1
        · rw [eval_getD_extends ((hext1.trans hext2).trans hext3) init h0Lt, hev0]
        · rw [eval_getD_extends (hext2.trans hext3) init h1Lt, hev1,
            eval_getD_extends hext0 init ha1, eval_getD_extends hext0 init hb1]
        · rw [eval_getD_extends hext3 init h2Lt, hev2,
            eval_getD_extends (hext0.trans hext1) init ha2, eval_getD_extends (hext0.trans hext1) init hb2]
        · rw [hev3,
            eval_getD_extends ((hext0.trans hext1).trans hext2) init ha3,
            eval_getD_extends ((hext0.trans hext1).trans hext2) init hb3]
      have hex : VecInst.exec ρ xmms mem ctx (.vbin op dst src) =
          some (ρ, xmms.set dst (some (op.apply
            (pack4U32 ((LaneDag.eval st.dag init).getD a.l0 0) ((LaneDag.eval st.dag init).getD a.l1 0)
              ((LaneDag.eval st.dag init).getD a.l2 0) ((LaneDag.eval st.dag init).getD a.l3 0))
            (pack4U32 ((LaneDag.eval st.dag init).getD b.l0 0) ((LaneDag.eval st.dag init).getD b.l1 0)
              ((LaneDag.eval st.dag init).getD b.l2 0) ((LaneDag.eval st.dag init).getD b.l3 0)))), mem) := by
        simp only [VecInst.exec, bind, Option.bind_some, pure, hxa, hxb]
      exact mkXmmStep (row := ⟨n0, n1, n2, n3⟩) hex hwf3 hextAll
        (fun l => by
          rcases l with ⟨l, hl⟩; match l, hl with
          | 0, _ => exact Nat.lt_of_lt_of_le h0Lt ((hext1.trans hext2).trans hext3).1
          | 1, _ => exact Nat.lt_of_lt_of_le h1Lt (hext2.trans hext3).1
          | 2, _ => exact Nat.lt_of_lt_of_le h2Lt hext3.1
          | 3, _ => exact h3Lt)
        hpack hinv.dstRrSize hinv.srcRmSize hst.symm
  | vshift op dst imm =>
      simp only [symStepVecMulti, bind, Option.bind_eq_some_iff, Option.some.injEq, guard, pure] at hsym
      obtain ⟨_, hk, a, hga, hst⟩ := hsym
      have hkLt : imm.toNat < 32 := by simpa using hk
      have hmod : imm.toNat % 32 = imm.toNat := Nat.mod_eq_of_lt hkLt
      obtain ⟨haLt, hxa⟩ := hinv.xmmsMatch dst a hga
      have ha0 : a.l0 < st.dag.size := haLt ⟨0, by decide⟩
      have ha1 : a.l1 < st.dag.size := haLt ⟨1, by decide⟩
      have ha2 : a.l2 < st.dag.size := haLt ⟨2, by decide⟩
      have ha3 : a.l3 < st.dag.size := haLt ⟨3, by decide⟩
      cases op with
      | pslld =>
          dsimp only at hst
          obtain ⟨h0Lt, hwf0, hext0, hev0⟩ := mkShl_spec hinv.wf ha0 imm.toNat init
          generalize hmk0 : st.dag.mkShl a.l0 imm.toNat = r0 at hst h0Lt hwf0 hext0 hev0
          rcases r0 with ⟨n0, dag0⟩
          dsimp only at hst h0Lt hwf0 hext0 hev0
          obtain ⟨h1Lt, hwf1, hext1, hev1⟩ := mkShl_spec hwf0 (Nat.lt_of_lt_of_le ha1 hext0.1) imm.toNat init
          generalize hmk1 : dag0.mkShl a.l1 imm.toNat = r1 at hst h1Lt hwf1 hext1 hev1
          rcases r1 with ⟨n1, dag1⟩
          dsimp only at hst h1Lt hwf1 hext1 hev1
          obtain ⟨h2Lt, hwf2, hext2, hev2⟩ := mkShl_spec hwf1 (Nat.lt_of_lt_of_le ha2 (hext0.trans hext1).1) imm.toNat init
          generalize hmk2 : dag1.mkShl a.l2 imm.toNat = r2 at hst h2Lt hwf2 hext2 hev2
          rcases r2 with ⟨n2, dag2⟩
          dsimp only at hst h2Lt hwf2 hext2 hev2
          obtain ⟨h3Lt, hwf3, hext3, hev3⟩ := mkShl_spec hwf2 (Nat.lt_of_lt_of_le ha3 ((hext0.trans hext1).trans hext2).1) imm.toNat init
          generalize hmk3 : dag2.mkShl a.l3 imm.toNat = r3 at hst h3Lt hwf3 hext3 hev3
          rcases r3 with ⟨n3, dag3⟩
          dsimp only at hst h3Lt hwf3 hext3 hev3
          have hpack := vecShiftOp_pack4U32 .pslld
            ⟨(LaneDag.eval st.dag init).getD a.l0 0, (LaneDag.eval st.dag init).getD a.l1 0,
             (LaneDag.eval st.dag init).getD a.l2 0, (LaneDag.eval st.dag init).getD a.l3 0⟩ hkLt
          dsimp only at hpack
          have hex : VecInst.exec ρ xmms mem ctx (.vshift .pslld dst imm) =
              some (ρ, xmms.set dst (some (X86.VecShiftOp.pslld.apply
                (pack4U32 ((LaneDag.eval st.dag init).getD a.l0 0) ((LaneDag.eval st.dag init).getD a.l1 0)
                  ((LaneDag.eval st.dag init).getD a.l2 0) ((LaneDag.eval st.dag init).getD a.l3 0)) imm)), mem) := by
            simp only [VecInst.exec, bind, Option.bind_some, pure, hxa]
          exact mkXmmStep (row := ⟨n0, n1, n2, n3⟩) hex hwf3 (((hext0.trans hext1).trans hext2).trans hext3)
            (fun l => by
              rcases l with ⟨l, hl⟩; match l, hl with
              | 0, _ => exact Nat.lt_of_lt_of_le h0Lt ((hext1.trans hext2).trans hext3).1
              | 1, _ => exact Nat.lt_of_lt_of_le h1Lt (hext2.trans hext3).1
              | 2, _ => exact Nat.lt_of_lt_of_le h2Lt hext3.1
              | 3, _ => exact h3Lt)
            (by
              rw [hpack]; congr 1
              · rw [eval_getD_extends ((hext1.trans hext2).trans hext3) init h0Lt, hev0, hmod]
              · rw [eval_getD_extends (hext2.trans hext3) init h1Lt, hev1, eval_getD_extends hext0 init ha1, hmod]
              · rw [eval_getD_extends hext3 init h2Lt, hev2, eval_getD_extends (hext0.trans hext1) init ha2, hmod]
              · rw [hev3, eval_getD_extends ((hext0.trans hext1).trans hext2) init ha3, hmod])
            hinv.dstRrSize hinv.srcRmSize hst.symm
      | psrld =>
          dsimp only at hst
          obtain ⟨h0Lt, hwf0, hext0, hev0⟩ := mkShr_spec hinv.wf ha0 imm.toNat init
          generalize hmk0 : st.dag.mkShr a.l0 imm.toNat = r0 at hst h0Lt hwf0 hext0 hev0
          rcases r0 with ⟨n0, dag0⟩
          dsimp only at hst h0Lt hwf0 hext0 hev0
          obtain ⟨h1Lt, hwf1, hext1, hev1⟩ := mkShr_spec hwf0 (Nat.lt_of_lt_of_le ha1 hext0.1) imm.toNat init
          generalize hmk1 : dag0.mkShr a.l1 imm.toNat = r1 at hst h1Lt hwf1 hext1 hev1
          rcases r1 with ⟨n1, dag1⟩
          dsimp only at hst h1Lt hwf1 hext1 hev1
          obtain ⟨h2Lt, hwf2, hext2, hev2⟩ := mkShr_spec hwf1 (Nat.lt_of_lt_of_le ha2 (hext0.trans hext1).1) imm.toNat init
          generalize hmk2 : dag1.mkShr a.l2 imm.toNat = r2 at hst h2Lt hwf2 hext2 hev2
          rcases r2 with ⟨n2, dag2⟩
          dsimp only at hst h2Lt hwf2 hext2 hev2
          obtain ⟨h3Lt, hwf3, hext3, hev3⟩ := mkShr_spec hwf2 (Nat.lt_of_lt_of_le ha3 ((hext0.trans hext1).trans hext2).1) imm.toNat init
          generalize hmk3 : dag2.mkShr a.l3 imm.toNat = r3 at hst h3Lt hwf3 hext3 hev3
          rcases r3 with ⟨n3, dag3⟩
          dsimp only at hst h3Lt hwf3 hext3 hev3
          have hpack := vecShiftOp_pack4U32 .psrld
            ⟨(LaneDag.eval st.dag init).getD a.l0 0, (LaneDag.eval st.dag init).getD a.l1 0,
             (LaneDag.eval st.dag init).getD a.l2 0, (LaneDag.eval st.dag init).getD a.l3 0⟩ hkLt
          dsimp only at hpack
          have hex : VecInst.exec ρ xmms mem ctx (.vshift .psrld dst imm) =
              some (ρ, xmms.set dst (some (X86.VecShiftOp.psrld.apply
                (pack4U32 ((LaneDag.eval st.dag init).getD a.l0 0) ((LaneDag.eval st.dag init).getD a.l1 0)
                  ((LaneDag.eval st.dag init).getD a.l2 0) ((LaneDag.eval st.dag init).getD a.l3 0)) imm)), mem) := by
            simp only [VecInst.exec, bind, Option.bind_some, pure, hxa]
          exact mkXmmStep (row := ⟨n0, n1, n2, n3⟩) hex hwf3 (((hext0.trans hext1).trans hext2).trans hext3)
            (fun l => by
              rcases l with ⟨l, hl⟩; match l, hl with
              | 0, _ => exact Nat.lt_of_lt_of_le h0Lt ((hext1.trans hext2).trans hext3).1
              | 1, _ => exact Nat.lt_of_lt_of_le h1Lt (hext2.trans hext3).1
              | 2, _ => exact Nat.lt_of_lt_of_le h2Lt hext3.1
              | 3, _ => exact h3Lt)
            (by
              rw [hpack]; congr 1
              · rw [eval_getD_extends ((hext1.trans hext2).trans hext3) init h0Lt, hev0, hmod]
              · rw [eval_getD_extends (hext2.trans hext3) init h1Lt, hev1, eval_getD_extends hext0 init ha1, hmod]
              · rw [eval_getD_extends hext3 init h2Lt, hev2, eval_getD_extends (hext0.trans hext1) init ha2, hmod]
              · rw [hev3, eval_getD_extends ((hext0.trans hext1).trans hext2) init ha3, hmod])
            hinv.dstRrSize hinv.srcRmSize hst.symm
  | vpshufd dst src imm =>
      simp only [symStepVecMulti, bind, Option.bind_eq_some_iff, Option.some.injEq] at hsym
      obtain ⟨a, hga, rfl⟩ := hsym
      obtain ⟨haLt, hxa⟩ := hinv.xmmsMatch src a hga
      have hsh := vecShuf32_pack4U32
        ⟨(LaneDag.eval st.dag init).getD a.l0 0, (LaneDag.eval st.dag init).getD a.l1 0,
         (LaneDag.eval st.dag init).getD a.l2 0, (LaneDag.eval st.dag init).getD a.l3 0⟩ imm
      have hget : ∀ i : Fin 4,
          (Row4.mk ((LaneDag.eval st.dag init).getD a.l0 0) ((LaneDag.eval st.dag init).getD a.l1 0)
            ((LaneDag.eval st.dag init).getD a.l2 0) ((LaneDag.eval st.dag init).getD a.l3 0)).get i =
          (LaneDag.eval st.dag init).getD (a.get i) 0 := by
        intro i; rcases i with ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      have hex : VecInst.exec ρ xmms mem ctx (.vpshufd dst src imm) =
          some (ρ, xmms.set dst (some (vecShuf32
            (pack4U32 ((LaneDag.eval st.dag init).getD a.l0 0) ((LaneDag.eval st.dag init).getD a.l1 0)
              ((LaneDag.eval st.dag init).getD a.l2 0) ((LaneDag.eval st.dag init).getD a.l3 0)) (X86.signExtend8 imm))), mem) := by
        simp only [VecInst.exec, bind, Option.bind_some, pure, hxa]
      exact mkXmmStep hex hinv.wf (DagExtends.refl _)
        (fun l => by rcases l with ⟨l, hl⟩; match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ => exact haLt _)
        (by dsimp only at hsh ⊢; rw [hsh, hget, hget, hget, hget]) hinv.dstRrSize hinv.srcRmSize rfl
  | _ => simp [symStepVecMulti] at hsym

private theorem symStepVecMulti_mono {L : MultiLayout} {st st' : SymVecMulti} {vi : VecInst VReg}
    (hrr : st.dstReadRows.size = L.dstRows.size)
    (hwr : st.dstWriteRows.size = L.dstRows.size)
    (hsm : st.srcReadMask.size = L.srcCount)
    (h : symStepVecMulti L st vi = some st') :
    st'.dstReadRows.size = L.dstRows.size ∧
    st'.dstWriteRows.size = L.dstRows.size ∧
    st'.srcReadMask.size = L.srcCount ∧
    (∀ r < L.dstRows.size, st.dstReadRows[r]! = true → st'.dstReadRows[r]! = true) ∧
    (∀ r < L.dstRows.size, st.dstWriteRows[r]! = true → st'.dstWriteRows[r]! = true) ∧
    (∀ k < L.srcCount, st.srcReadMask[k]! = true → st'.srcReadMask[k]! = true) ∧
    (st.srcLoadAfterDstStore = true → st'.srcLoadAfterDstStore = true) := by
  have hsetMono : ∀ (a : Array Bool) (idx i : Nat), i < a.size → a[i]! = true → (a.set! idx true)[i]! = true := by
    intro a idx i hi ha
    by_cases he : i = idx
    · subst he; exact arr_set_bang_self hi
    · rw [arr_set_bang_ne hi he]; exact ha
  cases vi with
  | vload128 _ src =>
      unfold symStepVecMulti at h
      cases hdr : L.lookupDstRow src with
      | some r =>
          simp only [hdr, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          exact ⟨by simp [hrr], hwr, hsm,
            fun r' hr' h1 => hsetMono _ r r' (hrr ▸ hr') h1,
            fun _ _ => id, fun _ _ => id, id⟩
      | none =>
          simp only [hdr] at h
          cases hsr : L.lookupSrcRow src with
          | none => simp [hsr] at h
          | some k =>
              simp only [hsr, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
              obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h
              refine ⟨hrr, hwr, by simp [hsm], fun _ _ => id, fun _ _ => id, ?_, fun ht => by simp [ht]⟩
              intro k' hk' h1
              have hlt : k' < st.srcReadMask.size := hsm ▸ hk'
              exact hsetMono _ (k + 3) k' (by simpa using hlt)
                (hsetMono _ (k + 2) k' (by simpa using hlt)
                  (hsetMono _ (k + 1) k' (by simpa using hlt)
                    (hsetMono _ k k' hlt h1)))
  | vstore128 _ _ =>
      simp only [symStepVecMulti, bind, Option.bind_eq_some_iff, Option.some.injEq, guard, pure] at h
      obtain ⟨_, _, r, _, _, _, rfl⟩ := h
      exact ⟨hrr, by simp [hwr], hsm, fun _ _ => id,
        fun r' hr' h1 => hsetMono _ r r' (hwr ▸ hr') h1, fun _ _ => id, id⟩
  | vmov _ _ =>
      simp only [symStepVecMulti, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨hrr, hwr, hsm, fun _ _ => id, fun _ _ => id, fun _ _ => id, id⟩
  | vzero _ =>
      simp only [symStepVecMulti, Option.some.injEq] at h; subst h
      exact ⟨hrr, hwr, hsm, fun _ _ => id, fun _ _ => id, fun _ _ => id, id⟩
  | vbin _ _ _ =>
      simp only [symStepVecMulti, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, _, _, _, _, hEq⟩ := h; subst hEq
      exact ⟨hrr, hwr, hsm, fun _ _ => id, fun _ _ => id, fun _ _ => id, id⟩
  | vshift _ _ _ =>
      simp only [symStepVecMulti, bind, Option.bind_eq_some_iff, Option.some.injEq, guard, pure] at h
      obtain ⟨_, _, _, _, hEq⟩ := h; subst hEq
      exact ⟨hrr, hwr, hsm, fun _ _ => id, fun _ _ => id, fun _ _ => id, id⟩
  | vpshufd _ _ _ =>
      simp only [symStepVecMulti, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨hrr, hwr, hsm, fun _ _ => id, fun _ _ => id, fun _ _ => id, id⟩
  | _ => simp [symStepVecMulti] at h

private theorem mem_eq_of_dstRows {rowOffs : Array Int32} {dstP : Word} {m1 m2 : Memory}
    (hr : m1.readable = m2.readable) (hw : m1.writable = m2.writable)
    (hout : ∀ p : Word,
      (∀ r < rowOffs.size, ∀ b < 16, p ≠ dstP + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat b) →
      m1.bytes p = m2.bytes p)
    (hrows : ∀ r < rowOffs.size, ∀ l : Fin 4,
      (m1.read .w32 (dstP + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * l.val))).toUInt32 =
      (m2.read .w32 (dstP + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * l.val))).toUInt32) :
    m1 = m2 := by
  cases m1; cases m2; simp only at hr hw; subst hr hw; congr 1; funext p
  by_cases hin : ∃ r < rowOffs.size, ∃ b < 16, p = dstP + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat b
  · obtain ⟨r, hr', b, hb, rfl⟩ := hin
    have hbyte := read32_bytes_eq (hrows r hr' ⟨b / 4, by omega⟩) (Nat.mod_lt b (by decide))
    have haddr : dstP + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat (4 * (b / 4)) + UInt64.ofNat (b % 4) =
        dstP + X86.signExtend32 (rowOffs[r]!).toUInt32 + UInt64.ofNat b := by
      rw [UInt64.add_assoc, ← UInt64.ofNat_add]; congr 2; omega
    rwa [haddr] at hbyte
  · exact hout p fun r hr' b hb heq => hin ⟨r, hr', b, hb, heq⟩

/-- **Main multi-base translation-validation soundness theorem**:
If `validateMultiSlice L slice vec dead = some needsGuard` and `slice` succeeds
on `(ρ₀, mem₀, ctx)` producing `(ρ', mem')`, then:
1. `L.dst` (and `L.src` when `L.srcCount ≠ 0`) evaluate cleanly in `ρ₀` and `σ₀`
   to the same `dstP`, `srcP`.
2. Whenever `needsGuard = false` OR `DstSrcDisjoint L dstP srcP`, executing `vec`
   on `(σ₀, xmms₀, mem₀, ctx)` succeeds with the exact same `mem'` and `EnvEq D ρ' σ₀`. -/
theorem validateMultiSlice_sound {L : MultiLayout} {slice : List (Inst VReg)}
    {vec : List (VecInst VReg)} {dead D : List VReg} {needsGuard : Bool}
    (hval : validateMultiSlice L slice vec dead = some needsGuard)
    (hsub : ∀ d ∈ dead, d ∈ D)
    (hdstAv : ∀ r ∈ L.dst.uses, r ∉ D)
    (hsrcAv : L.srcCount ≠ 0 → ∀ r ∈ L.src.uses, r ∉ D)
    {ρ₀ σ₀ ρ' : Env} {mem₀ mem' : Memory} {ctx : Word} {xmms₀ : X86.Xmms}
    (hxmSz : xmms₀.size = 16)
    (heq : EnvEq D ρ₀ σ₀)
    (hex : execSeq ρ₀ mem₀ ctx slice = some (ρ', mem')) :
    ∃ dstP srcP,
      evalPrefix ρ₀ ctx L.dst = some dstP ∧ evalPrefix σ₀ ctx L.dst = some dstP ∧
      (L.srcCount ≠ 0 → evalPrefix ρ₀ ctx L.src = some srcP ∧ evalPrefix σ₀ ctx L.src = some srcP) ∧
      ((needsGuard = false ∨ DstSrcDisjoint L dstP srcP) →
        ∃ xmms', execVecSeq σ₀ xmms₀ mem₀ ctx vec = some (σ₀, xmms', mem') ∧
          xmms'.size = 16 ∧ EnvEq D ρ' σ₀) := by
  unfold validateMultiSlice at hval
  simp only [bind, guard, pure, Option.bind_eq_some_iff, Option.some.injEq] at hval
  obtain ⟨_, hok, _, hdstS, _, hsrcS, _, hdIn, _, _, sc, hsc, vc, hvc,
          _, hdstU, _, hsrcU, _, hdstOk, _, hsrcOk, rfl⟩ := hval
  have hok' : L.ok = true := by cases h : L.ok <;> simp [h] at hok ⊢
  have hdstSafe : ∀ i ∈ slice, ∀ r ∈ L.dst.uses, r ∉ i.defs := by
    have h1 : L.dst.safe slice dead = true := by cases h : L.dst.safe slice dead <;> simp [h] at hdstS ⊢
    simp only [AddrPrefix.safe, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
    intro i hi r hr hmem
    have h2 := (h1 r hr).2 i hi
    rw [List.contains_iff_mem.2 hmem] at h2; cases h2
  have hsrcSafe : L.srcCount ≠ 0 → ∀ i ∈ slice, ∀ r ∈ L.src.uses, r ∉ i.defs := by
    intro hnz
    have h1 : (L.srcCount == 0 || L.src.safe slice dead) = true := by
      cases h : (L.srcCount == 0 || L.src.safe slice dead) <;> simp [h] at hsrcS ⊢
    simp only [Bool.or_eq_true, beq_iff_eq, hnz, false_or, AddrPrefix.safe, List.all_eq_true,
      Bool.and_eq_true, Bool.not_eq_true'] at h1
    intro i hi r hr hmem
    have h2 := (h1 r hr).2 i hi
    rw [List.contains_iff_mem.2 hmem] at h2; cases h2
  have hdIn' : ∀ i ∈ slice, ∀ d ∈ i.defs, d ∈ dead := by
    have h1 : defsInDead slice dead = true := by cases h : defsInDead slice dead <;> simp [h] at hdIn ⊢
    simp only [defsInDead, List.all_eq_true, List.contains_iff_mem] at h1
    exact h1
  have hdstU' : ∃ r < L.dstRows.size, ∃ l : Fin 4,
      (sc.dstReadMask[r]!).get l = true ∨ (sc.dstWriteMask[r]!).get l = true := by
    have h1 : ((List.range L.dstRows.size).any fun r =>
        let rm := sc.dstReadMask.getD r ⟨false, false, false, false⟩
        let wm := sc.dstWriteMask.getD r ⟨false, false, false, false⟩
        rm.l0 || rm.l1 || rm.l2 || rm.l3 || wm.l0 || wm.l1 || wm.l2 || wm.l3) = true := by
      split at hdstU
      · assumption
      · cases hdstU
    simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true] at h1
    obtain ⟨r, hr, hbits⟩ := h1
    refine ⟨r, hr, ?_⟩
    have hrmEq : sc.dstReadMask.getD r ⟨false, false, false, false⟩ = sc.dstReadMask[r]! := by
      rw [Array.getElem!_eq_getD]; rfl
    have hwmEq : sc.dstWriteMask.getD r ⟨false, false, false, false⟩ = sc.dstWriteMask[r]! := by
      rw [Array.getElem!_eq_getD]; rfl
    rw [hrmEq, hwmEq] at hbits
    rcases hbits with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact ⟨⟨0, by decide⟩, .inl h⟩
    · exact ⟨⟨1, by decide⟩, .inl h⟩
    · exact ⟨⟨2, by decide⟩, .inl h⟩
    · exact ⟨⟨3, by decide⟩, .inl h⟩
    · exact ⟨⟨0, by decide⟩, .inr h⟩
    · exact ⟨⟨1, by decide⟩, .inr h⟩
    · exact ⟨⟨2, by decide⟩, .inr h⟩
    · exact ⟨⟨3, by decide⟩, .inr h⟩
  have hsrcU' : L.srcCount ≠ 0 → ∃ k < L.srcCount, sc.srcReadMask[k]! = true := by
    intro hnz
    have h1 : ((L.srcCount == 0) || (List.range L.srcCount).any fun k => sc.srcReadMask.getD k false) = true := by
      split at hsrcU
      · assumption
      · cases hsrcU
    simp only [Bool.or_eq_true, beq_iff_eq, hnz, false_or, List.any_eq_true, List.mem_range] at h1
    obtain ⟨k, hk, hbit⟩ := h1
    exact ⟨k, hk, by rw [Array.getElem!_eq_getD]; exact hbit⟩
  obtain ⟨⟨dstP, hdstP⟩, hsrcPEx⟩ := prefixes_defined_of_scalar hdstSafe hsrcSafe hsc hex hdstU' hsrcU'
  have hdstPσ : evalPrefix σ₀ ctx L.dst = some dstP := by
    rw [← evalPrefix_congr (fun r hr => heq r (hdstAv r hr))]; exact hdstP
  have ⟨srcP, hsrcP, hsrcPσ⟩ : ∃ srcP,
      (L.srcCount ≠ 0 → evalPrefix ρ₀ ctx L.src = some srcP) ∧
      (L.srcCount ≠ 0 → evalPrefix σ₀ ctx L.src = some srcP) := by
    by_cases hnz : L.srcCount = 0
    · exact ⟨0, fun h => absurd hnz h, fun h => absurd hnz h⟩
    · obtain ⟨sp, hsp⟩ := hsrcPEx hnz
      refine ⟨sp, fun _ => hsp, fun _ => ?_⟩
      rw [← evalPrefix_congr (fun r hr => heq r (hsrcAv hnz r hr))]; exact hsp
  refine ⟨dstP, srcP, hdstP, hdstPσ, fun hnz => ⟨hsrcP hnz, hsrcPσ hnz⟩, ?_⟩
  intro hGuardOk
  have hDisjSc : sc.srcReadAfterDstWrite = true → DstSrcDisjoint L dstP srcP := by
    intro hsr
    rcases hGuardOk with hng | hd
    · by_cases hnz : L.srcCount = 0
      · intro _ _ _ _ k hk; omega
      · have : (L.srcCount != 0 && (sc.srcReadAfterDstWrite || vc.srcLoadAfterDstStore)) = true := by
          simp [hnz, hsr]
        rw [this] at hng; cases hng
    · exact hd
  have hDisjVc : vc.srcLoadAfterDstStore = true → DstSrcDisjoint L dstP srcP := by
    intro hvl
    rcases hGuardOk with hng | hd
    · by_cases hnz : L.srcCount = 0
      · intro _ _ _ _ k hk; omega
      · have : (L.srcCount != 0 && (sc.srcReadAfterDstWrite || vc.srcLoadAfterDstStore)) = true := by
          simp [hnz, hvl]
        rw [this] at hng; cases hng
    · exact hd
  let init : Nat → Fin 4 → UInt32 := fun r l =>
    if r < L.dstRows.size then
      (mem₀.read .w32 (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32 + UInt64.ofNat (4 * l.val))).toUInt32
    else
      (mem₀.read .w32 (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (4 * (r - L.dstRows.size)))).toUInt32
  have hscSound : ∀ (is : List (Inst VReg)) (st st' : SymScalarMulti) (ρ ρ'' : Env) (mem mem'' : Memory),
      (∀ i ∈ is, ∀ r ∈ L.dst.uses, r ∉ i.defs) →
      (L.srcCount ≠ 0 → ∀ i ∈ is, ∀ r ∈ L.src.uses, r ∉ i.defs) →
      (∀ i ∈ is, ∀ d ∈ i.defs, d ∈ dead) →
      (st'.srcReadAfterDstWrite = true → DstSrcDisjoint L dstP srcP) →
      ScalarInvMulti L dead ρ₀ mem₀ ctx init dstP srcP ρ mem st →
      is.foldlM (symStepScalarMulti L) st = some st' →
      execSeq ρ mem ctx is = some (ρ'', mem'') →
      ScalarInvMulti L dead ρ₀ mem₀ ctx init dstP srcP ρ'' mem'' st' ∧
        DagExtends st.dag st'.dag := by
    intro is
    induction is with
    | nil =>
        intro st st' ρ ρ'' mem mem'' _ _ _ _ hinv hs he
        simp only [List.foldlM_nil, pure, Option.some.injEq] at hs; subst hs
        simp only [execSeq, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he; exact ⟨hinv, DagExtends.refl _⟩
    | cons x xs ih =>
        intro st st' ρ ρ'' mem mem'' hds hss hdi hdj hinv hs he
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hs
        obtain ⟨stm, hm, hrest⟩ := hs
        simp only [execSeq, bind, Option.bind_eq_some_iff] at he
        obtain ⟨⟨ρm, mm⟩, hex1, hexRest⟩ := he
        have hmonoRest : ∀ (ys : List (Inst VReg)) (s0 s1 : SymScalarMulti),
            ys.foldlM (symStepScalarMulti L) s0 = some s1 →
            s0.srcReadAfterDstWrite = true → s1.srcReadAfterDstWrite = true := by
          intro ys; induction ys with
          | nil =>
              intro s0 s1 hf; simp only [List.foldlM_nil, pure, Option.some.injEq] at hf; subst hf; exact id
          | cons y ys' ihy =>
              intro s0 s1 hf htrue
              simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
              obtain ⟨s2, h1, h2⟩ := hf
              exact ihy s2 s1 h2 (symStepScalarMulti_mono h1 htrue)
        obtain ⟨hinv1, hext1⟩ :=
          symStepScalarMulti_sound hok' (hds x List.mem_cons_self)
            (fun hnz => hss hnz x List.mem_cons_self) (hdi x List.mem_cons_self)
            (fun h => hdj (hmonoRest xs stm st' hrest h)) hinv hm hex1
        obtain ⟨hinv2, hext2⟩ :=
          ih stm st' ρm ρ'' mm mem''
            (fun i hi => hds i (List.mem_cons_of_mem _ hi))
            (fun hnz i hi => hss hnz i (List.mem_cons_of_mem _ hi))
            (fun i hi => hdi i (List.mem_cons_of_mem _ hi))
            hdj hinv1 hrest hexRest
        exact ⟨hinv2, hext1.trans hext2⟩
  have hinitSpec := initMultiDag_spec L.dstRows.size L.srcCount init
  unfold symExecScalarMulti at hsc
  unfold symExecVecMulti at hvc
  rcases hinitM : initMultiDag L.dstRows.size L.srcCount with ⟨dag0, dstRows0, srcNodes0⟩
  rw [hinitM] at hinitSpec hsc hvc
  obtain ⟨hwf0, hdstSz0, hsrcSz0, hdstR0, hsrcN0⟩ := hinitSpec
  have hrepRow : ∀ (n r : Nat) (l : Fin 4), r < n →
      ((Array.replicate n (Row4.mk false false false false))[r]!).get l = false := by
    intro n r l hr
    have heq : (Array.replicate n (Row4.mk false false false false))[r]! = Row4.mk false false false false := by
      simp [hr]
    rw [heq]; rcases l with ⟨l, hl⟩; match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have hrepBool : ∀ (n k : Nat), k < n → (Array.replicate n false)[k]! = false := by
    intro n k hk
    simp [hk]
  have hinvSc0 : ScalarInvMulti L dead ρ₀ mem₀ ctx init dstP srcP ρ₀ mem₀
      { dag := dag0, regs := [], dstMem := dstRows0, srcNodes := srcNodes0,
        dstReadMask := Array.replicate L.dstRows.size (Row4.mk false false false false),
        dstWriteMask := Array.replicate L.dstRows.size (Row4.mk false false false false),
        srcReadMask := Array.replicate L.srcCount false,
        seenDstWrite := false, srcReadAfterDstWrite := false } := {
    wf := hwf0
    dstMemSize := hdstSz0
    srcNodesSize := hsrcSz0
    dstRmSize := by simp
    dstWmSize := by simp
    srcRmSize := by simp
    perms := ⟨rfl, rfl⟩
    dstPres := hdstP
    srcPres := hsrcP
    outside := fun _ _ => rfl
    unwritten := fun _ => rfl
    dstRows := fun r hr l => by
      obtain ⟨hlt, hev⟩ := hdstR0 r hr l
      exact ⟨hlt, by rw [hev]; simp [init, hr]⟩
    srcNodesOk := fun k hk => by
      obtain ⟨hlt, hev⟩ := hsrcN0 k hk
      have hnot : ¬(L.dstRows.size + k < L.dstRows.size) := by omega
      exact ⟨hlt, by rw [hev]; simp [init, hnot]⟩
    regs := fun _ _ h => by cases h
    dstRmOk := fun r hr l h => by rw [hrepRow _ r l hr] at h; cases h
    dstWmOk := fun r hr l h => by rw [hrepRow _ r l hr] at h; cases h
    srcRmOk := fun k hk h => by rw [hrepBool _ k hk] at h; cases h
    envDead := fun _ _ => rfl
  }
  obtain ⟨hinvSc, hextSc⟩ := hscSound slice _ sc ρ₀ ρ' mem₀ mem' hdstSafe hsrcSafe hdIn' hDisjSc hinvSc0 hsc hex
  have hdstOk' : ∀ r < L.dstRows.size,
      (!vc.dstReadRows[r]! || (sc.dstReadMask[r]!).allBool) = true ∧
      (!vc.dstWriteRows[r]! || (sc.dstWriteMask[r]!).allBool) = true ∧
      sc.dstMem[r]! = vc.dstMem[r]! := by
    have h1 : ((List.range L.dstRows.size).all fun r =>
        (!vc.dstReadRows.getD r false || (sc.dstReadMask.getD r ⟨false, false, false, false⟩).allBool) &&
        (!vc.dstWriteRows.getD r false || (sc.dstWriteMask.getD r ⟨false, false, false, false⟩).allBool) &&
        match sc.dstMem[r]?, vc.dstMem[r]? with | some sr, some vr => sr == vr | _, _ => false) = true := by
      split at hdstOk
      · assumption
      · cases hdstOk
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at h1
    intro r hr
    obtain ⟨⟨h1a, h1b⟩, h1c⟩ := h1 r hr
    have hrrEq : vc.dstReadRows.getD r false = vc.dstReadRows[r]! := by rw [Array.getElem!_eq_getD]; rfl
    have hrmEq : sc.dstReadMask.getD r ⟨false, false, false, false⟩ = sc.dstReadMask[r]! := by rw [Array.getElem!_eq_getD]; rfl
    have hwrEq : vc.dstWriteRows.getD r false = vc.dstWriteRows[r]! := by rw [Array.getElem!_eq_getD]; rfl
    have hwmEq : sc.dstWriteMask.getD r ⟨false, false, false, false⟩ = sc.dstWriteMask[r]! := by rw [Array.getElem!_eq_getD]; rfl
    rw [hrrEq, hrmEq] at h1a
    rw [hwrEq, hwmEq] at h1b
    refine ⟨h1a, h1b, ?_⟩
    cases hs1 : sc.dstMem[r]? with
    | none => simp [hs1] at h1c
    | some sr =>
        cases hv1 : vc.dstMem[r]? with
        | none => simp [hs1, hv1] at h1c
        | some vr =>
            simp only [hs1, hv1] at h1c
            have hsrEq : sr = vr := by
              cases sr; cases vr
              have h1c' : (_ == _ && (_ == _ && (_ == _ && _ == _))) = true := h1c
              simp only [Bool.and_eq_true, beq_iff_eq] at h1c'
              rw [h1c'.1, h1c'.2.1, h1c'.2.2.1, h1c'.2.2.2]
            have hsr' : sc.dstMem[r]! = sr := by
              rw [Array.getElem!_eq_getD, Array.getD]
              split
              · rename_i hlt; simp only [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hs1; exact hs1
              · rename_i hlt; simp [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hs1
            have hvr' : vc.dstMem[r]! = vr := by
              rw [Array.getElem!_eq_getD, Array.getD]
              split
              · rename_i hlt; simp only [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hv1; exact hv1
              · rename_i hlt; simp [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hv1
            rw [hsr', hvr', hsrEq]
  have hsrcOk' : ∀ k < L.srcCount, vc.srcReadMask[k]! = true → sc.srcReadMask[k]! = true := by
    have h1 : ((List.range L.srcCount).all fun k => !vc.srcReadMask.getD k false || sc.srcReadMask.getD k false) = true := by
      split at hsrcOk
      · assumption
      · cases hsrcOk
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h1
    intro k hk hv
    have h2 := h1 k hk
    have hvEq : vc.srcReadMask.getD k false = vc.srcReadMask[k]! := by rw [Array.getElem!_eq_getD]; rfl
    have hsEq : sc.srcReadMask.getD k false = sc.srcReadMask[k]! := by rw [Array.getElem!_eq_getD]; rfl
    rw [hvEq, hsEq] at h2
    rcases h2 with h2 | h2
    · rw [hv] at h2; cases h2
    · exact h2
  have hvcDstReadP : ∀ r < L.dstRows.size, vc.dstReadRows[r]! = true →
      Memory.rangeAllowed mem₀.readable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) 16 = true := by
    intro r hr hvr
    have h1 := (hdstOk' r hr).1
    simp only [hvr, Bool.not_true, Bool.false_or, Row4.allBool, Bool.and_eq_true] at h1
    apply rangeAllowed_16_of_4x4
    intro l; rcases l with ⟨lv, hlv⟩
    match lv, hlv with
    | 0, _ => exact hinvSc.dstRmOk r hr ⟨0, by decide⟩ h1.1.1.1
    | 1, _ => exact hinvSc.dstRmOk r hr ⟨1, by decide⟩ h1.1.1.2
    | 2, _ => exact hinvSc.dstRmOk r hr ⟨2, by decide⟩ h1.1.2
    | 3, _ => exact hinvSc.dstRmOk r hr ⟨3, by decide⟩ h1.2
  have hvcDstWriteP : ∀ r < L.dstRows.size, vc.dstWriteRows[r]! = true →
      Memory.rangeAllowed mem₀.writable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) 16 = true := by
    intro r hr hvw
    have h1 := (hdstOk' r hr).2.1
    simp only [hvw, Bool.not_true, Bool.false_or, Row4.allBool, Bool.and_eq_true] at h1
    apply rangeAllowed_16_of_4x4
    intro l; rcases l with ⟨lv, hlv⟩
    match lv, hlv with
    | 0, _ => exact hinvSc.dstWmOk r hr ⟨0, by decide⟩ h1.1.1.1
    | 1, _ => exact hinvSc.dstWmOk r hr ⟨1, by decide⟩ h1.1.1.2
    | 2, _ => exact hinvSc.dstWmOk r hr ⟨2, by decide⟩ h1.1.2
    | 3, _ => exact hinvSc.dstWmOk r hr ⟨3, by decide⟩ h1.2
  have hvcSrcReadP : ∀ k < L.srcCount, vc.srcReadMask[k]! = true →
      Memory.rangeAllowed mem₀.readable
        (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (4 * k)) 4 = true :=
    fun k hk hv => hinvSc.srcRmOk k hk (hsrcOk' k hk hv)
  have hvcMono : ∀ (vis : List (VecInst VReg)) (st st' : SymVecMulti),
      st.dstReadRows.size = L.dstRows.size → st.dstWriteRows.size = L.dstRows.size →
      st.srcReadMask.size = L.srcCount →
      vis.foldlM (symStepVecMulti L) st = some st' →
      (∀ r < L.dstRows.size, st.dstReadRows[r]! = true → st'.dstReadRows[r]! = true) ∧
      (∀ r < L.dstRows.size, st.dstWriteRows[r]! = true → st'.dstWriteRows[r]! = true) ∧
      (∀ k < L.srcCount, st.srcReadMask[k]! = true → st'.srcReadMask[k]! = true) ∧
      (st.srcLoadAfterDstStore = true → st'.srcLoadAfterDstStore = true) := by
    intro vis
    induction vis with
    | nil =>
        intro st st' _ _ _ hf
        simp only [List.foldlM_nil, pure, Option.some.injEq] at hf; subst hf
        exact ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id, id⟩
    | cons v vs ih =>
        intro st st' hrr hwr hsm hf
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
        obtain ⟨stm, hm, hrest⟩ := hf
        obtain ⟨hrr1, hwr1, hsm1, hr1, hw1, hs1, hla1⟩ := symStepVecMulti_mono hrr hwr hsm hm
        obtain ⟨hr2, hw2, hs2, hla2⟩ := ih stm st' hrr1 hwr1 hsm1 hrest
        exact ⟨fun r hr h => hr2 r hr (hr1 r hr h),
               fun r hr h => hw2 r hr (hw1 r hr h),
               fun k hk h => hs2 k hk (hs1 k hk h),
               fun h => hla2 (hla1 h)⟩
  have hvcSound : ∀ (vis : List (VecInst VReg)) (xmms : X86.Xmms) (mem : Memory) (st st' : SymVecMulti),
      VecInvMulti L mem₀ init dstP srcP xmms mem st →
      vis.foldlM (symStepVecMulti L) st = some st' →
      (st'.srcLoadAfterDstStore = true → DstSrcDisjoint L dstP srcP) →
      (∀ r < L.dstRows.size, st'.dstReadRows[r]! = true →
        Memory.rangeAllowed mem₀.readable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) 16 = true) →
      (∀ r < L.dstRows.size, st'.dstWriteRows[r]! = true →
        Memory.rangeAllowed mem₀.writable (dstP + X86.signExtend32 (L.dstRows[r]!).toUInt32) 16 = true) →
      (∀ k < L.srcCount, st'.srcReadMask[k]! = true →
        Memory.rangeAllowed mem₀.readable
          (srcP + X86.signExtend32 L.srcDisp0.toUInt32 + UInt64.ofNat (4 * k)) 4 = true) →
      ∃ xmms' mem', execVecSeq σ₀ xmms mem ctx vis = some (σ₀, xmms', mem') ∧
        VecInvMulti L mem₀ init dstP srcP xmms' mem' st' ∧ DagExtends st.dag st'.dag := by
    intro vis
    induction vis with
    | nil =>
        intro xmms mem st st' hinv hf _ _ _ _
        simp only [List.foldlM_nil, pure, Option.some.injEq] at hf; subst hf
        exact ⟨xmms, mem, rfl, hinv, DagExtends.refl _⟩
    | cons v vs ih =>
        intro xmms mem st st' hinv hf hdj hRP hWP hSP
        simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
        obtain ⟨stm, hm, hrest⟩ := hf
        obtain ⟨hrr1, hwr1, hsm1, _, _, _, _⟩ :=
          symStepVecMulti_mono hinv.dstRrSize hinv.dstWrSize hinv.srcRmSize hm
        obtain ⟨hr2, hw2, hs2, hla2⟩ := hvcMono vs stm st' hrr1 hwr1 hsm1 hrest
        obtain ⟨xmms1, mem1, hex1, hinv1, hext1⟩ :=
          symStepVecMulti_sound hok' hdstPσ hsrcPσ (fun h => hdj (hla2 h)) hinv hm
            (fun r hr h => hRP r hr (hr2 r hr h))
            (fun r hr h => hWP r hr (hw2 r hr h))
            (fun k hk h => hSP k hk (hs2 k hk h))
        obtain ⟨xmms2, mem2, hex2, hinv2, hext2⟩ := ih xmms1 mem1 stm st' hinv1 hrest hdj hRP hWP hSP
        exact ⟨xmms2, mem2, by simp [execVecSeq, hex1, hex2], hinv2, hext1.trans hext2⟩
  have hinvVc0 : VecInvMulti L mem₀ init dstP srcP xmms₀ mem₀
      { dag := sc.dag, xmms := Array.replicate 16 none, dstMem := dstRows0, srcNodes := srcNodes0,
        dstReadRows := Array.replicate L.dstRows.size false,
        dstWriteRows := Array.replicate L.dstRows.size false,
        srcReadMask := Array.replicate L.srcCount false,
        seenDstStore := false, srcLoadAfterDstStore := false } := {
    wf := hinvSc.wf
    xmmsSize := hxmSz
    symXmmsSize := by simp
    dstMemSize := hdstSz0
    srcNodesSize := hsrcSz0
    dstRrSize := by simp
    dstWrSize := by simp
    srcRmSize := by simp
    perms := ⟨rfl, rfl⟩
    outside := fun _ _ => rfl
    unwritten := fun _ => rfl
    dstRows := fun r hr l => by
      obtain ⟨hlt, hev⟩ := hdstR0 r hr l
      exact ⟨Nat.lt_of_lt_of_le hlt hextSc.1, by rw [eval_getD_extends hextSc init hlt, hev]; simp [init, hr]⟩
    srcNodesOk := fun k hk => by
      obtain ⟨hlt, hev⟩ := hsrcN0 k hk
      have hnot : ¬(L.dstRows.size + k < L.dstRows.size) := by omega
      exact ⟨Nat.lt_of_lt_of_le hlt hextSc.1, by rw [eval_getD_extends hextSc init hlt, hev]; simp [init, hnot]⟩
    xmmsMatch := fun x _ hx => by
      have hlt : X86.xmmIndex x < (Array.replicate 16 (none : Option (Row4 Nat))).size := by
        simpa using X86.xmmIndex_lt x
      simp [symXmmGet, Array.getElem?_eq_getElem hlt] at hx
  }
  obtain ⟨xmms', memV, hexV, hinvVc, hextVc⟩ :=
    hvcSound vec xmms₀ mem₀ _ vc hinvVc0 hvc hDisjVc hvcDstReadP hvcDstWriteP hvcSrcReadP
  have hmemEq : memV = mem' := by
    apply mem_eq_of_dstRows (rowOffs := L.dstRows) (dstP := dstP)
    · exact hinvVc.perms.1.trans hinvSc.perms.1.symm
    · exact hinvVc.perms.2.trans hinvSc.perms.2.symm
    · intro p hout; exact (hinvVc.outside p hout).trans (hinvSc.outside p hout).symm
    · intro r hr l
      obtain ⟨hScLt, hScVal⟩ := hinvSc.dstRows r hr l
      obtain ⟨_, hVcVal⟩ := hinvVc.dstRows r hr l
      have hEqRow := (hdstOk' r hr).2.2
      rw [hVcVal, hScVal, ← hEqRow, eval_getD_extends hextVc init hScLt]
  subst hmemEq
  refine ⟨xmms', hexV, hinvVc.xmmsSize, fun u hu => ?_⟩
  rw [hinvSc.envDead u (fun h => hu (hsub u h))]
  exact heq u hu

end IxCC.Xv.Select.Proof.RegSimdMulti
