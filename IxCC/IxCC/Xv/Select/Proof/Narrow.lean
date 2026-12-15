import IxCC.Xv.Select.Proof.Assign
import IxCC.Xv.Select.Narrow

/-!
# Known-zero upper bits: soundness

`argFits_spec`: when `argFits` holds at the site, the argument's Lir value is
below `2 ^ bits` there, given the site's stable values (`Known`). `aluFits_spec`
turns that into `AluFits` for a narrow `and`/`or`/`xor`, and `alu_fits` shows the
32-bit result of such an operation is already below `2 ^ w.bits`, so the
`movzx` the rule would add is the identity. `shift_fits` is the same for a
narrow shift row: its write keeps the destination's (zero) upper bits.
-/

namespace IxCC.Xv.Select.Proof

open IxCC.Lir (VReg Word Env)
open IxCC.X86 (Width)
open IxCC.Xv.Select
open IxCC.Xv.Validate (mergeWrite)

/-! ## Results below a width -/

theorem truncate_toNat_le (w : Width) (z : Word) : (w.truncate z).toNat ≤ z.toNat := by
  rw [X86.Encode.truncate_nat]; exact Nat.mod_le _ _

/-- Every Lir binary operation at width `w` leaves a value below `2 ^ w.bits`. -/
theorem binOp_eval_lt {o : Lir.BinOp} {w : Width} {a b v : Word} (h : o.eval w a b = some v) :
    v.toNat < 2 ^ w.bits := by
  cases o <;> simp only [Lir.BinOp.eval, Lir.sarWord, Lir.rolWord, Lir.rorWord] at h
  case udiv =>
    split at h
    · cases h
    · cases h
      rw [UInt64.toNat_div]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (truncate_lt w a)
  case urem =>
    split at h
    · cases h
    · cases h
      rw [UInt64.toNat_mod]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (truncate_lt w a)
  case rol =>
    cases h
    split
    · exact truncate_lt w a
    · exact truncate_lt w _
  case ror =>
    cases h
    split
    · exact truncate_lt w a
    · exact truncate_lt w _
  all_goals (cases h; exact truncate_lt w _)

theorem and_fits_left {w : Width} {va vb : Word} {n : Nat} (h : va.toNat < 2 ^ n) :
    (w.truncate (va &&& vb)).toNat < 2 ^ n :=
  Nat.lt_of_le_of_lt (Nat.le_trans (truncate_toNat_le w _) (by rw [UInt64.toNat_and]; exact Nat.and_le_left)) h

theorem and_fits_right {w : Width} {va vb : Word} {n : Nat} (h : vb.toNat < 2 ^ n) :
    (w.truncate (va &&& vb)).toNat < 2 ^ n :=
  Nat.lt_of_le_of_lt (Nat.le_trans (truncate_toNat_le w _) (by rw [UInt64.toNat_and]; exact Nat.and_le_right)) h

theorem loadWord_zero_lt {mem : X86.Memory} {w : Width} {addr v : Word}
    (h : Lir.loadWord mem w .zero addr = some v) : v.toNat < 2 ^ w.bits := by
  have := loadWord_read h (Nat.le_refl w.bytes)
  unfold Lir.loadWord at h
  split at h
  · rename_i raw hraw
    simp only [Option.some.injEq] at h
    subst h
    rw [hraw] at this
    simp only [Except.ok.injEq] at this
    rw [this]
    exact truncate_lt w _
  · cases h

/-! ## `argFits` -/

theorem argFits_spec {c : Ctx} {bits : Nat} {ρ : Env} {mem : X86.Memory} {ctx : Word}
    (hk : Known c ρ mem ctx) :
    ∀ (fuel : Nat) (a : Lir.Arg) (v : Word), argFits c bits fuel a = true → a.eval ρ = some v →
      v.toNat < 2 ^ bits
  | _, .imm k, v, h, hv => by
      simp only [argFits, decide_eq_true_eq] at h
      simp only [Lir.Arg.eval, Option.some.injEq] at hv
      subst hv
      exact h
  | 0, .v _, _, h, _ => by simp [argFits] at h
  | fuel + 1, .v y, v, h, hv => by
      simp only [Lir.Arg.eval] at hv
      simp only [argFits] at h
      cases hd : c.defs[y]? with
      | none => simp [hd] at h
      | some p =>
        obtain ⟨j, r⟩ := p
        simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hj, hst⟩, hr⟩ := h
        have get : (∀ w e m, r = .load w e m → (c.effects.all fun p => p ≤ j || c.pos ≤ p) = true) →
            r.eval ρ mem ctx = some v := by
          intro hl
          obtain ⟨v', hv', hev⟩ := hk y j r hd hj hst hl
          rw [hv] at hv'
          cases hv'
          exact hev
        have nl : ∀ {r' : Lir.Rhs}, r = r' → (∀ w e m, r' ≠ .load w e m) →
            ∀ w e m, r = .load w e m → (c.effects.all fun p => p ≤ j || c.pos ≤ p) = true :=
          fun he hn w e m hl => absurd (he.symm.trans hl) (hn w e m)
        cases r with
        | arg a =>
          have hev := get (nl rfl (fun _ _ _ h' => by cases h'))
          exact argFits_spec hk fuel a v hr hev
        | bin o w a b =>
          have hev := get (nl rfl (fun _ _ _ h' => by cases h'))
          simp only [Lir.Rhs.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
          obtain ⟨va, ha, vb, hb, hev⟩ := hev
          have hw : w.bits ≤ bits → v.toNat < 2 ^ bits := fun hle =>
            Nat.lt_of_lt_of_le (binOp_eval_lt hev) (Nat.pow_le_pow_right (by decide) hle)
          cases o
          case and =>
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
            simp only [Lir.BinOp.eval, Option.some.injEq] at hev
            subst hev
            rcases hr with (hr | hr) | hr
            · exact hw hr
            · exact and_fits_left (argFits_spec hk fuel a va hr ha)
            · exact and_fits_right (argFits_spec hk fuel b vb hr hb)
          all_goals (simp only [decide_eq_true_eq] at hr; exact hw hr)
        | load w e m =>
          cases e with
          | zero =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
            obtain ⟨hle, heff⟩ := hr
            have hev := get (fun _ _ _ _ => heff)
            simp only [Lir.Rhs.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
            obtain ⟨addr, -, hev⟩ := hev
            exact Nat.lt_of_lt_of_le (loadWord_zero_lt hev) (Nat.pow_le_pow_right (by decide) hle)
          | sign => simp at hr
        | addr m => simp at hr
        | select cond w a b t f =>
          have hev := get (nl rfl (fun _ _ _ h' => by cases h'))
          simp only [Bool.and_eq_true] at hr
          simp only [Lir.Rhs.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hev
          obtain ⟨va, -, vb, -, vt, ht, vf, hf, rfl⟩ := hev
          split
          · exact argFits_spec hk fuel t vt hr.1 ht
          · exact argFits_spec hk fuel f vf hr.2 hf
        | test cond w a b =>
          have hev := get (nl rfl (fun _ _ _ h' => by cases h'))
          simp only [decide_eq_true_eq] at hr
          simp only [Lir.Rhs.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hev
          obtain ⟨va, -, vb, -, rfl⟩ := hev
          have h2 : 2 ≤ 2 ^ bits := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide) hr
          split
          · exact Nat.lt_of_lt_of_le (by decide) h2
          · exact Nat.lt_of_lt_of_le (by decide) h2
        | bsr64 a => simp at hr

/-! ## Narrow `and`, `or`, `xor` -/

/-- The operands of a narrow `and` (one) or `or`/`xor` (both) are below `2 ^ w.bits`. -/
def AluFits (o : Lir.BinOp) (w : Width) (va vb : Word) : Prop :=
  (o = .and ∧ (va.toNat < 2 ^ w.bits ∨ vb.toNat < 2 ^ w.bits)) ∨
    ((o = .or ∨ o = .xor) ∧ va.toNat < 2 ^ w.bits ∧ vb.toNat < 2 ^ w.bits)

theorem aluFits_spec {c : Ctx} {o : Lir.BinOp} {w : Width} {a b : Lir.Arg} {ρ : Env} {mem : X86.Memory}
    {ctx va vb : Word} (h : aluFits c o w a b = true) (hk : Known c ρ mem ctx) (ha : a.eval ρ = some va)
    (hb : b.eval ρ = some vb) : AluFits o w va vb := by
  cases o <;> simp only [aluFits, Bool.false_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
  case and =>
    refine .inl ⟨rfl, ?_⟩
    rcases h with h | h
    · exact .inl (argFits_spec hk _ a va h ha)
    · exact .inr (argFits_spec hk _ b vb h hb)
  case or => exact .inr ⟨.inl rfl, argFits_spec hk _ a va h.1 ha, argFits_spec hk _ b vb h.2 hb⟩
  case xor => exact .inr ⟨.inr rfl, argFits_spec hk _ a va h.1 ha, argFits_spec hk _ b vb h.2 hb⟩

/-- A narrow `and`/`or`/`xor` of operands no larger than fitting ones fits. -/
theorem alu_fits {o : Lir.BinOp} {w : Width} {va vb va' vb' : Word} (h : AluFits o w va vb)
    (ha : va'.toNat ≤ va.toNat) (hb : vb'.toNat ≤ vb.toNat) : ((aluOf o).eval va' vb').toNat < 2 ^ w.bits := by
  rcases h with ⟨rfl, h | h⟩ | ⟨ho, h₁, h₂⟩
  · show (va' &&& vb').toNat < _
    rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left ha) h
  · show (va' &&& vb').toNat < _
    rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_right hb) h
  · have h₁' := Nat.lt_of_le_of_lt ha h₁
    have h₂' := Nat.lt_of_le_of_lt hb h₂
    rcases ho with rfl | rfl
    · show (va' ||| vb').toNat < _
      rw [UInt64.toNat_or]
      exact Nat.or_lt_two_pow h₁' h₂'
    · show (va' ^^^ vb').toNat < _
      rw [UInt64.toNat_xor]
      exact Nat.xor_lt_two_pow h₁' h₂'

/-- A narrow result computed at width 32 that already fits needs no extension. -/
theorem fits_close {w : Width} {z : Word} (h : z.toNat < 2 ^ w.bits) :
    (opWidth w).truncate z = w.truncate z := by
  have hw : w.bits ≤ (opWidth w).bits := bits_opWidth w
  rw [truncate_eq_self h, truncate_eq_self (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hw))]

/-! ## Narrow shift rows -/

/-- A narrow register write over a destination that fits leaves only the written bits. -/
theorem mergeWrite_fits {w : Width} (hn : narrowWidth w = true) {old : Word} (h : old.toNat < 2 ^ w.bits)
    (v : Word) : mergeWrite w old v = w.truncate v := by
  rw [← truncate_eq_self h]
  cases w with
  | w8 =>
    simp only [mergeWrite, X86.Width.truncate]
    rw [UInt64.and_assoc, show (Width.w8.mask &&& (0xffffffffffffffff ^^^ Width.w8.mask)) = 0 by decide,
      UInt64.and_zero, UInt64.zero_or]
  | w16 =>
    simp only [mergeWrite, X86.Width.truncate]
    rw [UInt64.and_assoc, show (Width.w16.mask &&& (0xffffffffffffffff ^^^ Width.w16.mask)) = 0 by decide,
      UInt64.and_zero, UInt64.zero_or]
  | w32 => simp [narrowWidth] at hn
  | w64 => simp [narrowWidth] at hn

/-- A narrow shift row of a fitting operand is already zero-extended. -/
theorem shift_fits {w : Width} (hn : narrowWidth w = true) (op : X86.ShiftOp) {va : Word}
    (h : va.toNat < 2 ^ w.bits) (k : Word) : shiftResult op w va k = w.truncate (shiftResult op w va k) := by
  unfold shiftResult
  rw [mergeWrite_fits hn h, truncate_idem]

end IxCC.Xv.Select.Proof
