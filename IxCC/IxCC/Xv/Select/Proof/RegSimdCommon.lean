import IxCC.Xv.Select.RegSimdMulti
import IxCC.Xv.Select.Proof.RegSimdScalar

/-!
# Shared SIMD validation helpers (`Xv.Select.Proof.RegSimdCommon`)

Factored out of `RegSimdVal` and `RegSimdMultiVal` so `RegSimdU8`,
`RegSimdU64`, `RegSimdVal`, and `RegSimdMultiVal` build in parallel.
-/

namespace IxCC.Xv.Select.Proof.RegSimd

open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.X86 (Width Memory Vec128 XMM)
open IxCC.Xv
open IxCC.Xv.Select
open IxCC.Xv.Select.Proof
open IxCC.Xv.Select.RegSimd

/-- Execute a `List (VecInst VReg)` in `Xv`. -/
def execVecSeq (ρ : Env) (xmms : X86.Xmms) (mem : Memory) (ctx : Word) :
    List (VecInst VReg) → Option (Env × X86.Xmms × Memory)
  | [] => some (ρ, xmms, mem)
  | vi :: vis => do
      let (ρ', xmms', mem') ← vi.exec ρ xmms mem ctx
      execVecSeq ρ' xmms' mem' ctx vis

/-- Environment agreement outside `dead` registers. -/
def EnvEq (D : List VReg) (ρ σ : Env) : Prop :=
  ∀ u, u ∉ D → ρ[u]? = σ[u]?

theorem EnvEq.refl (D : List VReg) (ρ : Env) : EnvEq D ρ ρ :=
  fun _ _ => rfl

theorem EnvEq.insert {D : List VReg} {ρ σ : Env} (h : EnvEq D ρ σ) (x : VReg) (v : Word) :
    EnvEq D (ρ.insert x v) (σ.insert x v) := by
  intro u hu
  by_cases hx : x = u
  · subst hx; simp
  · rw [env_insert_ne hx, env_insert_ne hx]; exact h u hu

end IxCC.Xv.Select.Proof.RegSimd

namespace IxCC.Xv.Select.Proof.RegSimdMulti

open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.X86 (Width Memory Vec128 XMM)
open IxCC.Xv
open IxCC.Xv.Select
open IxCC.Xv.Select.Proof
open IxCC.Xv.Select.Proof.RegSimd
open IxCC.Xv.Select.RegSimd
open IxCC.Xv.Select.RegSimdMulti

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

end IxCC.Xv.Select.Proof.RegSimdMulti
