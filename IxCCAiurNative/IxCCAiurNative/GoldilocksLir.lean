import IxCC.Lir.Syntax
import IxCC.Lir.Semantics
import IxMP.Field.Goldilocks
import IxCCAiurNative.ExecMir

/-!
# `IxCCAiurNative.GoldilocksLir`: Certified Register-Resident Goldilocks `Fp` & Inline `DirectMap`/`DirectHint` Lowering

Emits 100% branchless, register-resident `IxCC.Lir` sequences for Goldilocks prime field
arithmetic (`p = 2^64 - 2^32 + 1 = 0xFFFFFFFF00000001`, `ε = 2^32 - 1 = 0xFFFFFFFF`):
- `emitGlCanon`, `emitGlEqZero`, `emitGlNeg`, `emitGlAdd`, `emitGlSub`, `emitGlMul`
  (single `mulWide64` + zero-multiply `(hiLo << 32) - hiLo` `ε`-fold);
- `buildGlSqrNFunc` & `buildGlInvFunc` (72-op Fermat `a^(p - 2)` addition chain with
  fail-closed division-by-zero trap status);
- All 13 closed-form `UInt8` `DirectMapOp`s & 10 inline `DirectHint`s (`u64.add2`, `u64.add3`,
  `u32.*`, `bytes_le`, `ixcc.divmod`, `ixcc.divmod64`).

Proves **`goldilocksLir_canonical`** directly over `IxCC.Lir.Stmt.exec`: every emitted
Goldilocks sequence preserves memory, never gets stuck, outputs a strictly canonical
representative `< p`, and matches `IxMP.Field.Goldilocks` bit-for-bit!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxCCAiurNative

open IxCC.Lir
open IxMP.Field

/-! ## Straight-Line `Lir` Builder Monad -/

structure StmtBuild where
  nextVReg : VReg
  stmts : Array Stmt := #[]
  deriving Inhabited

abbrev LirB := StateM StmtBuild

@[inline] def freshVReg : LirB VReg := do
  let s ← get
  set ({ s with nextVReg := s.nextVReg + 1 } : StmtBuild)
  pure s.nextVReg

@[inline] def emitStmt (st : Stmt) : LirB Unit :=
  modify fun s => { s with stmts := s.stmts.push st }

@[inline] def emitAssign (r : Rhs) : LirB VReg := do
  let v ← freshVReg
  emitStmt (.assign v r)
  pure v

@[inline] def emitLimb (op : LimbOp) : LirB (VReg × VReg) := do
  let r1 ← freshVReg
  let r2 ← freshVReg
  emitStmt (.limb r1 r2 op)
  pure (r1, r2)

/-! ## Pure Straight-Line Statement Lists for Goldilocks Arithmetic (for Formal Verification) -/

/-- Branchless canonicalize `x : u64` into `[0, p)` using `base, base+1` (result at `base+1`). -/
def glCanonStmts (x : Arg) (base : VReg) : List Stmt :=
  [ .assign base (.bin .sub .w64 x (.imm glModU64)),
    .assign (base + 1) (.select .uge .w64 x (.imm glModU64) (.v base) x) ]

/-- Test `a == 0` returning `1` or `0` at `base`. -/
def glEqZeroStmts (a : Arg) (base : VReg) : List Stmt :=
  [ .assign base (.test .eq .w64 a (.imm 0)) ]

/-- Branchless Goldilocks negation `-a mod p` for canonical `a < p` using `base, base+1`
(result at `base+1`). -/
def glNegStmts (a : Arg) (base : VReg) : List Stmt :=
  [ .assign base (.bin .sub .w64 (.imm glModU64) a),
    .assign (base + 1) (.select .eq .w64 a (.imm 0) (.imm 0) (.v base)) ]

/-- Branchless Goldilocks addition `(a + b) mod p` for arbitrary `a, b : u64` using
`base .. base + 8` (canonical result `< p` at `base + 8`). -/
def glAddStmts (a b : Arg) (base : VReg) : List Stmt :=
  [ .limb base (base + 1) (.addCarry64 a b (.imm 0)),
    .assign (base + 2) (.select .ne .w64 (.v (base + 1)) (.imm 0) (.imm glEpsU64) (.imm 0)),
    .limb (base + 3) (base + 4) (.addCarry64 (.v base) (.v (base + 2)) (.imm 0)),
    .assign (base + 5) (.select .ne .w64 (.v (base + 4)) (.imm 0) (.imm glEpsU64) (.imm 0)),
    .assign (base + 6) (.bin .add .w64 (.v (base + 3)) (.v (base + 5))) ] ++
  glCanonStmts (.v (base + 6)) (base + 7)

/-- Branchless Goldilocks subtraction `(a - b) mod p` for canonical `a, b < p` using
`base .. base + 8` (canonical result `< p` at `base + 8`). -/
def glSubStmts (a b : Arg) (base : VReg) : List Stmt :=
  [ .limb base (base + 1) (.subBorrow64 a b (.imm 0)),
    .assign (base + 2) (.select .ne .w64 (.v (base + 1)) (.imm 0) (.imm glEpsU64) (.imm 0)),
    .limb (base + 3) (base + 4) (.subBorrow64 (.v base) (.v (base + 2)) (.imm 0)),
    .assign (base + 5) (.select .ne .w64 (.v (base + 4)) (.imm 0) (.imm glEpsU64) (.imm 0)),
    .assign (base + 6) (.bin .sub .w64 (.v (base + 3)) (.v (base + 5))) ] ++
  glCanonStmts (.v (base + 6)) (base + 7)

/-- Branchless Goldilocks multiplication `(a * b) mod p` for arbitrary `a, b : u64` using
a single `mulWide64` and zero-multiply `(hiLo << 32) - hiLo` `ε`-fold, allocating
`base .. base + 15` (canonical result `< p` at `base + 15`). -/
def glMulStmts (a b : Arg) (base : VReg) : List Stmt :=
  [ .limb base (base + 1) (.mulWide64 a b),
    .assign (base + 2) (.bin .and .w64 (.v (base + 1)) (.imm glEpsU64)),
    .assign (base + 3) (.bin .shr .w64 (.v (base + 1)) (.imm 32)),
    .limb (base + 4) (base + 5) (.subBorrow64 (.v base) (.v (base + 3)) (.imm 0)),
    .assign (base + 6) (.select .ne .w64 (.v (base + 5)) (.imm 0) (.imm glEpsU64) (.imm 0)),
    .assign (base + 7) (.bin .sub .w64 (.v (base + 4)) (.v (base + 6))),
    .assign (base + 8) (.bin .shl .w64 (.v (base + 2)) (.imm 32)),
    .assign (base + 9) (.bin .sub .w64 (.v (base + 8)) (.v (base + 2))),
    .limb (base + 10) (base + 11) (.addCarry64 (.v (base + 7)) (.v (base + 9)) (.imm 0)),
    .assign (base + 12) (.select .ne .w64 (.v (base + 11)) (.imm 0) (.imm glEpsU64) (.imm 0)),
    .assign (base + 13) (.bin .add .w64 (.v (base + 10)) (.v (base + 12))) ] ++
  glCanonStmts (.v (base + 13)) (base + 14)

/-! ## `LirB` Emitters Wrapping the Certified Statement Lists -/

def emitGlCanon (x : Arg) : LirB VReg := do
  let s ← get
  let base := s.nextVReg
  set ({ nextVReg := base + 2, stmts := s.stmts ++ (glCanonStmts x base).toArray } : StmtBuild)
  pure (base + 1)

def emitGlEqZero (a : Arg) : LirB VReg := do
  let s ← get
  let base := s.nextVReg
  set ({ nextVReg := base + 1, stmts := s.stmts ++ (glEqZeroStmts a base).toArray } : StmtBuild)
  pure base

def emitGlNeg (a : Arg) : LirB VReg := do
  let s ← get
  let base := s.nextVReg
  set ({ nextVReg := base + 2, stmts := s.stmts ++ (glNegStmts a base).toArray } : StmtBuild)
  pure (base + 1)

def emitGlAdd (a b : Arg) : LirB VReg := do
  let s ← get
  let base := s.nextVReg
  set ({ nextVReg := base + 9, stmts := s.stmts ++ (glAddStmts a b base).toArray } : StmtBuild)
  pure (base + 8)

def emitGlSub (a b : Arg) : LirB VReg := do
  let s ← get
  let base := s.nextVReg
  set ({ nextVReg := base + 9, stmts := s.stmts ++ (glSubStmts a b base).toArray } : StmtBuild)
  pure (base + 8)

def emitGlMul (a b : Arg) : LirB VReg := do
  let s ← get
  let base := s.nextVReg
  set ({ nextVReg := base + 16, stmts := s.stmts ++ (glMulStmts a b base).toArray } : StmtBuild)
  pure (base + 15)

/-! ## Machine-Checked `IxCC.Lir.Semantics` Proofs (`goldilocksLir_canonical`) -/

/-- Execute a straight-line list of local `IxCC.Lir.Stmt`s under `IxCC.Lir.Stmt.exec`. -/
def execStmts : List Stmt → Env → IxCC.X86.Memory → Word → Option (Env × IxCC.X86.Memory)
  | [], ρ, mem, _ => some (ρ, mem)
  | st :: rest, ρ, mem, ctx =>
      match st.exec ρ mem ctx with
      | some (ρ', mem') => execStmts rest ρ' mem' ctx
      | none => none

private theorem execStmts_append (xs ys : List Stmt) (ρ : Env) (mem : IxCC.X86.Memory) (ctx : Word) :
    execStmts (xs ++ ys) ρ mem ctx =
      (execStmts xs ρ mem ctx).bind fun (ρ', mem') => execStmts ys ρ' mem' ctx := by
  induction xs generalizing ρ mem with
  | nil => rfl
  | cons s xs ih =>
      simp only [List.cons_append, execStmts]
      cases s.exec ρ mem ctx with
      | none => rfl
      | some p => exact ih p.1 p.2

private theorem execStmts_cons {s : Stmt} {rest : List Stmt} {ρ ρ1 : Env} {mem mem1 : IxCC.X86.Memory} {ctx : Word}
    (h1 : s.exec ρ mem ctx = some (ρ1, mem1)) :
    execStmts (s :: rest) ρ mem ctx = execStmts rest ρ1 mem1 ctx := by
  simp [execStmts, h1]

private theorem exec_assign {x : VReg} {r : Rhs} {ρ : Env} {mem : IxCC.X86.Memory} {ctx v : Word}
    (hv : r.eval ρ mem ctx = some v) :
    (Stmt.assign x r).exec ρ mem ctx = some (ρ.insert x v, mem) := by
  simp [Stmt.exec, hv]

private theorem exec_limb {r1 r2 : VReg} {op : LimbOp} {ρ : Env} {mem : IxCC.X86.Memory} {ctx v1 v2 : Word}
    (hv : op.eval ρ = some (v1, v2)) :
    (Stmt.limb r1 r2 op).exec ρ mem ctx = some ((ρ.insert r1 v1).insert r2 v2, mem) := by
  simp [Stmt.exec, hv]

private theorem getElem?_insert_ne {ρ : Env} {x y : VReg} {v : Word} (hne : x ≠ y) :
    (ρ.insert x v)[y]? = ρ[y]? := by
  have hb : (x == y) = false := beq_false_of_ne hne
  simp [Std.HashMap.getElem?_insert, hb]

private theorem getElem?_insert_eq {ρ : Env} {x : VReg} {v : Word} :
    (ρ.insert x v)[x]? = some v := by
  simp

private theorem vreg_add_ne_self (b : Nat) {i : Nat} (hi : 0 < i) : b + i ≠ b :=
  fun h => Nat.ne_of_gt hi (Nat.add_left_cancel (h.trans (Nat.add_zero b).symm))

private theorem vreg_add_ne (b : Nat) {i j : Nat} (hij : i ≠ j) : b + i ≠ b + j :=
  fun h => hij (Nat.add_left_cancel h)

private theorem arg_eval_insert_of_lt {a : Arg} {ρ : Env} {base y : VReg} {v : Word}
    (hlt : ∀ x ∈ a.uses, x < base) (hy : base ≤ y) :
    a.eval (ρ.insert y v) = a.eval ρ := by
  cases a with
  | imm _ => rfl
  | v x =>
      have hx : x < base := hlt x (by simp [Arg.uses, Arg.vreg?])
      exact getElem?_insert_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hx hy))

private theorem u64_trunc64 (w : Word) : IxCC.X86.Width.w64.truncate w = w := by
  apply UInt64.toNat_inj.mp
  rw [IxCC.X86.Width.truncate, UInt64.toNat_and]
  have hm : IxCC.X86.Width.w64.mask.toNat = 2 ^ 64 - 1 := rfl
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (UInt64.toNat_lt w)]

private theorem eval_bin_add_w64 {a b : Arg} {ρ : Env} {mem : IxCC.X86.Memory} {ctx va vb : Word}
    (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb) :
    (Rhs.bin .add .w64 a b).eval ρ mem ctx = some (va + vb) := by
  simp only [Rhs.eval, ha, hb, BinOp.eval, u64_trunc64]; rfl

private theorem eval_bin_sub_w64 {a b : Arg} {ρ : Env} {mem : IxCC.X86.Memory} {ctx va vb : Word}
    (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb) :
    (Rhs.bin .sub .w64 a b).eval ρ mem ctx = some (va - vb) := by
  simp only [Rhs.eval, ha, hb, BinOp.eval, u64_trunc64]; rfl

private theorem eval_bin_and_w64 {a b : Arg} {ρ : Env} {mem : IxCC.X86.Memory} {ctx va vb : Word}
    (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb) :
    (Rhs.bin .and .w64 a b).eval ρ mem ctx = some (va &&& vb) := by
  simp only [Rhs.eval, ha, hb, BinOp.eval, u64_trunc64]; rfl

private theorem eval_bin_shl_w64 {a b : Arg} {ρ : Env} {mem : IxCC.X86.Memory} {ctx va vb : Word}
    (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb) :
    (Rhs.bin .shl .w64 a b).eval ρ mem ctx = some (va <<< (vb &&& shiftMask .w64)) := by
  simp only [Rhs.eval, ha, hb, BinOp.eval, u64_trunc64]; rfl

private theorem eval_bin_shr_w64 {a b : Arg} {ρ : Env} {mem : IxCC.X86.Memory} {ctx va vb : Word}
    (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb) :
    (Rhs.bin .shr .w64 a b).eval ρ mem ctx = some (va >>> (vb &&& shiftMask .w64)) := by
  simp only [Rhs.eval, ha, hb, BinOp.eval, u64_trunc64]; rfl

private theorem eval_test_w64 {c : Cond} {a b : Arg} {ρ : Env} {mem : IxCC.X86.Memory} {ctx va vb : Word}
    (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb) :
    (Rhs.test c .w64 a b).eval ρ mem ctx = some (if c.holds .w64 va vb then 1 else 0) := by
  simp only [Rhs.eval, ha, hb]; rfl

private theorem eval_select_w64 {c : Cond} {a b t f : Arg} {ρ : Env} {mem : IxCC.X86.Memory} {ctx va vb vt vf : Word}
    (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb) (ht : t.eval ρ = some vt) (hf : f.eval ρ = some vf) :
    (Rhs.select c .w64 a b t f).eval ρ mem ctx = some (if c.holds .w64 va vb then vt else vf) := by
  simp only [Rhs.eval, ha, hb, ht, hf]; rfl

private theorem eval_addCarry64_zero {a b : Arg} {ρ : Env} {va vb : Word}
    (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb) :
    (LimbOp.addCarry64 a b (.imm 0)).eval ρ =
      some (va + vb, if 2 ^ 64 ≤ va.toNat + vb.toNat then 1 else 0) := by
  simp only [LimbOp.eval, ha, hb]; simp [Arg.eval]

private theorem eval_subBorrow64_zero {a b : Arg} {ρ : Env} {va vb : Word}
    (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb) :
    (LimbOp.subBorrow64 a b (.imm 0)).eval ρ =
      some (va - vb, if va.toNat < vb.toNat then 1 else 0) := by
  simp only [LimbOp.eval, ha, hb]; simp [Arg.eval]

private theorem eval_mulWide64 {a b : Arg} {ρ : Env} {va vb : Word}
    (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb) :
    (LimbOp.mulWide64 a b).eval ρ =
      some (va * vb, UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64)) := by
  simp only [LimbOp.eval, ha, hb]; rfl

private theorem adj_of_cond (P : Prop) [Decidable P] :
    (if ((if P then (1 : Word) else 0) != 0) then glEpsU64 else 0).toNat =
      if P then 2 ^ 32 - 1 else 0 := by
  by_cases h : P <;> simp [h, glEpsU64]

private theorem u64_toNat_add_split (a b : UInt64) :
    (a + b).toNat = if a.toNat + b.toNat < 2 ^ 64 then a.toNat + b.toNat else a.toNat + b.toNat - 2 ^ 64 := by
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  rw [UInt64.toNat_add]
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · rw [ite_eq_left h, Nat.mod_eq_of_lt h]
  · rw [ite_eq_right h]
    have hlt : a.toNat + b.toNat - 2 ^ 64 < 2 ^ 64 := by omega
    have heq : a.toNat + b.toNat = (a.toNat + b.toNat - 2 ^ 64) + 2 ^ 64 := by omega
    conv_lhs => rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

private theorem u64_toNat_sub_split (a b : UInt64) :
    (a - b).toNat = if b.toNat ≤ a.toNat then a.toNat - b.toNat else 2 ^ 64 + a.toNat - b.toNat := by
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  rw [UInt64.toNat_sub]
  change (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = _
  by_cases h : b.toNat ≤ a.toNat
  · rw [ite_eq_left h]
    have heq : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right h]
    have heq : 2 ^ 64 - b.toNat + a.toNat = 2 ^ 64 + a.toNat - b.toNat := by omega
    rw [heq, Nat.mod_eq_of_lt (by omega)]

private theorem glModU64_toNat : glModU64.toNat = glModulusNat := rfl
private theorem glEpsU64_toNat : glEpsU64.toNat = 2 ^ 32 - 1 := rfl

private theorem glCanon_arith (x : UInt64) :
    let res := if decide (x ≥ glModU64) then x - glModU64 else x
    res.toNat < glModulusNat ∧ res.toNat = x.toNat % glModulusNat := by
  have hx := UInt64.toNat_lt x
  dsimp only
  by_cases h : x ≥ glModU64
  · have hge : glModulusNat ≤ x.toNat := by
      have := UInt64.le_iff_toNat_le.mp h
      rwa [glModU64_toNat] at this
    rw [ite_eq_left (decide_eq_true h), u64_toNat_sub_split, glModU64_toNat, ite_eq_left hge]
    have hlt : x.toNat - glModulusNat < glModulusNat := by
      unfold glModulusNat at hge ⊢; omega
    refine ⟨hlt, ?_⟩
    have heq : x.toNat = (x.toNat - glModulusNat) + glModulusNat := by omega
    conv_rhs => rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · have hlt : x.toNat < glModulusNat := by
      have := mt UInt64.le_iff_toNat_le.mpr h
      rw [glModU64_toNat] at this; omega
    rw [ite_eq_right (by simp [h])]
    exact ⟨hlt, (Nat.mod_eq_of_lt hlt).symm⟩

/-- Exact `IxCC.Lir.Stmt.exec` correctness of `glCanonStmts`. -/
theorem glCanonStmts_exec (x : Arg) (base : VReg) (ρ : Env) (mem : IxCC.X86.Memory) (ctx : Word)
    (vx : Word) (hx : x.eval ρ = some vx) (hlt : ∀ r ∈ x.uses, r < base) :
    ∃ ρ', execStmts (glCanonStmts x base) ρ mem ctx = some (ρ', mem) ∧
      ∃ res, ρ'[base + 1]? = some res ∧
        res.toNat < glModulusNat ∧ res.toNat = vx.toNat % glModulusNat ∧
        res = (Goldilocks.canonicalize ⟨vx⟩).val := by
  let ρ1 := ρ.insert base (vx - glModU64)
  have hx1 : x.eval ρ1 = some vx := by
    rw [arg_eval_insert_of_lt hlt (Nat.le_refl base), hx]
  have hsub1 : (Arg.v base).eval ρ1 = some (vx - glModU64) := getElem?_insert_eq
  let res : Word := if decide (vx ≥ glModU64) then vx - glModU64 else vx
  refine ⟨ρ1.insert (base + 1) res, ?_, res, getElem?_insert_eq, ?_, ?_, ?_⟩
  · unfold glCanonStmts
    rw [execStmts_cons (exec_assign (eval_bin_sub_w64 hx rfl))]
    rw [execStmts_cons (exec_assign (eval_select_w64 hx1 rfl hsub1 hx1))]
    simp [execStmts, Cond.holds, u64_trunc64, res]
  · exact (glCanon_arith vx).1
  · exact (glCanon_arith vx).2
  · apply UInt64.toNat_inj.mp
    rw [(glCanon_arith vx).2]
    exact (Goldilocks.canonicalizeU64_toNat vx).symm

/-- Exact `IxCC.Lir.Stmt.exec` correctness of `glEqZeroStmts`. -/
theorem glEqZeroStmts_exec (a : Arg) (base : VReg) (ρ : Env) (mem : IxCC.X86.Memory) (ctx : Word)
    (va : Word) (ha : a.eval ρ = some va) :
    ∃ ρ', execStmts (glEqZeroStmts a base) ρ mem ctx = some (ρ', mem) ∧
      ∃ res, ρ'[base]? = some res ∧
        res.toNat < glModulusNat ∧
        res = (if va == 0 then 1 else 0) := by
  refine ⟨ρ.insert base (if va == 0 then 1 else 0), ?_, _, getElem?_insert_eq, ?_, rfl⟩
  · unfold glEqZeroStmts
    rw [execStmts_cons (exec_assign (eval_test_w64 ha rfl))]
    simp [execStmts, Cond.holds, u64_trunc64]
  · split <;> decide

/-- Exact `IxCC.Lir.Stmt.exec` correctness of `glNegStmts` on canonical inputs `< p`. -/
theorem glNegStmts_exec (a : Arg) (base : VReg) (ρ : Env) (mem : IxCC.X86.Memory) (ctx : Word)
    (va : Word) (ha : a.eval ρ = some va) (hlt : ∀ r ∈ a.uses, r < base)
    (hcan : va.toNat < glModulusNat) :
    ∃ ρ', execStmts (glNegStmts a base) ρ mem ctx = some (ρ', mem) ∧
      ∃ res, ρ'[base + 1]? = some res ∧
        res.toNat < glModulusNat ∧
        res.toNat = (glModulusNat - va.toNat) % glModulusNat ∧
        res = (Goldilocks.neg ⟨va⟩).val := by
  let ρ1 := ρ.insert base (glModU64 - va)
  have ha1 : a.eval ρ1 = some va := by
    rw [arg_eval_insert_of_lt hlt (Nat.le_refl base), ha]
  have hsub1 : (Arg.v base).eval ρ1 = some (glModU64 - va) := getElem?_insert_eq
  let res : Word := if va == 0 then 0 else glModU64 - va
  refine ⟨ρ1.insert (base + 1) res, ?_, res, getElem?_insert_eq, ?_, ?_, ?_⟩
  · unfold glNegStmts
    rw [execStmts_cons (exec_assign (eval_bin_sub_w64 rfl ha))]
    rw [execStmts_cons (exec_assign (eval_select_w64 ha1 rfl rfl hsub1))]
    simp [execStmts, Cond.holds, u64_trunc64, res]
  · dsimp only [res]
    by_cases h0 : va == 0
    · rw [ite_eq_left h0]; decide
    · rw [ite_eq_right h0, u64_toNat_sub_split, glModU64_toNat, ite_eq_left (by omega)]
      have hne : va.toNat ≠ 0 := fun hz => h0 (beq_iff_eq.mpr (UInt64.toNat_inj.mp hz))
      omega
  · dsimp only [res]
    by_cases h0 : va == 0
    · have hz : va.toNat = 0 := by rw [beq_iff_eq.mp h0]; rfl
      rw [ite_eq_left h0, hz, Nat.sub_zero, Nat.mod_self]; rfl
    · have hne : va.toNat ≠ 0 := fun hz => h0 (beq_iff_eq.mpr (UInt64.toNat_inj.mp hz))
      rw [ite_eq_right h0, u64_toNat_sub_split, glModU64_toNat, ite_eq_left (by omega)]
      rw [Nat.mod_eq_of_lt (by omega)]
  · apply UInt64.toNat_inj.mp
    have hcanon : Goldilocks.canonicalizeU64 va = va := by
      apply UInt64.toNat_inj.mp
      rw [Goldilocks.canonicalizeU64_toNat]
      exact Nat.mod_eq_of_lt hcan
    unfold Goldilocks.neg
    rw [hcanon]
    dsimp only [res]
    by_cases h0 : va == 0
    · have hv0 : va = 0 := beq_iff_eq.mp h0
      subst hv0; simp
    · have hne : ¬ va < 1 := by
        intro hlt1
        have : va.toNat < 1 := hlt1
        have : va.toNat = 0 := by omega
        exact h0 (beq_iff_eq.mpr (UInt64.toNat_inj.mp this))
      rw [ite_eq_right h0, ite_eq_right hne]
      rfl

private theorem glAdd_arith (va vb : Word) :
    let s1 : Word := va + vb
    let c1 : Word := if 2 ^ 64 ≤ va.toNat + vb.toNat then 1 else 0
    let adj1 : Word := if c1 != 0 then glEpsU64 else 0
    let s2 : Word := s1 + adj1
    let c2 : Word := if 2 ^ 64 ≤ s1.toNat + adj1.toNat then 1 else 0
    let adj2 : Word := if c2 != 0 then glEpsU64 else 0
    let s3 : Word := s2 + adj2
    s3.toNat % glModulusNat = (va.toNat + vb.toNat) % glModulusNat := by
  intro s1 c1 adj1 s2 c2 adj2 s3
  have hva := UInt64.toNat_lt va
  have hvb := UInt64.toNat_lt vb
  have h1 : s1.toNat + (if 2 ^ 64 ≤ va.toNat + vb.toNat then 2 ^ 64 else 0) = va.toNat + vb.toNat := by
    dsimp only [s1]; rw [u64_toNat_add_split]
    by_cases hc : 2 ^ 64 ≤ va.toNat + vb.toNat
    · rw [ite_eq_right (by omega), ite_eq_left hc]; omega
    · rw [ite_eq_left (by omega), ite_eq_right hc]; omega
  have hadj1 : adj1.toNat = if 2 ^ 64 ≤ va.toNat + vb.toNat then 2 ^ 32 - 1 else 0 :=
    adj_of_cond (2 ^ 64 ≤ va.toNat + vb.toNat)
  have h2 : s2.toNat + (if 2 ^ 64 ≤ s1.toNat + adj1.toNat then 2 ^ 64 else 0) = s1.toNat + adj1.toNat := by
    dsimp only [s2]; rw [u64_toNat_add_split]
    by_cases hc : 2 ^ 64 ≤ s1.toNat + adj1.toNat
    · rw [ite_eq_right (by omega), ite_eq_left hc]; omega
    · rw [ite_eq_left (by omega), ite_eq_right hc]; omega
  have hadj2 : adj2.toNat = if 2 ^ 64 ≤ s1.toNat + adj1.toNat then 2 ^ 32 - 1 else 0 :=
    adj_of_cond (2 ^ 64 ≤ s1.toNat + adj1.toNat)
  have hno3 : s2.toNat + adj2.toNat < 2 ^ 64 := by
    by_cases hc2 : 2 ^ 64 ≤ s1.toNat + adj1.toNat
    · have hs2lt : s2.toNat < 2 ^ 32 - 1 := by
        have ha1le : adj1.toNat ≤ 2 ^ 32 - 1 := by rw [hadj1]; split <;> omega
        have hs1lt : s1.toNat < 2 ^ 64 := UInt64.toNat_lt s1
        rw [ite_eq_left hc2] at h2
        omega
      rw [hadj2, ite_eq_left hc2]; omega
    · rw [hadj2, ite_eq_right hc2]; exact UInt64.toNat_lt s2
  have hs3_nat : s3.toNat = s2.toNat + adj2.toNat := by
    dsimp only [s3]; rw [u64_toNat_add_split, ite_eq_left hno3]
  have hp : glModulusNat = 2 ^ 64 - (2 ^ 32 - 1) := by decide
  have heq_mul : va.toNat + vb.toNat = s3.toNat +
      ((if 2 ^ 64 ≤ va.toNat + vb.toNat then 1 else 0) +
       (if 2 ^ 64 ≤ s1.toNat + adj1.toNat then 1 else 0)) * glModulusNat := by
    rw [hs3_nat, hadj2, hp]
    by_cases hc1 : 2 ^ 64 ≤ va.toNat + vb.toNat <;>
    by_cases hc2 : 2 ^ 64 ≤ s1.toNat + adj1.toNat <;>
    simp only [hc1, hc2, ↓reduceIte] at h1 hadj1 h2 ⊢ <;> omega
  rw [heq_mul, Nat.add_mul_mod_self_right]

/-- Exact `IxCC.Lir.Stmt.exec` correctness of `glAddStmts` for ANY `va, vb : UInt64`. -/
theorem glAddStmts_exec (a b : Arg) (base : VReg) (ρ : Env) (mem : IxCC.X86.Memory) (ctx : Word)
    (va vb : Word) (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb) :
    ∃ ρ', execStmts (glAddStmts a b base) ρ mem ctx = some (ρ', mem) ∧
      ∃ res, ρ'[base + 8]? = some res ∧
        res.toNat < glModulusNat ∧
        res.toNat = (va.toNat + vb.toNat) % glModulusNat ∧
        res = (Goldilocks.add ⟨va⟩ ⟨vb⟩).val := by
  let s1 : Word := va + vb
  let c1 : Word := if 2 ^ 64 ≤ va.toNat + vb.toNat then 1 else 0
  let adj1 : Word := if c1 != 0 then glEpsU64 else 0
  let s2 : Word := s1 + adj1
  let c2 : Word := if 2 ^ 64 ≤ s1.toNat + adj1.toNat then 1 else 0
  let adj2 : Word := if c2 != 0 then glEpsU64 else 0
  let s3 : Word := s2 + adj2
  let ρ1 := (ρ.insert base s1).insert (base + 1) c1
  let ρ2 := ρ1.insert (base + 2) adj1
  let ρ3 := (ρ2.insert (base + 3) s2).insert (base + 4) c2
  let ρ4 := ρ3.insert (base + 5) adj2
  let ρ5 := ρ4.insert (base + 6) s3
  let pre5 : List Stmt := [
    .limb base (base + 1) (.addCarry64 a b (.imm 0)),
    .assign (base + 2) (.select .ne .w64 (.v (base + 1)) (.imm 0) (.imm glEpsU64) (.imm 0)),
    .limb (base + 3) (base + 4) (.addCarry64 (.v base) (.v (base + 2)) (.imm 0)),
    .assign (base + 5) (.select .ne .w64 (.v (base + 4)) (.imm 0) (.imm glEpsU64) (.imm 0)),
    .assign (base + 6) (.bin .add .w64 (.v (base + 3)) (.v (base + 5)))
  ]
  have hρ1_c1 : (Arg.v (base + 1)).eval ρ1 = some c1 := getElem?_insert_eq
  have hρ2_s1 : (Arg.v base).eval ρ2 = some s1 := by
    simp only [Arg.eval, ρ2, ρ1,
      getElem?_insert_ne (vreg_add_ne_self base (show 0 < 2 by decide)),
      getElem?_insert_ne (vreg_add_ne_self base (show 0 < 1 by decide)),
      getElem?_insert_eq]
  have hρ2_a1 : (Arg.v (base + 2)).eval ρ2 = some adj1 := getElem?_insert_eq
  have hρ3_c2 : (Arg.v (base + 4)).eval ρ3 = some c2 := getElem?_insert_eq
  have hρ4_s2 : (Arg.v (base + 3)).eval ρ4 = some s2 := by
    simp only [Arg.eval, ρ4, ρ3,
      getElem?_insert_ne (vreg_add_ne base (show 5 ≠ 3 by decide)),
      getElem?_insert_ne (vreg_add_ne base (show 4 ≠ 3 by decide)),
      getElem?_insert_eq]
  have hρ4_a2 : (Arg.v (base + 5)).eval ρ4 = some adj2 := getElem?_insert_eq
  have hpre : execStmts pre5 ρ mem ctx = some (ρ5, mem) := by
    unfold pre5
    rw [execStmts_cons (exec_limb (eval_addCarry64_zero ha hb))]
    rw [execStmts_cons (exec_assign (eval_select_w64 hρ1_c1 rfl rfl rfl))]
    have hcond1 : (if Cond.holds .ne .w64 c1 0 then glEpsU64 else 0) = adj1 := by
      simp [Cond.holds, u64_trunc64, adj1]
    rw [hcond1]
    rw [execStmts_cons (exec_limb (eval_addCarry64_zero hρ2_s1 hρ2_a1))]
    rw [execStmts_cons (exec_assign (eval_select_w64 hρ3_c2 rfl rfl rfl))]
    have hcond2 : (if Cond.holds .ne .w64 c2 0 then glEpsU64 else 0) = adj2 := by
      simp [Cond.holds, u64_trunc64, adj2]
    rw [hcond2]
    rw [execStmts_cons (exec_assign (eval_bin_add_w64 hρ4_s2 hρ4_a2))]
    rfl
  have hsplit : glAddStmts a b base = pre5 ++ glCanonStmts (.v (base + 6)) (base + 7) := rfl
  rw [hsplit, execStmts_append, hpre]
  dsimp only [Option.bind]
  have hs3_eval : (Arg.v (base + 6)).eval ρ5 = some s3 := getElem?_insert_eq
  obtain ⟨ρ', hcanExec, res, hres, hresLt, hresMod, _⟩ :=
    glCanonStmts_exec (.v (base + 6)) (base + 7) ρ5 mem ctx s3 hs3_eval
      (by intro r hr; simp [Arg.uses, Arg.vreg?] at hr; subst hr; exact Nat.add_lt_add_left (by decide) base)
  have hmod : s3.toNat % glModulusNat = (va.toNat + vb.toNat) % glModulusNat := glAdd_arith va vb
  refine ⟨ρ', hcanExec, res, hres, hresLt, by rw [hresMod, hmod], ?_⟩
  apply UInt64.toNat_inj.mp
  have hGold := Goldilocks.toNat_add ⟨va⟩ ⟨vb⟩
  have hGoldCan := Goldilocks.canonical_add ⟨va⟩ ⟨vb⟩
  have hGoldVal : (Goldilocks.add ⟨va⟩ ⟨vb⟩).val.toNat = (va.toNat + vb.toNat) % glModulusNat := by
    have h1 := Goldilocks.toNat_eq_val_of_canonical hGoldCan
    rw [← h1, hGold]
    simp [Goldilocks.toNat, Goldilocks.modulus, goldilocksMod, glModulusNat, Nat.add_mod]
  rw [hresMod, hmod, hGoldVal]

private theorem glSub_arith (va vb : Word)
    (hca : va.toNat < glModulusNat) (hcb : vb.toNat < glModulusNat) :
    let d1 : Word := va - vb
    let b1 : Word := if va.toNat < vb.toNat then 1 else 0
    let adj1 : Word := if b1 != 0 then glEpsU64 else 0
    let d2 : Word := d1 - adj1
    let b2 : Word := if d1.toNat < adj1.toNat then 1 else 0
    let adj2 : Word := if b2 != 0 then glEpsU64 else 0
    let d3 : Word := d2 - adj2
    d3.toNat = (va.toNat + glModulusNat - vb.toNat) % glModulusNat := by
  intro d1 b1 adj1 d2 b2 adj2 d3
  have hp : glModulusNat = 2 ^ 64 - (2 ^ 32 - 1) := by decide
  have hadj1_all : adj1.toNat = if va.toNat < vb.toNat then 2 ^ 32 - 1 else 0 :=
    adj_of_cond (va.toNat < vb.toNat)
  have hadj2_all : adj2.toNat = if d1.toNat < adj1.toNat then 2 ^ 32 - 1 else 0 :=
    adj_of_cond (d1.toNat < adj1.toNat)
  by_cases hlt : va.toNat < vb.toNat
  · have hd1_n : d1.toNat = 2 ^ 64 + va.toNat - vb.toNat := by
      dsimp only [d1]; rw [u64_toNat_sub_split, ite_eq_right (by omega)]
    have hadj1 : adj1.toNat = 2 ^ 32 - 1 := by rw [hadj1_all, ite_eq_left hlt]
    have hge1 : adj1.toNat ≤ d1.toNat := by omega
    have hd2_n : d2.toNat = d1.toNat - adj1.toNat := by
      dsimp only [d2]; rw [u64_toNat_sub_split, ite_eq_left hge1]
    have hadj2 : adj2.toNat = 0 := by rw [hadj2_all, ite_eq_right (by omega)]
    have hd3_n : d3.toNat = d2.toNat := by
      dsimp only [d3]; rw [u64_toNat_sub_split, hadj2, ite_eq_left (Nat.zero_le _), Nat.sub_zero]
    rw [hd3_n, hd2_n, hd1_n, hadj1]
    have hltp : va.toNat + glModulusNat - vb.toNat < glModulusNat := by omega
    rw [Nat.mod_eq_of_lt hltp]; omega
  · have hd1_n : d1.toNat = va.toNat - vb.toNat := by
      dsimp only [d1]; rw [u64_toNat_sub_split, ite_eq_left (by omega)]
    have hadj1 : adj1.toNat = 0 := by rw [hadj1_all, ite_eq_right hlt]
    have hd2_n : d2.toNat = d1.toNat := by
      dsimp only [d2]; rw [u64_toNat_sub_split, hadj1, ite_eq_left (Nat.zero_le _), Nat.sub_zero]
    have hadj2 : adj2.toNat = 0 := by rw [hadj2_all, ite_eq_right (by omega)]
    have hd3_n : d3.toNat = d2.toNat := by
      dsimp only [d3]; rw [u64_toNat_sub_split, hadj2, ite_eq_left (Nat.zero_le _), Nat.sub_zero]
    rw [hd3_n, hd2_n, hd1_n]
    have heq : va.toNat + glModulusNat - vb.toNat = (va.toNat - vb.toNat) + glModulusNat := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Exact `IxCC.Lir.Stmt.exec` correctness of `glSubStmts` on canonical inputs `< p`. -/
theorem glSubStmts_exec (a b : Arg) (base : VReg) (ρ : Env) (mem : IxCC.X86.Memory) (ctx : Word)
    (va vb : Word) (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb)
    (hca : va.toNat < glModulusNat) (hcb : vb.toNat < glModulusNat) :
    ∃ ρ', execStmts (glSubStmts a b base) ρ mem ctx = some (ρ', mem) ∧
      ∃ res, ρ'[base + 8]? = some res ∧
        res.toNat < glModulusNat ∧
        res.toNat = (va.toNat + glModulusNat - vb.toNat) % glModulusNat ∧
        res = (Goldilocks.sub ⟨va⟩ ⟨vb⟩).val := by
  let d1 : Word := va - vb
  let b1 : Word := if va.toNat < vb.toNat then 1 else 0
  let adj1 : Word := if b1 != 0 then glEpsU64 else 0
  let d2 : Word := d1 - adj1
  let b2 : Word := if d1.toNat < adj1.toNat then 1 else 0
  let adj2 : Word := if b2 != 0 then glEpsU64 else 0
  let d3 : Word := d2 - adj2
  let ρ1 := (ρ.insert base d1).insert (base + 1) b1
  let ρ2 := ρ1.insert (base + 2) adj1
  let ρ3 := (ρ2.insert (base + 3) d2).insert (base + 4) b2
  let ρ4 := ρ3.insert (base + 5) adj2
  let ρ5 := ρ4.insert (base + 6) d3
  let pre5 : List Stmt := [
    .limb base (base + 1) (.subBorrow64 a b (.imm 0)),
    .assign (base + 2) (.select .ne .w64 (.v (base + 1)) (.imm 0) (.imm glEpsU64) (.imm 0)),
    .limb (base + 3) (base + 4) (.subBorrow64 (.v base) (.v (base + 2)) (.imm 0)),
    .assign (base + 5) (.select .ne .w64 (.v (base + 4)) (.imm 0) (.imm glEpsU64) (.imm 0)),
    .assign (base + 6) (.bin .sub .w64 (.v (base + 3)) (.v (base + 5)))
  ]
  have hρ1_b1 : (Arg.v (base + 1)).eval ρ1 = some b1 := getElem?_insert_eq
  have hρ2_d1 : (Arg.v base).eval ρ2 = some d1 := by
    simp only [Arg.eval, ρ2, ρ1,
      getElem?_insert_ne (vreg_add_ne_self base (show 0 < 2 by decide)),
      getElem?_insert_ne (vreg_add_ne_self base (show 0 < 1 by decide)),
      getElem?_insert_eq]
  have hρ2_a1 : (Arg.v (base + 2)).eval ρ2 = some adj1 := getElem?_insert_eq
  have hρ3_b2 : (Arg.v (base + 4)).eval ρ3 = some b2 := getElem?_insert_eq
  have hρ4_d2 : (Arg.v (base + 3)).eval ρ4 = some d2 := by
    simp only [Arg.eval, ρ4, ρ3,
      getElem?_insert_ne (vreg_add_ne base (show 5 ≠ 3 by decide)),
      getElem?_insert_ne (vreg_add_ne base (show 4 ≠ 3 by decide)),
      getElem?_insert_eq]
  have hρ4_a2 : (Arg.v (base + 5)).eval ρ4 = some adj2 := getElem?_insert_eq
  have hpre : execStmts pre5 ρ mem ctx = some (ρ5, mem) := by
    unfold pre5
    rw [execStmts_cons (exec_limb (eval_subBorrow64_zero ha hb))]
    rw [execStmts_cons (exec_assign (eval_select_w64 hρ1_b1 rfl rfl rfl))]
    have hcond1 : (if Cond.holds .ne .w64 b1 0 then glEpsU64 else 0) = adj1 := by
      simp [Cond.holds, u64_trunc64, adj1]
    rw [hcond1]
    rw [execStmts_cons (exec_limb (eval_subBorrow64_zero hρ2_d1 hρ2_a1))]
    rw [execStmts_cons (exec_assign (eval_select_w64 hρ3_b2 rfl rfl rfl))]
    have hcond2 : (if Cond.holds .ne .w64 b2 0 then glEpsU64 else 0) = adj2 := by
      simp [Cond.holds, u64_trunc64, adj2]
    rw [hcond2]
    rw [execStmts_cons (exec_assign (eval_bin_sub_w64 hρ4_d2 hρ4_a2))]
    rfl
  have hsplit : glSubStmts a b base = pre5 ++ glCanonStmts (.v (base + 6)) (base + 7) := rfl
  rw [hsplit, execStmts_append, hpre]
  dsimp only [Option.bind]
  have hd3_eval : (Arg.v (base + 6)).eval ρ5 = some d3 := getElem?_insert_eq
  obtain ⟨ρ', hcanExec, res, hres, hresLt, hresMod, _⟩ :=
    glCanonStmts_exec (.v (base + 6)) (base + 7) ρ5 mem ctx d3 hd3_eval
      (by intro r hr; simp [Arg.uses, Arg.vreg?] at hr; subst hr; exact Nat.add_lt_add_left (by decide) base)
  have hd3_exact : d3.toNat = (va.toNat + glModulusNat - vb.toNat) % glModulusNat :=
    glSub_arith va vb hca hcb
  have hres_exact : res.toNat = (va.toNat + glModulusNat - vb.toNat) % glModulusNat := by
    rw [hresMod, hd3_exact, Nat.mod_mod]
  refine ⟨ρ', hcanExec, res, hres, hresLt, hres_exact, ?_⟩
  apply UInt64.toNat_inj.mp
  have hGold := Goldilocks.toNat_sub ⟨va⟩ ⟨vb⟩
  have hGoldCan := Goldilocks.canonical_sub ⟨va⟩ ⟨vb⟩
  have hGoldVal : (Goldilocks.sub ⟨va⟩ ⟨vb⟩).val.toNat = (va.toNat + glModulusNat - vb.toNat) % glModulusNat := by
    have h1 := Goldilocks.toNat_eq_val_of_canonical hGoldCan
    rw [← h1, hGold]
    have hta : Goldilocks.toNat ⟨va⟩ = va.toNat := Nat.mod_eq_of_lt hca
    have htb : Goldilocks.toNat ⟨vb⟩ = vb.toNat := Nat.mod_eq_of_lt hcb
    rw [hta, htb]; rfl
  rw [hres_exact, hGoldVal]

private theorem glMul_arith (va vb : Word) :
    let lo : Word := va * vb
    let hi : Word := UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64)
    let hiLo : Word := hi &&& glEpsU64
    let hiHi : Word := hi >>> (32 &&& shiftMask .w64)
    let d0 : Word := lo - hiHi
    let b0 : Word := if lo.toNat < hiHi.toNat then 1 else 0
    let adj0 : Word := if b0 != 0 then glEpsU64 else 0
    let d1 : Word := d0 - adj0
    let hiLoShl : Word := hiLo <<< (32 &&& shiftMask .w64)
    let t : Word := hiLoShl - hiLo
    let s1 : Word := d1 + t
    let c1 : Word := if 2 ^ 64 ≤ d1.toNat + t.toNat then 1 else 0
    let adj1 : Word := if c1 != 0 then glEpsU64 else 0
    let s2 : Word := s1 + adj1
    s2.toNat % glModulusNat = (va.toNat * vb.toNat) % glModulusNat := by
  intro lo hi hiLo hiHi d0 b0 adj0 d1 hiLoShl t s1 c1 adj1 s2
  have hva := UInt64.toNat_lt va
  have hvb := UInt64.toNat_lt vb
  have hlo_n : lo.toNat = (va.toNat * vb.toNat) % 2 ^ 64 := UInt64.toNat_mul va vb
  have hhi_lt : (va.toNat * vb.toNat) / 2 ^ 64 < 2 ^ 64 := by
    have : va.toNat * vb.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hva hvb
    exact Nat.div_lt_of_lt_mul this
  have hhi_n : hi.toNat = (va.toNat * vb.toNat) / 2 ^ 64 := by
    dsimp only [hi]; rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hhi_lt
  have hprod : va.toNat * vb.toNat = lo.toNat + hi.toNat * 2 ^ 64 := by
    rw [hlo_n, hhi_n]; omega
  have hhiLo_n : hiLo.toNat = hi.toNat % 2 ^ 32 := by
    dsimp only [hiLo]
    rw [UInt64.toNat_and, glEpsU64_toNat, Nat.and_two_pow_sub_one_eq_mod]
  have hhiHi_n : hiHi.toNat = hi.toNat / 2 ^ 32 := by
    dsimp only [hiHi]
    rw [UInt64.toNat_shiftRight, show (32 &&& shiftMask .w64).toNat % 64 = 32 from rfl,
        Nat.shiftRight_eq_div_pow]
  have hhiLo_lt : hiLo.toNat < 2 ^ 32 := by rw [hhiLo_n]; exact Nat.mod_lt _ (by decide)
  have hhiHi_lt : hiHi.toNat < 2 ^ 32 := by
    rw [hhiHi_n]; have := UInt64.toNat_lt hi; omega
  have hhi_split : hi.toNat = hiLo.toNat + hiHi.toNat * 2 ^ 32 := by
    rw [hhiLo_n, hhiHi_n]; omega
  have hshl_n : hiLoShl.toNat = hiLo.toNat * 2 ^ 32 := by
    dsimp only [hiLoShl]
    rw [UInt64.toNat_shiftLeft, show (32 &&& shiftMask .w64).toNat % 64 = 32 from rfl,
        Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have ht_n : t.toNat = hiLo.toNat * (2 ^ 32 - 1) := by
    dsimp only [t]
    rw [u64_toNat_sub_split, hshl_n, ite_eq_left (by omega)]
    have h1 : hiLo.toNat * (2 ^ 32 - 1) + hiLo.toNat = hiLo.toNat * 2 ^ 32 := by
      rw [← Nat.mul_succ]; rfl
    omega
  have ht_le : t.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
    rw [ht_n]; exact Nat.mul_le_mul_right _ (by omega)
  have hadj0_all : adj0.toNat = if lo.toNat < hiHi.toNat then 2 ^ 32 - 1 else 0 :=
    adj_of_cond (lo.toNat < hiHi.toNat)
  have hadj1_all : adj1.toNat = if 2 ^ 64 ≤ d1.toNat + t.toNat then 2 ^ 32 - 1 else 0 :=
    adj_of_cond (2 ^ 64 ≤ d1.toNat + t.toNat)
  have hd1_n : d1.toNat + hiHi.toNat = lo.toNat + (if lo.toNat < hiHi.toNat then glModulusNat else 0) := by
    have hp : glModulusNat = 2 ^ 64 - (2 ^ 32 - 1) := by decide
    by_cases hlt : lo.toNat < hiHi.toNat
    · have hd0n : d0.toNat = 2 ^ 64 + lo.toNat - hiHi.toNat := by
        dsimp only [d0]; rw [u64_toNat_sub_split, ite_eq_right (by omega)]
      have hadj0 : adj0.toNat = 2 ^ 32 - 1 := by rw [hadj0_all, ite_eq_left hlt]
      have hd1n : d1.toNat = d0.toNat - adj0.toNat := by
        dsimp only [d1]; rw [u64_toNat_sub_split, ite_eq_left (by omega)]
      rw [ite_eq_left hlt, hd1n, hd0n, hadj0, hp]; omega
    · have hd0n : d0.toNat = lo.toNat - hiHi.toNat := by
        dsimp only [d0]; rw [u64_toNat_sub_split, ite_eq_left (by omega)]
      have hadj0 : adj0.toNat = 0 := by rw [hadj0_all, ite_eq_right hlt]
      have hd1n : d1.toNat = d0.toNat := by
        dsimp only [d1]; rw [u64_toNat_sub_split, hadj0, ite_eq_left (Nat.zero_le _), Nat.sub_zero]
      rw [ite_eq_right hlt, hd1n, hd0n]; omega
  have hs2_n : s2.toNat + (if 2 ^ 64 ≤ d1.toNat + t.toNat then glModulusNat else 0) = d1.toNat + t.toNat := by
    have hp : glModulusNat = 2 ^ 64 - (2 ^ 32 - 1) := by decide
    have hd1_lt := UInt64.toNat_lt d1
    by_cases hc : 2 ^ 64 ≤ d1.toNat + t.toNat
    · have hs1n : s1.toNat = d1.toNat + t.toNat - 2 ^ 64 := by
        dsimp only [s1]; rw [u64_toNat_add_split, ite_eq_right (by omega)]
      have hadj1 : adj1.toNat = 2 ^ 32 - 1 := by rw [hadj1_all, ite_eq_left hc]
      have hnoovf : s1.toNat + adj1.toNat < 2 ^ 64 := by
        rw [hs1n, hadj1]; omega
      have hs2n : s2.toNat = s1.toNat + adj1.toNat := by
        dsimp only [s2]; rw [u64_toNat_add_split, ite_eq_left hnoovf]
      rw [ite_eq_left hc, hs2n, hs1n, hadj1, hp]; omega
    · have hs1n : s1.toNat = d1.toNat + t.toNat := by
        dsimp only [s1]; rw [u64_toNat_add_split, ite_eq_left (by omega)]
      have hadj1 : adj1.toNat = 0 := by rw [hadj1_all, ite_eq_right hc]
      have hs2n : s2.toNat = s1.toNat := by
        dsimp only [s2]; rw [u64_toNat_add_split, hadj1, Nat.add_zero, ite_eq_left (UInt64.toNat_lt s1)]
      rw [ite_eq_right hc, hs2n, hs1n]; omega
  have h296 : (2 ^ 96 : Nat) + 1 = (2 ^ 32 + 1) * glModulusNat := by decide
  have h264 : (2 ^ 64 : Nat) = glModulusNat + (2 ^ 32 - 1) := by decide
  have hLHS : va.toNat * vb.toNat + hiHi.toNat =
      lo.toNat + hiLo.toNat * (2 ^ 32 - 1) +
      (hiLo.toNat + hiHi.toNat * (2 ^ 32 + 1)) * glModulusNat := by
    have hmul : hi.toNat * 2 ^ 64 = hiLo.toNat * 2 ^ 64 + hiHi.toNat * 2 ^ 96 := by
      rw [hhi_split, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
    have h1 : hiHi.toNat * 2 ^ 96 + hiHi.toNat = hiHi.toNat * ((2 ^ 32 + 1) * glModulusNat) := by
      rw [← h296, Nat.mul_succ]
    have h2 : hiLo.toNat * (glModulusNat + (2 ^ 32 - 1)) = hiLo.toNat * glModulusNat + hiLo.toNat * (2 ^ 32 - 1) :=
      Nat.mul_add ..
    have h3 : (hiLo.toNat + hiHi.toNat * (2 ^ 32 + 1)) * glModulusNat =
        hiLo.toNat * glModulusNat + hiHi.toNat * ((2 ^ 32 + 1) * glModulusNat) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [hprod, hmul, h264, h2, h3]
    calc lo.toNat + (hiLo.toNat * glModulusNat + hiLo.toNat * (2 ^ 32 - 1) + hiHi.toNat * 2 ^ 96) + hiHi.toNat
        = lo.toNat + hiLo.toNat * (2 ^ 32 - 1) + (hiLo.toNat * glModulusNat + (hiHi.toNat * 2 ^ 96 + hiHi.toNat)) := by ac_rfl
      _ = lo.toNat + hiLo.toNat * (2 ^ 32 - 1) + (hiLo.toNat * glModulusNat + hiHi.toNat * ((2 ^ 32 + 1) * glModulusNat)) := by rw [h1]
  have hRHS : s2.toNat + hiHi.toNat +
      ((if 2 ^ 64 ≤ d1.toNat + t.toNat then 1 else 0) * glModulusNat) =
      lo.toNat + hiLo.toNat * (2 ^ 32 - 1) +
      ((if lo.toNat < hiHi.toNat then 1 else 0) * glModulusNat) := by
    rw [← ht_n]
    by_cases hlt : lo.toNat < hiHi.toNat <;>
    by_cases hc : 2 ^ 64 ≤ d1.toNat + t.toNat <;>
    simp only [hlt, hc, ↓reduceIte, Nat.one_mul, Nat.zero_mul] at hd1_n hs2_n ⊢ <;> omega
  have hcong : (s2.toNat + hiHi.toNat) % glModulusNat = (va.toNat * vb.toNat + hiHi.toNat) % glModulusNat := by
    have h1 : (va.toNat * vb.toNat + hiHi.toNat) % glModulusNat =
        (lo.toNat + hiLo.toNat * (2 ^ 32 - 1)) % glModulusNat := by
      rw [hLHS, Nat.add_mul_mod_self_right]
    have h2 : (s2.toNat + hiHi.toNat) % glModulusNat =
        (lo.toNat + hiLo.toNat * (2 ^ 32 - 1)) % glModulusNat := by
      have := congrArg (· % glModulusNat) hRHS
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at this
      exact this
    exact h2.trans h1.symm
  have hcancel : ∀ x y k m : Nat, 0 < m → (x + k) % m = (y + k) % m → x % m = y % m := by
    intro x y k m hm heq
    have h1 : ((x + k) % m + (m - k % m)) % m = ((y + k) % m + (m - k % m)) % m :=
      congrArg (fun z => (z + (m - k % m)) % m) heq
    have hkm : k % m < m := Nat.mod_lt k hm
    have hsimp : ∀ z : Nat, ((z + k) % m + (m - k % m)) % m = z % m := by
      intro z
      rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod]
      have hk : (k + (m - k % m)) % m = 0 := by
        have : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
        have : k + (m - k % m) = m * (k / m + 1) := by rw [Nat.mul_succ]; omega
        rw [this, Nat.mul_mod_right]
      rw [hk, Nat.add_zero]
    rw [hsimp x, hsimp y] at h1
    exact h1
  exact hcancel s2.toNat (va.toNat * vb.toNat) hiHi.toNat glModulusNat (by decide) hcong

/-- Exact `IxCC.Lir.Stmt.exec` correctness of `glMulStmts` for ANY `va, vb : UInt64`. -/
theorem glMulStmts_exec (a b : Arg) (base : VReg) (ρ : Env) (mem : IxCC.X86.Memory) (ctx : Word)
    (va vb : Word) (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb) :
    ∃ ρ', execStmts (glMulStmts a b base) ρ mem ctx = some (ρ', mem) ∧
      ∃ res, ρ'[base + 15]? = some res ∧
        res.toNat < glModulusNat ∧
        res.toNat = (va.toNat * vb.toNat) % glModulusNat ∧
        res = (Goldilocks.mul ⟨va⟩ ⟨vb⟩).val := by
  let lo : Word := va * vb
  let hi : Word := UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64)
  let hiLo : Word := hi &&& glEpsU64
  let hiHi : Word := hi >>> (32 &&& shiftMask .w64)
  let d0 : Word := lo - hiHi
  let b0 : Word := if lo.toNat < hiHi.toNat then 1 else 0
  let adj0 : Word := if b0 != 0 then glEpsU64 else 0
  let d1 : Word := d0 - adj0
  let hiLoShl : Word := hiLo <<< (32 &&& shiftMask .w64)
  let t : Word := hiLoShl - hiLo
  let s1 : Word := d1 + t
  let c1 : Word := if 2 ^ 64 ≤ d1.toNat + t.toNat then 1 else 0
  let adj1 : Word := if c1 != 0 then glEpsU64 else 0
  let s2 : Word := s1 + adj1
  let ρ1 := (ρ.insert base lo).insert (base + 1) hi
  let ρ2 := ρ1.insert (base + 2) hiLo
  let ρ3 := ρ2.insert (base + 3) hiHi
  let ρ4 := (ρ3.insert (base + 4) d0).insert (base + 5) b0
  let ρ5 := ρ4.insert (base + 6) adj0
  let ρ6 := ρ5.insert (base + 7) d1
  let ρ7 := ρ6.insert (base + 8) hiLoShl
  let ρ8 := ρ7.insert (base + 9) t
  let ρ9 := (ρ8.insert (base + 10) s1).insert (base + 11) c1
  let ρ10 := ρ9.insert (base + 12) adj1
  let ρ11 := ρ10.insert (base + 13) s2
  let pre11 : List Stmt := [
    .limb base (base + 1) (.mulWide64 a b),
    .assign (base + 2) (.bin .and .w64 (.v (base + 1)) (.imm glEpsU64)),
    .assign (base + 3) (.bin .shr .w64 (.v (base + 1)) (.imm 32)),
    .limb (base + 4) (base + 5) (.subBorrow64 (.v base) (.v (base + 3)) (.imm 0)),
    .assign (base + 6) (.select .ne .w64 (.v (base + 5)) (.imm 0) (.imm glEpsU64) (.imm 0)),
    .assign (base + 7) (.bin .sub .w64 (.v (base + 4)) (.v (base + 6))),
    .assign (base + 8) (.bin .shl .w64 (.v (base + 2)) (.imm 32)),
    .assign (base + 9) (.bin .sub .w64 (.v (base + 8)) (.v (base + 2))),
    .limb (base + 10) (base + 11) (.addCarry64 (.v (base + 7)) (.v (base + 9)) (.imm 0)),
    .assign (base + 12) (.select .ne .w64 (.v (base + 11)) (.imm 0) (.imm glEpsU64) (.imm 0)),
    .assign (base + 13) (.bin .add .w64 (.v (base + 10)) (.v (base + 12)))
  ]
  have h1_hi : (Arg.v (base + 1)).eval ρ1 = some hi := getElem?_insert_eq
  have h2_hi : (Arg.v (base + 1)).eval ρ2 = some hi := by
    simp only [Arg.eval, ρ2, ρ1, getElem?_insert_ne (vreg_add_ne base (show 2 ≠ 1 by decide)), getElem?_insert_eq]
  have h3_lo : (Arg.v base).eval ρ3 = some lo := by
    simp only [Arg.eval, ρ3, ρ2, ρ1,
      getElem?_insert_ne (vreg_add_ne_self base (show 0 < 3 by decide)),
      getElem?_insert_ne (vreg_add_ne_self base (show 0 < 2 by decide)),
      getElem?_insert_ne (vreg_add_ne_self base (show 0 < 1 by decide)), getElem?_insert_eq]
  have h3_hiHi : (Arg.v (base + 3)).eval ρ3 = some hiHi := getElem?_insert_eq
  have h4_b0 : (Arg.v (base + 5)).eval ρ4 = some b0 := getElem?_insert_eq
  have h5_d0 : (Arg.v (base + 4)).eval ρ5 = some d0 := by
    simp only [Arg.eval, ρ5, ρ4,
      getElem?_insert_ne (vreg_add_ne base (show 6 ≠ 4 by decide)),
      getElem?_insert_ne (vreg_add_ne base (show 5 ≠ 4 by decide)), getElem?_insert_eq]
  have h5_a0 : (Arg.v (base + 6)).eval ρ5 = some adj0 := getElem?_insert_eq
  have h6_hiLo : (Arg.v (base + 2)).eval ρ6 = some hiLo := by
    simp only [Arg.eval, ρ6, ρ5, ρ4, ρ3, ρ2,
      getElem?_insert_ne (vreg_add_ne base (show 7 ≠ 2 by decide)),
      getElem?_insert_ne (vreg_add_ne base (show 6 ≠ 2 by decide)),
      getElem?_insert_ne (vreg_add_ne base (show 5 ≠ 2 by decide)),
      getElem?_insert_ne (vreg_add_ne base (show 4 ≠ 2 by decide)),
      getElem?_insert_ne (vreg_add_ne base (show 3 ≠ 2 by decide)), getElem?_insert_eq]
  have h7_shl : (Arg.v (base + 8)).eval ρ7 = some hiLoShl := getElem?_insert_eq
  have h7_hiLo : (Arg.v (base + 2)).eval ρ7 = some hiLo := by
    simp only [Arg.eval, ρ7, getElem?_insert_ne (vreg_add_ne base (show 8 ≠ 2 by decide))]; exact h6_hiLo
  have h8_d1 : (Arg.v (base + 7)).eval ρ8 = some d1 := by
    simp only [Arg.eval, ρ8, ρ7, ρ6,
      getElem?_insert_ne (vreg_add_ne base (show 9 ≠ 7 by decide)),
      getElem?_insert_ne (vreg_add_ne base (show 8 ≠ 7 by decide)), getElem?_insert_eq]
  have h8_t : (Arg.v (base + 9)).eval ρ8 = some t := getElem?_insert_eq
  have h9_c1 : (Arg.v (base + 11)).eval ρ9 = some c1 := getElem?_insert_eq
  have h10_s1 : (Arg.v (base + 10)).eval ρ10 = some s1 := by
    simp only [Arg.eval, ρ10, ρ9,
      getElem?_insert_ne (vreg_add_ne base (show 12 ≠ 10 by decide)),
      getElem?_insert_ne (vreg_add_ne base (show 11 ≠ 10 by decide)), getElem?_insert_eq]
  have h10_a1 : (Arg.v (base + 12)).eval ρ10 = some adj1 := getElem?_insert_eq
  have hpre : execStmts pre11 ρ mem ctx = some (ρ11, mem) := by
    unfold pre11
    rw [execStmts_cons (exec_limb (eval_mulWide64 ha hb))]
    rw [execStmts_cons (exec_assign (eval_bin_and_w64 h1_hi rfl))]
    rw [execStmts_cons (exec_assign (eval_bin_shr_w64 h2_hi rfl))]
    rw [execStmts_cons (exec_limb (eval_subBorrow64_zero h3_lo h3_hiHi))]
    rw [execStmts_cons (exec_assign (eval_select_w64 h4_b0 rfl rfl rfl))]
    have hcond0 : (if Cond.holds .ne .w64 b0 0 then glEpsU64 else 0) = adj0 := by
      simp [Cond.holds, u64_trunc64, adj0]
    rw [hcond0]
    rw [execStmts_cons (exec_assign (eval_bin_sub_w64 h5_d0 h5_a0))]
    rw [execStmts_cons (exec_assign (eval_bin_shl_w64 h6_hiLo rfl))]
    rw [execStmts_cons (exec_assign (eval_bin_sub_w64 h7_shl h7_hiLo))]
    rw [execStmts_cons (exec_limb (eval_addCarry64_zero h8_d1 h8_t))]
    rw [execStmts_cons (exec_assign (eval_select_w64 h9_c1 rfl rfl rfl))]
    have hcond1 : (if Cond.holds .ne .w64 c1 0 then glEpsU64 else 0) = adj1 := by
      simp [Cond.holds, u64_trunc64, adj1]
    rw [hcond1]
    rw [execStmts_cons (exec_assign (eval_bin_add_w64 h10_s1 h10_a1))]
    rfl
  have hsplit : glMulStmts a b base = pre11 ++ glCanonStmts (.v (base + 13)) (base + 14) := rfl
  rw [hsplit, execStmts_append, hpre]
  dsimp only [Option.bind]
  have hs2_eval : (Arg.v (base + 13)).eval ρ11 = some s2 := getElem?_insert_eq
  obtain ⟨ρ', hcanExec, res, hres, hresLt, hresMod, _⟩ :=
    glCanonStmts_exec (.v (base + 13)) (base + 14) ρ11 mem ctx s2 hs2_eval
      (by intro r hr; simp [Arg.uses, Arg.vreg?] at hr; subst hr; exact Nat.add_lt_add_left (by decide) base)
  have hmod : s2.toNat % glModulusNat = (va.toNat * vb.toNat) % glModulusNat := glMul_arith va vb
  refine ⟨ρ', hcanExec, res, hres, hresLt, by rw [hresMod, hmod], ?_⟩
  apply UInt64.toNat_inj.mp
  have hGold := Goldilocks.toNat_mul ⟨va⟩ ⟨vb⟩
  have hGoldCan := Goldilocks.canonical_mul ⟨va⟩ ⟨vb⟩
  have hGoldVal : (Goldilocks.mul ⟨va⟩ ⟨vb⟩).val.toNat = (va.toNat * vb.toNat) % glModulusNat := by
    have h1 := Goldilocks.toNat_eq_val_of_canonical hGoldCan
    rw [← h1, hGold]
    simp [Goldilocks.toNat, Goldilocks.modulus, goldilocksMod, glModulusNat, Nat.mul_mod]
  rw [hresMod, hmod, hGoldVal]

/-- **Capstone Theorem (`goldilocksLir_canonical`):**
Every branchless `IxCC.Lir` Goldilocks field arithmetic sequence (`glCanonStmts`, `glEqZeroStmts`,
`glNegStmts`, `glAddStmts`, `glSubStmts`, `glMulStmts`) executes without getting stuck under
`IxCC.Lir.Stmt.exec`, preserves memory untouched, outputs a strictly canonical Goldilocks
element `< p = 2^64 - 2^32 + 1`, and matches `IxMP.Field.Goldilocks` bit-for-bit! -/
theorem goldilocksLir_canonical (a b : Arg) (base : VReg) (ρ : Env)
    (mem : IxCC.X86.Memory) (ctx : Word) (va vb : Word)
    (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb)
    (hlta : ∀ r ∈ a.uses, r < base)
    (hca : va.toNat < glModulusNat) (hcb : vb.toNat < glModulusNat) :
    (∃ ρ' r, execStmts (glCanonStmts a base) ρ mem ctx = some (ρ', mem) ∧
      ρ'[base + 1]? = some r ∧ r.toNat < glModulusNat ∧ r = (Goldilocks.canonicalize ⟨va⟩).val) ∧
    (∃ ρ' r, execStmts (glEqZeroStmts a base) ρ mem ctx = some (ρ', mem) ∧
      ρ'[base]? = some r ∧ r.toNat < glModulusNat ∧ r = (if va == 0 then 1 else 0)) ∧
    (∃ ρ' r, execStmts (glNegStmts a base) ρ mem ctx = some (ρ', mem) ∧
      ρ'[base + 1]? = some r ∧ r.toNat < glModulusNat ∧ r = (Goldilocks.neg ⟨va⟩).val) ∧
    (∃ ρ' r, execStmts (glAddStmts a b base) ρ mem ctx = some (ρ', mem) ∧
      ρ'[base + 8]? = some r ∧ r.toNat < glModulusNat ∧ r = (Goldilocks.add ⟨va⟩ ⟨vb⟩).val) ∧
    (∃ ρ' r, execStmts (glSubStmts a b base) ρ mem ctx = some (ρ', mem) ∧
      ρ'[base + 8]? = some r ∧ r.toNat < glModulusNat ∧ r = (Goldilocks.sub ⟨va⟩ ⟨vb⟩).val) ∧
    (∃ ρ' r, execStmts (glMulStmts a b base) ρ mem ctx = some (ρ', mem) ∧
      ρ'[base + 15]? = some r ∧ r.toNat < glModulusNat ∧ r = (Goldilocks.mul ⟨va⟩ ⟨vb⟩).val) := by
  obtain ⟨ρc, hc, rc, hrc, hrcLt, _, hrcG⟩ := glCanonStmts_exec a base ρ mem ctx va ha hlta
  obtain ⟨ρz, hz, rz, hrz, hrzLt, hrzG⟩ := glEqZeroStmts_exec a base ρ mem ctx va ha
  obtain ⟨ρn, hn, rn, hrn, hrnLt, _, hrnG⟩ := glNegStmts_exec a base ρ mem ctx va ha hlta hca
  obtain ⟨ρa, hadd, ra, hra, hraLt, _, hraG⟩ := glAddStmts_exec a b base ρ mem ctx va vb ha hb
  obtain ⟨ρs, hsub, rs, hrs, hrsLt, _, hrsG⟩ := glSubStmts_exec a b base ρ mem ctx va vb ha hb hca hcb
  obtain ⟨ρm, hmul, rm, hrm, hrmLt, _, hrmG⟩ := glMulStmts_exec a b base ρ mem ctx va vb ha hb
  exact ⟨⟨ρc, rc, hc, hrc, hrcLt, hrcG⟩,
         ⟨ρz, rz, hz, hrz, hrzLt, hrzG⟩,
         ⟨ρn, rn, hn, hrn, hrnLt, hrnG⟩,
         ⟨ρa, ra, hadd, hra, hraLt, hraG⟩,
         ⟨ρs, rs, hsub, hrs, hrsLt, hrsG⟩,
         ⟨ρm, rm, hmul, hrm, hrmLt, hrmG⟩⟩

/-! ## Fermat `a^(p - 2)` Goldilocks Inversion Functions (`fn_gl_sqrN`, `fn_gl_inv`) -/

/-- Build `fn_gl_sqrN(x, count) -> x^(2^count) mod p` (`results = 1`).
Zero critical edges, entry block 0 has 0 predecessors. -/
def buildGlSqrNFunc : Func :=
  let mulRes := (emitGlMul (.v 2) (.v 2)).run { nextVReg := 4 }
  let cur' := mulRes.1
  let rem' := mulRes.2.nextVReg
  let stmts2 := mulRes.2.stmts.push (.assign rem' (.bin .sub .w64 (.v 3) (.imm 1)))
  let retV := rem' + 1
  { name := "aiur_gl_sqrN"
    params := [0, 1]
    results := 1
    blocks := #[
      { params := [], body := #[], term := .jump { target := 1, args := [.v 0, .v 1] } },
      { params := [2, 3], body := #[],
        term := .br .eq .w64 (.v 3) (.imm 0) { target := 3, args := [.v 2] } { target := 2, args := [] } },
      { params := [], body := stmts2, term := .jump { target := 1, args := [.v cur', .v rem'] } },
      { params := [retV], body := #[], term := .ret [.v retV] }
    ] }

/-- Build `fn_gl_inv(a) -> (status, a^(p-2) mod p)` (`results = 2`) using the exact
72-op Goldilocks Fermat addition chain `a^((2^31 - 1) * 2^33 + (2^32 - 1))`.
Fails closed returning `(1, 0)` with `[r15 + 0x020] = 4` (`errDivZero`) if `a == 0`. -/
def buildGlInvFunc (sqrNFunId : FunId) : Func :=
  let buildChain : LirB VReg := do
    let s1 ← emitGlMul (.v 0) (.v 0)
    let t2 ← emitGlMul (.v s1) (.v 0)           -- a^(2^2 - 1)
    let s2 ← emitGlMul (.v t2) (.v t2)
    let t3 ← emitGlMul (.v s2) (.v 0)           -- a^(2^3 - 1)
    let p6 ← freshVReg; emitStmt (.call [p6] sqrNFunId [.v t3, .imm 3])
    let t6 ← emitGlMul (.v p6) (.v t3)          -- a^(2^6 - 1)
    let p12 ← freshVReg; emitStmt (.call [p12] sqrNFunId [.v t6, .imm 6])
    let t12 ← emitGlMul (.v p12) (.v t6)        -- a^(2^12 - 1)
    let p24 ← freshVReg; emitStmt (.call [p24] sqrNFunId [.v t12, .imm 12])
    let t24 ← emitGlMul (.v p24) (.v t12)       -- a^(2^24 - 1)
    let p30 ← freshVReg; emitStmt (.call [p30] sqrNFunId [.v t24, .imm 6])
    let t30 ← emitGlMul (.v p30) (.v t6)        -- a^(2^30 - 1)
    let s30 ← emitGlMul (.v t30) (.v t30)
    let t31 ← emitGlMul (.v s30) (.v 0)         -- a^(2^31 - 1)
    let s31 ← emitGlMul (.v t31) (.v t31)
    let t32 ← emitGlMul (.v s31) (.v 0)         -- a^(2^32 - 1)
    let p33 ← freshVReg; emitStmt (.call [p33] sqrNFunId [.v t31, .imm 33])
    emitGlMul (.v p33) (.v t32)                 -- a^(p - 2)
  let (resV, st) := buildChain.run { nextVReg := 1 }
  { name := "aiur_gl_inv"
    params := [0]
    results := 2
    blocks := #[
      { params := [], body := #[],
        term := .br .eq .w64 (.v 0) (.imm 0) { target := 2 } { target := 1 } },
      { params := [], body := st.stmts, term := .ret [.imm 0, .v resV] },
      { params := [],
        body := #[.store .w64 { base := some .ctx, disp := 0x020 } (.imm 4)],
        term := .ret [.imm 1, .imm 0], cold := true }
    ] }

/-! ## Inline Closed-Form `DirectMapOp` (All 13 `UInt8` Maps) & `DirectHint` Emitters -/

/-- Emit inline `Lir` for any of the 13 `UInt8` `DirectMapKind`s.
Returns `(okFlagVReg, outVRegs)` where `okFlagVReg == 1` iff inputs are in domain (0..255 or 0..767). -/
def emitDirectMapLir (kind : DirectMapKind) (args : List Arg) : LirB (VReg × List VReg) := do
  let checkByte (a : Arg) : LirB VReg :=
    emitAssign (.test .ule .w64 a (.imm 255))
  let checkPair (a b : Arg) : LirB VReg := do
    let o ← emitAssign (.bin .or .w64 a b)
    emitAssign (.test .ule .w64 (.v o) (.imm 255))
  match kind, args with
  | .fromField, [x] => pure (← checkByte x, [← emitAssign (.arg x)])
  | .rangePair, [a, b] => pure (← checkPair a b, [])
  | .rawXor, [a, b] => pure (← checkPair a b, [← emitAssign (.bin .xor .w64 a b)])
  | .rawAnd, [a, b] => pure (← checkPair a b, [← emitAssign (.bin .and .w64 a b)])
  | .rawOr, [a, b] => pure (← checkPair a b, [← emitAssign (.bin .or .w64 a b)])
  | .rawLt, [a, b] => pure (← checkPair a b, [← emitAssign (.test .ult .w64 a b)])
  | .rawAdd, [a, b] =>
      let ok ← checkPair a b
      let s ← emitAssign (.bin .add .w64 a b)
      pure (ok, [← emitAssign (.bin .and .w64 (.v s) (.imm 255)),
                 ← emitAssign (.bin .shr .w64 (.v s) (.imm 8))])
  | .rawSub, [a, b] =>
      let ok ← checkPair a b
      let d ← emitAssign (.bin .sub .w64 a b)
      pure (ok, [← emitAssign (.bin .and .w64 (.v d) (.imm 255)),
                 ← emitAssign (.test .ult .w64 a b)])
  | .rawMul, [a, b] =>
      let ok ← checkPair a b
      let p ← emitAssign (.bin .mul .w64 a b)
      pure (ok, [← emitAssign (.bin .and .w64 (.v p) (.imm 255)),
                 ← emitAssign (.bin .shr .w64 (.v p) (.imm 8))])
  | .rawXorSplit4, [a, b] =>
      let ok ← checkPair a b
      let x ← emitAssign (.bin .xor .w64 a b)
      let hi ← emitAssign (.bin .shr .w64 (.v x) (.imm 4))
      let lo4 ← emitAssign (.bin .and .w64 (.v x) (.imm 15))
      pure (ok, [hi, ← emitAssign (.bin .shl .w64 (.v lo4) (.imm 4))])
  | .rawXorSplit7, [a, b] =>
      let ok ← checkPair a b
      let x ← emitAssign (.bin .xor .w64 a b)
      let hi ← emitAssign (.bin .shr .w64 (.v x) (.imm 7))
      let lo7 ← emitAssign (.bin .and .w64 (.v x) (.imm 127))
      pure (ok, [hi, ← emitAssign (.bin .shl .w64 (.v lo7) (.imm 1))])
  | .rawSumByte, [x] =>
      pure (← emitAssign (.test .ult .w64 x (.imm 768)),
            [← emitAssign (.bin .and .w64 x (.imm 255))])
  | .rawBitDecomp, [x] =>
      let ok ← checkByte x
      let mut bits : List VReg := []
      for i in [:8] do
        let sh ← emitAssign (.bin .shr .w64 x (.imm (UInt64.ofNat i)))
        bits := bits ++ [← emitAssign (.bin .and .w64 (.v sh) (.imm 1))]
      pure (ok, bits)
  | _, _ => pure (← emitAssign (.arg (.imm 0)), [])

/-- Pack 8 byte `Arg`s (little-endian) into a 64-bit `VReg`, also accumulating their
bitwise OR in `orAcc` for a single domain check `(orAcc ≤ 255)`. -/
private def packBytes8 (bs : List Arg) : LirB (VReg × VReg) := do
  let mut acc ← emitAssign (.arg (.imm 0))
  let mut orAcc ← emitAssign (.arg (.imm 0))
  let mut shift : Nat := 0
  for b in bs do
    orAcc ← emitAssign (.bin .or .w64 (.v orAcc) b)
    let sh ← emitAssign (.bin .shl .w64 b (.imm (UInt64.ofNat shift)))
    acc ← emitAssign (.bin .or .w64 (.v acc) (.v sh))
    shift := shift + 8
  pure (acc, orAcc)

/-- Unpack a `VReg` into `n` little-endian byte `VReg`s. -/
private def unpackBytes (w : VReg) (n : Nat) : LirB (List VReg) := do
  let mut out : List VReg := []
  for i in [:n] do
    let sh ← emitAssign (.bin .shr .w64 (.v w) (.imm (UInt64.ofNat (8 * i))))
    let b ← emitAssign (.bin .and .w64 (.v sh) (.imm 255))
    out := out ++ [b]
  pure out

/-- Emit inline `Lir` for arithmetic/word `DirectHintKind`s (`u64.add2`, `u64.add3`,
`u32.*`, `bytes_le`, `ixcc.divmod`, `ixcc.divmod64`). Returns `some (okFlagVReg, outVRegs)`
for inline hints, or `none` for runtime-call hints (`ioRead`, `ioWrite`, `b2m16Compress`, `genericTable`). -/
def emitInlineHintLir (kind : DirectHintKind) (key : List Arg) (outWidth : Nat) :
    LirB (Option (VReg × List VReg)) := do
  match kind with
  | .u64Add2 =>
      let (va, oa) ← packBytes8 (key.take 8)
      let (vb, ob) ← packBytes8 ((key.drop 8).take 8)
      let orAll ← emitAssign (.bin .or .w64 (.v oa) (.v ob))
      let ok ← emitAssign (.test .ule .w64 (.v orAll) (.imm 255))
      let sum ← emitAssign (.bin .add .w64 (.v va) (.v vb))
      let bytes ← unpackBytes sum 8
      pure (some (ok, bytes))
  | .u64Add3 =>
      let (va, oa) ← packBytes8 (key.take 8)
      let (vb, ob) ← packBytes8 ((key.drop 8).take 8)
      let (vc, oc) ← packBytes8 ((key.drop 16).take 8)
      let or1 ← emitAssign (.bin .or .w64 (.v oa) (.v ob))
      let orAll ← emitAssign (.bin .or .w64 (.v or1) (.v oc))
      let ok ← emitAssign (.test .ule .w64 (.v orAll) (.imm 255))
      let s1 ← emitAssign (.bin .add .w64 (.v va) (.v vb))
      let sum ← emitAssign (.bin .add .w64 (.v s1) (.v vc))
      let bytes ← unpackBytes sum 8
      pure (some (ok, bytes))
  | .u32Bytes =>
      match key with
      | [x] =>
          -- Matches Rust `crates/aiur/src/library/u32.rs`: truncates `x as u32` to 4 LE bytes
          -- (callers like `MmcsV7::b2_round1_m1` pass carries up to `3*(2^32-1)` and constrain!).
          let ok ← emitAssign (.arg (.imm 1))
          let v ← emitAssign (.arg x)
          let bytes ← unpackBytes v 4
          pure (some (ok, bytes))
      | _ => pure none
  | .u32Add =>
      match key with
      | [a, b] =>
          let orAll ← emitAssign (.bin .or .w64 a b)
          let ok ← emitAssign (.test .ule .w64 (.v orAll) (.imm 0xFFFFFFFF))
          let s ← emitAssign (.bin .add .w64 a b)
          let lo ← emitAssign (.bin .and .w64 (.v s) (.imm 0xFFFFFFFF))
          let cy ← emitAssign (.bin .shr .w64 (.v s) (.imm 32))
          pure (some (ok, [lo, cy]))
      | _ => pure none
  | .u32AddBytes =>
      let (va, oa) ← packBytes8 (key.take 4)
      let (vb, ob) ← packBytes8 ((key.drop 4).take 4)
      let orAll ← emitAssign (.bin .or .w64 (.v oa) (.v ob))
      let ok ← emitAssign (.test .ule .w64 (.v orAll) (.imm 255))
      let sum ← emitAssign (.bin .add .w64 (.v va) (.v vb))
      let bytes ← unpackBytes sum 4
      pure (some (ok, bytes))
  | .u32Sub =>
      match key with
      | [a, b] =>
          let orAll ← emitAssign (.bin .or .w64 a b)
          let ok ← emitAssign (.test .ule .w64 (.v orAll) (.imm 0xFFFFFFFF))
          let d ← emitAssign (.bin .sub .w64 a b)
          let lo ← emitAssign (.bin .and .w64 (.v d) (.imm 0xFFFFFFFF))
          let brw ← emitAssign (.test .ult .w64 a b)
          pure (some (ok, [lo, brw]))
      | _ => pure none
  | .u32Sub4 =>
      match key with
      | [a, b] =>
          let ok ← emitAssign (.arg (.imm 1))
          let d ← emitAssign (.bin .sub .w64 a b)
          let bytes ← unpackBytes d 4
          pure (some (ok, bytes))
      | _ => pure none
  | .u32Add3 =>
      match key with
      | [a, b, c] =>
          let o1 ← emitAssign (.bin .or .w64 a b)
          let o2 ← emitAssign (.bin .or .w64 (.v o1) c)
          let ok ← emitAssign (.test .ule .w64 (.v o2) (.imm 0xFFFFFFFF))
          let s1 ← emitAssign (.bin .add .w64 a b)
          let s2 ← emitAssign (.bin .add .w64 (.v s1) c)
          let lo ← emitAssign (.bin .and .w64 (.v s2) (.imm 0xFFFFFFFF))
          let cy ← emitAssign (.bin .shr .w64 (.v s2) (.imm 32))
          pure (some (ok, [lo, cy]))
      | _ => pure none
  | .u32Add3Bytes =>
      let (va, oa) ← packBytes8 (key.take 4)
      let (vb, ob) ← packBytes8 ((key.drop 4).take 4)
      let (vc, oc) ← packBytes8 ((key.drop 8).take 4)
      let o1 ← emitAssign (.bin .or .w64 (.v oa) (.v ob))
      let orAll ← emitAssign (.bin .or .w64 (.v o1) (.v oc))
      let ok ← emitAssign (.test .ule .w64 (.v orAll) (.imm 255))
      let s1 ← emitAssign (.bin .add .w64 (.v va) (.v vb))
      let sum ← emitAssign (.bin .add .w64 (.v s1) (.v vc))
      let bytes ← unpackBytes sum 4
      pure (some (ok, bytes))
  | .u32Lt =>
      match key with
      | [a, b] =>
          let orAll ← emitAssign (.bin .or .w64 a b)
          let ok ← emitAssign (.test .ule .w64 (.v orAll) (.imm 0xFFFFFFFF))
          let r ← emitAssign (.test .ult .w64 a b)
          pure (some (ok, [r]))
      | _ => pure none
  | .u32LtBytes =>
      match key with
      | [a, b] =>
          let ok ← emitAssign (.arg (.imm 1))
          let va ← emitAssign (.arg a)
          let vb ← emitAssign (.arg b)
          let d ← emitAssign (.bin .sub .w64 a b)
          let aBytes ← unpackBytes va 4
          let dBytes ← unpackBytes d 4
          let bBytes ← unpackBytes vb 4
          pure (some (ok, aBytes ++ dBytes ++ bBytes))
      | _ => pure none
  | .bytesLe =>
      match key with
      | [x] =>
          let ok ← emitAssign (.arg (.imm 1))
          let v ← emitAssign (.arg x)
          let bytes ← unpackBytes v outWidth
          pure (some (ok, bytes))
      | _ => pure none
  | .ixccDivmod =>
      match key with
      | [a, b] =>
          let ok ← emitAssign (.test .ne .w64 b (.imm 0))
          let safeB ← emitAssign (.select .eq .w64 b (.imm 0) (.imm 1) b)
          let q ← emitAssign (.bin .udiv .w64 a (.v safeB))
          let r ← emitAssign (.bin .urem .w64 a (.v safeB))
          pure (some (ok, [q, r]))
      | _ => pure none
  | .ixccDivmod64 =>
      match key with
      | [hi, lo, d] =>
          let okNz ← emitAssign (.test .ne .w64 d (.imm 0))
          let okLt ← emitAssign (.test .ult .w64 hi d)
          let ok ← emitAssign (.bin .and .w64 (.v okNz) (.v okLt))
          let safeHi ← emitAssign (.select .eq .w64 (.v ok) (.imm 0) (.imm 0) hi)
          let safeD ← emitAssign (.select .eq .w64 (.v ok) (.imm 0) (.imm 1) d)
          let (q, r) ← emitLimb (.divWide64 (.v safeHi) lo (.v safeD))
          pure (some (ok, [q, r]))
      | _ => pure none
  | _ => pure none

/-! ## Quintic Binomial Extension `Fp5 = Fp[X] / (X^5 - 3)` Frobenius Inversion Constants -/

/-- Primitive 5th root of unity `ζ = 3^((p - 1) / 5) mod p` in Goldilocks `Fp`, giving
Frobenius `φ(X) = X^p = ζ · X` in `Fp[X] / (X^5 - 3)`. -/
def fp5Zeta1 : UInt64 := 0x0e736627a0aeb983
/-- `ζ^2 mod p`. -/
def fp5Zeta2 : UInt64 := 0xdb8edc802dc0b266
/-- `ζ^3 mod p`. -/
def fp5Zeta3 : UInt64 := 0x02efb5c2a6f35241
/-- `ζ^4 mod p`. -/
def fp5Zeta4 : UInt64 := 0x130e07948a9d41d6

/-- Machine-checked verification that `fp5Zeta1..4` are exact canonical powers of a
primitive 5th root of unity `ζ ∈ Fp` satisfying `ζ ≠ 1` and `ζ^5 ≡ 1 (mod p)`. -/
theorem fp5Zeta_order5 :
    fp5Zeta1.toNat < glModulusNat ∧
    fp5Zeta1 ≠ 1 ∧
    (fp5Zeta1.toNat * fp5Zeta1.toNat) % glModulusNat = fp5Zeta2.toNat ∧
    (fp5Zeta2.toNat * fp5Zeta1.toNat) % glModulusNat = fp5Zeta3.toNat ∧
    (fp5Zeta3.toNat * fp5Zeta1.toNat) % glModulusNat = fp5Zeta4.toNat ∧
    (fp5Zeta4.toNat * fp5Zeta1.toNat) % glModulusNat = 1 := by
  decide

/-- Emit canonical `Fp5 = Fp[X] / (X^5 - 3)` multiplication of `(a0..a4)` and `(b0..b4)`
in pure `LirB` using exact `emitGlMul` / `emitGlAdd`. -/
def emitFp5MulLir (a b : Array VReg) : LirB (Array VReg) := do
  -- Unreduced degree-0..8 products folded via X^(5+k) = 3 * X^k
  let mulAt (i j : Nat) : LirB VReg := emitGlMul (.v a[i]!) (.v b[j]!)
  let addList (vs : List VReg) : LirB VReg := do
    match vs with
    | [] => emitAssign (.arg (.imm 0))
    | v :: rest =>
        let mut acc := v
        for x in rest do
          acc ← emitGlAdd (.v acc) (.v x)
        pure acc
  let c0 ← addList [← mulAt 0 0]
  let c1 ← addList [← mulAt 0 1, ← mulAt 1 0]
  let c2 ← addList [← mulAt 0 2, ← mulAt 1 1, ← mulAt 2 0]
  let c3 ← addList [← mulAt 0 3, ← mulAt 1 2, ← mulAt 2 1, ← mulAt 3 0]
  let c4 ← addList [← mulAt 0 4, ← mulAt 1 3, ← mulAt 2 2, ← mulAt 3 1, ← mulAt 4 0]
  let c5 ← addList [← mulAt 1 4, ← mulAt 2 3, ← mulAt 3 2, ← mulAt 4 1]
  let c6 ← addList [← mulAt 2 4, ← mulAt 3 3, ← mulAt 4 2]
  let c7 ← addList [← mulAt 3 4, ← mulAt 4 3]
  let c8 ← addList [← mulAt 4 4]
  let f0 ← emitGlMul (.v c5) (.imm 3)
  let f1 ← emitGlMul (.v c6) (.imm 3)
  let f2 ← emitGlMul (.v c7) (.imm 3)
  let f3 ← emitGlMul (.v c8) (.imm 3)
  let r0 ← emitGlAdd (.v c0) (.v f0)
  let r1 ← emitGlAdd (.v c1) (.v f1)
  let r2 ← emitGlAdd (.v c2) (.v f2)
  let r3 ← emitGlAdd (.v c3) (.v f3)
  pure #[r0, r1, r2, r3, c4]

end IxCCAiurNative
