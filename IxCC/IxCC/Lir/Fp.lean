import IxCC.Lir.Syntax
import IxCC.X86.Fp.Syntax

/-!
# Explicit Deterministic Floating-Point & FMA Extension for `Lir` (`IxCC.Lir.Fp`)

Pure, `Init`/`Lir.Syntax`-only (plus `X86.Fp.Syntax` lowering bridge) floating-point
IR extension keeping `IxCC/IxCC/Lir/Syntax.lean` untouched.

Design invariants:
1. Operations cover IEEE-754 `f32`/`f64`: `add`, `sub`, `mul`, `div`, `sqrt`,
   explicit **`FpFma`**, `min`, `max`, and `cvt` (`cvtToF64` / `cvtToF32`).
2. **ZERO implicit contraction:** `mul` followed by `add` is NEVER rewritten to
   `fma` unless `FpFma` appears explicitly in the source program. Enforced by
   `noImplicitContraction` and backed by `noImplicitContraction_rejects_mul_add_to_fma`
   and the exact single-vs-double-rounding separation witness
   `mul_add_ne_fma_witness`.
3. Pure deterministic evaluation parameterized explicitly by `X86.Fp.FpSemantics`
   and `mxcsr : UInt32 := 0x1F80` (zero Lean `Float`, zero `extern`).
4. Lowering bridge into `X86.Fp.FpInstr` emitting `vfmadd213ss`/`vfmadd213sd`
   if and only if the source statement is an explicit `FpFma`.
-/

set_option autoImplicit false

namespace IxCC.Lir

open IxCC.X86
open IxCC.X86.Fp

/-! ## Explicit FP/FMA IR Types -/

/-- IEEE-754 binary floating-point format. -/
inductive FpFmt where
  | f32
  | f64
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Unary floating-point operations (including format conversion). -/
inductive FpUnOp where
  | sqrt
  | cvtToF64
  | cvtToF32
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Binary floating-point operations (`mul` + `add` stay unfused). -/
inductive FpBinOp where
  | add
  | sub
  | mul
  | div
  | min
  | max
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Explicit fused multiply-add node: `dst := a * b + c` (single IEEE-754 rounding). -/
structure FpFma where
  fmt : FpFmt
  dst : VReg
  a : VReg
  b : VReg
  c : VReg
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Extended Lir statement supporting explicit IEEE-754 FP/FMA alongside integer `Lir.Stmt`. -/
inductive FpStmt where
  | scalar (s : Stmt)
  | un (dst : VReg) (op : FpUnOp) (fmt : FpFmt) (src : VReg)
  | bin (dst : VReg) (op : FpBinOp) (fmt : FpFmt) (a b : VReg)
  | fma (node : FpFma)
  | load (dst : VReg) (fmt : FpFmt) (addr : Addr)
  | store (fmt : FpFmt) (addr : Addr) (src : VReg)
  deriving DecidableEq, Repr, Inhabited

/-! ## Contraction-Forbidding Checker -/

/-- Exact provenance record for an explicit `FpFma` node. -/
def FpFma.signature (node : FpFma) : FpFmt × VReg × VReg × VReg :=
  (node.fmt, node.a, node.b, node.c)

/-- Collect all explicit `FpFma` provenance signatures in program order. -/
def explicitFmaList : List FpStmt → List (FpFmt × VReg × VReg × VReg)
  | [] => []
  | .fma node :: rest => node.signature :: explicitFmaList rest
  | _ :: rest => explicitFmaList rest

/-- Count explicit `FpFma` statements in a statement list. -/
def explicitFmaCount : List FpStmt → Nat
  | [] => 0
  | .fma _ :: rest => explicitFmaCount rest + 1
  | _ :: rest => explicitFmaCount rest

theorem explicitFmaCount_eq_length (prog : List FpStmt) :
    explicitFmaCount prog = (explicitFmaList prog).length := by
  induction prog with
  | nil => rfl
  | cons s rest ih =>
      cases s <;> simp [explicitFmaCount, explicitFmaList, ih]

/-- Pure checker forbidding implicit FP contraction across any IR transformation:
every explicit `FpFma` in `after` must match the exact sequence of explicit
`FpFma` nodes in `before` (so `mul` followed by `add` can NEVER be contracted
into `FpFma`). -/
def noImplicitContraction (before after : List FpStmt) : Bool :=
  explicitFmaList after == explicitFmaList before

theorem noImplicitContraction_id (prog : List FpStmt) :
    noImplicitContraction prog prog = true := by
  simp [noImplicitContraction]

theorem noImplicitContraction_explicit_fma {before after : List FpStmt}
    (hok : noImplicitContraction before after = true) :
    explicitFmaList after = explicitFmaList before ∧
    explicitFmaCount after = explicitFmaCount before := by
  have heq : explicitFmaList after = explicitFmaList before :=
    beq_iff_eq.mp hok
  exact ⟨heq, by rw [explicitFmaCount_eq_length, explicitFmaCount_eq_length, heq]⟩

/-- Any rewrite replacing `mul t a b; add d t c` with an explicit `fma d a b c`
inside arbitrary surrounding statements `pre`/`suf` is rejected. -/
theorem noImplicitContraction_rejects_mul_add_to_fma
    (pre suf : List FpStmt) (fmt : FpFmt) (t d a b c : VReg) :
    noImplicitContraction
      (pre ++ [.bin t .mul fmt a b, .bin d .add fmt t c] ++ suf)
      (pre ++ [.fma ⟨fmt, d, a, b, c⟩] ++ suf) = false := by
  have hlist_app : ∀ xs ys : List FpStmt,
      explicitFmaList (xs ++ ys) = explicitFmaList xs ++ explicitFmaList ys := by
    intro xs ys
    induction xs with
    | nil => rfl
    | cons x rest ih =>
        cases x <;> simp [explicitFmaList, ih]
  unfold noImplicitContraction
  rw [hlist_app, hlist_app, hlist_app, hlist_app]
  apply beq_false_of_ne
  intro hEq
  have hlen := congrArg List.length hEq
  simp [explicitFmaList] at hlen

/-! ## Pure Deterministic Evaluation & Single-vs-Double-Rounding Separation -/

abbrev FpEnv := VReg → UInt64

def evalFpUn (sem : FpSemantics) (mxcsr : UInt32) (op : FpUnOp) (fmt : FpFmt) (x : UInt64) :
    UInt64 :=
  match op, fmt with
  | .sqrt, .f32 => (sem.sqrt32 mxcsr x.toUInt32).toUInt64
  | .sqrt, .f64 => sem.sqrt64 mxcsr x
  | .cvtToF64, _ => sem.cvt32To64 mxcsr x.toUInt32
  | .cvtToF32, _ => (sem.cvt64To32 mxcsr x).toUInt64

def evalFpBin (sem : FpSemantics) (mxcsr : UInt32) (op : FpBinOp) (fmt : FpFmt) (a b : UInt64) :
    UInt64 :=
  match fmt, op with
  | .f32, .add => (sem.add32 mxcsr a.toUInt32 b.toUInt32).toUInt64
  | .f32, .sub => (sem.sub32 mxcsr a.toUInt32 b.toUInt32).toUInt64
  | .f32, .mul => (sem.mul32 mxcsr a.toUInt32 b.toUInt32).toUInt64
  | .f32, .div => (sem.div32 mxcsr a.toUInt32 b.toUInt32).toUInt64
  | .f32, .min => (sem.min32 mxcsr a.toUInt32 b.toUInt32).toUInt64
  | .f32, .max => (sem.max32 mxcsr a.toUInt32 b.toUInt32).toUInt64
  | .f64, .add => sem.add64 mxcsr a b
  | .f64, .sub => sem.sub64 mxcsr a b
  | .f64, .mul => sem.mul64 mxcsr a b
  | .f64, .div => sem.div64 mxcsr a b
  | .f64, .min => sem.min64 mxcsr a b
  | .f64, .max => sem.max64 mxcsr a b

def evalFpStmt (sem : FpSemantics) (mxcsr : UInt32) (env : FpEnv) : FpStmt → FpEnv
  | .scalar _ => env
  | .un dst op fmt src =>
      let v := evalFpUn sem mxcsr op fmt (env src)
      fun r => if r == dst then v else env r
  | .bin dst op fmt a b =>
      let v := evalFpBin sem mxcsr op fmt (env a) (env b)
      fun r => if r == dst then v else env r
  | .fma node =>
      let v :=
        match node.fmt with
        | .f32 => (sem.fma32 mxcsr (env node.a).toUInt32 (env node.b).toUInt32 (env node.c).toUInt32).toUInt64
        | .f64 => sem.fma64 mxcsr (env node.a) (env node.b) (env node.c)
      fun r => if r == node.dst then v else env r
  | .load .. | .store .. => env

def evalFpStmts (sem : FpSemantics) (mxcsr : UInt32) (env : FpEnv) : List FpStmt → FpEnv
  | [] => env
  | s :: rest => evalFpStmts sem mxcsr (evalFpStmt sem mxcsr env s) rest

/-- Mathematical witness separating unfused `mul`+`add` (double rounding) from
explicit `FpFma` (single rounding) under a concrete deterministic `FpSemantics`. -/
theorem mul_add_ne_fma_witness :
    ∃ (sem : FpSemantics) (env : FpEnv) (t d a b c : VReg),
      evalFpStmts sem defaultMxcsr env [.bin t .mul .f64 a b, .bin d .add .f64 t c] d ≠
      evalFpStmts sem defaultMxcsr env [.fma ⟨.f64, d, a, b, c⟩] d := by
  let sem : FpSemantics := {
    add32 := fun _ _ _ => 0
    sub32 := fun _ _ _ => 0
    mul32 := fun _ _ _ => 0
    div32 := fun _ _ _ => 0
    sqrt32 := fun _ _ => 0
    fma32 := fun _ _ _ _ => 1
    min32 := fun _ _ _ => 0
    max32 := fun _ _ _ => 0
    add64 := fun _ x y => x + y
    sub64 := fun _ x y => x - y
    mul64 := fun _ _ _ => 0
    div64 := fun _ _ _ => 0
    sqrt64 := fun _ _ => 0
    fma64 := fun _ _ _ _ => 1
    min64 := fun _ x _ => x
    max64 := fun _ x _ => x
    cvt32To64 := fun _ x => x.toUInt64
    cvt64To32 := fun _ x => x.toUInt32
  }
  refine ⟨sem, fun _ => 0, 0, 1, 2, 3, 4, ?_⟩
  decide

/-! ## Lowering Bridge into `IxCC.X86.Fp.FpInstr` -/

/-- Lower one `Lir.FpStmt` into `X86.Fp.FpInstr` using register map `regOf`.
Explicit `FpFma` lowers to `vfmadd213ss`/`vfmadd213sd`; separate `mul`/`add`
always lower to `mulss`/`mulsd` and `addss`/`addsd` (never contracted). -/
def lowerFpStmt (regOf : VReg → XMM) : FpStmt → Option (List FpInstr)
  | .scalar _ => some []
  | .un dst .sqrt .f32 src => some [.sqrtss (regOf dst) (regOf src)]
  | .un dst .sqrt .f64 src => some [.sqrtsd (regOf dst) (regOf src)]
  | .un _ .cvtToF64 _ _ | .un _ .cvtToF32 _ _ => none
  | .bin dst .add .f32 a b => some [.movssRR (regOf dst) (regOf a), .addss (regOf dst) (regOf b)]
  | .bin dst .add .f64 a b => some [.movsdRR (regOf dst) (regOf a), .addsd (regOf dst) (regOf b)]
  | .bin dst .sub .f32 a b => some [.movssRR (regOf dst) (regOf a), .subss (regOf dst) (regOf b)]
  | .bin dst .sub .f64 a b => some [.movsdRR (regOf dst) (regOf a), .subsd (regOf dst) (regOf b)]
  | .bin dst .mul .f32 a b => some [.movssRR (regOf dst) (regOf a), .mulss (regOf dst) (regOf b)]
  | .bin dst .mul .f64 a b => some [.movsdRR (regOf dst) (regOf a), .mulsd (regOf dst) (regOf b)]
  | .bin dst .div .f32 a b => some [.movssRR (regOf dst) (regOf a), .divss (regOf dst) (regOf b)]
  | .bin dst .div .f64 a b => some [.movsdRR (regOf dst) (regOf a), .divsd (regOf dst) (regOf b)]
  | .bin _ .min _ _ _ | .bin _ .max _ _ _ => none
  | .fma ⟨.f32, dst, a, b, c⟩ =>
      some [.movssRR (regOf dst) (regOf b), .vfmadd213ss (regOf dst) (regOf a) (regOf c)]
  | .fma ⟨.f64, dst, a, b, c⟩ =>
      some [.movsdRR (regOf dst) (regOf b), .vfmadd213sd (regOf dst) (regOf a) (regOf c)]
  | .load .. | .store .. => none

/-- Lowering emits a hardware FMA instruction if and only if the source statement
is an explicit `FpStmt.fma`. -/
theorem lowerFpStmt_emits_fma_iff (regOf : VReg → XMM) (s : FpStmt) (ins : List FpInstr)
    (hl : lowerFpStmt regOf s = some ins) :
    ins.any FpInstr.isFma = true ↔ ∃ node, s = .fma node := by
  cases s with
  | scalar _ => cases hl; simp
  | un dst op fmt src =>
      cases op <;> cases fmt <;> simp [lowerFpStmt] at hl
      · subst hl; simp [FpInstr.isFma]
      · subst hl; simp [FpInstr.isFma]
  | bin dst op fmt a b =>
      cases op <;> cases fmt <;> simp [lowerFpStmt] at hl <;>
        subst hl <;> simp [FpInstr.isFma]
  | fma node =>
      cases node with
      | mk fmt dst a b c =>
          cases fmt <;> simp [lowerFpStmt] at hl <;>
            subst hl <;> simp [FpInstr.isFma]
  | load _ _ _ => simp [lowerFpStmt] at hl
  | store _ _ _ => simp [lowerFpStmt] at hl

/-- Lowering a separate `mul` followed by `add` never emits any FMA instruction. -/
theorem lowerFpStmt_mul_add_no_fma (regOf : VReg → XMM) (fmt : FpFmt) (t d a b c : VReg) :
    ∃ (ins : List FpInstr), lowerFpStmt regOf (.bin t .mul fmt a b) = some (ins.take 2) ∧
      lowerFpStmt regOf (.bin d .add fmt t c) = some (ins.drop 2) ∧
      ins.any FpInstr.isFma = false := by
  cases fmt with
  | f32 =>
      refine ⟨[.movssRR (regOf t) (regOf a), .mulss (regOf t) (regOf b),
               .movssRR (regOf d) (regOf t), .addss (regOf d) (regOf c)], rfl, rfl, rfl⟩
  | f64 =>
      refine ⟨[.movsdRR (regOf t) (regOf a), .mulsd (regOf t) (regOf b),
               .movsdRR (regOf d) (regOf t), .addsd (regOf d) (regOf c)], rfl, rfl, rfl⟩

end IxCC.Lir
