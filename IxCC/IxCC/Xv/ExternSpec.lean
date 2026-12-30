import IxCC.X86.ExternBlob
import IxCC.X86.IxMP.CertBlobs
import IxCC.X86.Memory
import IxCC.Lir.Syntax

/-!
# Generic External Call Specification (`IxCC.Xv.ExternSpec`)

Open, enum-free executable functional memory semantics for `Xv.Inst.externCall`:

- **`ExternOp`**: pairs an `X86.ExternAbi` with a partial deterministic memory
  transformer `exec : X86.Memory → List Word → Option (List Word × X86.Memory)`
  that preserves memory permissions (`exec_perms`) and enforces exact ABI argument
  and result arities (`exec_length`).
- **`ExternEnv`**: open lookup map `Nat → Option ExternOp` resolving each
  `Inst.externCall id` slot in an `Xv.Program` (`p.externs[id]?`).
- **Concrete `IxMP` `ExternOp` specifications**: lightweight, proof-free memory
  specifications for the 10 multi-precision / NTT operations implemented by our
  16 Stage-1 proved x86-64 `IxMP` kernels (10 `--isa modern` + 6 `--isa avx512`).
  Zero `IxMP` / `KernelBridge` / proof imports keep `Xv.Semantics`,
  `Xv.XlSemantics`, and the `ixcc` CLI binary fast and cycle-free.
-/

set_option autoImplicit false

namespace IxCC.Xv.ExternSpec

open IxCC.Lir (Word)
open IxCC.X86 (ExternAbi ExternBlob Memory)
open IxCC.X86.IxMP

/-! ## Generic External Call Contract (`ExternOp` / `ExternEnv`) -/

/-- Executable abstract memory semantics for one certified external machine-code blob. -/
structure ExternOp where
  /-- System V AMD64 ABI contract matching the implementing `ExternBlob`. -/
  abi : ExternAbi
  /-- Deterministic memory & register-value semantics (`none` = precondition failure). -/
  exec : Memory → List Word → Option (List Word × Memory)
  /-- Successful execution matches `abi.arity` arguments and `abi.results` return words. -/
  exec_length : ∀ {mem args rets mem'}, exec mem args = some (rets, mem') →
    args.length = abi.arity ∧ rets.length = abi.results
  /-- Successful execution never mutates memory readability or writability permissions. -/
  exec_perms : ∀ {mem args rets mem'}, exec mem args = some (rets, mem') →
    mem'.readable = mem.readable ∧ mem'.writable = mem.writable

/-- Open environment resolving `Inst.externCall id` to its abstract `ExternOp`. -/
abbrev ExternEnv := Nat → Option ExternOp

/-- Empty external environment (used when `p.externs = #[]`). -/
def ExternEnv.empty : ExternEnv := fun _ => none

/-- Build an `ExternEnv` for a program's `externs` table using a blob-to-spec resolver. -/
def ExternEnv.ofBlobs (externs : Array ExternBlob) (resolve : ExternBlob → Option ExternOp) :
    ExternEnv := fun id =>
  (externs[id]?).bind resolve

theorem ExternEnv.ofBlobs_empty (resolve : ExternBlob → Option ExternOp) :
    ExternEnv.ofBlobs #[] resolve = ExternEnv.empty := by
  funext id
  simp [ExternEnv.ofBlobs, ExternEnv.empty]

/-! ## Pure 64-bit Word Arithmetic (Bit-Exact with `IxMP.Word` & `IxMP.Mpn.NttFast`) -/

@[inline] def mulWideHi (a b : Word) : Word :=
  UInt64.ofNat ((a.toNat * b.toNat) / 2 ^ 64)

@[inline] def addCarryLo (a b c : Word) : Word := a + b + c

@[inline] def addCarryOut (a b c : Word) : Word :=
  UInt64.ofNat ((a.toNat + b.toNat + c.toNat) / 2 ^ 64)

@[inline] def subBorrowLo (a b c : Word) : Word := a - b - c

@[inline] def subBorrowOut (a b c : Word) : Word :=
  if a.toNat < b.toNat + c.toNat then 1 else 0

@[inline] def add2Q (q2 a b : Word) : Word :=
  let s := a + b
  if q2 ≤ s then s - q2 else s

@[inline] def sub2Q (q2 a b : Word) : Word :=
  let d := a + q2 - b
  if q2 ≤ d then d - q2 else d

@[inline] def mulShoup (q w wq v : Word) : Word :=
  v * w - mulWideHi v wq * q

@[inline] def mulMont (q qInv x y : Word) : Word :=
  mulWideHi x y + q - mulWideHi (x * y * qInv) q

/-! ## Alignment, Non-Wrapping, and Disjointness Predicates -/

@[inline] def aligned8 (p : Word) : Bool := p.toNat % 8 == 0

@[inline] def noWrapWords (p : Word) (n : Nat) : Bool :=
  decide (p.toNat + 8 * n < 2 ^ 64)

@[inline] def disjointWords (p1 : Word) (n1 : Nat) (p2 : Word) (n2 : Nat) : Bool :=
  decide (p1.toNat + 8 * n1 ≤ p2.toNat ∨ p2.toNat + 8 * n2 ≤ p1.toNat)

@[inline] def rd64 (mem : Memory) (addr : Word) : Option Word :=
  match mem.read64? addr with
  | .ok v => some v
  | .error _ => none

@[inline] def wr64 (mem : Memory) (addr v : Word) : Option Memory :=
  match mem.write64? addr v with
  | .ok m => some m
  | .error _ => none

/-! ## Per-Operation Executable Loops over `X86.Memory` -/

/-- `ixmp_add_n`: `dst[0..n) := a[0..n) + b[0..n)`, returning carry-out `∈ {0, 1}`. -/
def loopAddN (dst a b : Word) (c : Word) : Nat → Memory → Option (Word × Memory)
  | 0, mem => some (c, mem)
  | rem + 1, mem => do
      let x ← rd64 mem a
      let y ← rd64 mem b
      let r := addCarryLo x y c
      let c' := addCarryOut x y c
      let mem' ← wr64 mem dst r
      loopAddN (dst + 8) (a + 8) (b + 8) c' rem mem'

/-- `ixmp_sub_n`: `dst[0..n) := a[0..n) - b[0..n)`, returning borrow-out `∈ {0, 1}`. -/
def loopSubN (dst a b : Word) (c : Word) : Nat → Memory → Option (Word × Memory)
  | 0, mem => some (c, mem)
  | rem + 1, mem => do
      let x ← rd64 mem a
      let y ← rd64 mem b
      let r := subBorrowLo x y c
      let c' := subBorrowOut x y c
      let mem' ← wr64 mem dst r
      loopSubN (dst + 8) (a + 8) (b + 8) c' rem mem'

/-- `ixmp_addmul1_adx`: `dst[0..n) += a[0..n) * m`, returning final carry limb. -/
def loopAddMul1 (dst a m : Word) (c : Word) : Nat → Memory → Option (Word × Memory)
  | 0, mem => some (c, mem)
  | rem + 1, mem => do
      let d ← rd64 mem dst
      let x ← rd64 mem a
      let tot := d.toNat + x.toNat * m.toNat + c.toNat
      let r := UInt64.ofNat tot
      let c' := UInt64.ofNat (tot / 2 ^ 64)
      let mem' ← wr64 mem dst r
      loopAddMul1 (dst + 8) (a + 8) m c' rem mem'

/-- `ixmp_addmul2_adx`: `dst[0..n+2) := dst[0..n) + a[0..n) * (m0 + 2^64 * m1)`,
writing carry limbs at `dst[n]` and `dst[n+1]` and returning `dst[n+1]`. -/
def loopAddMul2 (dst a m0 m1 : Word) (c0 c1 : Word) : Nat → Memory → Option (Word × Memory)
  | 0, mem => do
      let mem1 ← wr64 mem dst c0
      let mem2 ← wr64 mem1 (dst + 8) c1
      some (c1, mem2)
  | rem + 1, mem => do
      let d ← rd64 mem dst
      let x ← rd64 mem a
      let lo := d.toNat + x.toNat * m0.toNat + c0.toNat
      let r := UInt64.ofNat lo
      let hi := lo / 2 ^ 64 + x.toNat * m1.toNat + c1.toNat
      let c0' := UInt64.ofNat hi
      let c1' := UInt64.ofNat (hi / 2 ^ 64)
      let mem' ← wr64 mem dst r
      loopAddMul2 (dst + 8) (a + 8) m0 m1 c0' c1' rem mem'

/-- `ixmp_ntt_pointwise_mul_{scalar,avx512}`: `b1[0..rem) := mulMont(b1, b2)`. -/
def loopPointwiseMul (b1 b2 q qInv : Word) : Nat → Memory → Option Memory
  | 0, mem => some mem
  | rem + 1, mem => do
      let x ← rd64 mem b1
      let y ← rd64 mem b2
      let mem' ← wr64 mem b1 (mulMont q qInv x y)
      loopPointwiseMul (b1 + 8) (b2 + 8) q qInv rem mem'

/-- `ixmp_ntt_pointwise_sqr_{scalar,avx512}`: `b[0..rem) := mulMont(b, b)`. -/
def loopPointwiseSqr (b q qInv : Word) : Nat → Memory → Option Memory
  | 0, mem => some mem
  | rem + 1, mem => do
      let x ← rd64 mem b
      let mem' ← wr64 mem b (mulMont q qInv x x)
      loopPointwiseSqr (b + 8) q qInv rem mem'

/-- `ixmp_ntt_dif_last2_{scalar,avx512}`: fused 2-stage DIF butterfly on `4 * rem` limbs. -/
def loopDifLast2 (b q q2 J Jq : Word) : Nat → Memory → Option Memory
  | 0, mem => some mem
  | rem + 1, mem => do
      let x0 ← rd64 mem b
      let x1 ← rd64 mem (b + 8)
      let x2 ← rd64 mem (b + 16)
      let x3 ← rd64 mem (b + 24)
      let a0 := add2Q q2 x0 x2
      let d0 := sub2Q q2 x0 x2
      let a1 := add2Q q2 x1 x3
      let d1 := mulShoup q J Jq (x1 + q2 - x3)
      let y0 := add2Q q2 a0 a1
      let y1 := sub2Q q2 a0 a1
      let y2 := add2Q q2 d0 d1
      let y3 := sub2Q q2 d0 d1
      let mem1 ← wr64 mem b y0
      let mem2 ← wr64 mem1 (b + 8) y1
      let mem3 ← wr64 mem2 (b + 16) y2
      let mem4 ← wr64 mem3 (b + 24) y3
      loopDifLast2 (b + 32) q q2 J Jq rem mem4

/-- `ixmp_ntt_dit_first2_{scalar,avx512}`: fused 2-stage DIT butterfly on `4 * rem` limbs. -/
def loopDitFirst2 (b q q2 iJ iJq : Word) : Nat → Memory → Option Memory
  | 0, mem => some mem
  | rem + 1, mem => do
      let x0 ← rd64 mem b
      let x1 ← rd64 mem (b + 8)
      let x2 ← rd64 mem (b + 16)
      let x3 ← rd64 mem (b + 24)
      let s0 := add2Q q2 x0 x1
      let d0 := sub2Q q2 x0 x1
      let s1 := add2Q q2 x2 x3
      let d1 := mulShoup q iJ iJq (x2 + q2 - x3)
      let y0 := add2Q q2 s0 s1
      let y2 := sub2Q q2 s0 s1
      let y1 := add2Q q2 d0 d1
      let y3 := sub2Q q2 d0 d1
      let mem1 ← wr64 mem b y0
      let mem2 ← wr64 mem1 (b + 8) y1
      let mem3 ← wr64 mem2 (b + 16) y2
      let mem4 ← wr64 mem3 (b + 24) y3
      loopDitFirst2 (b + 32) q q2 iJ iJq rem mem4

/-- `ixmp_ntt_dif_r4_{scalar,avx512}`: radix-4 DIF inner loop (`rem` iterations, stride `m`). -/
def loopDifR4 (b p q q2 J Jq : Word) (m step2 : Nat) : Nat → Nat → Memory → Option Memory
  | _, 0, mem => some mem
  | idx, rem + 1, mem => do
      let stride := UInt64.ofNat (8 * m)
      let b1 := b + stride
      let b2 := b1 + stride
      let b3 := b2 + stride
      let x0 ← rd64 mem b
      let x1 ← rd64 mem b1
      let x2 ← rd64 mem b2
      let x3 ← rd64 mem b3
      let a0 := add2Q q2 x0 x2
      let d0 := sub2Q q2 x0 x2
      let a1 := add2Q q2 x1 x3
      let d1 := mulShoup q J Jq (x1 + q2 - x3)
      let y0 := add2Q q2 a0 a1
      let mem1 ← wr64 mem b y0
      let idx2 := idx + idx
      let idx3 := idx2 + idx
      let w2 ← rd64 mem1 (p + UInt64.ofNat (8 * idx2))
      let wq2 ← rd64 mem1 (p + UInt64.ofNat (8 * (idx2 + 1)))
      let y1 := mulShoup q w2 wq2 (a0 + q2 - a1)
      let mem2 ← wr64 mem1 b1 y1
      let w1 ← rd64 mem2 (p + UInt64.ofNat (8 * idx))
      let wq1 ← rd64 mem2 (p + UInt64.ofNat (8 * (idx + 1)))
      let y2 := mulShoup q w1 wq1 (d0 + d1)
      let mem3 ← wr64 mem2 b2 y2
      let w3 ← rd64 mem3 (p + UInt64.ofNat (8 * idx3))
      let wq3 ← rd64 mem3 (p + UInt64.ofNat (8 * (idx3 + 1)))
      let y3 := mulShoup q w3 wq3 (d0 + q2 - d1)
      let mem4 ← wr64 mem3 b3 y3
      loopDifR4 (b + 8) p q q2 J Jq m step2 (idx + step2) rem mem4

/-- `ixmp_ntt_dit_r4_{scalar,avx512}`: radix-4 DIT inner loop (`rem` iterations, stride `m`). -/
def loopDitR4 (b p q q2 iJ iJq : Word) (twoN m step2 : Nat) : Nat → Nat → Memory → Option Memory
  | _, 0, mem => some mem
  | idx, rem + 1, mem => do
      let stride := UInt64.ofNat (8 * m)
      let b1 := b + stride
      let b2 := b1 + stride
      let b3 := b2 + stride
      let x0 ← rd64 mem b
      let x1 ← rd64 mem b1
      let x2 ← rd64 mem b2
      let x3 ← rd64 mem b3
      let idx2 := idx + idx
      let idx3 := idx2 + idx
      let k2 := twoN - idx2
      let k1 := twoN - idx
      let k3 := twoN - idx3
      let w2 ← rd64 mem (p + UInt64.ofNat (8 * k2))
      let wq2 ← rd64 mem (p + UInt64.ofNat (8 * (k2 + 1)))
      let t1 := mulShoup q w2 wq2 x1
      let w1 ← rd64 mem (p + UInt64.ofNat (8 * k1))
      let wq1 ← rd64 mem (p + UInt64.ofNat (8 * (k1 + 1)))
      let t2 := mulShoup q w1 wq1 x2
      let w3 ← rd64 mem (p + UInt64.ofNat (8 * k3))
      let wq3 ← rd64 mem (p + UInt64.ofNat (8 * (k3 + 1)))
      let t3 := mulShoup q w3 wq3 x3
      let s0 := add2Q q2 x0 t1
      let d0 := sub2Q q2 x0 t1
      let s1 := add2Q q2 t2 t3
      let d1 := mulShoup q iJ iJq (t2 + q2 - t3)
      let y0 := add2Q q2 s0 s1
      let y2 := sub2Q q2 s0 s1
      let y1 := add2Q q2 d0 d1
      let y3 := sub2Q q2 d0 d1
      let mem1 ← wr64 mem b y0
      let mem2 ← wr64 mem1 b1 y1
      let mem3 ← wr64 mem2 b2 y2
      let mem4 ← wr64 mem3 b3 y3
      loopDitR4 (b + 8) p q q2 iJ iJq twoN m step2 (idx + step2) rem mem4

/-! ## Permission-Preservation Lemmas for Loop Specs -/

private theorem guard_bind_some {p : Prop} [Decidable p] {α : Type} {f : PUnit → Option α} {x : α}
    (h : ((guard p : Option PUnit) >>= f) = some x) : p ∧ f PUnit.unit = some x := by
  by_cases hp : p
  · exact ⟨hp, by simpa [guard, hp, pure] using h⟩
  · simp [guard, hp, failure] at h

private theorem wr64_perms {mem mem' : Memory} {addr v : Word}
    (h : wr64 mem addr v = some mem') :
    mem'.readable = mem.readable ∧ mem'.writable = mem.writable := by
  unfold wr64 Memory.write64? Memory.write? at h
  cases hall : Memory.rangeAllowed mem.writable addr X86.Width.w64.bytes with
  | false => simp [hall] at h
  | true =>
      simp only [hall, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩

private theorem loopAddN_perms : ∀ {dst a b c n mem r mem'},
    loopAddN dst a b c n mem = some (r, mem') →
    mem'.readable = mem.readable ∧ mem'.writable = mem.writable
  | _, _, _, _, 0, _, _, _, h => by simp only [loopAddN, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
  | dst, a, b, c, n + 1, mem, r, mem', h => by
      simp only [loopAddN, bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, m1, hm1, hrest⟩ := h
      obtain ⟨r1, w1⟩ := wr64_perms hm1
      obtain ⟨r2, w2⟩ := loopAddN_perms hrest
      exact ⟨r2.trans r1, w2.trans w1⟩

private theorem loopSubN_perms : ∀ {dst a b c n mem r mem'},
    loopSubN dst a b c n mem = some (r, mem') →
    mem'.readable = mem.readable ∧ mem'.writable = mem.writable
  | _, _, _, _, 0, _, _, _, h => by simp only [loopSubN, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
  | dst, a, b, c, n + 1, mem, r, mem', h => by
      simp only [loopSubN, bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, m1, hm1, hrest⟩ := h
      obtain ⟨r1, w1⟩ := wr64_perms hm1
      obtain ⟨r2, w2⟩ := loopSubN_perms hrest
      exact ⟨r2.trans r1, w2.trans w1⟩

private theorem loopAddMul1_perms : ∀ {dst a m c n mem r mem'},
    loopAddMul1 dst a m c n mem = some (r, mem') →
    mem'.readable = mem.readable ∧ mem'.writable = mem.writable
  | _, _, _, _, 0, _, _, _, h => by simp only [loopAddMul1, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
  | dst, a, m, c, n + 1, mem, r, mem', h => by
      simp only [loopAddMul1, bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, m1, hm1, hrest⟩ := h
      obtain ⟨r1, w1⟩ := wr64_perms hm1
      obtain ⟨r2, w2⟩ := loopAddMul1_perms hrest
      exact ⟨r2.trans r1, w2.trans w1⟩

private theorem loopAddMul2_perms : ∀ {dst a m0 m1 c0 c1 n mem r mem'},
    loopAddMul2 dst a m0 m1 c0 c1 n mem = some (r, mem') →
    mem'.readable = mem.readable ∧ mem'.writable = mem.writable
  | _, _, _, _, _, _, 0, _, _, _, h => by
      simp only [loopAddMul2, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨m1, hm1, m2, hm2, _, rfl⟩ := h
      obtain ⟨r1, w1⟩ := wr64_perms hm1
      obtain ⟨r2, w2⟩ := wr64_perms hm2
      exact ⟨r2.trans r1, w2.trans w1⟩
  | dst, a, m0, m1, c0, c1, n + 1, mem, r, mem', h => by
      simp only [loopAddMul2, bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, m1', hm1, hrest⟩ := h
      obtain ⟨r1, w1⟩ := wr64_perms hm1
      obtain ⟨r2, w2⟩ := loopAddMul2_perms hrest
      exact ⟨r2.trans r1, w2.trans w1⟩

private theorem loopPointwiseMul_perms : ∀ {b1 b2 q qInv n mem mem'},
    loopPointwiseMul b1 b2 q qInv n mem = some mem' →
    mem'.readable = mem.readable ∧ mem'.writable = mem.writable
  | _, _, _, _, 0, _, _, h => by simp only [loopPointwiseMul, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | b1, b2, q, qInv, n + 1, mem, mem', h => by
      simp only [loopPointwiseMul, bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, m1, hm1, hrest⟩ := h
      obtain ⟨r1, w1⟩ := wr64_perms hm1
      obtain ⟨r2, w2⟩ := loopPointwiseMul_perms hrest
      exact ⟨r2.trans r1, w2.trans w1⟩

private theorem loopPointwiseSqr_perms : ∀ {b q qInv n mem mem'},
    loopPointwiseSqr b q qInv n mem = some mem' →
    mem'.readable = mem.readable ∧ mem'.writable = mem.writable
  | _, _, _, 0, _, _, h => by simp only [loopPointwiseSqr, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | b, q, qInv, n + 1, mem, mem', h => by
      simp only [loopPointwiseSqr, bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, m1, hm1, hrest⟩ := h
      obtain ⟨r1, w1⟩ := wr64_perms hm1
      obtain ⟨r2, w2⟩ := loopPointwiseSqr_perms hrest
      exact ⟨r2.trans r1, w2.trans w1⟩

private theorem loopDifLast2_perms : ∀ {b q q2 J Jq n mem mem'},
    loopDifLast2 b q q2 J Jq n mem = some mem' →
    mem'.readable = mem.readable ∧ mem'.writable = mem.writable
  | _, _, _, _, _, 0, _, _, h => by simp only [loopDifLast2, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | b, q, q2, J, Jq, n + 1, mem, mem', h => by
      simp only [loopDifLast2, bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, _, _, m1, hm1, m2, hm2, m3, hm3, m4, hm4, hrest⟩ := h
      obtain ⟨r1, w1⟩ := wr64_perms hm1; obtain ⟨r2, w2⟩ := wr64_perms hm2
      obtain ⟨r3, w3⟩ := wr64_perms hm3; obtain ⟨r4, w4⟩ := wr64_perms hm4
      obtain ⟨r5, w5⟩ := loopDifLast2_perms hrest
      exact ⟨r5.trans (r4.trans (r3.trans (r2.trans r1))), w5.trans (w4.trans (w3.trans (w2.trans w1)))⟩

private theorem loopDitFirst2_perms : ∀ {b q q2 iJ iJq n mem mem'},
    loopDitFirst2 b q q2 iJ iJq n mem = some mem' →
    mem'.readable = mem.readable ∧ mem'.writable = mem.writable
  | _, _, _, _, _, 0, _, _, h => by simp only [loopDitFirst2, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | b, q, q2, iJ, iJq, n + 1, mem, mem', h => by
      simp only [loopDitFirst2, bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, _, _, m1, hm1, m2, hm2, m3, hm3, m4, hm4, hrest⟩ := h
      obtain ⟨r1, w1⟩ := wr64_perms hm1; obtain ⟨r2, w2⟩ := wr64_perms hm2
      obtain ⟨r3, w3⟩ := wr64_perms hm3; obtain ⟨r4, w4⟩ := wr64_perms hm4
      obtain ⟨r5, w5⟩ := loopDitFirst2_perms hrest
      exact ⟨r5.trans (r4.trans (r3.trans (r2.trans r1))), w5.trans (w4.trans (w3.trans (w2.trans w1)))⟩

private theorem loopDifR4_perms : ∀ {b p q q2 J Jq m step2 idx n mem mem'},
    loopDifR4 b p q q2 J Jq m step2 idx n mem = some mem' →
    mem'.readable = mem.readable ∧ mem'.writable = mem.writable
  | _, _, _, _, _, _, _, _, _, 0, _, _, h => by simp only [loopDifR4, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | b, p, q, q2, J, Jq, m, step2, idx, n + 1, mem, mem', h => by
      simp only [loopDifR4, bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, _, _, m1, hm1, _, _, _, _, m2, hm2, _, _, _, _, m3, hm3, _, _, _, _, m4, hm4, hrest⟩ := h
      obtain ⟨r1, w1⟩ := wr64_perms hm1; obtain ⟨r2, w2⟩ := wr64_perms hm2
      obtain ⟨r3, w3⟩ := wr64_perms hm3; obtain ⟨r4, w4⟩ := wr64_perms hm4
      obtain ⟨r5, w5⟩ := loopDifR4_perms hrest
      exact ⟨r5.trans (r4.trans (r3.trans (r2.trans r1))), w5.trans (w4.trans (w3.trans (w2.trans w1)))⟩

private theorem loopDitR4_perms : ∀ {b p q q2 iJ iJq twoN m step2 idx n mem mem'},
    loopDitR4 b p q q2 iJ iJq twoN m step2 idx n mem = some mem' →
    mem'.readable = mem.readable ∧ mem'.writable = mem.writable
  | _, _, _, _, _, _, _, _, _, _, 0, _, _, h => by simp only [loopDitR4, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | b, p, q, q2, iJ, iJq, twoN, m, step2, idx, n + 1, mem, mem', h => by
      simp only [loopDitR4, bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, m1, hm1, m2, hm2, m3, hm3, m4, hm4, hrest⟩ := h
      obtain ⟨r1, w1⟩ := wr64_perms hm1; obtain ⟨r2, w2⟩ := wr64_perms hm2
      obtain ⟨r3, w3⟩ := wr64_perms hm3; obtain ⟨r4, w4⟩ := wr64_perms hm4
      obtain ⟨r5, w5⟩ := loopDitR4_perms hrest
      exact ⟨r5.trans (r4.trans (r3.trans (r2.trans r1))), w5.trans (w4.trans (w3.trans (w2.trans w1)))⟩

/-! ## Concrete `ExternOp` Definitions for the 16 Certified `IxMP` Kernels -/

def execAddN (mem : Memory) : List Word → Option (List Word × Memory)
  | [dst, a, b, nW] => do
      let n := nW.toNat
      guard (decide (0 < n))
      guard (aligned8 dst && aligned8 a && aligned8 b)
      guard (noWrapWords dst n && noWrapWords a n && noWrapWords b n)
      guard (disjointWords dst n a n && disjointWords dst n b n)
      let (c, mem') ← loopAddN dst a b 0 n mem
      some ([c], mem')
  | _ => none

def execSubN (mem : Memory) : List Word → Option (List Word × Memory)
  | [dst, a, b, nW] => do
      let n := nW.toNat
      guard (decide (0 < n))
      guard (aligned8 dst && aligned8 a && aligned8 b)
      guard (noWrapWords dst n && noWrapWords a n && noWrapWords b n)
      guard (disjointWords dst n a n && disjointWords dst n b n)
      let (c, mem') ← loopSubN dst a b 0 n mem
      some ([c], mem')
  | _ => none

def execAddMul1 (mem : Memory) : List Word → Option (List Word × Memory)
  | [dst, a, nW, m] => do
      let n := nW.toNat
      guard (decide (0 < n))
      guard (aligned8 dst && aligned8 a)
      guard (noWrapWords dst n && noWrapWords a n)
      guard (disjointWords dst n a n)
      let (c, mem') ← loopAddMul1 dst a m 0 n mem
      some ([c], mem')
  | _ => none

def execAddMul2 (mem : Memory) : List Word → Option (List Word × Memory)
  | [dst, a, nW, m0, m1] => do
      let n := nW.toNat
      guard (decide (0 < n))
      guard (aligned8 dst && aligned8 a)
      guard (noWrapWords dst (n + 2) && noWrapWords a n)
      guard (disjointWords dst (n + 2) a n)
      let (c1, mem') ← loopAddMul2 dst a m0 m1 0 0 n mem
      some ([c1], mem')
  | _ => none

def execPointwiseMul (mem : Memory) : List Word → Option (List Word × Memory)
  | [b1, b2, remW, q, qInv] => do
      let rem := remW.toNat
      guard (decide (0 < rem))
      guard (aligned8 b1 && aligned8 b2)
      guard (noWrapWords b1 rem && noWrapWords b2 rem)
      guard (disjointWords b1 rem b2 rem)
      let mem' ← loopPointwiseMul b1 b2 q qInv rem mem
      some ([], mem')
  | _ => none

def execPointwiseSqr (mem : Memory) : List Word → Option (List Word × Memory)
  | [b, remW, q, qInv] => do
      let rem := remW.toNat
      guard (decide (0 < rem))
      guard (aligned8 b && noWrapWords b rem)
      let mem' ← loopPointwiseSqr b q qInv rem mem
      some ([], mem')
  | _ => none

def execDifLast2 (requirePosQ2 : Bool) (mem : Memory) : List Word → Option (List Word × Memory)
  | [b, remW, q, q2, J, Jq] => do
      let rem := remW.toNat
      guard (decide (0 < rem))
      guard (aligned8 b && noWrapWords b (4 * rem) && (!requirePosQ2 || decide (0 < q2.toNat)))
      let mem' ← loopDifLast2 b q q2 J Jq rem mem
      some ([], mem')
  | _ => none

def execDitFirst2 (requirePosQ2 : Bool) (mem : Memory) : List Word → Option (List Word × Memory)
  | [b, remW, q, q2, iJ, iJq] => do
      let rem := remW.toNat
      guard (decide (0 < rem))
      guard (aligned8 b && noWrapWords b (4 * rem) && (!requirePosQ2 || decide (0 < q2.toNat)))
      let mem' ← loopDitFirst2 b q q2 iJ iJq rem mem
      some ([], mem')
  | _ => none

def execDifR4 (requirePosQ2 : Bool) (mem : Memory) : List Word → Option (List Word × Memory)
  | [b, p, mW, idxW, remW, _, _, q, q2, J, Jq, step2W] => do
      let m := mW.toNat
      let idx0 := idxW.toNat
      let rem := remW.toNat
      let step2 := step2W.toNat
      guard (decide (1 ≤ m ∧ 0 < rem ∧ rem ≤ m ∧ 2 ≤ step2) && (!requirePosQ2 || decide (0 < q2.toNat)))
      guard (aligned8 b && aligned8 p)
      guard (noWrapWords b (3 * m + rem) && noWrapWords p (3 * (idx0 + rem * step2)))
      guard (disjointWords b (3 * m + rem) p (3 * (idx0 + rem * step2)))
      let mem' ← loopDifR4 b p q q2 J Jq m step2 idx0 rem mem
      some ([], mem')
  | _ => none

def execDitR4 (requirePosQ2 : Bool) (mem : Memory) : List Word → Option (List Word × Memory)
  | [b, p, mW, idxW, remW, _, _, q, q2, iJ, iJq, step2W, twoNW] => do
      let m := mW.toNat
      let idx0 := idxW.toNat
      let rem := remW.toNat
      let step2 := step2W.toNat
      let twoN := twoNW.toNat
      guard (decide (1 ≤ m ∧ 0 < rem ∧ rem ≤ m ∧ 2 ≤ idx0 ∧ 3 * (idx0 + rem * step2) ≤ twoN) &&
        (!requirePosQ2 || decide (0 < q2.toNat)))
      guard (aligned8 b && aligned8 p)
      guard (noWrapWords b (3 * m + rem) && noWrapWords p twoN)
      guard (disjointWords b (3 * m + rem) p twoN)
      let mem' ← loopDitR4 b p q q2 iJ iJq twoN m step2 idx0 rem mem
      some ([], mem')
  | _ => none

/-- Construct an `ExternOp` for `ixmp_add_n` with the given `abi` (`arity = 4`, `results = 1`). -/
def opAddN (abi : ExternAbi) (ha : abi.arity = 4) (hr : abi.results = 1) : ExternOp where
  abi := abi
  exec := execAddN
  exec_length := by
    intro mem args rets mem' h
    rcases args with _ | ⟨dst, _ | ⟨a, _ | ⟨b, _ | ⟨nW, _ | _⟩⟩⟩⟩ <;> try (simp [execAddN] at h; done)
    unfold execAddN at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl, _⟩; exact ⟨by simp [ha], by simp [hr]⟩
  exec_perms := by
    intro mem args rets mem' h
    rcases args with _ | ⟨dst, _ | ⟨a, _ | ⟨b, _ | ⟨nW, _ | _⟩⟩⟩⟩ <;> try (simp [execAddN] at h; done)
    unfold execAddN at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, hl, _, rfl⟩; exact loopAddN_perms hl

/-- Construct an `ExternOp` for `ixmp_sub_n` (`arity = 4`, `results = 1`). -/
def opSubN (abi : ExternAbi) (ha : abi.arity = 4) (hr : abi.results = 1) : ExternOp where
  abi := abi
  exec := execSubN
  exec_length := by
    intro mem args rets mem' h
    rcases args with _ | ⟨dst, _ | ⟨a, _ | ⟨b, _ | ⟨nW, _ | _⟩⟩⟩⟩ <;> try (simp [execSubN] at h; done)
    unfold execSubN at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl, _⟩; exact ⟨by simp [ha], by simp [hr]⟩
  exec_perms := by
    intro mem args rets mem' h
    rcases args with _ | ⟨dst, _ | ⟨a, _ | ⟨b, _ | ⟨nW, _ | _⟩⟩⟩⟩ <;> try (simp [execSubN] at h; done)
    unfold execSubN at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, hl, _, rfl⟩; exact loopSubN_perms hl

/-- Construct an `ExternOp` for `ixmp_addmul1_adx` (`arity = 4`, `results = 1`). -/
def opAddMul1 (abi : ExternAbi) (ha : abi.arity = 4) (hr : abi.results = 1) : ExternOp where
  abi := abi
  exec := execAddMul1
  exec_length := by
    intro mem args rets mem' h
    rcases args with _ | ⟨dst, _ | ⟨a, _ | ⟨nW, _ | ⟨m, _ | _⟩⟩⟩⟩ <;> try (simp [execAddMul1] at h; done)
    unfold execAddMul1 at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl, _⟩; exact ⟨by simp [ha], by simp [hr]⟩
  exec_perms := by
    intro mem args rets mem' h
    rcases args with _ | ⟨dst, _ | ⟨a, _ | ⟨nW, _ | ⟨m, _ | _⟩⟩⟩⟩ <;> try (simp [execAddMul1] at h; done)
    unfold execAddMul1 at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, hl, _, rfl⟩; exact loopAddMul1_perms hl

/-- Construct an `ExternOp` for `ixmp_addmul2_adx` (`arity = 5`, `results = 1`). -/
def opAddMul2 (abi : ExternAbi) (ha : abi.arity = 5) (hr : abi.results = 1) : ExternOp where
  abi := abi
  exec := execAddMul2
  exec_length := by
    intro mem args rets mem' h
    rcases args with _ | ⟨dst, _ | ⟨a, _ | ⟨nW, _ | ⟨m0, _ | ⟨m1, _ | _⟩⟩⟩⟩⟩ <;> try (simp [execAddMul2] at h; done)
    unfold execAddMul2 at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl, _⟩; exact ⟨by simp [ha], by simp [hr]⟩
  exec_perms := by
    intro mem args rets mem' h
    rcases args with _ | ⟨dst, _ | ⟨a, _ | ⟨nW, _ | ⟨m0, _ | ⟨m1, _ | _⟩⟩⟩⟩⟩ <;> try (simp [execAddMul2] at h; done)
    unfold execAddMul2 at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, hl, _, rfl⟩; exact loopAddMul2_perms hl

/-- Construct an `ExternOp` for `ixmp_ntt_pointwise_mul_{scalar,avx512}` (`arity = 5`, `results = 0`). -/
def opPointwiseMul (abi : ExternAbi) (ha : abi.arity = 5) (hr : abi.results = 0) : ExternOp where
  abi := abi
  exec := execPointwiseMul
  exec_length := by
    intro mem args rets mem' h
    rcases args with _ | ⟨b1, _ | ⟨b2, _ | ⟨remW, _ | ⟨q, _ | ⟨qInv, _ | _⟩⟩⟩⟩⟩ <;> try (simp [execPointwiseMul] at h; done)
    unfold execPointwiseMul at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl, _⟩; exact ⟨by simp [ha], by simp [hr]⟩
  exec_perms := by
    intro mem args rets mem' h
    rcases args with _ | ⟨b1, _ | ⟨b2, _ | ⟨remW, _ | ⟨q, _ | ⟨qInv, _ | _⟩⟩⟩⟩⟩ <;> try (simp [execPointwiseMul] at h; done)
    unfold execPointwiseMul at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, hl, _, rfl⟩; exact loopPointwiseMul_perms hl

/-- Construct an `ExternOp` for `ixmp_ntt_pointwise_sqr_{scalar,avx512}` (`arity = 4`, `results = 0`). -/
def opPointwiseSqr (abi : ExternAbi) (ha : abi.arity = 4) (hr : abi.results = 0) : ExternOp where
  abi := abi
  exec := execPointwiseSqr
  exec_length := by
    intro mem args rets mem' h
    rcases args with _ | ⟨b, _ | ⟨remW, _ | ⟨q, _ | ⟨qInv, _ | _⟩⟩⟩⟩ <;> try (simp [execPointwiseSqr] at h; done)
    unfold execPointwiseSqr at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl, _⟩; exact ⟨by simp [ha], by simp [hr]⟩
  exec_perms := by
    intro mem args rets mem' h
    rcases args with _ | ⟨b, _ | ⟨remW, _ | ⟨q, _ | ⟨qInv, _ | _⟩⟩⟩⟩ <;> try (simp [execPointwiseSqr] at h; done)
    unfold execPointwiseSqr at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, hl, _, rfl⟩; exact loopPointwiseSqr_perms hl

/-- Construct an `ExternOp` for `ixmp_ntt_dif_last2_{scalar,avx512}` (`arity = 6`, `results = 0`). -/
def opDifLast2 (requirePosQ2 : Bool) (abi : ExternAbi) (ha : abi.arity = 6) (hr : abi.results = 0) :
    ExternOp where
  abi := abi
  exec := execDifLast2 requirePosQ2
  exec_length := by
    intro mem args rets mem' h
    rcases args with _ | ⟨b, _ | ⟨remW, _ | ⟨q, _ | ⟨q2, _ | ⟨J, _ | ⟨Jq, _ | _⟩⟩⟩⟩⟩⟩ <;> try (simp [execDifLast2] at h; done)
    unfold execDifLast2 at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl, _⟩; exact ⟨by simp [ha], by simp [hr]⟩
  exec_perms := by
    intro mem args rets mem' h
    rcases args with _ | ⟨b, _ | ⟨remW, _ | ⟨q, _ | ⟨q2, _ | ⟨J, _ | ⟨Jq, _ | _⟩⟩⟩⟩⟩⟩ <;> try (simp [execDifLast2] at h; done)
    unfold execDifLast2 at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, hl, _, rfl⟩; exact loopDifLast2_perms hl

/-- Construct an `ExternOp` for `ixmp_ntt_dit_first2_{scalar,avx512}` (`arity = 6`, `results = 0`). -/
def opDitFirst2 (requirePosQ2 : Bool) (abi : ExternAbi) (ha : abi.arity = 6) (hr : abi.results = 0) :
    ExternOp where
  abi := abi
  exec := execDitFirst2 requirePosQ2
  exec_length := by
    intro mem args rets mem' h
    rcases args with _ | ⟨b, _ | ⟨remW, _ | ⟨q, _ | ⟨q2, _ | ⟨iJ, _ | ⟨iJq, _ | _⟩⟩⟩⟩⟩⟩ <;> try (simp [execDitFirst2] at h; done)
    unfold execDitFirst2 at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl, _⟩; exact ⟨by simp [ha], by simp [hr]⟩
  exec_perms := by
    intro mem args rets mem' h
    rcases args with _ | ⟨b, _ | ⟨remW, _ | ⟨q, _ | ⟨q2, _ | ⟨iJ, _ | ⟨iJq, _ | _⟩⟩⟩⟩⟩⟩ <;> try (simp [execDitFirst2] at h; done)
    unfold execDitFirst2 at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, hl, _, rfl⟩; exact loopDitFirst2_perms hl

/-- Construct an `ExternOp` for `ixmp_ntt_dif_r4_{scalar,avx512}` (`arity = 12`, `results = 0`). -/
def opDifR4 (requirePosQ2 : Bool) (abi : ExternAbi) (ha : abi.arity = 12) (hr : abi.results = 0) :
    ExternOp where
  abi := abi
  exec := execDifR4 requirePosQ2
  exec_length := by
    intro mem args rets mem' h
    rcases args with _ | ⟨b, _ | ⟨p, _ | ⟨mW, _ | ⟨idxW, _ | ⟨remW, _ | ⟨a5, _ | ⟨a6, _ | ⟨q, _ | ⟨q2, _ | ⟨J, _ | ⟨Jq, _ | ⟨step2W, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [execDifR4] at h; done)
    unfold execDifR4 at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl, _⟩; exact ⟨by simp [ha], by simp [hr]⟩
  exec_perms := by
    intro mem args rets mem' h
    rcases args with _ | ⟨b, _ | ⟨p, _ | ⟨mW, _ | ⟨idxW, _ | ⟨remW, _ | ⟨a5, _ | ⟨a6, _ | ⟨q, _ | ⟨q2, _ | ⟨J, _ | ⟨Jq, _ | ⟨step2W, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [execDifR4] at h; done)
    unfold execDifR4 at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, hl, _, rfl⟩; exact loopDifR4_perms hl

/-- Construct an `ExternOp` for `ixmp_ntt_dit_r4_{scalar,avx512}` (`arity = 13`, `results = 0`). -/
def opDitR4 (requirePosQ2 : Bool) (abi : ExternAbi) (ha : abi.arity = 13) (hr : abi.results = 0) :
    ExternOp where
  abi := abi
  exec := execDitR4 requirePosQ2
  exec_length := by
    intro mem args rets mem' h
    rcases args with _ | ⟨b, _ | ⟨p, _ | ⟨mW, _ | ⟨idxW, _ | ⟨remW, _ | ⟨a5, _ | ⟨a6, _ | ⟨q, _ | ⟨q2, _ | ⟨iJ, _ | ⟨iJq, _ | ⟨step2W, _ | ⟨twoNW, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [execDitR4] at h; done)
    unfold execDitR4 at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl, _⟩; exact ⟨by simp [ha], by simp [hr]⟩
  exec_perms := by
    intro mem args rets mem' h
    rcases args with _ | ⟨b, _ | ⟨p, _ | ⟨mW, _ | ⟨idxW, _ | ⟨remW, _ | ⟨a5, _ | ⟨a6, _ | ⟨q, _ | ⟨q2, _ | ⟨iJ, _ | ⟨iJq, _ | ⟨step2W, _ | ⟨twoNW, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [execDitR4] at h; done)
    unfold execDitR4 at h
    repeat (have ⟨_, h⟩ := guard_bind_some h)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, hl, _, rfl⟩; exact loopDitR4_perms hl

/-- Resolve an exact certified `IxMP` `ExternBlob` (matching exact bytes, `retOffset`,
ABI, symbol name, and digest against `CertBlobs`) to its executable `ExternOp`.
Returns `none` for unknown or tampered blobs, keeping `defaultEnv_contracts_ok`
unconditionally sound for arbitrary `LProgram` with zero assumptions. -/
def lookupIxmpOp (blob : ExternBlob) : Option ExternOp :=
  if blob == CertBlobs.blobAddN then some (opAddN CertBlobs.blobAddN.abi rfl rfl)
  else if blob == CertBlobs.blobSubN then some (opSubN CertBlobs.blobSubN.abi rfl rfl)
  else if blob == CertBlobs.blobAddMul1Adx then some (opAddMul1 CertBlobs.blobAddMul1Adx.abi rfl rfl)
  else if blob == CertBlobs.blobAddMul2Adx then some (opAddMul2 CertBlobs.blobAddMul2Adx.abi rfl rfl)
  else if blob == CertBlobs.blobPointwiseMulScalar then some (opPointwiseMul CertBlobs.blobPointwiseMulScalar.abi rfl rfl)
  else if blob == CertBlobs.blobPointwiseSqrScalar then some (opPointwiseSqr CertBlobs.blobPointwiseSqrScalar.abi rfl rfl)
  else if blob == CertBlobs.blobDifLast2Scalar then some (opDifLast2 false CertBlobs.blobDifLast2Scalar.abi rfl rfl)
  else if blob == CertBlobs.blobDitFirst2Scalar then some (opDitFirst2 false CertBlobs.blobDitFirst2Scalar.abi rfl rfl)
  else if blob == CertBlobs.blobDifR4Scalar then some (opDifR4 false CertBlobs.blobDifR4Scalar.abi rfl rfl)
  else if blob == CertBlobs.blobDitR4Scalar then some (opDitR4 false CertBlobs.blobDitR4Scalar.abi rfl rfl)
  else if blob == CertBlobs.blobPointwiseMulAvx512 then some (opPointwiseMul CertBlobs.blobPointwiseMulAvx512.abi rfl rfl)
  else if blob == CertBlobs.blobPointwiseSqrAvx512 then some (opPointwiseSqr CertBlobs.blobPointwiseSqrAvx512.abi rfl rfl)
  else if blob == CertBlobs.blobDifLast2Avx512 then some (opDifLast2 true CertBlobs.blobDifLast2Avx512.abi rfl rfl)
  else if blob == CertBlobs.blobDitFirst2Avx512 then some (opDitFirst2 true CertBlobs.blobDitFirst2Avx512.abi rfl rfl)
  else if blob == CertBlobs.blobDifR4Avx512 then some (opDifR4 true CertBlobs.blobDifR4Avx512.abi rfl rfl)
  else if blob == CertBlobs.blobDitR4Avx512 then some (opDitR4 true CertBlobs.blobDitR4Avx512.abi rfl rfl)
  else none

/-- Default `ExternEnv` resolving a program's `externs` array via `lookupIxmpOp`. -/
def defaultEnv (externs : Array ExternBlob) : ExternEnv :=
  ExternEnv.ofBlobs externs lookupIxmpOp

theorem defaultEnv_empty : defaultEnv #[] = ExternEnv.empty :=
  ExternEnv.ofBlobs_empty lookupIxmpOp

end IxCC.Xv.ExternSpec
