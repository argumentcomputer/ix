import IxCCAiur.GlLimbPrimProof

/-! # Guarded `u64BytesOfNat` and `glValBytes` soundness and relative FIR clock bounds

Certifies the guarded Goldilocks 8-byte word conversions (`GoldilocksLimbMul.guardedU64BytesBody`
and `GoldilocksLimbMul.guardedGlValBytesBody`):

1. **Symbolic FIR matchers and soundness**:
   - `matchesU64BytesOfNat` / `matchesU64BytesOfNat_sound`: matches straight-line `u64BytesOfNat`
     bodies using either `UInt8.ofNat` (+ optional `UInt8.toNat`) or `· % 256` with `Nat.div`
     reductions, proving `Fir.run P (fuel + 1) fid [.lit (.nat n)] = .ok (.ctor c [...])` for all
     `n : Nat`.
   - `matchesGlValBytes` / `matchesGlValBytes_sound`: matches straight-line (optionally
     single-`case`-unpacked) `glValBytes` bodies via an affine symbolic evaluator over `b0..b7`
     supporting arbitrary operand ordering across `natAdd`, `natMul`, `natMod`, and `glAdd`/`glMul`
     calls (including tail calls), proving
     `Fir.run P 2 fid [.ctor c [.lit (.nat b0), ..., .lit (.nat b7)]] = .ok (.lit (.nat (glValBytesNat b0..b7)))`.
2. **Operational contracts and relative FIR clock bounds**:
   - `guarded_u64Bytes_world`, `guardedU64BytesRelative_world`, `checkGuardedU64BytesOn`,
     `guardedU64BytesRelative_of_checkOn`, `guardedU64BytesRelative_unfusedWorldExcept`
     (`BigBoundSoundRelative ... 0 0`).
   - `guarded_glValBytes_world`, `guardedGlValBytesRelative_world`, `checkGuardedGlValBytesOn`,
     `guardedGlValBytesRelative_of_checkOn`, `guardedGlValBytesRelative_unfusedWorldExcept`
     (`BigBoundSoundRelative ... 0 1`).
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatU64BytesProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Transfer
open CompressionIntrinsicsProof (GLF)
open IxCC.Fir (Program FunId Fun Code Rhs Arg Val Env)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.Key (CtorKey)
open Lower (qualified funName qualifyExprF ctorNameOf)
open TypedRep (dataName dataQName)
open GoldilocksLimbMul
open BigNatLower (BigNatPlan)
open BigNatWholeProof (BTVR BTVRs bigFast paramBigReps retBigRep BTVR_bigNat_inv)
open BigNatChainBridge (BigChipSpec BigBoundSoundRelative)
open KernelPrimSpec (RepLimbs RepLimbsC KernelPrimWorld KernelPrimContracts)
open NativeGlBytesProof (byteNames)
open GlLimbPrimProof (ByteStructLayout checkByteStructLayout byteStructLayout_of_check
  lowU64Fields_world fastEncodeVar_world expectedGlLowU64FieldsBody
  checkGlLowU64FieldsPrim worldHasFn_of_checkGlLowU64FieldsPrim
  glLowU64FieldsPrim_unfusedWorldExcept)

/-! ## Section 1: Symbolic FIR matcher for `StarkWire.u64BytesOfNat` -/

section U64BytesFir

private inductive U64Sym where
  | const (k : Nat)
  | div (d : Nat)
  | byte (d : Nat)
  | result (c : Fir.CtorInfo)
  deriving DecidableEq

private def readU64Arg (env : List (Fir.Var × U64Sym)) : Arg → Option U64Sym
  | .var v => (env.find? (·.1 == v)).map Prod.snd
  | .lit (.nat k) => some (.const k)
  | _ => none

private def readU64Rhs (cBytes : CtorKey) (env : List (Fir.Var × U64Sym)) : Rhs → Option U64Sym
  | .arg a => readU64Arg env a
  | .prim .natDiv [a, b] =>
    match readU64Arg env a, readU64Arg env b with
    | some (.div d), some (.const m) => if m > 0 then some (.div (d * m)) else none
    | some (.const k), some (.const m) => if m > 0 then some (.const (k / m)) else none
    | _, _ => none
  | .prim .natMod [a, b] =>
    match readU64Arg env a, readU64Arg env b with
    | some (.div d), some (.const 256) => some (.byte d)
    | some (.byte d), some (.const 256) => some (.byte d)
    | _, _ => none
  | .prim (.word .w8 .ofNat) [a] =>
    match readU64Arg env a with
    | some (.div d) => some (.byte d)
    | some (.byte d) => some (.byte d)
    | _ => none
  | .prim (.word .w8 .toNat) [a] =>
    match readU64Arg env a with
    | some (.byte d) => some (.byte d)
    | _ => none
  | .ctor c [a0, a1, a2, a3, a4, a5, a6, a7] =>
    if decide (c.key = cBytes) && decide (c.arity = 8) &&
       decide (readU64Arg env a0 = some (.byte 1)) &&
       decide (readU64Arg env a1 = some (.byte 256)) &&
       decide (readU64Arg env a2 = some (.byte 65536)) &&
       decide (readU64Arg env a3 = some (.byte 16777216)) &&
       decide (readU64Arg env a4 = some (.byte 4294967296)) &&
       decide (readU64Arg env a5 = some (.byte 1099511627776)) &&
       decide (readU64Arg env a6 = some (.byte 281474976710656)) &&
       decide (readU64Arg env a7 = some (.byte 72057594037927936)) then
      some (.result c)
    else none
  | _ => none

private def u64BytesCodeCtor? (cBytes : CtorKey) (env : List (Fir.Var × U64Sym)) :
    Code → Option Fir.CtorInfo
  | .bind x rhs k =>
    match readU64Rhs cBytes env rhs with
    | some s => u64BytesCodeCtor? cBytes ((x, s) :: env) k
    | none => none
  | .ret a =>
    match readU64Arg env a with
    | some (.result c) => if decide (c.key = cBytes) then some c else none
    | _ => none
  | _ => none

/-- Extract the constructed `U64Bytes` `CtorInfo` if `fd` matches straight-line `u64BytesOfNat`. -/
def u64BytesCtor? (cBytes : CtorKey) (fd : Fun) : Option Fir.CtorInfo :=
  match fd.params with
  | [(v, _)] => u64BytesCodeCtor? cBytes [(v, .div 1)] fd.body
  | _ => none

/-- Straight-line FIR matcher for `StarkWire.u64BytesOfNat`, accepting both `UInt8.ofNat`/`toNat`
and `· % 256` byte extraction. -/
def matchesU64BytesOfNat (cBytes : CtorKey) (fd : Fun) : Bool :=
  (u64BytesCtor? cBytes fd).isSome

/-- Canonical 8-byte FIR literal fields of `n % 2^64` in little-endian order. -/
def u64ByteFields (n : Nat) : List Val :=
  [ .lit (.nat (n % 256)),
    .lit (.nat ((n / 256) % 256)),
    .lit (.nat ((n / 65536) % 256)),
    .lit (.nat ((n / 16777216) % 256)),
    .lit (.nat ((n / 4294967296) % 256)),
    .lit (.nat ((n / 1099511627776) % 256)),
    .lit (.nat ((n / 281474976710656) % 256)),
    .lit (.nat ((n / 72057594037927936) % 256)) ]

private def U64Sym.eval (n : Nat) : U64Sym → Val
  | .const k => .lit (.nat k)
  | .div d => .lit (.nat (n / d))
  | .byte d => .lit (.nat ((n / d) % 256))
  | .result c => .ctor c (u64ByteFields n)

private def U64EnvOk (n : Nat) (syms : List (Fir.Var × U64Sym)) (env : Env) : Prop :=
  ∀ v s, (syms.find? (·.1 == v)).map Prod.snd = some s → env.get? v = some (s.eval n)

private theorem u64EnvOk_extend {n : Nat} {syms : List (Fir.Var × U64Sym)} {env : Env}
    (ok : U64EnvOk n syms env) (x : Fir.Var) (s : U64Sym) :
    U64EnvOk n ((x, s) :: syms) (env.insert x (s.eval n)) := by
  intro v u hlook
  by_cases h : v = x
  · subst h
    have hs : s = u := by simpa using hlook
    subst hs
    exact Src.NatMap.get?_insert_self _ _ _
  · have hrest : (syms.find? (·.1 == v)).map Prod.snd = some u := by
      simpa [Ne.symm h] using hlook
    exact (Src.NatMap.get?_insert_ne _ _ h).trans (ok v u hrest)

private theorem readU64Arg_eval {n : Nat} {syms : List (Fir.Var × U64Sym)} {env : Env}
    (ok : U64EnvOk n syms env) {a : Arg} {s : U64Sym} (h : readU64Arg syms a = some s) :
    a.eval env = some (s.eval n) := by
  cases a with
  | var v => exact ok v s h
  | erased => cases h
  | lit l =>
    cases l with
    | str _ => cases h
    | nat k =>
      simp only [readU64Arg, Option.some.injEq] at h
      subst h
      rfl

private theorem primResult_w8_ofNat (P : Program) (x : Nat) :
    Fir.primResult P (.word .w8 .ofNat) [.lit (.nat x)] = .ok (.lit (.nat (x % 256))) := by
  simp [Fir.primResult, Fir.natArgs, Lam.Prim.sem, Lam.wordSem, Src.WordOp.arity,
    Src.WordOp.isDecision, Src.WordOp.eval, Src.Width.size, Src.Width.bits, Src.WordResult.val]

private theorem primResult_w8_toNat (P : Program) {x : Nat} (hx : x < 256) :
    Fir.primResult P (.word .w8 .toNat) [.lit (.nat x)] = .ok (.lit (.nat x)) := by
  have hlt : x < Src.Width.w8.size := hx
  simp [Fir.primResult, Fir.natArgs, Lam.Prim.sem, Lam.wordSem, Src.WordOp.arity,
    Src.WordOp.isDecision, hlt, Src.WordOp.eval, Src.WordResult.val]

private theorem readU64Rhs_eval {n : Nat} {cBytes : CtorKey} {syms : List (Fir.Var × U64Sym)}
    {env : Env} (P : Program) (ok : U64EnvOk n syms env) {rhs : Rhs} {s : U64Sym}
    (h : readU64Rhs cBytes syms rhs = some s) :
    Fir.evalRhs P env rhs = .ok (s.eval n) := by
  unfold readU64Rhs at h
  split at h
  · next a =>
    simp only [Fir.evalRhs, readU64Arg_eval ok h]
    rfl
  · next a b =>
    split at h
    · next d m ha hb =>
      split at h
      · next hm =>
        cases h
        have hne : (m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hm)
        simp only [Fir.evalRhs, Fir.evalArgs, readU64Arg_eval ok ha, readU64Arg_eval ok hb,
          U64Sym.eval, Fir.primResult, Fir.natArgs, Option.map_some, Lam.Prim.sem,
          Lam.Prim.sem.srcOp, Src.PrimOp.eval2, hne, Bool.false_eq_true, ↓reduceIte,
          Nat.div_div_eq_div_mul]
      · cases h
    · next k m ha hb =>
      split at h
      · next hm =>
        cases h
        have hne : (m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hm)
        simp only [Fir.evalRhs, Fir.evalArgs, readU64Arg_eval ok ha, readU64Arg_eval ok hb,
          U64Sym.eval, Fir.primResult, Fir.natArgs, Option.map_some, Lam.Prim.sem,
          Lam.Prim.sem.srcOp, Src.PrimOp.eval2, hne, Bool.false_eq_true, ↓reduceIte]
      · cases h
    · cases h
  · next a b =>
    split at h
    · next d ha hb =>
      cases h
      simp only [Fir.evalRhs, Fir.evalArgs, readU64Arg_eval ok ha, readU64Arg_eval ok hb,
        U64Sym.eval, Fir.primResult, Fir.natArgs, Option.map_some, Lam.Prim.sem,
        Lam.Prim.sem.srcOp, Src.PrimOp.eval2]
      rfl
    · next d ha hb =>
      cases h
      simp only [Fir.evalRhs, Fir.evalArgs, readU64Arg_eval ok ha, readU64Arg_eval ok hb,
        U64Sym.eval, Fir.primResult, Fir.natArgs, Option.map_some, Lam.Prim.sem,
        Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Nat.mod_mod]
      rfl
    · cases h
  · next a =>
    split at h
    · next d ha =>
      cases h
      simp only [Fir.evalRhs, Fir.evalArgs, readU64Arg_eval ok ha, U64Sym.eval]
      exact primResult_w8_ofNat P (n / d)
    · next d ha =>
      cases h
      simp only [Fir.evalRhs, Fir.evalArgs, readU64Arg_eval ok ha, U64Sym.eval]
      rw [primResult_w8_ofNat, Nat.mod_mod]
    · cases h
  · next a =>
    split at h
    · next d ha =>
      cases h
      simp only [Fir.evalRhs, Fir.evalArgs, readU64Arg_eval ok ha, U64Sym.eval]
      exact primResult_w8_toNat P (Nat.mod_lt _ (by decide))
    · cases h
  · next c a0 a1 a2 a3 a4 a5 a6 a7 =>
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, har⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
      simp only [Fir.evalRhs, Fir.evalArgs,
        readU64Arg_eval ok h0, readU64Arg_eval ok h1, readU64Arg_eval ok h2,
        readU64Arg_eval ok h3, readU64Arg_eval ok h4, readU64Arg_eval ok h5,
        readU64Arg_eval ok h6, readU64Arg_eval ok h7,
        U64Sym.eval, Nat.div_one, List.length_cons, List.length_nil, har, ↓reduceIte,
        u64ByteFields]
    · cases h
  · cases h

private theorem u64BytesCodeCtor?_eval {n : Nat} {cBytes : CtorKey} (P : Program) (k : Nat)
    (syms : List (Fir.Var × U64Sym)) (env : Env) (ok : U64EnvOk n syms env) :
    ∀ code c, u64BytesCodeCtor? cBytes syms code = some c →
      c.key = cBytes ∧ Fir.eval P k env [] code = .ok (.ctor c (u64ByteFields n))
  | .bind x rhs tail, c, h => by
    cases hr : readU64Rhs cBytes syms rhs with
    | none => simp [u64BytesCodeCtor?, hr] at h
    | some s =>
      have ht : u64BytesCodeCtor? cBytes ((x, s) :: syms) tail = some c := by
        simpa [u64BytesCodeCtor?, hr] using h
      have hval := readU64Rhs_eval P ok hr
      have hrest := u64BytesCodeCtor?_eval P k _ _ (u64EnvOk_extend ok x s) tail c ht
      refine ⟨hrest.1, ?_⟩
      cases rhs with
      | call _ _ => simp [readU64Rhs] at hr
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        simpa [Fir.eval, hval] using hrest.2
  | .ret a, c, h => by
    unfold u64BytesCodeCtor? at h
    cases ha : readU64Arg syms a with
    | none => simp [ha] at h
    | some s =>
      cases s with
      | result c' =>
        simp only [ha] at h
        split at h
        · next hk =>
          simp only [decide_eq_true_eq] at hk
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨hk, ?_⟩
          rw [Fir.eval, readU64Arg_eval ok ha]
          rfl
        · cases h
      | const _ | div _ | byte _ => simp [ha] at h
  | .jp .., _, h | .case .., _, h | .jmp .., _, h | .tcall .., _, h | .trap, _, h => by
    cases h

/-- Soundness of `u64BytesCtor?`: returns the constructed `CtorInfo` matching `cBytes` and
evaluates in 1 FIR tick for every `n : Nat`. -/
theorem u64BytesCtor?_sound {P : Program} {cBytes : CtorKey} {fid : FunId} {fd : Fun}
    {c : Fir.CtorInfo} (source : P.fun? fid = some fd) (h : u64BytesCtor? cBytes fd = some c) :
    c.key = cBytes ∧
      ∀ (n fuel : Nat), Fir.run P (fuel + 1) fid [.lit (.nat n)] = .ok (.ctor c (u64ByteFields n)) := by
  unfold u64BytesCtor? at h
  split at h
  · next v _ hparams =>
    have hrun : ∀ n fuel,
        c.key = cBytes ∧
        Fir.run P (fuel + 1) fid [.lit (.nat n)] = .ok (.ctor c (u64ByteFields n)) := by
      intro n fuel
      rw [Fir.run, Fir.evalCall, source]
      simp only [hparams, List.length_cons, List.length_nil, ↓reduceIte, List.map_cons, List.map_nil]
      apply u64BytesCodeCtor?_eval P fuel [(v, .div 1)] _ _ fd.body c h
      intro u s hlook
      by_cases hu : u = v
      · subst hu
        have hs : U64Sym.div 1 = s := by simpa using hlook
        subst hs
        simp [Fir.bindAll, Src.NatMap.get?_insert_self, U64Sym.eval]
      · simp [Ne.symm hu] at hlook
    exact ⟨(hrun 0 0).1, fun n fuel => (hrun n fuel).2⟩
  · cases h

/-- Soundness of `matchesU64BytesOfNat`: yields the constructed `CtorInfo` with key `cBytes`
and proves exact evaluation on every natural input `n` in one FIR clock tick. -/
theorem matchesU64BytesOfNat_sound {P : Program} {cBytes : CtorKey} {fid : FunId} {fd : Fun}
    (source : P.fun? fid = some fd) (accepted : matchesU64BytesOfNat cBytes fd = true) :
    ∃ c : Fir.CtorInfo, c.key = cBytes ∧
      ∀ (n fuel : Nat),
        Fir.run P (fuel + 1) fid [.lit (.nat n)] = .ok (.ctor c (u64ByteFields n)) := by
  unfold matchesU64BytesOfNat at accepted
  cases hc : u64BytesCtor? cBytes fd with
  | none => simp [hc] at accepted
  | some c => exact ⟨c, u64BytesCtor?_sound source hc⟩

end U64BytesFir

/-! ## Section 2: Symbolic FIR matcher for `StarkWire.glValBytes` -/

section GlValBytesFir

/-- Canonical Goldilocks field residue of an 8-byte little-endian word. -/
abbrev glValBytesNat (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  let lo := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3
  let hi := b4 + 256 * b5 + 65536 * b6 + 16777216 * b7
  (((lo : GLF) + (4294967296 : GLF) * (hi : GLF)).val)

private structure LinForm where
  c : Nat := 0
  k0 : Nat := 0
  k1 : Nat := 0
  k2 : Nat := 0
  k3 : Nat := 0
  k4 : Nat := 0
  k5 : Nat := 0
  k6 : Nat := 0
  k7 : Nat := 0
  deriving DecidableEq

private def LinForm.const (n : Nat) : LinForm := { c := n }

private def LinForm.var : Nat → Option LinForm
  | 0 => some { k0 := 1 }
  | 1 => some { k1 := 1 }
  | 2 => some { k2 := 1 }
  | 3 => some { k3 := 1 }
  | 4 => some { k4 := 1 }
  | 5 => some { k5 := 1 }
  | 6 => some { k6 := 1 }
  | 7 => some { k7 := 1 }
  | _ => none

private def LinForm.isConst? (f : LinForm) : Option Nat :=
  if f.k0 == 0 && f.k1 == 0 && f.k2 == 0 && f.k3 == 0 &&
     f.k4 == 0 && f.k5 == 0 && f.k6 == 0 && f.k7 == 0 then
    some f.c
  else none

private def LinForm.add (f g : LinForm) : LinForm :=
  { c := f.c + g.c, k0 := f.k0 + g.k0, k1 := f.k1 + g.k1, k2 := f.k2 + g.k2,
    k3 := f.k3 + g.k3, k4 := f.k4 + g.k4, k5 := f.k5 + g.k5, k6 := f.k6 + g.k6,
    k7 := f.k7 + g.k7 }

private def LinForm.scale (s : Nat) (f : LinForm) : LinForm :=
  { c := s * f.c, k0 := s * f.k0, k1 := s * f.k1, k2 := s * f.k2,
    k3 := s * f.k3, k4 := s * f.k4, k5 := s * f.k5, k6 := s * f.k6,
    k7 := s * f.k7 }

private def LinForm.eval (f : LinForm) (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  f.c + f.k0 * b0 + f.k1 * b1 + f.k2 * b2 + f.k3 * b3 +
    f.k4 * b4 + f.k5 * b5 + f.k6 * b6 + f.k7 * b7

private def glValTargetForm : LinForm :=
  { c := 0, k0 := 1, k1 := 256, k2 := 65536, k3 := 16777216,
    k4 := 4294967296, k5 := 1099511627776, k6 := 281474976710656,
    k7 := 72057594037927936 }

private theorem LinForm.eval_isConst? {f : LinForm} {k : Nat} (h : f.isConst? = some k)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : f.eval b0 b1 b2 b3 b4 b5 b6 b7 = k := by
  unfold LinForm.isConst? at h
  split at h
  · next hc =>
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
    simp [LinForm.eval, h0, h1, h2, h3, h4, h5, h6, h7]
  · cases h

private theorem LinForm.eval_add (f g : LinForm) (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) :
    (f.add g).eval b0 b1 b2 b3 b4 b5 b6 b7 =
      f.eval b0 b1 b2 b3 b4 b5 b6 b7 + g.eval b0 b1 b2 b3 b4 b5 b6 b7 := by
  simp only [LinForm.add, LinForm.eval, Nat.add_mul]
  omega

private theorem LinForm.eval_scale (s : Nat) (f : LinForm) (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) :
    (f.scale s).eval b0 b1 b2 b3 b4 b5 b6 b7 = s * f.eval b0 b1 b2 b3 b4 b5 b6 b7 := by
  simp only [LinForm.scale, LinForm.eval, Nat.mul_add, Nat.mul_assoc]

private theorem glValTargetForm_mod (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) :
    glValTargetForm.eval b0 b1 b2 b3 b4 b5 b6 b7 % StarkWire.glPrime =
      glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 := by
  have hlin : glValTargetForm.eval b0 b1 b2 b3 b4 b5 b6 b7 =
      (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) +
        4294967296 * (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7) := by
    simp only [glValTargetForm, LinForm.eval]
    omega
  rw [hlin]
  dsimp only [glValBytesNat]
  rw [← ZMod.val_natCast (n := StarkWire.glPrime)]
  congr 1
  push_cast
  rfl

private inductive GlSym where
  | param
  | expr (form : LinForm) (modP : Bool)
  deriving DecidableEq

private def readGlArg (env : List (Fir.Var × GlSym)) : Arg → Option GlSym
  | .var v => (env.find? (·.1 == v)).map Prod.snd
  | .lit (.nat n) => some (.expr (.const n) false)
  | _ => none

private def readGlCall (isAdd isMul : FunId → Bool) (env : List (Fir.Var × GlSym))
    (fid : FunId) (args : List Arg) : Option GlSym :=
  match args with
  | [a, b] =>
    if isAdd fid then
      match readGlArg env a, readGlArg env b with
      | some (.expr f _), some (.expr g _) => some (.expr (f.add g) true)
      | _, _ => none
    else if isMul fid then
      match readGlArg env a, readGlArg env b with
      | some (.expr f _), some (.expr g _) =>
        match f.isConst? with
        | some s => some (.expr (g.scale s) true)
        | none =>
          match g.isConst? with
          | some s => some (.expr (f.scale s) true)
          | none => none
      | _, _ => none
    else none
  | _ => none

private def readGlRhs (isAdd isMul : FunId → Bool) (cBytes : CtorKey)
    (env : List (Fir.Var × GlSym)) : Rhs → Option GlSym
  | .arg a => readGlArg env a
  | .proj x ck i =>
    if decide (ck = cBytes) && decide (readGlArg env (.var x) = some .param) then
      (LinForm.var i).map (GlSym.expr · false)
    else none
  | .prim .natAdd [a, b] =>
    match readGlArg env a, readGlArg env b with
    | some (.expr f false), some (.expr g false) => some (.expr (f.add g) false)
    | _, _ => none
  | .prim .natMul [a, b] =>
    match readGlArg env a, readGlArg env b with
    | some (.expr f false), some (.expr g false) =>
      match f.isConst? with
      | some s => some (.expr (g.scale s) false)
      | none =>
        match g.isConst? with
        | some s => some (.expr (f.scale s) false)
        | none => none
    | _, _ => none
  | .prim .natMod [a, b] =>
    match readGlArg env a, readGlArg env b with
    | some (.expr f _), some (.expr g false) =>
      if g.isConst? == some FieldLower.goldilocksModulus then some (.expr f true) else none
    | _, _ => none
  | .call fid args => readGlCall isAdd isMul env fid args
  | _ => none

private def findCaseArm (cBytes : CtorKey) : List Fir.Alt → Option Code
  | [] => none
  | .mk k body :: rest => if k == cBytes then some body else findCaseArm cBytes rest

private theorem findCaseArm_sizeOf {cBytes : CtorKey} :
    ∀ {alts : List Fir.Alt} {body : Code},
      findCaseArm cBytes alts = some body → sizeOf body < sizeOf alts
  | [], _, h => by cases h
  | .mk k b :: rest, body, h => by
    unfold findCaseArm at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp; omega
    · have := findCaseArm_sizeOf h
      simp; omega

private def matchesGlValCode (isAdd isMul : FunId → Bool) (cBytes : CtorKey)
    (env : List (Fir.Var × GlSym)) : Code → Bool
  | .bind x rhs k =>
    match readGlRhs isAdd isMul cBytes env rhs with
    | some s => matchesGlValCode isAdd isMul cBytes ((x, s) :: env) k
    | none => false
  | .case x alts dflt =>
    if decide (readGlArg env (.var x) = some .param) then
      match _harm : findCaseArm cBytes alts with
      | some body => matchesGlValCode isAdd isMul cBytes env body
      | none =>
        match dflt with
        | some body => matchesGlValCode isAdd isMul cBytes env body
        | none => false
    else false
  | .ret a => decide (readGlArg env a = some (.expr glValTargetForm true))
  | .tcall fid args => decide (readGlCall isAdd isMul env fid args = some (.expr glValTargetForm true))
  | _ => false
termination_by code => sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := findCaseArm_sizeOf _harm; omega)

/-- Straight-line FIR matcher for `StarkWire.glValBytes` over `b0..b7`, invariant to operand
order in `natAdd`/`natMul`/`glAdd`/`glMul` and supporting both direct projections and single-`case`
unpacking as well as tail or non-tail `glAdd` calls. -/
def matchesGlValBytes (isAdd isMul : FunId → Bool) (cBytes : CtorKey) (fd : Fun) : Bool :=
  match fd.params with
  | [(v, _)] => matchesGlValCode isAdd isMul cBytes [(v, .param)] fd.body
  | _ => false

private def GlSym.evalNat (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (f : LinForm) (modP : Bool) : Nat :=
  if modP then f.eval b0 b1 b2 b3 b4 b5 b6 b7 % StarkWire.glPrime
  else f.eval b0 b1 b2 b3 b4 b5 b6 b7

private theorem GlSym.evalNat_mod (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (f : LinForm) (modP : Bool) :
    GlSym.evalNat b0 b1 b2 b3 b4 b5 b6 b7 f modP % StarkWire.glPrime =
      f.eval b0 b1 b2 b3 b4 b5 b6 b7 % StarkWire.glPrime := by
  cases modP <;> simp [GlSym.evalNat]

private def GlSym.eval (c : Fir.CtorInfo) (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : GlSym → Val
  | .param => .ctor c [
      .lit (.nat b0), .lit (.nat b1), .lit (.nat b2), .lit (.nat b3),
      .lit (.nat b4), .lit (.nat b5), .lit (.nat b6), .lit (.nat b7)]
  | .expr f modP => .lit (.nat (GlSym.evalNat b0 b1 b2 b3 b4 b5 b6 b7 f modP))

private def GlEnvOk (c : Fir.CtorInfo) (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (syms : List (Fir.Var × GlSym)) (env : Env) : Prop :=
  ∀ v s, (syms.find? (·.1 == v)).map Prod.snd = some s →
    env.get? v = some (s.eval c b0 b1 b2 b3 b4 b5 b6 b7)

private theorem glEnvOk_extend {c : Fir.CtorInfo} {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    {syms : List (Fir.Var × GlSym)} {env : Env}
    (ok : GlEnvOk c b0 b1 b2 b3 b4 b5 b6 b7 syms env) (x : Fir.Var) (s : GlSym) :
    GlEnvOk c b0 b1 b2 b3 b4 b5 b6 b7 ((x, s) :: syms)
      (env.insert x (s.eval c b0 b1 b2 b3 b4 b5 b6 b7)) := by
  intro v u hlook
  by_cases h : v = x
  · subst h
    have hs : s = u := by simpa using hlook
    subst hs
    exact Src.NatMap.get?_insert_self _ _ _
  · have hrest : (syms.find? (·.1 == v)).map Prod.snd = some u := by
      simpa [Ne.symm h] using hlook
    exact (Src.NatMap.get?_insert_ne _ _ h).trans (ok v u hrest)

private theorem readGlArg_eval {c : Fir.CtorInfo} {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    {syms : List (Fir.Var × GlSym)} {env : Env}
    (ok : GlEnvOk c b0 b1 b2 b3 b4 b5 b6 b7 syms env) {a : Arg} {s : GlSym}
    (h : readGlArg syms a = some s) :
    a.eval env = some (s.eval c b0 b1 b2 b3 b4 b5 b6 b7) := by
  cases a with
  | var v => exact ok v s h
  | erased => cases h
  | lit l =>
    cases l with
    | str _ => cases h
    | nat n =>
      simp only [readGlArg, Option.some.injEq] at h
      subst h
      simp [Arg.eval, GlSym.eval, GlSym.evalNat, LinForm.const, LinForm.eval]

private theorem readGlCall_eval {P : Program} {isAdd isMul : FunId → Bool}
    {c : Fir.CtorInfo} {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    {syms : List (Fir.Var × GlSym)} {env : Env}
    (ok : GlEnvOk c b0 b1 b2 b3 b4 b5 b6 b7 syms env)
    (hAdd : ∀ f, isAdd f = true → ∀ a b,
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glAdd a b))))
    (hMul : ∀ f, isMul f = true → ∀ a b,
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glMul a b))))
    {fid : FunId} {args : List Arg} {s : GlSym}
    (h : readGlCall isAdd isMul syms fid args = some s) :
    ∃ vs, Fir.evalArgs env args = some vs ∧
      Fir.evalCall P 1 fid vs = .ok (s.eval c b0 b1 b2 b3 b4 b5 b6 b7) := by
  unfold readGlCall at h
  split at h
  · next a b =>
    split at h
    · next hfid =>
      split at h
      · next f mf g mg ha hb =>
        cases h
        refine ⟨[.lit (.nat (GlSym.evalNat b0 b1 b2 b3 b4 b5 b6 b7 f mf)),
                 .lit (.nat (GlSym.evalNat b0 b1 b2 b3 b4 b5 b6 b7 g mg))], ?_, ?_⟩
        · simp only [Fir.evalArgs, readGlArg_eval ok ha, readGlArg_eval ok hb, GlSym.eval]
        · have hcall := hAdd fid hfid
            (GlSym.evalNat b0 b1 b2 b3 b4 b5 b6 b7 f mf)
            (GlSym.evalNat b0 b1 b2 b3 b4 b5 b6 b7 g mg)
          rw [Fir.run] at hcall
          simp only [GlSym.eval] at hcall ⊢
          rw [hcall]
          simp only [Sem.Result.ok.injEq, Val.lit.injEq, Lam.Lit.nat.injEq, StarkWire.glAdd]
          change _ = (f.add g).eval b0 b1 b2 b3 b4 b5 b6 b7 % StarkWire.glPrime
          rw [LinForm.eval_add, Nat.add_mod, GlSym.evalNat_mod, GlSym.evalNat_mod, ← Nat.add_mod]
      · cases h
    · next hnotAdd =>
      split at h
      · next hfid =>
        split at h
        · next f mf g mg ha hb =>
          cases hfc : f.isConst? with
          | some sc =>
            simp only [hfc, Option.some.injEq] at h
            subst h
            have hfeq := LinForm.eval_isConst? hfc b0 b1 b2 b3 b4 b5 b6 b7
            refine ⟨[.lit (.nat (GlSym.evalNat b0 b1 b2 b3 b4 b5 b6 b7 f mf)),
                     .lit (.nat (GlSym.evalNat b0 b1 b2 b3 b4 b5 b6 b7 g mg))], ?_, ?_⟩
            · simp only [Fir.evalArgs, readGlArg_eval ok ha, readGlArg_eval ok hb, GlSym.eval]
            · have hcall := hMul fid hfid
                (GlSym.evalNat b0 b1 b2 b3 b4 b5 b6 b7 f mf)
                (GlSym.evalNat b0 b1 b2 b3 b4 b5 b6 b7 g mg)
              rw [Fir.run] at hcall
              simp only [GlSym.eval] at hcall ⊢
              rw [hcall]
              simp only [Sem.Result.ok.injEq, Val.lit.injEq, Lam.Lit.nat.injEq, StarkWire.glMul]
              change _ = (g.scale sc).eval b0 b1 b2 b3 b4 b5 b6 b7 % StarkWire.glPrime
              rw [LinForm.eval_scale, Nat.mul_mod, GlSym.evalNat_mod, GlSym.evalNat_mod, hfeq,
                ← Nat.mul_mod]
          | none =>
            simp only [hfc] at h
            cases hgc : g.isConst? with
            | some sc =>
              simp only [hgc, Option.some.injEq] at h
              subst h
              have hgeq := LinForm.eval_isConst? hgc b0 b1 b2 b3 b4 b5 b6 b7
              refine ⟨[.lit (.nat (GlSym.evalNat b0 b1 b2 b3 b4 b5 b6 b7 f mf)),
                       .lit (.nat (GlSym.evalNat b0 b1 b2 b3 b4 b5 b6 b7 g mg))], ?_, ?_⟩
              · simp only [Fir.evalArgs, readGlArg_eval ok ha, readGlArg_eval ok hb, GlSym.eval]
              · have hcall := hMul fid hfid
                  (GlSym.evalNat b0 b1 b2 b3 b4 b5 b6 b7 f mf)
                  (GlSym.evalNat b0 b1 b2 b3 b4 b5 b6 b7 g mg)
                rw [Fir.run] at hcall
                simp only [GlSym.eval] at hcall ⊢
                rw [hcall]
                simp only [Sem.Result.ok.injEq, Val.lit.injEq, Lam.Lit.nat.injEq, StarkWire.glMul]
                change _ = (f.scale sc).eval b0 b1 b2 b3 b4 b5 b6 b7 % StarkWire.glPrime
                rw [LinForm.eval_scale, Nat.mul_mod, GlSym.evalNat_mod, GlSym.evalNat_mod, hgeq,
                  ← Nat.mul_mod, Nat.mul_comm]
            | none => simp [hgc] at h
        · cases h
      · cases h
  · cases h

private theorem readGlRhs_eval {P : Program} {isAdd isMul : FunId → Bool} {cBytes : CtorKey}
    {c : Fir.CtorInfo} (hc : c.key = cBytes) {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    {syms : List (Fir.Var × GlSym)} {env : Env}
    (ok : GlEnvOk c b0 b1 b2 b3 b4 b5 b6 b7 syms env)
    {rhs : Rhs} {s : GlSym}
    (hnotCall : ∀ fid args, rhs ≠ .call fid args)
    (h : readGlRhs isAdd isMul cBytes syms rhs = some s) :
    Fir.evalRhs P env rhs = .ok (s.eval c b0 b1 b2 b3 b4 b5 b6 b7) := by
  unfold readGlRhs at h
  split at h
  · next a =>
    simp only [Fir.evalRhs, readGlArg_eval ok h]
    rfl
  · next x ck i =>
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨rfl, hx⟩ := hcond
      have hget : env.get? x = some (GlSym.param.eval c b0 b1 b2 b3 b4 b5 b6 b7) :=
        ok x .param hx
      cases hi : LinForm.var i with
      | none => simp [hi] at h
      | some f =>
        simp only [hi, Option.map_some, Option.some.injEq] at h
        subst h
        have hproj :
            ([Val.lit (.nat b0), .lit (.nat b1), .lit (.nat b2), .lit (.nat b3),
              .lit (.nat b4), .lit (.nat b5), .lit (.nat b6), .lit (.nat b7)] : List Val)[i]? =
              some (.lit (.nat (f.eval b0 b1 b2 b3 b4 b5 b6 b7))) := by
          match i, hi with
          | 0, h0 => cases h0; simp [LinForm.eval]
          | 1, h1 => cases h1; simp [LinForm.eval]
          | 2, h2 => cases h2; simp [LinForm.eval]
          | 3, h3 => cases h3; simp [LinForm.eval]
          | 4, h4 => cases h4; simp [LinForm.eval]
          | 5, h5 => cases h5; simp [LinForm.eval]
          | 6, h6 => cases h6; simp [LinForm.eval]
          | 7, h7 => cases h7; simp [LinForm.eval]
          | i + 8, h8 => cases h8
        simp only [Fir.evalRhs, hget, GlSym.eval, Val.asCtor, hc, ↓reduceIte, hproj,
          GlSym.evalNat, Bool.false_eq_true]
        rfl
    · cases h
  · next a b =>
    split at h
    · next f g ha hb =>
      cases h
      simp only [Fir.evalRhs, Fir.evalArgs, readGlArg_eval ok ha, readGlArg_eval ok hb,
        GlSym.eval, GlSym.evalNat, Bool.false_eq_true, ↓reduceIte,
        Fir.primResult, Fir.natArgs, Option.map_some, Lam.Prim.sem, Lam.Prim.sem.srcOp,
        Src.PrimOp.eval2, LinForm.eval_add]
    · cases h
  · next a b =>
    split at h
    · next f g ha hb =>
      cases hfc : f.isConst? with
      | some sc =>
        simp only [hfc, Option.some.injEq] at h
        subst h
        have hfeq := LinForm.eval_isConst? hfc b0 b1 b2 b3 b4 b5 b6 b7
        simp only [Fir.evalRhs, Fir.evalArgs, readGlArg_eval ok ha, readGlArg_eval ok hb,
          GlSym.eval, GlSym.evalNat, Bool.false_eq_true, ↓reduceIte, hfeq,
          Fir.primResult, Fir.natArgs, Option.map_some, Lam.Prim.sem, Lam.Prim.sem.srcOp,
          Src.PrimOp.eval2, LinForm.eval_scale]
      | none =>
        simp only [hfc] at h
        cases hgc : g.isConst? with
        | some sc =>
          simp only [hgc, Option.some.injEq] at h
          subst h
          have hgeq := LinForm.eval_isConst? hgc b0 b1 b2 b3 b4 b5 b6 b7
          simp only [Fir.evalRhs, Fir.evalArgs, readGlArg_eval ok ha, readGlArg_eval ok hb,
            GlSym.eval, GlSym.evalNat, Bool.false_eq_true, ↓reduceIte, hgeq,
            Fir.primResult, Fir.natArgs, Option.map_some, Lam.Prim.sem, Lam.Prim.sem.srcOp,
            Src.PrimOp.eval2, LinForm.eval_scale, Nat.mul_comm]
        | none => simp [hgc] at h
    · cases h
  · next a b =>
    split at h
    · next f mf g ha hb =>
      split at h
      · next hmod =>
        cases h
        have hgc : g.isConst? = some FieldLower.goldilocksModulus := beq_iff_eq.mp hmod
        have hgeq := LinForm.eval_isConst? hgc b0 b1 b2 b3 b4 b5 b6 b7
        have hpEq : FieldLower.goldilocksModulus = StarkWire.glPrime := rfl
        have hne : (StarkWire.glPrime == 0) = false := by decide
        simp only [Fir.evalRhs, Fir.evalArgs, readGlArg_eval ok ha, readGlArg_eval ok hb,
          GlSym.eval, GlSym.evalNat, Bool.false_eq_true, ↓reduceIte, hgeq, hpEq,
          Fir.primResult, Fir.natArgs, Option.map_some, Lam.Prim.sem, Lam.Prim.sem.srcOp,
          Src.PrimOp.eval2, hne, Sem.Result.ok.injEq, Val.lit.injEq, Lam.Lit.nat.injEq]
        exact GlSym.evalNat_mod b0 b1 b2 b3 b4 b5 b6 b7 f mf
      · cases h
    · cases h
  · next fid args => exact False.elim (hnotCall fid args rfl)
  · cases h

private theorem findCaseArm_evalAlts {P : Program} {k : Nat} {env : Env} {cBytes : CtorKey}
    {dflt : Option Code} :
    ∀ {alts : List Fir.Alt},
      (∀ body, findCaseArm cBytes alts = some body →
        Fir.evalAlts P k env [] cBytes alts dflt = Fir.eval P k env [] body) ∧
      (findCaseArm cBytes alts = none →
        ∀ body, dflt = some body →
          Fir.evalAlts P k env [] cBytes alts dflt = Fir.eval P k env [] body)
  | [] => ⟨fun _ h => (by cases h), fun _ body hd => by simp [Fir.evalAlts, hd]⟩
  | .mk key' b :: rest => by
    constructor
    · intro body h
      unfold findCaseArm at h
      by_cases hk : key' = cBytes
      · subst hk
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp [Fir.evalAlts]
      · have hbeq : (key' == cBytes) = false := beq_false_of_ne hk
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Fir.evalAlts, hk, ↓reduceIte]
        exact (findCaseArm_evalAlts (alts := rest)).1 body h
    · intro h body hd
      unfold findCaseArm at h
      by_cases hk : key' = cBytes
      · subst hk
        simp at h
      · have hbeq : (key' == cBytes) = false := beq_false_of_ne hk
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Fir.evalAlts, hk, ↓reduceIte]
        exact (findCaseArm_evalAlts (alts := rest)).2 h body hd

private theorem matchesGlValCode_eval {P : Program} {isAdd isMul : FunId → Bool}
    {cBytes : CtorKey} {c : Fir.CtorInfo} (hc : c.key = cBytes)
    {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (hAdd : ∀ f, isAdd f = true → ∀ a b,
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glAdd a b))))
    (hMul : ∀ f, isMul f = true → ∀ a b,
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glMul a b))))
    (syms : List (Fir.Var × GlSym)) (env : Env)
    (ok : GlEnvOk c b0 b1 b2 b3 b4 b5 b6 b7 syms env) :
    ∀ code, matchesGlValCode isAdd isMul cBytes syms code = true →
      Fir.eval P 1 env [] code = .ok (.lit (.nat (glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7)))
  | .bind x rhs tail, h => by
    cases hr : readGlRhs isAdd isMul cBytes syms rhs with
    | none => simp [matchesGlValCode, hr] at h
    | some s =>
      have ht : matchesGlValCode isAdd isMul cBytes ((x, s) :: syms) tail = true := by
        simpa [matchesGlValCode, hr] using h
      have hrest := matchesGlValCode_eval hc hAdd hMul _ _ (glEnvOk_extend ok x s) tail ht
      cases rhs with
      | call fid args =>
        have hcall : readGlCall isAdd isMul syms fid args = some s := hr
        obtain ⟨vs, hargs, hcal⟩ := readGlCall_eval ok hAdd hMul hcall
        simp only [Fir.eval, hargs, hcal]
        exact hrest
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        have hval := readGlRhs_eval (P := P) hc ok (by intro _ _ heq; cases heq) hr
        simpa only [Fir.eval, hval] using hrest
  | .case x alts dflt, h => by
    unfold matchesGlValCode at h
    split at h
    · next hx =>
      simp only [decide_eq_true_eq] at hx
      have hget : env.get? x = some (GlSym.param.eval c b0 b1 b2 b3 b4 b5 b6 b7) :=
        ok x .param hx
      simp only [Fir.eval, hget, GlSym.eval, Val.asCtor, hc]
      split at h
      · next body harm =>
        rw [(findCaseArm_evalAlts (alts := alts)).1 body harm]
        exact matchesGlValCode_eval hc hAdd hMul syms env ok body h
      · next harm =>
        cases dflt with
        | none => cases h
        | some body =>
          rw [(findCaseArm_evalAlts (alts := alts)).2 harm body rfl]
          exact matchesGlValCode_eval hc hAdd hMul syms env ok body h
    · cases h
  | .ret a, h => by
    unfold matchesGlValCode at h
    have ha : readGlArg syms a = some (.expr glValTargetForm true) := of_decide_eq_true h
    rw [Fir.eval, readGlArg_eval ok ha]
    simp only [GlSym.eval, GlSym.evalNat, ↓reduceIte, glValTargetForm_mod]
    rfl
  | .tcall fid args, h => by
    unfold matchesGlValCode at h
    have hc' : readGlCall isAdd isMul syms fid args = some (.expr glValTargetForm true) :=
      of_decide_eq_true h
    obtain ⟨vs, hargs, hcal⟩ := readGlCall_eval ok hAdd hMul hc'
    simp only [Fir.eval, hargs, hcal, GlSym.eval, GlSym.evalNat, ↓reduceIte, glValTargetForm_mod]
  | .jp .., h | .jmp .., h | .trap, h => by
    unfold matchesGlValCode at h
    cases h
termination_by code => sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (subst_vars; simp_wf; omega)
    | (have := findCaseArm_sizeOf ‹_›; omega)

/-- Soundness of `matchesGlValBytes`: for arbitrary `b0..b7 : Nat`, evaluating `fid` at clock `2`
produces `.ok (.lit (.nat (glValBytesNat b0..b7)))`. -/
theorem matchesGlValBytes_sound {P : Program} {isAdd isMul : FunId → Bool}
    {cBytes : CtorKey} {fid : FunId} {fd : Fun}
    (source : P.fun? fid = some fd)
    (accepted : matchesGlValBytes isAdd isMul cBytes fd = true)
    (hAdd : ∀ f, isAdd f = true → ∀ a b,
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glAdd a b))))
    (hMul : ∀ f, isMul f = true → ∀ a b,
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glMul a b))))
    {c : Fir.CtorInfo} (hc : c.key = cBytes)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) :
    Fir.run P 2 fid [.ctor c [
      .lit (.nat b0), .lit (.nat b1), .lit (.nat b2), .lit (.nat b3),
      .lit (.nat b4), .lit (.nat b5), .lit (.nat b6), .lit (.nat b7)]] =
      .ok (.lit (.nat (glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7))) := by
  unfold matchesGlValBytes at accepted
  split at accepted
  · next v _ hparams =>
    rw [Fir.run, Fir.evalCall, source]
    simp only [hparams, List.length_cons, List.length_nil, ↓reduceIte, List.map_cons, List.map_nil]
    apply matchesGlValCode_eval hc hAdd hMul [(v, .param)] _ _ fd.body accepted
    intro u s hlook
    by_cases hu : u = v
    · subst hu
      have hs : GlSym.param = s := by simpa using hlook
      subst hs
      simp [Fir.bindAll, Src.NatMap.get?_insert_self, GlSym.eval]
    · simp [Ne.symm hu] at hlook
  · cases accepted

/-- Decidable `glAdd` predicate on `P`'s function ids using `GoldilocksLimbMul.matchesAdd`. -/
def isAddFn (P : Program) (fid : FunId) : Bool :=
  match P.fun? fid with
  | some f => GoldilocksLimbMul.matchesAdd f
  | none => false

/-- Decidable `glMul` predicate on `P`'s function ids using `GoldilocksLimbMul.matchesMul`. -/
def isMulFn (P : Program) (fid : FunId) : Bool :=
  match P.fun? fid with
  | some f => GoldilocksLimbMul.matchesMul f
  | none => false

theorem isAddFn_sound {P : Program} {fid : FunId} (h : isAddFn P fid = true) (a b : Nat) :
    Fir.run P 1 fid [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glAdd a b))) := by
  unfold isAddFn at h
  cases hf : P.fun? fid with
  | none => simp [hf] at h
  | some f =>
    simp only [hf] at h
    exact GoldilocksLimbMul.matchesAdd_sound hf h a b 0

theorem isMulFn_sound {P : Program} {fid : FunId} (h : isMulFn P fid = true) (a b : Nat) :
    Fir.run P 1 fid [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glMul a b))) := by
  unfold isMulFn at h
  cases hf : P.fun? fid with
  | none => simp [hf] at h
  | some f =>
    simp only [hf] at h
    exact GoldilocksLimbMul.matchesMul_sound hf h a b 0

end GlValBytesFir

/-! ## Section 3: Aiur operational contracts for `guardedU64BytesBody` and `guardedGlValBytesBody` -/

section AiurEval

private abbrev V := SourceValue GLF
private abbrev Loc := Environment GLF Nat

private theorem readVar {world : World GLF} {env : Loc} {name : String} {v r : V} {h h' : Heap GLF}
    (lookup : env.find? (·.1 == name) = some (name, v))
    (ev : EvalExpr world [] env (.var name) h r h') : r = v ∧ h' = h := by
  obtain ⟨look, same⟩ := Gadgets.evalExpr_var_inv ev
  exact ⟨by simpa using (lookup.symm.trans look).symm, same⟩

private theorem evalIdxBs {world : World GLF} {env : Loc} {vs : List V} {i : Nat} {w r : V}
    {h h' : Heap GLF}
    (lookup : env.find? (·.1 == "_gl_bs") = some ("_gl_bs", .tuple vs))
    (hget : vs[i]? = some w)
    (ev : EvalExpr world [] env (.index (.var "_gl_bs") i) h r h') :
    r = w ∧ h' = h := by
  obtain ⟨vt, evVar, hp⟩ := Gadgets.evalExpr_index_inv ev
  obtain ⟨rfl, rfl⟩ := readVar lookup evVar
  simp only [projectValue, hget, pure, Except.pure, Except.ok.injEq] at hp
  exact ⟨hp.symm, rfl⟩

private theorem evalLitMulVar {world : World GLF} {env : Loc} {c : GLF} {nm : String} {v : GLF}
    {r : V} {h h' : Heap GLF}
    (lookup : env.find? (·.1 == nm) = some (nm, .field v))
    (ev : EvalExpr world [] env (.binary .mul (.literal c) (.var nm)) h r h') :
    r = .field (c * v) ∧ h' = h := by
  obtain ⟨_, _, _, evL, evR, hop⟩ := Gadgets.evalExpr_binary_inv ev
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv evL
  obtain ⟨rfl, rfl⟩ := readVar lookup evR
  simp only [evalBinOp, Except.ok.injEq] at hop
  exact ⟨hop.symm, rfl⟩

private theorem evalLin4 {world : World GLF} {env : Loc} {n0 n1 n2 n3 : String}
    {v0 v1 v2 v3 : GLF} {r : V} {h h' : Heap GLF}
    (l0 : env.find? (·.1 == n0) = some (n0, .field v0))
    (l1 : env.find? (·.1 == n1) = some (n1, .field v1))
    (l2 : env.find? (·.1 == n2) = some (n2, .field v2))
    (l3 : env.find? (·.1 == n3) = some (n3, .field v3))
    (ev : EvalExpr world [] env
      (.binary .add
        (.binary .add
          (.binary .add (.var n0) (.binary .mul (.literal (256 : GLF)) (.var n1)))
          (.binary .mul (.literal (65536 : GLF)) (.var n2)))
        (.binary .mul (.literal (16777216 : GLF)) (.var n3)))
      h r h') :
    r = .field (v0 + 256 * v1 + 65536 * v2 + 16777216 * v3) ∧ h' = h := by
  obtain ⟨_, _, _, e012, e3, hop3⟩ := Gadgets.evalExpr_binary_inv ev
  obtain ⟨_, _, _, e01, e2, hop2⟩ := Gadgets.evalExpr_binary_inv e012
  obtain ⟨_, _, _, e0, e1, hop1⟩ := Gadgets.evalExpr_binary_inv e01
  obtain ⟨rfl, rfl⟩ := readVar l0 e0
  obtain ⟨rfl, rfl⟩ := evalLitMulVar l1 e1
  simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
  obtain ⟨rfl, rfl⟩ := evalLitMulVar l2 e2
  simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
  obtain ⟨rfl, rfl⟩ := evalLitMulVar l3 e3
  simp only [evalBinOp, Except.ok.injEq] at hop3; subst hop3
  exact ⟨rfl, rfl⟩

private theorem plain_guardedU64BytesBody (enumName ctorName x : String) :
    Lower.isPlainExpr (guardedU64BytesBody enumName ctorName x) = true := by
  simp [guardedU64BytesBody, Lower.letE, Lower.callE, Lower.vE, Lower.isPlainExpr, Lower.isPlainList]

private theorem plain_guardedGlValBytesBody (enumName ctorName x : String) :
    Lower.isPlainExpr (guardedGlValBytesBody enumName ctorName x) = true := by
  simp [guardedGlValBytesBody, fastEncodeExpr, Lower.matchE, Lower.letE, Lower.callE, Lower.litE,
    Lower.vE, Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms]

/-- Operational soundness of `guardedU64BytesBody`: extracts the 8 little-endian bytes of
`n % 2^64` into an unboxed `ByteStructLayout` constructor value without modifying the heap. -/
theorem guarded_u64Bytes_world {world : World GLF}
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world)
    {g : FunId} {d idx : Nat} {k : CtorKey} {x : String}
    (wfLow : Gadgets.WorldHasFn world glLowU64FieldsName ["p"] expectedGlLowU64FieldsBody)
    (wfWrap : Gadgets.WorldHasFn world (qualified (funName g)) [x]
      (qualifyExprF GLF (guardedU64BytesBody (dataName d) (ctorNameOf idx k) x)))
    {n : Nat} {p out : V} {h h' : Heap GLF} (rep : RepLimbs h n p)
    (ev : EvalFn world (qualified (funName g)) [p] h out h') :
    h' = h ∧
    out = .construct (dataQName d) (ctorNameOf idx k) [
      .field ((n % 256 : Nat) : GLF),
      .field (((n / 256) % 256 : Nat) : GLF),
      .field (((n / 65536) % 256 : Nat) : GLF),
      .field (((n / 16777216) % 256 : Nat) : GLF),
      .field (((n / 4294967296) % 256 : Nat) : GLF),
      .field (((n / 1099511627776) % 256 : Nat) : GLF),
      .field (((n / 281474976710656) % 256 : Nat) : GLF),
      .field (((n / 72057594037927936) % 256 : Nat) : GLF)] := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv wfWrap
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact plain_guardedU64BytesBody _ _ _) ev
  simp only [guardedU64BytesBody, Lower.letE, Lower.callE, Lower.vE, Lower.qualifyExprF,
    Lower.qualifyExpr, Lower.qualifyPat, TypedBackward.qualifyName_dataName,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map_cons, List.map_nil,
    Option.map_some] at body
  have hlowQ : Lower.qualifyName glLowU64FieldsName = glLowU64FieldsName := by decide
  rw [hlowQ] at body
  obtain ⟨vbs, hbs, evCall, evCtor⟩ := Gadgets.evalExpr_let_bind_inv body
  obtain ⟨vx, hx, evX, calLow⟩ := Gadgets.evalExpr_call1_inv evCall
  obtain ⟨rfl, rfl⟩ := readVar (v := p) (by simp) evX
  obtain ⟨rfl, rfl⟩ := lowU64Fields_world agree kw wfLow rep calLow
  cases evCtor with
  | construct hargs =>
    cases hargs with | cons e0 t0 =>
    cases t0 with | cons e1 t1 =>
    cases t1 with | cons e2 t2 =>
    cases t2 with | cons e3 t3 =>
    cases t3 with | cons e4 t4 =>
    cases t4 with | cons e5 t5 =>
    cases t5 with | cons e6 t6 =>
    cases t6 with | cons e7 t7 =>
    cases t7
    obtain ⟨rfl, rfl⟩ := evalIdxBs (by rfl) (i := 0) rfl e0
    obtain ⟨rfl, rfl⟩ := evalIdxBs (by rfl) (i := 1) rfl e1
    obtain ⟨rfl, rfl⟩ := evalIdxBs (by rfl) (i := 2) rfl e2
    obtain ⟨rfl, rfl⟩ := evalIdxBs (by rfl) (i := 3) rfl e3
    obtain ⟨rfl, rfl⟩ := evalIdxBs (by rfl) (i := 4) rfl e4
    obtain ⟨rfl, rfl⟩ := evalIdxBs (by rfl) (i := 5) rfl e5
    obtain ⟨rfl, rfl⟩ := evalIdxBs (by rfl) (i := 6) rfl e6
    obtain ⟨rfl, rfl⟩ := evalIdxBs (by rfl) (i := 7) rfl e7
    exact ⟨rfl, by simp [instanceName, Instance.symbol]⟩

/-- Operational soundness of `guardedGlValBytesBody`: recombines an unboxed 8-byte `Field` struct
into the canonical `Limbs` representation of `glValBytesNat b0..b7`. -/
theorem guarded_glValBytes_world {world : World GLF}
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world)
    {g : FunId} {d idx : Nat} {k : CtorKey} {x : String}
    (wfWrap : Gadgets.WorldHasFn world (qualified (funName g)) [x]
      (qualifyExprF GLF (guardedGlValBytesBody (dataName d) (ctorNameOf idx k) x)))
    {b0 b1 b2 b3 b4 b5 b6 b7 : Nat} {out : V} {h h' : Heap GLF}
    (ev : EvalFn world (qualified (funName g))
      [.construct (dataQName d) (ctorNameOf idx k) [
        .field (b0 : GLF), .field (b1 : GLF), .field (b2 : GLF), .field (b3 : GLF),
        .field (b4 : GLF), .field (b5 : GLF), .field (b6 : GLF), .field (b7 : GLF)]]
      h out h') :
    Heap.Extends h h' ∧ RepLimbsC h' (glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7) out := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv wfWrap
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact plain_guardedGlValBytesBody _ _ _) ev
  have hqualBody :
      qualifyExprF GLF (guardedGlValBytesBody (dataName d) (ctorNameOf idx k) x) =
      .matchValue (.var x)
        [(.construct (.named (dataQName d) []) (ctorNameOf idx k)
            [.bind "_gl_b0", .bind "_gl_b1", .bind "_gl_b2", .bind "_gl_b3",
             .bind "_gl_b4", .bind "_gl_b5", .bind "_gl_b6", .bind "_gl_b7"],
          .letValue (.bind "_gl_lo")
            (.binary .add
              (.binary .add
                (.binary .add (.var "_gl_b0") (.binary .mul (.literal (256 : GLF)) (.var "_gl_b1")))
                (.binary .mul (.literal (65536 : GLF)) (.var "_gl_b2")))
              (.binary .mul (.literal (16777216 : GLF)) (.var "_gl_b3")))
            (.letValue (.bind "_gl_hi")
              (.binary .add
                (.binary .add
                  (.binary .add (.var "_gl_b4") (.binary .mul (.literal (256 : GLF)) (.var "_gl_b5")))
                  (.binary .mul (.literal (65536 : GLF)) (.var "_gl_b6")))
                (.binary .mul (.literal (16777216 : GLF)) (.var "_gl_b7")))
              (.letValue (.bind "_gl_res")
                (.binary .add (.var "_gl_lo") (.binary .mul (.literal (4294967296 : GLF)) (.var "_gl_hi")))
                (qualifyExprF GLF (fastEncodeExpr (Lower.vE "_gl_res"))))))] := by
    simp only [guardedGlValBytesBody, Lower.matchE, Lower.letE, Lower.litE, Lower.vE,
      Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
      TypedBackward.qualifyName_dataName, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map_cons, List.map_nil]
    rfl
  rw [hqualBody] at body
  obtain ⟨vscr, hscr, bs, armBody, evScr, hsel, evArm⟩ := Blake3Spec.evalExpr_match_inv body
  obtain ⟨rfl, rfl⟩ := readVar (v := .construct (dataQName d) (ctorNameOf idx k) [
    .field (b0 : GLF), .field (b1 : GLF), .field (b2 : GLF), .field (b3 : GLF),
    .field (b4 : GLF), .field (b5 : GLF), .field (b6 : GLF), .field (b7 : GLF)]) (by simp) evScr
  rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨_, hnil⟩
  · have hctor : constructorName [] (.named (dataQName d) []) = dataQName d := by
      simp [constructorName, Generic.Ty.subst_nil, Generic.Ty.toCore, Instance.symbol]
    simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind,
      pure, Except.pure] at hmatch
    subst hmatch
    obtain ⟨vlo, hlo, evLo, evCont1⟩ := Gadgets.evalExpr_let_bind_inv evArm
    obtain ⟨rfl, rfl⟩ := evalLin4
      (v0 := (b0 : GLF)) (v1 := (b1 : GLF)) (v2 := (b2 : GLF)) (v3 := (b3 : GLF))
      (by rfl) (by rfl) (by rfl) (by rfl) evLo
    obtain ⟨vhi, hhi, evHi, evCont2⟩ := Gadgets.evalExpr_let_bind_inv evCont1
    obtain ⟨rfl, rfl⟩ := evalLin4
      (v0 := (b4 : GLF)) (v1 := (b5 : GLF)) (v2 := (b6 : GLF)) (v3 := (b7 : GLF))
      (by rfl) (by rfl) (by rfl) (by rfl) evHi
    obtain ⟨vres, hres, evRes, evEnc⟩ := Gadgets.evalExpr_let_bind_inv evCont2
    obtain ⟨_, _, _, evLoV, evMulHi, hopRes⟩ := Gadgets.evalExpr_binary_inv evRes
    obtain ⟨rfl, rfl⟩ := readVar (v := .field _) (by rfl) evLoV
    obtain ⟨rfl, rfl⟩ := evalLitMulVar (v := _) (by rfl) evMulHi
    simp only [evalBinOp, Except.ok.injEq] at hopRes
    subst hopRes
    have kc := KernelPrimContracts.ofWorld Gadgets.goldilocks_fieldCompatible kw
    have henc := fastEncodeVar_world agree kc (varName := "_gl_res") (by rfl) evEnc
    have hvalEq :
        ((b0 : GLF) + (256 : GLF) * (b1 : GLF) + (65536 : GLF) * (b2 : GLF) +
            (16777216 : GLF) * (b3 : GLF) +
          (4294967296 : GLF) *
            ((b4 : GLF) + (256 : GLF) * (b5 : GLF) + (65536 : GLF) * (b6 : GLF) +
              (16777216 : GLF) * (b7 : GLF))).val =
        glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7 := by
      dsimp only [glValBytesNat]
      congr 1
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    simpa only [hvalEq] using henc
  · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)

end AiurEval

/-! ## Section 4: `BigChipSpec`, `BigBoundSoundRelative`, and decidable checkers -/

section Contracts

/-- Relational FIR specification of `u64BytesOfNat` for a concrete constructor info `c`. -/
def u64BytesSpec (c : Fir.CtorInfo) (vs : List Val) (v : Val) : Prop :=
  ∃ n : Nat, vs = [.lit (.nat n)] ∧ v = .ctor c (u64ByteFields n)

/-- Relational FIR specification of `glValBytes` for a constructor key `k`. -/
def glValBytesSpec (k : CtorKey) (vs : List Val) (v : Val) : Prop :=
  ∃ (c : Fir.CtorInfo) (b0 b1 b2 b3 b4 b5 b6 b7 : Nat),
    c.key = k ∧
    vs = [.ctor c [
      .lit (.nat b0), .lit (.nat b1), .lit (.nat b2), .lit (.nat b3),
      .lit (.nat b4), .lit (.nat b5), .lit (.nat b6), .lit (.nat b7)]] ∧
    v = .lit (.nat (glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7))

/-- Chip-level behavioral contract for `u64BytesOfNat`. -/
theorem u64BytesBigChip {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World GLF} {g : FunId} {chip : String} {d idx : Nat} {k : CtorKey}
    {c : Fir.CtorInfo} (hc : c.key = k)
    (L : ByteStructLayout P cert plan d k idx)
    (args : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [.bigNat])
    (ret : retBigRep cert plan (bigFast P cert) g = .base (.data d))
    (exec : ∀ {n : Nat} {p out : SourceValue GLF} {h h' : Heap GLF},
      RepLimbs h n p → EvalFn world chip [p] h out h' →
      h' = h ∧
      out = .construct (dataQName d) (ctorNameOf idx k) [
        .field ((n % 256 : Nat) : GLF),
        .field (((n / 256) % 256 : Nat) : GLF),
        .field (((n / 65536) % 256 : Nat) : GLF),
        .field (((n / 16777216) % 256 : Nat) : GLF),
        .field (((n / 4294967296) % 256 : Nat) : GLF),
        .field (((n / 1099511627776) % 256 : Nat) : GLF),
        .field (((n / 281474976710656) % 256 : Nat) : GLF),
        .field (((n / 72057594037927936) % 256 : Nat) : GLF)]) :
    BigChipSpec P cert plan world g chip (u64BytesSpec c) := by
  constructor
  intro fd fdAt vs ws h out h' inputs _ call
  rw [args fd fdAt] at inputs
  cases inputs with
  | cons hd tl =>
    cases tl
    obtain ⟨n, rfl, hn⟩ := BTVR_bigNat_inv hd
    obtain ⟨rfl, rfl⟩ := exec hn call
    refine ⟨.ctor c (u64ByteFields n), ⟨n, rfl, rfl⟩, ?_⟩
    rw [ret]
    exact L.btvr_mk hc
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

/-- Chip-level behavioral contract for `glValBytes`. -/
theorem glValBytesBigChip {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World GLF} {g : FunId} {chip : String} {d idx : Nat} {k : CtorKey}
    (L : ByteStructLayout P cert plan d k idx)
    (args : ∀ fd, P.fun? g = some fd →
      paramBigReps cert plan (bigFast P cert) g fd = [.base (.data d)])
    (ret : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (exec : ∀ {b0 b1 b2 b3 b4 b5 b6 b7 : Nat} {out : SourceValue GLF} {h h' : Heap GLF},
      EvalFn world chip
        [.construct (dataQName d) (ctorNameOf idx k) [
          .field (b0 : GLF), .field (b1 : GLF), .field (b2 : GLF), .field (b3 : GLF),
          .field (b4 : GLF), .field (b5 : GLF), .field (b6 : GLF), .field (b7 : GLF)]]
        h out h' →
      RepLimbsC h' (glValBytesNat b0 b1 b2 b3 b4 b5 b6 b7) out) :
    BigChipSpec P cert plan world g chip (glValBytesSpec k) := by
  constructor
  intro fd fdAt vs ws h out h' inputs _ call
  rw [args fd fdAt] at inputs
  cases inputs with
  | cons hd tl =>
    cases tl
    obtain ⟨c, b0, b1, b2, b3, b4, b5, b6, b7, hc, _, _, _, _, _, _, _, _, rfl, rfl⟩ :=
      L.btvr_inv hd
    refine ⟨_, ⟨c, b0, b1, b2, b3, b4, b5, b6, b7, hc, rfl, rfl⟩, ?_⟩
    rw [ret]
    exact BTVR.bigNat (exec call).toRepLimbs

/-- World-parameterized relative FIR clock bound (slope `0`, slack `0`) for guarded
`u64BytesOfNat`. -/
theorem guardedU64BytesRelative_world {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World GLF} {g : FunId} {fd : Fun} {d idx : Nat} {k : CtorKey} {x : String}
    (sourceAt : P.fun? g = some fd)
    (matched : matchesU64BytesOfNat k fd = true)
    (layout : ByteStructLayout P cert plan d k idx)
    (args : paramBigReps cert plan (bigFast P cert) g fd = [.bigNat])
    (ret : retBigRep cert plan (bigFast P cert) g = .base (.data d))
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world)
    (wfLow : Gadgets.WorldHasFn world glLowU64FieldsName ["p"] expectedGlLowU64FieldsBody)
    (wfWrap : Gadgets.WorldHasFn world (qualified (funName g)) [x]
      (qualifyExprF GLF (guardedU64BytesBody (dataName d) (ctorNameOf idx k) x))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) 0 0 := by
  obtain ⟨cFir, hcKey, hrun⟩ := matchesU64BytesOfNat_sound sourceAt matched
  have chip : BigChipSpec P cert plan world g (qualified (funName g)) (u64BytesSpec cFir) :=
    u64BytesBigChip hcKey layout
      (fun fd' found => by rw [sourceAt] at found; cases found; exact args) ret
      (fun rep call => guarded_u64Bytes_world agree kw wfLow wfWrap rep call)
  apply BigBoundSoundRelative.ofChipAndBody chip.toBigChipSpecN
  · intro _ vs v spec
    obtain ⟨n, rfl, rfl⟩ := spec
    exact ⟨1, by omega, hrun n 0⟩
  · intro _ _ _ _ _ ev
    exact ev

/-- World-parameterized relative FIR clock bound (slope `0`, slack `1`) for guarded
`glValBytes`. -/
theorem guardedGlValBytesRelative_world {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World GLF} {g : FunId} {fd : Fun} {d idx : Nat} {k : CtorKey} {x : String}
    {isAdd isMul : FunId → Bool}
    (sourceAt : P.fun? g = some fd)
    (matched : matchesGlValBytes isAdd isMul k fd = true)
    (hAdd : ∀ f, isAdd f = true → ∀ a b,
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glAdd a b))))
    (hMul : ∀ f, isMul f = true → ∀ a b,
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glMul a b))))
    (layout : ByteStructLayout P cert plan d k idx)
    (args : paramBigReps cert plan (bigFast P cert) g fd = [.base (.data d)])
    (ret : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world)
    (wfWrap : Gadgets.WorldHasFn world (qualified (funName g)) [x]
      (qualifyExprF GLF (guardedGlValBytesBody (dataName d) (ctorNameOf idx k) x))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) 0 1 := by
  have chip : BigChipSpec P cert plan world g (qualified (funName g)) (glValBytesSpec k) :=
    glValBytesBigChip layout
      (fun fd' found => by rw [sourceAt] at found; cases found; exact args) ret
      (fun call => (guarded_glValBytes_world agree kw wfWrap call).2)
  apply BigBoundSoundRelative.ofChipAndBody chip.toBigChipSpecN
  · intro _ vs v spec
    obtain ⟨c, b0, b1, b2, b3, b4, b5, b6, b7, hc, rfl, rfl⟩ := spec
    exact ⟨2, by omega, matchesGlValBytes_sound sourceAt matched hAdd hMul hc b0 b1 b2 b3 b4 b5 b6 b7⟩
  · intro _ _ _ _ _ ev
    exact ev

private def findCtorIdx? (ctors : List IxCC.Lam.CtorInfo) (k : CtorKey) : Option Nat :=
  go 0 ctors
where
  go (i : Nat) : List IxCC.Lam.CtorInfo → Option Nat
    | [] => none
    | e :: rest => if decide (e.key = k) then some i else go (i + 1) rest

/-- Decidable binding check for a guarded `u64BytesOfNat` function `g` in `fnsRun`. -/
def checkGuardedU64BytesOn (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (fnsRun : List Lower.Fn) (g : FunId) : Bool :=
  match P.fun? g with
  | none => false
  | some fd =>
    match retBigRep cert plan (bigFast P cert) g with
    | .base (.data d) =>
      match cert.data? d with
      | some D =>
        match D.ctors with
        | [(k, _)] =>
          match findCtorIdx? P.ctors k, fnsRun.find? (·.name == funName g) with
          | some idx, some f =>
            match f.params with
            | [(x, _)] =>
              matchesU64BytesOfNat k fd &&
              checkByteStructLayout P cert plan d k idx &&
              decide (paramBigReps cert plan (bigFast P cert) g fd = [.bigNat]) &&
              (f.body == guardedU64BytesBody (dataName d) (ctorNameOf idx k) x)
            | _ => false
          | _, _ => false
        | _ => false
      | none => false
    | _ => false

/-- Decidable binding check for a guarded `glValBytes` function `g` in `fnsRun`. -/
def checkGuardedGlValBytesOn (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (fnsRun : List Lower.Fn) (g : FunId) : Bool :=
  match P.fun? g with
  | none => false
  | some fd =>
    match paramBigReps cert plan (bigFast P cert) g fd with
    | [.base (.data d)] =>
      match cert.data? d with
      | some D =>
        match D.ctors with
        | [(k, _)] =>
          match findCtorIdx? P.ctors k, fnsRun.find? (·.name == funName g) with
          | some idx, some f =>
            match f.params with
            | [(x, _)] =>
              matchesGlValBytes (isAddFn P) (isMulFn P) k fd &&
              checkByteStructLayout P cert plan d k idx &&
              decide (retBigRep cert plan (bigFast P cert) g = .bigNat) &&
              (f.body == guardedGlValBytesBody (dataName d) (ctorNameOf idx k) x)
            | _ => false
          | _, _ => false
        | _ => false
      | none => false
    | _ => false

/-- Soundness of `checkGuardedU64BytesOn` in any world carrying `fnsRun` and `GlLimbPrim::low_u64_fields`. -/
theorem guardedU64BytesRelative_of_checkOn {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World GLF} {fnsRun : List Lower.Fn} {g : FunId}
    (checked : checkGuardedU64BytesOn P cert plan fnsRun g = true)
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world)
    (wfLow : Gadgets.WorldHasFn world glLowU64FieldsName ["p"] expectedGlLowU64FieldsBody)
    (hasFns : InlineFuseProof.WorldHasFns world fnsRun) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) 0 0 := by
  unfold checkGuardedU64BytesOn at checked
  split at checked
  · cases checked
  · next fd hfd =>
    split at checked
    · next d hret =>
      split at checked
      · next D _ =>
        split at checked
        · next k _ _ =>
          split at checked
          · next idx f _ hfn =>
            split at checked
            · next x _ hparams =>
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
              obtain ⟨⟨⟨hmatch, hlay⟩, hargs⟩, hbody⟩ := checked
              have hmem : f ∈ fnsRun := List.mem_of_find?_eq_some hfn
              have hfnb := List.find?_some hfn
              have hname : f.name = funName g := beq_iff_eq.mp hfnb
              have wfWrap : Gadgets.WorldHasFn world (qualified (funName g)) [x]
                  (qualifyExprF GLF (guardedU64BytesBody (dataName d) (ctorNameOf idx k) x)) := by
                have hw := hasFns f hmem
                rw [hname, hparams, hbody] at hw
                simpa using hw
              exact guardedU64BytesRelative_world hfd hmatch (byteStructLayout_of_check hlay)
                hargs hret agree kw wfLow wfWrap
            · cases checked
          · cases checked
        · cases checked
      · cases checked
    · cases checked

/-- Soundness of `checkGuardedGlValBytesOn` in any world carrying `fnsRun`. -/
theorem guardedGlValBytesRelative_of_checkOn {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World GLF} {fnsRun : List Lower.Fn} {g : FunId}
    (checked : checkGuardedGlValBytesOn P cert plan fnsRun g = true)
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world)
    (hasFns : InlineFuseProof.WorldHasFns world fnsRun) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) 0 1 := by
  unfold checkGuardedGlValBytesOn at checked
  split at checked
  · cases checked
  · next fd hfd =>
    split at checked
    · next d hargs =>
      split at checked
      · next D _ =>
        split at checked
        · next k _ _ =>
          split at checked
          · next idx f _ hfn =>
            split at checked
            · next x _ hparams =>
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
              obtain ⟨⟨⟨hmatch, hlay⟩, hret⟩, hbody⟩ := checked
              have hmem : f ∈ fnsRun := List.mem_of_find?_eq_some hfn
              have hfnb := List.find?_some hfn
              have hname : f.name = funName g := beq_iff_eq.mp hfnb
              have wfWrap : Gadgets.WorldHasFn world (qualified (funName g)) [x]
                  (qualifyExprF GLF (guardedGlValBytesBody (dataName d) (ctorNameOf idx k) x)) := by
                have hw := hasFns f hmem
                rw [hname, hparams, hbody] at hw
                simpa using hw
              exact guardedGlValBytesRelative_world hfd hmatch
                (fun _ hf a b => isAddFn_sound hf a b)
                (fun _ hf a b => isMulFn_sound hf a b)
                (byteStructLayout_of_check hlay) hargs hret agree kw wfWrap
            · cases checked
          · cases checked
        · cases checked
      · cases checked
    · cases checked

/-- `unfusedWorldExcept` specialization of `guardedU64BytesRelative_of_checkOn` matching
`CertifiedEntryLimbs`. -/
theorem guardedU64BytesRelative_unfusedWorldExcept {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Source GLF} {skip : List String} {fnsRun : List Lower.Fn}
    {g : FunId} {fuel : Nat}
    (checked : checkGuardedU64BytesOn P cert plan fnsRun g = true)
    (hbytes : NativeGlBytesProof.checkAgreement s fuel = true)
    (hkern : KernelPrimSpec.checkKernelPrimWorld s = true)
    (hlow : checkGlLowU64FieldsPrim s = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hskip : NativeGlBytesProof.byteNames.all (fun nm => !skip.contains nm) = true)
    (hnd : (fnsRun.map (·.name)).Nodup) :
    BigBoundSoundRelative P cert plan
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      g (qualified (funName g)) 0 0 :=
  guardedU64BytesRelative_of_checkOn checked
    (GlLimbPrimProof.agree_unfusedWorldExcept (fns := fnsRun) hskip
      (NativeGlBytesProof.agreement_of_check hbytes))
    (GlLimbPrimProof.kernelPrimWorld_unfusedWorldExcept (fns := fnsRun) hlib
      (KernelPrimSpec.kernelPrimWorld_of_check Gadgets.goldilocks_fieldCompatible hkern))
    (glLowU64FieldsPrim_unfusedWorldExcept (skip := skip) (fns := fnsRun)
      (worldHasFn_of_checkGlLowU64FieldsPrim hlow))
    (InlineFuseProof.overlayWorld_hasFns _ hnd)

/-- `unfusedWorldExcept` specialization of `guardedGlValBytesRelative_of_checkOn` matching
`CertifiedEntryLimbs`. -/
theorem guardedGlValBytesRelative_unfusedWorldExcept {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Source GLF} {skip : List String} {fnsRun : List Lower.Fn}
    {g : FunId} {fuel : Nat}
    (checked : checkGuardedGlValBytesOn P cert plan fnsRun g = true)
    (hbytes : NativeGlBytesProof.checkAgreement s fuel = true)
    (hkern : KernelPrimSpec.checkKernelPrimWorld s = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hskip : NativeGlBytesProof.byteNames.all (fun nm => !skip.contains nm) = true)
    (hnd : (fnsRun.map (·.name)).Nodup) :
    BigBoundSoundRelative P cert plan
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      g (qualified (funName g)) 0 1 :=
  guardedGlValBytesRelative_of_checkOn checked
    (GlLimbPrimProof.agree_unfusedWorldExcept (fns := fnsRun) hskip
      (NativeGlBytesProof.agreement_of_check hbytes))
    (GlLimbPrimProof.kernelPrimWorld_unfusedWorldExcept (fns := fnsRun) hlib
      (KernelPrimSpec.kernelPrimWorld_of_check Gadgets.goldilocks_fieldCompatible hkern))
    (InlineFuseProof.overlayWorld_hasFns _ hnd)

end Contracts

/-! ## Section 5: Concrete Matcher Controls and Axiom Locks -/

section Controls

private def sampleBytesKey : CtorKey := .src 0

private def sampleBytesCtor : Fir.CtorInfo :=
  { key := sampleBytesKey, tag := 0, nobj := 8, fieldKinds := List.replicate 8 .shared }

private def sampleU64BytesWordFun : Fun :=
  { key := .const 0 []
    params := [(0, .tobj)]
    vars := 24
    body :=
      .bind 1 (.prim (.word .w8 .ofNat) [.var 0]) <|
      .bind 2 (.prim (.word .w8 .toNat) [.var 1]) <|
      .bind 3 (.prim .natDiv [.var 0, .lit (.nat 256)]) <|
      .bind 4 (.prim (.word .w8 .ofNat) [.var 3]) <|
      .bind 5 (.prim (.word .w8 .toNat) [.var 4]) <|
      .bind 6 (.prim .natDiv [.var 3, .lit (.nat 256)]) <|
      .bind 7 (.prim (.word .w8 .ofNat) [.var 6]) <|
      .bind 8 (.prim (.word .w8 .toNat) [.var 7]) <|
      .bind 9 (.prim .natDiv [.var 6, .lit (.nat 256)]) <|
      .bind 10 (.prim (.word .w8 .ofNat) [.var 9]) <|
      .bind 11 (.prim (.word .w8 .toNat) [.var 10]) <|
      .bind 12 (.prim .natDiv [.var 9, .lit (.nat 256)]) <|
      .bind 13 (.prim (.word .w8 .ofNat) [.var 12]) <|
      .bind 14 (.prim (.word .w8 .toNat) [.var 13]) <|
      .bind 15 (.prim .natDiv [.var 12, .lit (.nat 256)]) <|
      .bind 16 (.prim (.word .w8 .ofNat) [.var 15]) <|
      .bind 17 (.prim (.word .w8 .toNat) [.var 16]) <|
      .bind 18 (.prim .natDiv [.var 15, .lit (.nat 256)]) <|
      .bind 19 (.prim (.word .w8 .ofNat) [.var 18]) <|
      .bind 20 (.prim (.word .w8 .toNat) [.var 19]) <|
      .bind 21 (.prim .natDiv [.var 18, .lit (.nat 256)]) <|
      .bind 22 (.prim (.word .w8 .ofNat) [.var 21]) <|
      .bind 23 (.ctor sampleBytesCtor
        [.var 2, .var 5, .var 8, .var 11, .var 14, .var 17, .var 20, .var 22]) <|
      .ret (.var 23) }

private def sampleU64BytesModFun : Fun :=
  { key := .const 1 []
    params := [(0, .tobj)]
    vars := 17
    body :=
      .bind 1 (.prim .natMod [.var 0, .lit (.nat 256)]) <|
      .bind 2 (.prim .natDiv [.var 0, .lit (.nat 256)]) <|
      .bind 3 (.prim .natMod [.var 2, .lit (.nat 256)]) <|
      .bind 4 (.prim .natDiv [.var 2, .lit (.nat 256)]) <|
      .bind 5 (.prim .natMod [.var 4, .lit (.nat 256)]) <|
      .bind 6 (.prim .natDiv [.var 4, .lit (.nat 256)]) <|
      .bind 7 (.prim .natMod [.var 6, .lit (.nat 256)]) <|
      .bind 8 (.prim .natDiv [.var 6, .lit (.nat 256)]) <|
      .bind 9 (.prim .natMod [.var 8, .lit (.nat 256)]) <|
      .bind 10 (.prim .natDiv [.var 8, .lit (.nat 256)]) <|
      .bind 11 (.prim .natMod [.var 10, .lit (.nat 256)]) <|
      .bind 12 (.prim .natDiv [.var 10, .lit (.nat 256)]) <|
      .bind 13 (.prim .natMod [.var 12, .lit (.nat 256)]) <|
      .bind 14 (.prim .natDiv [.var 12, .lit (.nat 256)]) <|
      .bind 15 (.prim .natMod [.var 14, .lit (.nat 256)]) <|
      .bind 16 (.ctor sampleBytesCtor
        [.var 1, .var 3, .var 5, .var 7, .var 9, .var 11, .var 13, .var 15]) <|
      .ret (.var 16) }

private def sampleGlValBytesFun : Fun :=
  { key := .const 2 []
    params := [(0, .tobj)]
    vars := 24
    body :=
      .bind 1 (.proj 0 sampleBytesKey 0) <|
      .bind 2 (.proj 0 sampleBytesKey 1) <|
      .bind 3 (.proj 0 sampleBytesKey 2) <|
      .bind 4 (.proj 0 sampleBytesKey 3) <|
      .bind 5 (.proj 0 sampleBytesKey 4) <|
      .bind 6 (.proj 0 sampleBytesKey 5) <|
      .bind 7 (.proj 0 sampleBytesKey 6) <|
      .bind 8 (.proj 0 sampleBytesKey 7) <|
      .bind 9 (.prim .natMul [.lit (.nat 256), .var 2]) <|
      .bind 10 (.prim .natAdd [.var 1, .var 9]) <|
      .bind 11 (.prim .natMul [.var 3, .lit (.nat 65536)]) <|
      .bind 12 (.prim .natAdd [.var 10, .var 11]) <|
      .bind 13 (.prim .natMul [.lit (.nat 16777216), .var 4]) <|
      .bind 14 (.prim .natAdd [.var 12, .var 13]) <|
      .bind 15 (.prim .natMul [.lit (.nat 256), .var 6]) <|
      .bind 16 (.prim .natAdd [.var 5, .var 15]) <|
      .bind 17 (.prim .natMul [.lit (.nat 65536), .var 7]) <|
      .bind 18 (.prim .natAdd [.var 16, .var 17]) <|
      .bind 19 (.prim .natMul [.var 8, .lit (.nat 16777216)]) <|
      .bind 20 (.prim .natAdd [.var 18, .var 19]) <|
      .bind 21 (.call 1 [.var 20, .lit (.nat 4294967296)]) <|
      .tcall 0 [.var 14, .var 21] }

#guard matchesU64BytesOfNat sampleBytesKey sampleU64BytesWordFun == true
#guard matchesU64BytesOfNat sampleBytesKey sampleU64BytesModFun == true
#guard matchesU64BytesOfNat sampleBytesKey sampleGlValBytesFun == false
#guard matchesGlValBytes (· == 0) (· == 1) sampleBytesKey sampleGlValBytesFun == true
#guard matchesGlValBytes (· == 1) (· == 0) sampleBytesKey sampleGlValBytesFun == false

/-- info: 'IxCC.AiurBackend.BigNatU64BytesProof.matchesU64BytesOfNat_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms matchesU64BytesOfNat_sound

/-- info: 'IxCC.AiurBackend.BigNatU64BytesProof.matchesGlValBytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms matchesGlValBytes_sound

/-- info: 'IxCC.AiurBackend.BigNatU64BytesProof.guarded_u64Bytes_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guarded_u64Bytes_world

/-- info: 'IxCC.AiurBackend.BigNatU64BytesProof.guarded_glValBytes_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guarded_glValBytes_world

/-- info: 'IxCC.AiurBackend.BigNatU64BytesProof.guardedU64BytesRelative_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedU64BytesRelative_world

/-- info: 'IxCC.AiurBackend.BigNatU64BytesProof.guardedGlValBytesRelative_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedGlValBytesRelative_world

/-- info: 'IxCC.AiurBackend.BigNatU64BytesProof.guardedU64BytesRelative_of_checkOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedU64BytesRelative_of_checkOn

/-- info: 'IxCC.AiurBackend.BigNatU64BytesProof.guardedGlValBytesRelative_of_checkOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedGlValBytesRelative_of_checkOn

/-- info: 'IxCC.AiurBackend.BigNatU64BytesProof.guardedU64BytesRelative_unfusedWorldExcept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedU64BytesRelative_unfusedWorldExcept

/-- info: 'IxCC.AiurBackend.BigNatU64BytesProof.guardedGlValBytesRelative_unfusedWorldExcept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedGlValBytesRelative_unfusedWorldExcept

end Controls

end IxCC.AiurBackend.BigNatU64BytesProof
