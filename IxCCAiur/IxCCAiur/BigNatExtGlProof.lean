import IxCCAiur.GlLimbPrimProof

/-! # Guarded cubic Goldilocks extension (`ExtGl`) arithmetic proofs

Certifies the guarded Goldilocks cubic-extension fast paths (`guardedExtAddBody`,
`guardedExtSubBody`, `guardedExtMulBody`) over unboxed 3-limb structs (`ExtLimbLayout`):

1. **Symbolic FIR matchers & soundness** (`matchesExtAdd`, `matchesExtSub`, `matchesExtMul`):
   Parameterized by decidable base-field callee predicates (`isAdd`, `isSub`, `isMul`) and
   a constructor key `cExt : Key.CtorKey`. A bilinear symbolic evaluator (`BiPoly`) tracks
   raw and canonical `GLF` expressions through straight-line projections, single-constructor
   `case` splits, aliases, base-field calls, and `ExtGl` construction, proving exact 2-step
   FIR evaluation (`Fir.run P 2 fid [va, vb] = .ok v`).
2. **Operational contracts** (`guarded_extAdd_world`, `guarded_extSub_world`,
   `guarded_extMul_world`): Reuses `GlLimbPrimProof.toField_world` and `fastEncodeVar_world`
   to prove canonical 3-limb results for arbitrary incoming limb magnitudes in any `World GLF`.
3. **Relative FIR clock bounds & decidable checkers**: Packages `checkGuardedExt{Add,Sub,Mul}On`
   (for `unfusedWorldExcept` / `fnsRun`) and `checkGuardedExt{Add,Sub,Mul}` (for `Source GLF`
   via `World.checkFunction`), producing `BigBoundSoundRelative ... 0 1`.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatExtGlProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Transfer
open CompressionIntrinsicsProof (GLF)
open Lower (qualified funName qualifyExprF ctorNameOf)
open TypedRep (dataName dataQName)
open GoldilocksLimbMul
open GlLimbPrimProof (GlToFieldWorld toField_world fastEncodeVar_world
  ExtLimbLayout checkExtLimbLayout extLimbLayout_of_check)
open KernelPrimSpec (RepLimbs RepLimbsC KernelPrimWorld KernelPrimContracts)
open NativeGlBytesProof (byteNames)
open BigNatLower (BigNatPlan)
open BigNatWholeProof (BTVR BTVRs paramBigReps retBigRep bigFast)
open BigNatChainBridge (BigChipSpec BigBoundSoundRelative)

/-! ## Section 1: Bilinear Symbolic FIR Evaluator & Matchers -/

/-- Exact bilinear polynomial in `(a0, a1, a2)` and `(b0, b1, b2)` over `ℤ`. -/
structure BiPoly where
  a0 : Int := 0
  a1 : Int := 0
  a2 : Int := 0
  b0 : Int := 0
  b1 : Int := 0
  b2 : Int := 0
  ab00 : Int := 0
  ab01 : Int := 0
  ab02 : Int := 0
  ab10 : Int := 0
  ab11 : Int := 0
  ab12 : Int := 0
  ab20 : Int := 0
  ab21 : Int := 0
  ab22 : Int := 0
  deriving DecidableEq, Repr

namespace BiPoly

def eval (p : BiPoly) (a0 a1 a2 b0 b1 b2 : GLF) : GLF :=
  (p.a0 : GLF) * a0 + (p.a1 : GLF) * a1 + (p.a2 : GLF) * a2 +
  (p.b0 : GLF) * b0 + (p.b1 : GLF) * b1 + (p.b2 : GLF) * b2 +
  (p.ab00 : GLF) * a0 * b0 + (p.ab01 : GLF) * a0 * b1 + (p.ab02 : GLF) * a0 * b2 +
  (p.ab10 : GLF) * a1 * b0 + (p.ab11 : GLF) * a1 * b1 + (p.ab12 : GLF) * a1 * b2 +
  (p.ab20 : GLF) * a2 * b0 + (p.ab21 : GLF) * a2 * b1 + (p.ab22 : GLF) * a2 * b2

def varA0 : BiPoly := { a0 := 1 }
def varA1 : BiPoly := { a1 := 1 }
def varA2 : BiPoly := { a2 := 1 }
def varB0 : BiPoly := { b0 := 1 }
def varB1 : BiPoly := { b1 := 1 }
def varB2 : BiPoly := { b2 := 1 }

def add (p q : BiPoly) : BiPoly :=
  { a0 := p.a0 + q.a0, a1 := p.a1 + q.a1, a2 := p.a2 + q.a2,
    b0 := p.b0 + q.b0, b1 := p.b1 + q.b1, b2 := p.b2 + q.b2,
    ab00 := p.ab00 + q.ab00, ab01 := p.ab01 + q.ab01, ab02 := p.ab02 + q.ab02,
    ab10 := p.ab10 + q.ab10, ab11 := p.ab11 + q.ab11, ab12 := p.ab12 + q.ab12,
    ab20 := p.ab20 + q.ab20, ab21 := p.ab21 + q.ab21, ab22 := p.ab22 + q.ab22 }

def sub (p q : BiPoly) : BiPoly :=
  { a0 := p.a0 - q.a0, a1 := p.a1 - q.a1, a2 := p.a2 - q.a2,
    b0 := p.b0 - q.b0, b1 := p.b1 - q.b1, b2 := p.b2 - q.b2,
    ab00 := p.ab00 - q.ab00, ab01 := p.ab01 - q.ab01, ab02 := p.ab02 - q.ab02,
    ab10 := p.ab10 - q.ab10, ab11 := p.ab11 - q.ab11, ab12 := p.ab12 - q.ab12,
    ab20 := p.ab20 - q.ab20, ab21 := p.ab21 - q.ab21, ab22 := p.ab22 - q.ab22 }

def isPureA (p : BiPoly) : Bool :=
  p.b0 == 0 && p.b1 == 0 && p.b2 == 0 &&
  p.ab00 == 0 && p.ab01 == 0 && p.ab02 == 0 &&
  p.ab10 == 0 && p.ab11 == 0 && p.ab12 == 0 &&
  p.ab20 == 0 && p.ab21 == 0 && p.ab22 == 0

def isPureB (p : BiPoly) : Bool :=
  p.a0 == 0 && p.a1 == 0 && p.a2 == 0 &&
  p.ab00 == 0 && p.ab01 == 0 && p.ab02 == 0 &&
  p.ab10 == 0 && p.ab11 == 0 && p.ab12 == 0 &&
  p.ab20 == 0 && p.ab21 == 0 && p.ab22 == 0

def mulAB (p q : BiPoly) : BiPoly :=
  { ab00 := p.a0 * q.b0, ab01 := p.a0 * q.b1, ab02 := p.a0 * q.b2,
    ab10 := p.a1 * q.b0, ab11 := p.a1 * q.b1, ab12 := p.a1 * q.b2,
    ab20 := p.a2 * q.b0, ab21 := p.a2 * q.b1, ab22 := p.a2 * q.b2 }

def mul? (p q : BiPoly) : Option BiPoly :=
  if p.isPureA && q.isPureB then some (mulAB p q)
  else if p.isPureB && q.isPureA then some (mulAB q p)
  else none

theorem eval_add (p q : BiPoly) (a0 a1 a2 b0 b1 b2 : GLF) :
    (p.add q).eval a0 a1 a2 b0 b1 b2 = p.eval a0 a1 a2 b0 b1 b2 + q.eval a0 a1 a2 b0 b1 b2 := by
  simp only [add, eval, Int.cast_add]
  ring

theorem eval_sub (p q : BiPoly) (a0 a1 a2 b0 b1 b2 : GLF) :
    (p.sub q).eval a0 a1 a2 b0 b1 b2 = p.eval a0 a1 a2 b0 b1 b2 - q.eval a0 a1 a2 b0 b1 b2 := by
  simp only [sub, eval, Int.cast_sub]
  ring

private theorem eval_mulAB {p q : BiPoly} (hp : p.isPureA = true) (hq : q.isPureB = true)
    (a0 a1 a2 b0 b1 b2 : GLF) :
    (mulAB p q).eval a0 a1 a2 b0 b1 b2 = p.eval a0 a1 a2 b0 b1 b2 * q.eval a0 a1 a2 b0 b1 b2 := by
  simp only [isPureA, Bool.and_eq_true, beq_iff_eq] at hp
  simp only [isPureB, Bool.and_eq_true, beq_iff_eq] at hq
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, h00⟩, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩ := hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, q00⟩, q01⟩, q02⟩, q10⟩, q11⟩, q12⟩, q20⟩, q21⟩, q22⟩ := hq
  simp only [mulAB, eval, hb0, hb1, hb2, h00, h01, h02, h10, h11, h12, h20, h21, h22,
    ha0, ha1, ha2, q00, q01, q02, q10, q11, q12, q20, q21, q22, Int.cast_zero, Int.cast_mul]
  ring

theorem eval_mul? {p q r : BiPoly} (h : p.mul? q = some r) (a0 a1 a2 b0 b1 b2 : GLF) :
    r.eval a0 a1 a2 b0 b1 b2 = p.eval a0 a1 a2 b0 b1 b2 * q.eval a0 a1 a2 b0 b1 b2 := by
  unfold mul? at h
  split at h
  · next hab =>
    simp only [Bool.and_eq_true] at hab
    cases h
    exact eval_mulAB hab.1 hab.2 a0 a1 a2 b0 b1 b2
  · split at h
    · next hba =>
      simp only [Bool.and_eq_true] at hba
      cases h
      rw [eval_mulAB hba.2 hba.1 a0 a1 a2 b0 b1 b2, mul_comm]
    · cases h

def extAddTargets : BiPoly × BiPoly × BiPoly :=
  ({ a0 := 1, b0 := 1 }, { a1 := 1, b1 := 1 }, { a2 := 1, b2 := 1 })

def extSubTargets : BiPoly × BiPoly × BiPoly :=
  ({ a0 := 1, b0 := -1 }, { a1 := 1, b1 := -1 }, { a2 := 1, b2 := -1 })

def extMulTargets : BiPoly × BiPoly × BiPoly :=
  ({ ab00 := 1, ab12 := 1, ab21 := 1 },
   { ab01 := 1, ab10 := 1, ab12 := 1, ab21 := 1, ab22 := 1 },
   { ab02 := 1, ab20 := 1, ab11 := 1, ab22 := 1 })

end BiPoly

/-- Cubic extension product coordinates in `GLF[X] / (X^3 - X - 1)`. -/
def extMulC0 (a0 a1 a2 b0 b1 b2 : GLF) : GLF :=
  a0 * b0 + a1 * b2 + a2 * b1

def extMulC1 (a0 a1 a2 b0 b1 b2 : GLF) : GLF :=
  a0 * b1 + a1 * b0 + a1 * b2 + a2 * b1 + a2 * b2

def extMulC2 (a0 a1 a2 b0 b1 b2 : GLF) : GLF :=
  a0 * b2 + a2 * b0 + a1 * b1 + a2 * b2

/-- Karatsuba expressions match the expanded cubic extension product coordinates in `GLF`. -/
theorem karatsuba_eq_extMul (a0 a1 a2 b0 b1 b2 : GLF) :
    let v0 := a0 * b0
    let v1 := a1 * b1
    let v2 := a2 * b2
    let m01 := (a0 + a1) * (b0 + b1) - v0 - v1
    let m02 := (a0 + a2) * (b0 + b2) - v0 - v2
    let m12 := (a1 + a2) * (b1 + b2) - v1 - v2
    v0 + m12 = extMulC0 a0 a1 a2 b0 b1 b2 ∧
    m01 + m12 + v2 = extMulC1 a0 a1 a2 b0 b1 b2 ∧
    m02 + v1 + v2 = extMulC2 a0 a1 a2 b0 b1 b2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [extMulC0, extMulC1, extMulC2] <;> ring

private inductive SymVal where
  | extA
  | extB
  | raw (p : BiPoly)
  | canon (p : BiPoly)
  | mkExt (c : Fir.CtorInfo) (p0 p1 p2 : BiPoly)
  deriving DecidableEq

private def SymVal.asPoly? : SymVal → Option BiPoly
  | .raw p => some p
  | .canon p => some p
  | _ => none

private def readSymArg (env : List (Fir.Var × SymVal)) : Fir.Arg → Option SymVal
  | .var v => (env.find? (·.1 == v)).map Prod.snd
  | _ => none

private def pickAlt (key : Key.CtorKey) : List Fir.Alt → Option Fir.Code → Option Fir.Code
  | [], d => d
  | .mk key' body :: rest, d => if key' = key then some body else pickAlt key rest d

private theorem pickAlt_size_lt {key : Key.CtorKey} :
    ∀ {alts : List Fir.Alt} {d : Option Fir.Code} {body : Fir.Code},
      pickAlt key alts d = some body →
      body.size ≤ Fir.Code.altsSize alts + Fir.Code.optSize d
  | [], none, _, h => by simp [pickAlt] at h
  | [], some c, body, h => by
    simp only [pickAlt, Option.some.injEq] at h
    subst h
    simp [Fir.Code.altsSize, Fir.Code.optSize]
  | .mk key' b :: rest, d, body, h => by
    simp only [pickAlt] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp only [Fir.Code.altsSize]
      omega
    · have ih := pickAlt_size_lt h
      simp only [Fir.Code.altsSize]
      omega

private def symEvalCode (isAdd isSub isMul : Fir.FunId → Bool) (cExt : Key.CtorKey)
    (env : List (Fir.Var × SymVal)) (code : Fir.Code) :
    Option (Fir.CtorInfo × BiPoly × BiPoly × BiPoly) :=
  match code with
  | .bind x (.arg a) k =>
    match readSymArg env a with
    | some sv => symEvalCode isAdd isSub isMul cExt ((x, sv) :: env) k
    | none => none
  | .bind x (.proj y key i) k =>
    if key == cExt then
      match (env.find? (·.1 == y)).map Prod.snd with
      | some .extA =>
        let sv? : Option SymVal := match i with
          | 0 => some (.raw BiPoly.varA0)
          | 1 => some (.raw BiPoly.varA1)
          | 2 => some (.raw BiPoly.varA2)
          | _ => none
        match sv? with
        | some sv => symEvalCode isAdd isSub isMul cExt ((x, sv) :: env) k
        | none => none
      | some .extB =>
        let sv? : Option SymVal := match i with
          | 0 => some (.raw BiPoly.varB0)
          | 1 => some (.raw BiPoly.varB1)
          | 2 => some (.raw BiPoly.varB2)
          | _ => none
        match sv? with
        | some sv => symEvalCode isAdd isSub isMul cExt ((x, sv) :: env) k
        | none => none
      | some (.mkExt _ p0 p1 p2) =>
        let sv? : Option SymVal := match i with
          | 0 => some (.canon p0)
          | 1 => some (.canon p1)
          | 2 => some (.canon p2)
          | _ => none
        match sv? with
        | some sv => symEvalCode isAdd isSub isMul cExt ((x, sv) :: env) k
        | none => none
      | _ => none
    else none
  | .bind x (.call f [a, b]) k =>
    match readSymArg env a >>= SymVal.asPoly?, readSymArg env b >>= SymVal.asPoly? with
    | some p, some q =>
      if isAdd f then
        symEvalCode isAdd isSub isMul cExt ((x, .canon (p.add q)) :: env) k
      else if isSub f then
        symEvalCode isAdd isSub isMul cExt ((x, .canon (p.sub q)) :: env) k
      else if isMul f then
        match p.mul? q with
        | some r => symEvalCode isAdd isSub isMul cExt ((x, .canon r) :: env) k
        | none => none
      else none
    | _, _ => none
  | .bind x (.ctor c [a0, a1, a2]) k =>
    if c.key == cExt && c.arity == 3 then
      match readSymArg env a0, readSymArg env a1, readSymArg env a2 with
      | some (.canon p0), some (.canon p1), some (.canon p2) =>
        symEvalCode isAdd isSub isMul cExt ((x, .mkExt c p0 p1 p2) :: env) k
      | _, _, _ => none
    else none
  | .case y alts d =>
    match (env.find? (·.1 == y)).map Prod.snd with
    | some .extA | some .extB | some (.mkExt _ _ _ _) =>
      match _hpick : pickAlt cExt alts d with
      | some body => symEvalCode isAdd isSub isMul cExt env body
      | none => none
    | _ => none
  | .ret a =>
    match readSymArg env a with
    | some (.mkExt c p0 p1 p2) => some (c, p0, p1, p2)
    | _ => none
  | _ => none
termination_by code.size
decreasing_by
  all_goals first
    | (simp only [Fir.Code.size]; omega)
    | (have hlt := pickAlt_size_lt _hpick; simp only [Fir.Code.size]; omega)

private def symEvalExtFun (isAdd isSub isMul : Fir.FunId → Bool) (cExt : Key.CtorKey)
    (fd : Fir.Fun) : Option (Fir.CtorInfo × BiPoly × BiPoly × BiPoly) :=
  match fd.params with
  | [(a, _), (b, _)] =>
    if a != b then symEvalCode isAdd isSub isMul cExt [(a, .extA), (b, .extB)] fd.body
    else none
  | _ => none

/-- Decidable FIR matcher for `StarkWire.extAdd`. -/
def matchesExtAdd (isAdd : Fir.FunId → Bool) (cExt : Key.CtorKey) (fd : Fir.Fun) : Bool :=
  match symEvalExtFun isAdd (fun _ => false) (fun _ => false) cExt fd with
  | some (_, p0, p1, p2) => decide ((p0, p1, p2) = BiPoly.extAddTargets)
  | none => false

/-- Decidable FIR matcher for `StarkWire.extSub`. -/
def matchesExtSub (isSub : Fir.FunId → Bool) (cExt : Key.CtorKey) (fd : Fir.Fun) : Bool :=
  match symEvalExtFun (fun _ => false) isSub (fun _ => false) cExt fd with
  | some (_, p0, p1, p2) => decide ((p0, p1, p2) = BiPoly.extSubTargets)
  | none => false

/-- Decidable FIR matcher for `StarkWire.extMul` (Karatsuba or any bilinear equivalent). -/
def matchesExtMul (isAdd isSub isMul : Fir.FunId → Bool) (cExt : Key.CtorKey)
    (fd : Fir.Fun) : Bool :=
  match symEvalExtFun isAdd isSub isMul cExt fd with
  | some (_, p0, p1, p2) => decide ((p0, p1, p2) = BiPoly.extMulTargets)
  | none => false

/-! ### Soundness of the symbolic FIR evaluator -/

private def SymDen (cExt : Key.CtorKey) (ca cb : Fir.CtorInfo)
    (a0 a1 a2 b0 b1 b2 : Nat) : SymVal → Fir.Val → Prop
  | .extA, v => v = .ctor ca [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)]
  | .extB, v => v = .ctor cb [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2)]
  | .raw p, v => ∃ n : Nat, v = .lit (.nat n) ∧
      (n : GLF) = p.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)
  | .canon p, v =>
      v = .lit (.nat (p.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val)
  | .mkExt c p0 p1 p2, v =>
      c.key = cExt ∧ c.arity = 3 ∧
      v = .ctor c [
        .lit (.nat (p0.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val),
        .lit (.nat (p1.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val),
        .lit (.nat (p2.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val)]

private def SymEnvOk (cExt : Key.CtorKey) (ca cb : Fir.CtorInfo)
    (a0 a1 a2 b0 b1 b2 : Nat) (senv : List (Fir.Var × SymVal)) (ρ : Fir.Env) : Prop :=
  ∀ x sv, (senv.find? (·.1 == x)).map Prod.snd = some sv →
    ∃ v, ρ.get? x = some v ∧ SymDen cExt ca cb a0 a1 a2 b0 b1 b2 sv v

private theorem SymEnvOk.extend {cExt : Key.CtorKey} {ca cb : Fir.CtorInfo}
    {a0 a1 a2 b0 b1 b2 : Nat} {senv : List (Fir.Var × SymVal)} {ρ : Fir.Env}
    (ok : SymEnvOk cExt ca cb a0 a1 a2 b0 b1 b2 senv ρ)
    (x : Fir.Var) {sv : SymVal} {v : Fir.Val}
    (hden : SymDen cExt ca cb a0 a1 a2 b0 b1 b2 sv v) :
    SymEnvOk cExt ca cb a0 a1 a2 b0 b1 b2 ((x, sv) :: senv) (ρ.insert x v) := by
  intro y sv' hlook
  by_cases hxy : y = x
  · subst y
    have hEq : sv = sv' := by simpa using hlook
    subst hEq
    exact ⟨v, Src.NatMap.get?_insert_self _ _ _, hden⟩
  · have hrest : (senv.find? (·.1 == y)).map Prod.snd = some sv' := by
      simpa [Ne.symm hxy] using hlook
    obtain ⟨w, hw, hdw⟩ := ok y sv' hrest
    exact ⟨w, (Src.NatMap.get?_insert_ne _ _ hxy).trans hw, hdw⟩

private theorem readSymArg_sound {cExt : Key.CtorKey} {ca cb : Fir.CtorInfo}
    {a0 a1 a2 b0 b1 b2 : Nat} {senv : List (Fir.Var × SymVal)} {ρ : Fir.Env}
    (ok : SymEnvOk cExt ca cb a0 a1 a2 b0 b1 b2 senv ρ)
    {arg : Fir.Arg} {sv : SymVal} (h : readSymArg senv arg = some sv) :
    ∃ v, arg.eval ρ = some v ∧ SymDen cExt ca cb a0 a1 a2 b0 b1 b2 sv v := by
  cases arg with
  | var x => exact ok x sv h
  | lit _ | erased => cases h

private theorem symVal_asPoly_sound {cExt : Key.CtorKey} {ca cb : Fir.CtorInfo}
    {a0 a1 a2 b0 b1 b2 : Nat} {sv : SymVal} {p : BiPoly} {v : Fir.Val}
    (hp : sv.asPoly? = some p)
    (hden : SymDen cExt ca cb a0 a1 a2 b0 b1 b2 sv v) :
    ∃ n : Nat, v = .lit (.nat n) ∧
      (n : GLF) = p.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF) := by
  cases sv with
  | raw q =>
    simp only [SymVal.asPoly?, Option.some.injEq] at hp
    subst hp
    exact hden
  | canon q =>
    simp only [SymVal.asPoly?, Option.some.injEq] at hp
    subst hp
    exact ⟨_, hden, ZMod.natCast_zmod_val _⟩
  | extA | extB | mkExt _ _ _ _ => cases hp

private theorem evalAlts_eq_of_pickAlt {P : Fir.Program} {k : Nat} {ρ : Fir.Env}
    {J : List Fir.JEntry} {key : Key.CtorKey} :
    ∀ {alts : List Fir.Alt} {d : Option Fir.Code} {body : Fir.Code},
      pickAlt key alts d = some body →
      Fir.evalAlts P k ρ J key alts d = Fir.eval P k ρ J body
  | [], none, _, h => by simp [pickAlt] at h
  | [], some c, body, h => by
    simp only [pickAlt, Option.some.injEq] at h
    subst h
    rw [Fir.evalAlts]
  | .mk key' b :: rest, d, body, h => by
    simp only [pickAlt] at h
    rw [Fir.evalAlts]
    split at h
    · next heq =>
      simp only [Option.some.injEq] at h
      subst h
      simp [heq]
    · next hne =>
      simp only [hne, ↓reduceIte]
      exact evalAlts_eq_of_pickAlt h

private theorem symEvalCode_sound {P : Fir.Program}
    {isAdd isSub isMul : Fir.FunId → Bool} {cExt : Key.CtorKey}
    (hAdd : ∀ fid a b, isAdd fid = true →
      Fir.run P 1 fid [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) + (b : GLF)).val))))
    (hSub : ∀ fid a b, isSub fid = true →
      Fir.run P 1 fid [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) - (b : GLF)).val))))
    (hMul : ∀ fid a b, isMul fid = true →
      Fir.run P 1 fid [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) * (b : GLF)).val))))
    {ca cb : Fir.CtorInfo} (hca : ca.key = cExt) (hcb : cb.key = cExt)
    (a0 a1 a2 b0 b1 b2 : Nat)
    (senv : List (Fir.Var × SymVal)) (ρ : Fir.Env)
    (ok : SymEnvOk cExt ca cb a0 a1 a2 b0 b1 b2 senv ρ)
    (code : Fir.Code) {cOut : Fir.CtorInfo} {p0 p1 p2 : BiPoly}
    (hres : symEvalCode isAdd isSub isMul cExt senv code = some (cOut, p0, p1, p2)) :
    cOut.key = cExt ∧ cOut.arity = 3 ∧
    Fir.eval P 1 ρ [] code =
      .ok (.ctor cOut [
        .lit (.nat (p0.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val),
        .lit (.nat (p1.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val),
        .lit (.nat (p2.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val)]) := by
  match code with
  | .bind x (.arg a) k =>
    unfold symEvalCode at hres
    cases ha : readSymArg senv a with
    | none => simp [ha] at hres
    | some sv =>
      simp only [ha] at hres
      obtain ⟨v, hv, hden⟩ := readSymArg_sound ok ha
      have ih := symEvalCode_sound hAdd hSub hMul hca hcb a0 a1 a2 b0 b1 b2
        ((x, sv) :: senv) (ρ.insert x v) (ok.extend x hden) k hres
      simpa only [Fir.eval, Fir.evalRhs, hv, Sem.Result.ofOption] using ih
  | .bind x (.proj y key i) k =>
    unfold symEvalCode at hres
    by_cases hkey : key = cExt
    · subst key
      simp only [beq_self_eq_true, ↓reduceIte] at hres
      cases hy : (senv.find? (·.1 == y)).map Prod.snd with
      | none => simp [hy] at hres
      | some svy =>
        simp only [hy] at hres
        obtain ⟨vy, hvy, hdeny⟩ := ok y svy hy
        cases svy with
        | extA =>
          have hvy' : vy = .ctor ca [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)] := hdeny
          match i with
          | 0 =>
            have hden : SymDen cExt ca cb a0 a1 a2 b0 b1 b2 (.raw BiPoly.varA0) (.lit (.nat a0)) :=
              ⟨a0, rfl, by simp [BiPoly.varA0, BiPoly.eval]⟩
            have ih := symEvalCode_sound hAdd hSub hMul hca hcb a0 a1 a2 b0 b1 b2
              _ _ (ok.extend x hden) k hres
            simpa only [Fir.eval, Fir.evalRhs, hvy, hvy', Fir.Val.asCtor, hca, ↓reduceIte,
              List.getElem?_cons_zero, Sem.Result.ofOption] using ih
          | 1 =>
            have hden : SymDen cExt ca cb a0 a1 a2 b0 b1 b2 (.raw BiPoly.varA1) (.lit (.nat a1)) :=
              ⟨a1, rfl, by simp [BiPoly.varA1, BiPoly.eval]⟩
            have ih := symEvalCode_sound hAdd hSub hMul hca hcb a0 a1 a2 b0 b1 b2
              _ _ (ok.extend x hden) k hres
            simpa only [Fir.eval, Fir.evalRhs, hvy, hvy', Fir.Val.asCtor, hca, ↓reduceIte,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Sem.Result.ofOption] using ih
          | 2 =>
            have hden : SymDen cExt ca cb a0 a1 a2 b0 b1 b2 (.raw BiPoly.varA2) (.lit (.nat a2)) :=
              ⟨a2, rfl, by simp [BiPoly.varA2, BiPoly.eval]⟩
            have ih := symEvalCode_sound hAdd hSub hMul hca hcb a0 a1 a2 b0 b1 b2
              _ _ (ok.extend x hden) k hres
            simpa only [Fir.eval, Fir.evalRhs, hvy, hvy', Fir.Val.asCtor, hca, ↓reduceIte,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Sem.Result.ofOption] using ih
          | _ + 3 => cases hres
        | extB =>
          have hvy' : vy = .ctor cb [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2)] := hdeny
          match i with
          | 0 =>
            have hden : SymDen cExt ca cb a0 a1 a2 b0 b1 b2 (.raw BiPoly.varB0) (.lit (.nat b0)) :=
              ⟨b0, rfl, by simp [BiPoly.varB0, BiPoly.eval]⟩
            have ih := symEvalCode_sound hAdd hSub hMul hca hcb a0 a1 a2 b0 b1 b2
              _ _ (ok.extend x hden) k hres
            simpa only [Fir.eval, Fir.evalRhs, hvy, hvy', Fir.Val.asCtor, hcb, ↓reduceIte,
              List.getElem?_cons_zero, Sem.Result.ofOption] using ih
          | 1 =>
            have hden : SymDen cExt ca cb a0 a1 a2 b0 b1 b2 (.raw BiPoly.varB1) (.lit (.nat b1)) :=
              ⟨b1, rfl, by simp [BiPoly.varB1, BiPoly.eval]⟩
            have ih := symEvalCode_sound hAdd hSub hMul hca hcb a0 a1 a2 b0 b1 b2
              _ _ (ok.extend x hden) k hres
            simpa only [Fir.eval, Fir.evalRhs, hvy, hvy', Fir.Val.asCtor, hcb, ↓reduceIte,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Sem.Result.ofOption] using ih
          | 2 =>
            have hden : SymDen cExt ca cb a0 a1 a2 b0 b1 b2 (.raw BiPoly.varB2) (.lit (.nat b2)) :=
              ⟨b2, rfl, by simp [BiPoly.varB2, BiPoly.eval]⟩
            have ih := symEvalCode_sound hAdd hSub hMul hca hcb a0 a1 a2 b0 b1 b2
              _ _ (ok.extend x hden) k hres
            simpa only [Fir.eval, Fir.evalRhs, hvy, hvy', Fir.Val.asCtor, hcb, ↓reduceIte,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Sem.Result.ofOption] using ih
          | _ + 3 => cases hres
        | mkExt cm q0 q1 q2 =>
          obtain ⟨hcm, _, hvy'⟩ := hdeny
          match i with
          | 0 =>
            have hden : SymDen cExt ca cb a0 a1 a2 b0 b1 b2 (.canon q0)
                (.lit (.nat (q0.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val)) := rfl
            have ih := symEvalCode_sound hAdd hSub hMul hca hcb a0 a1 a2 b0 b1 b2
              _ _ (ok.extend x hden) k hres
            simpa only [Fir.eval, Fir.evalRhs, hvy, hvy', Fir.Val.asCtor, hcm, ↓reduceIte,
              List.getElem?_cons_zero, Sem.Result.ofOption] using ih
          | 1 =>
            have hden : SymDen cExt ca cb a0 a1 a2 b0 b1 b2 (.canon q1)
                (.lit (.nat (q1.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val)) := rfl
            have ih := symEvalCode_sound hAdd hSub hMul hca hcb a0 a1 a2 b0 b1 b2
              _ _ (ok.extend x hden) k hres
            simpa only [Fir.eval, Fir.evalRhs, hvy, hvy', Fir.Val.asCtor, hcm, ↓reduceIte,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Sem.Result.ofOption] using ih
          | 2 =>
            have hden : SymDen cExt ca cb a0 a1 a2 b0 b1 b2 (.canon q2)
                (.lit (.nat (q2.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val)) := rfl
            have ih := symEvalCode_sound hAdd hSub hMul hca hcb a0 a1 a2 b0 b1 b2
              _ _ (ok.extend x hden) k hres
            simpa only [Fir.eval, Fir.evalRhs, hvy, hvy', Fir.Val.asCtor, hcm, ↓reduceIte,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Sem.Result.ofOption] using ih
          | _ + 3 => cases hres
        | raw _ | canon _ => cases hres
    · have hkf : (key == cExt) = false := beq_false_of_ne hkey
      simp [hkf] at hres
  | .bind x (.call f [a, b]) k =>
    unfold symEvalCode at hres
    cases ha : readSymArg senv a with
    | none => simp [ha] at hres
    | some sva =>
      cases hb : readSymArg senv b with
      | none => simp [ha, hb] at hres
      | some svb =>
        cases hpa : sva.asPoly? with
        | none => simp [ha, hb, hpa] at hres
        | some pa =>
          cases hpb : svb.asPoly? with
          | none => simp [ha, hb, hpa, hpb] at hres
          | some pb =>
            simp only [ha, hb, Bind.bind, Option.bind, hpa, hpb] at hres
            obtain ⟨va, hva, hdena⟩ := readSymArg_sound ok ha
            obtain ⟨vb, hvb, hdenb⟩ := readSymArg_sound ok hb
            obtain ⟨na, rfl, hna⟩ := symVal_asPoly_sound hpa hdena
            obtain ⟨nb, rfl, hnb⟩ := symVal_asPoly_sound hpb hdenb
            by_cases hfAdd : isAdd f = true
            · simp only [hfAdd, ↓reduceIte] at hres
              have hcall := hAdd f na nb hfAdd
              rw [Fir.run] at hcall
              have hval : ((na : GLF) + (nb : GLF)) =
                  (pa.add pb).eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF) := by
                rw [hna, hnb, BiPoly.eval_add]
              have hden : SymDen cExt ca cb a0 a1 a2 b0 b1 b2 (.canon (pa.add pb))
                  (.lit (.nat ((na : GLF) + (nb : GLF)).val)) := by
                simp only [SymDen, hval]
              have ih := symEvalCode_sound hAdd hSub hMul hca hcb a0 a1 a2 b0 b1 b2
                _ _ (ok.extend x hden) k hres
              rw [Fir.eval]
              simpa only [Fir.evalArgs, hva, hvb, hcall] using ih
            · simp only [hfAdd, Bool.false_eq_true, ↓reduceIte] at hres
              by_cases hfSub : isSub f = true
              · simp only [hfSub, ↓reduceIte] at hres
                have hcall := hSub f na nb hfSub
                rw [Fir.run] at hcall
                have hval : ((na : GLF) - (nb : GLF)) =
                    (pa.sub pb).eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF) := by
                  rw [hna, hnb, BiPoly.eval_sub]
                have hden : SymDen cExt ca cb a0 a1 a2 b0 b1 b2 (.canon (pa.sub pb))
                    (.lit (.nat ((na : GLF) - (nb : GLF)).val)) := by
                  simp only [SymDen, hval]
                have ih := symEvalCode_sound hAdd hSub hMul hca hcb a0 a1 a2 b0 b1 b2
                  _ _ (ok.extend x hden) k hres
                rw [Fir.eval]
                simpa only [Fir.evalArgs, hva, hvb, hcall] using ih
              · simp only [hfSub, Bool.false_eq_true, ↓reduceIte] at hres
                by_cases hfMul : isMul f = true
                · simp only [hfMul, ↓reduceIte] at hres
                  cases hpm : pa.mul? pb with
                  | none => simp [hpm] at hres
                  | some pr =>
                    simp only [hpm] at hres
                    have hcall := hMul f na nb hfMul
                    rw [Fir.run] at hcall
                    have hval : ((na : GLF) * (nb : GLF)) =
                        pr.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF) := by
                      rw [hna, hnb, BiPoly.eval_mul? hpm]
                    have hden : SymDen cExt ca cb a0 a1 a2 b0 b1 b2 (.canon pr)
                        (.lit (.nat ((na : GLF) * (nb : GLF)).val)) := by
                      simp only [SymDen, hval]
                    have ih := symEvalCode_sound hAdd hSub hMul hca hcb a0 a1 a2 b0 b1 b2
                      _ _ (ok.extend x hden) k hres
                    rw [Fir.eval]
                    simpa only [Fir.evalArgs, hva, hvb, hcall] using ih
                · simp [hfMul] at hres
  | .bind x (.ctor c [e0, e1, e2]) k =>
    unfold symEvalCode at hres
    by_cases hc : c.key = cExt ∧ c.arity = 3
    · obtain ⟨hck, hca3⟩ := hc
      simp only [hck, hca3, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hres
      cases h0 : readSymArg senv e0 with
      | none => simp [h0] at hres
      | some s0 =>
        cases h1 : readSymArg senv e1 with
        | none => simp [h0, h1] at hres
        | some s1 =>
          cases h2 : readSymArg senv e2 with
          | none => simp [h0, h1, h2] at hres
          | some s2 =>
            simp only [h0, h1, h2] at hres
            cases s0 <;> try cases hres
            cases s1 <;> try cases hres
            cases s2 <;> try cases hres
            next q0 q1 q2 =>
              obtain ⟨v0, hv0, hd0⟩ := readSymArg_sound ok h0
              obtain ⟨v1, hv1, hd1⟩ := readSymArg_sound ok h1
              obtain ⟨v2, hv2, hd2⟩ := readSymArg_sound ok h2
              simp only [SymDen] at hd0 hd1 hd2
              have hden : SymDen cExt ca cb a0 a1 a2 b0 b1 b2 (.mkExt c q0 q1 q2)
                  (.ctor c [v0, v1, v2]) := ⟨hck, hca3, by rw [hd0, hd1, hd2]⟩
              have ih := symEvalCode_sound hAdd hSub hMul hca hcb a0 a1 a2 b0 b1 b2
                _ _ (ok.extend x hden) k hres
              simpa only [Fir.eval, Fir.evalRhs, Fir.evalArgs, hv0, hv1, hv2,
                List.length_cons, List.length_nil, hca3, ↓reduceIte] using ih
    · have hcf : (c.key == cExt && c.arity == 3) = false := by
        cases h1 : (c.key == cExt) <;> cases h2 : (c.arity == 3) <;> simp_all
      simp [hcf] at hres
  | .case y alts d =>
    unfold symEvalCode at hres
    cases hy : (senv.find? (·.1 == y)).map Prod.snd with
    | none => simp [hy] at hres
    | some svy =>
      simp only [hy] at hres
      obtain ⟨vy, hvy, hdeny⟩ := ok y svy hy
      have hstep : ∀ {cy : Fir.CtorInfo} {fs : List Fir.Val},
          vy = .ctor cy fs → cy.key = cExt →
          (match _hpick : pickAlt cExt alts d with
           | some body => symEvalCode isAdd isSub isMul cExt senv body
           | none => none) = some (cOut, p0, p1, p2) →
          cOut.key = cExt ∧ cOut.arity = 3 ∧
          Fir.eval P 1 ρ [] (.case y alts d) =
            .ok (.ctor cOut [
              .lit (.nat (p0.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val),
              .lit (.nat (p1.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val),
              .lit (.nat (p2.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val)]) := by
        intro cy fs hvyEq hcy hmatchCase
        split at hmatchCase
        · next body hpick =>
          have _hlt := pickAlt_size_lt hpick
          have ih := symEvalCode_sound hAdd hSub hMul hca hcb a0 a1 a2 b0 b1 b2 senv ρ ok body hmatchCase
          rw [Fir.eval, hvy, hvyEq]
          simp only [Fir.Val.asCtor, hcy]
          rw [evalAlts_eq_of_pickAlt hpick]
          exact ih
        · cases hmatchCase
      cases svy with
      | extA => exact hstep hdeny hca hres
      | extB => exact hstep hdeny hcb hres
      | mkExt cm _ _ _ => exact hstep hdeny.2.2 hdeny.1 hres
      | raw _ | canon _ => cases hres
  | .ret a =>
    unfold symEvalCode at hres
    cases ha : readSymArg senv a with
    | none => simp [ha] at hres
    | some sv =>
      simp only [ha] at hres
      cases sv with
      | mkExt c q0 q1 q2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hres
        obtain ⟨v, hv, hck, hca3, rfl⟩ := readSymArg_sound ok ha
        exact ⟨hck, hca3, by rw [Fir.eval, hv]; rfl⟩
      | extA | extB | raw _ | canon _ => cases hres
  | .bind _ (.prim _ _) _ | .bind _ (.call _ []) _ | .bind _ (.call _ [_]) _
  | .bind _ (.call _ (_ :: _ :: _ :: _)) _
  | .bind _ (.ctor _ []) _ | .bind _ (.ctor _ [_]) _ | .bind _ (.ctor _ [_, _]) _
  | .bind _ (.ctor _ (_ :: _ :: _ :: _ :: _)) _
  | .jp _ _ _ _ _ | .jmp _ _ | .tcall _ _ | .trap =>
    simp [symEvalCode] at hres
termination_by code.size
decreasing_by
  all_goals simp only [Fir.Code.size]
  all_goals omega

private theorem symEvalExtFun_sound {P : Fir.Program} {fid : Fir.FunId} {fd : Fir.Fun}
    {isAdd isSub isMul : Fir.FunId → Bool} {cExt : Key.CtorKey}
    (hfun : P.fun? fid = some fd)
    (hAdd : ∀ g a b, isAdd g = true →
      Fir.run P 1 g [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) + (b : GLF)).val))))
    (hSub : ∀ g a b, isSub g = true →
      Fir.run P 1 g [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) - (b : GLF)).val))))
    (hMul : ∀ g a b, isMul g = true →
      Fir.run P 1 g [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) * (b : GLF)).val))))
    {cOut : Fir.CtorInfo} {p0 p1 p2 : BiPoly}
    (hres : symEvalExtFun isAdd isSub isMul cExt fd = some (cOut, p0, p1, p2)) :
    cOut.key = cExt ∧ cOut.arity = 3 ∧
    ∀ (ca cb : Fir.CtorInfo) (a0 a1 a2 b0 b1 b2 : Nat),
      ca.key = cExt → cb.key = cExt →
      Fir.run P 2 fid
        [.ctor ca [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)],
         .ctor cb [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2)]] =
      .ok (.ctor cOut [
        .lit (.nat (p0.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val),
        .lit (.nat (p1.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val),
        .lit (.nat (p2.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val)]) := by
  unfold symEvalExtFun at hres
  cases hparams : fd.params with
  | nil => simp [hparams] at hres
  | cons pA rest =>
    cases rest with
    | nil => simp [hparams] at hres
    | cons pB rest2 =>
      cases rest2 with
      | cons _ _ => simp [hparams] at hres
      | nil =>
        rcases pA with ⟨va, _⟩
        rcases pB with ⟨vb, _⟩
        simp only [hparams] at hres
        split at hres
        · next hne =>
          have hne' : va ≠ vb := bne_iff_ne.mp hne
          have hrun : ∀ (ca cb : Fir.CtorInfo) (a0 a1 a2 b0 b1 b2 : Nat),
              ca.key = cExt → cb.key = cExt →
              cOut.key = cExt ∧ cOut.arity = 3 ∧
              Fir.run P 2 fid
                [.ctor ca [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)],
                 .ctor cb [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2)]] =
              .ok (.ctor cOut [
                .lit (.nat (p0.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val),
                .lit (.nat (p1.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val),
                .lit (.nat (p2.eval (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val)]) := by
            intro ca cb a0 a1 a2 b0 b1 b2 hca hcb
            rw [Fir.run, Fir.evalCall, hfun]
            simp only [hparams, List.length_cons, List.length_nil, ↓reduceIte,
              List.map_cons, List.map_nil]
            apply symEvalCode_sound hAdd hSub hMul hca hcb a0 a1 a2 b0 b1 b2
              [(va, .extA), (vb, .extB)] _ _ fd.body hres
            intro v sv hlook
            by_cases hva : v = va
            · subst v
              have heq : SymVal.extA = sv := by simpa using hlook
              subst sv
              exact ⟨_, by simp [Fir.bindAll, Src.NatMap.get?_insert, hne'], rfl⟩
            · by_cases hvb : v = vb
              · subst v
                have heq : SymVal.extB = sv := by simpa [hne'] using hlook
                subst sv
                exact ⟨_, by simp [Fir.bindAll, Src.NatMap.get?_insert], rfl⟩
              · simp [Ne.symm hva, Ne.symm hvb] at hlook
          let dummyC : Fir.CtorInfo :=
            { key := cExt, tag := 0, nobj := 3, fieldKinds := [.shared, .shared, .shared] }
          have h0 := hrun dummyC dummyC 0 0 0 0 0 0 rfl rfl
          exact ⟨h0.1, h0.2.1, fun ca cb a0 a1 a2 b0 b1 b2 hca hcb =>
            (hrun ca cb a0 a1 a2 b0 b1 b2 hca hcb).2.2⟩
        · cases hres

/-- Soundness of `matchesExtAdd`: any matched FIR function evaluates componentwise Goldilocks
addition in depth `2` for arbitrary input natural numbers. -/
theorem matchesExtAdd_sound {P : Fir.Program} {fid : Fir.FunId} {fd : Fir.Fun}
    {isAdd : Fir.FunId → Bool} {cExt : Key.CtorKey}
    (hfun : P.fun? fid = some fd)
    (hAdd : ∀ g a b, isAdd g = true →
      Fir.run P 1 g [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) + (b : GLF)).val))))
    (hmatch : matchesExtAdd isAdd cExt fd = true) :
    ∃ cOut : Fir.CtorInfo, cOut.key = cExt ∧ cOut.arity = 3 ∧
      ∀ (ca cb : Fir.CtorInfo) (a0 a1 a2 b0 b1 b2 : Nat),
        ca.key = cExt → cb.key = cExt →
        Fir.run P 2 fid
          [.ctor ca [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)],
           .ctor cb [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2)]] =
        .ok (.ctor cOut [
          .lit (.nat (((a0 : GLF) + (b0 : GLF)).val)),
          .lit (.nat (((a1 : GLF) + (b1 : GLF)).val)),
          .lit (.nat (((a2 : GLF) + (b2 : GLF)).val))]) := by
  unfold matchesExtAdd at hmatch
  cases hev : symEvalExtFun isAdd (fun _ => false) (fun _ => false) cExt fd with
  | none => simp [hev] at hmatch
  | some res =>
    rcases res with ⟨cOut, p0, p1, p2⟩
    simp only [hev, decide_eq_true_eq] at hmatch
    rcases hmatch with ⟨rfl, rfl, rfl⟩
    obtain ⟨hk, har, hrun⟩ := symEvalExtFun_sound hfun hAdd
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hev
    refine ⟨cOut, hk, har, fun ca cb a0 a1 a2 b0 b1 b2 hca hcb => ?_⟩
    have h := hrun ca cb a0 a1 a2 b0 b1 b2 hca hcb
    simpa only [BiPoly.extAddTargets, BiPoly.eval, Int.cast_zero, Int.cast_one,
      zero_mul, one_mul, add_zero, zero_add] using h

/-- Soundness of `matchesExtSub`: any matched FIR function evaluates componentwise Goldilocks
subtraction in depth `2` for arbitrary input natural numbers. -/
theorem matchesExtSub_sound {P : Fir.Program} {fid : Fir.FunId} {fd : Fir.Fun}
    {isSub : Fir.FunId → Bool} {cExt : Key.CtorKey}
    (hfun : P.fun? fid = some fd)
    (hSub : ∀ g a b, isSub g = true →
      Fir.run P 1 g [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) - (b : GLF)).val))))
    (hmatch : matchesExtSub isSub cExt fd = true) :
    ∃ cOut : Fir.CtorInfo, cOut.key = cExt ∧ cOut.arity = 3 ∧
      ∀ (ca cb : Fir.CtorInfo) (a0 a1 a2 b0 b1 b2 : Nat),
        ca.key = cExt → cb.key = cExt →
        Fir.run P 2 fid
          [.ctor ca [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)],
           .ctor cb [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2)]] =
        .ok (.ctor cOut [
          .lit (.nat (((a0 : GLF) - (b0 : GLF)).val)),
          .lit (.nat (((a1 : GLF) - (b1 : GLF)).val)),
          .lit (.nat (((a2 : GLF) - (b2 : GLF)).val))]) := by
  unfold matchesExtSub at hmatch
  cases hev : symEvalExtFun (fun _ => false) isSub (fun _ => false) cExt fd with
  | none => simp [hev] at hmatch
  | some res =>
    rcases res with ⟨cOut, p0, p1, p2⟩
    simp only [hev, decide_eq_true_eq] at hmatch
    rcases hmatch with ⟨rfl, rfl, rfl⟩
    obtain ⟨hk, har, hrun⟩ := symEvalExtFun_sound hfun
      (fun _ _ _ h => by cases h) hSub (fun _ _ _ h => by cases h) hev
    refine ⟨cOut, hk, har, fun ca cb a0 a1 a2 b0 b1 b2 hca hcb => ?_⟩
    have h := hrun ca cb a0 a1 a2 b0 b1 b2 hca hcb
    have he0 : ({ a0 := 1, b0 := -1 } : BiPoly).eval (a0 : GLF) (a1 : GLF) (a2 : GLF)
        (b0 : GLF) (b1 : GLF) (b2 : GLF) = (a0 : GLF) - (b0 : GLF) := by
      simp only [BiPoly.eval, Int.cast_zero, Int.cast_one, Int.cast_neg]
      ring
    have he1 : ({ a1 := 1, b1 := -1 } : BiPoly).eval (a0 : GLF) (a1 : GLF) (a2 : GLF)
        (b0 : GLF) (b1 : GLF) (b2 : GLF) = (a1 : GLF) - (b1 : GLF) := by
      simp only [BiPoly.eval, Int.cast_zero, Int.cast_one, Int.cast_neg]
      ring
    have he2 : ({ a2 := 1, b2 := -1 } : BiPoly).eval (a0 : GLF) (a1 : GLF) (a2 : GLF)
        (b0 : GLF) (b1 : GLF) (b2 : GLF) = (a2 : GLF) - (b2 : GLF) := by
      simp only [BiPoly.eval, Int.cast_zero, Int.cast_one, Int.cast_neg]
      ring
    simpa only [he0, he1, he2] using h

/-- Soundness of `matchesExtMul`: any matched FIR function evaluates the cubic extension product
in `GLF[X]/(X^3 - X - 1)` in depth `2` for arbitrary input natural numbers. -/
theorem matchesExtMul_sound {P : Fir.Program} {fid : Fir.FunId} {fd : Fir.Fun}
    {isAdd isSub isMul : Fir.FunId → Bool} {cExt : Key.CtorKey}
    (hfun : P.fun? fid = some fd)
    (hAdd : ∀ g a b, isAdd g = true →
      Fir.run P 1 g [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) + (b : GLF)).val))))
    (hSub : ∀ g a b, isSub g = true →
      Fir.run P 1 g [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) - (b : GLF)).val))))
    (hMul : ∀ g a b, isMul g = true →
      Fir.run P 1 g [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) * (b : GLF)).val))))
    (hmatch : matchesExtMul isAdd isSub isMul cExt fd = true) :
    ∃ cOut : Fir.CtorInfo, cOut.key = cExt ∧ cOut.arity = 3 ∧
      ∀ (ca cb : Fir.CtorInfo) (a0 a1 a2 b0 b1 b2 : Nat),
        ca.key = cExt → cb.key = cExt →
        Fir.run P 2 fid
          [.ctor ca [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)],
           .ctor cb [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2)]] =
        .ok (.ctor cOut [
          .lit (.nat (extMulC0 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val),
          .lit (.nat (extMulC1 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val),
          .lit (.nat (extMulC2 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val)]) := by
  unfold matchesExtMul at hmatch
  cases hev : symEvalExtFun isAdd isSub isMul cExt fd with
  | none => simp [hev] at hmatch
  | some res =>
    rcases res with ⟨cOut, p0, p1, p2⟩
    simp only [hev, decide_eq_true_eq] at hmatch
    rcases hmatch with ⟨rfl, rfl, rfl⟩
    obtain ⟨hk, har, hrun⟩ := symEvalExtFun_sound hfun hAdd hSub hMul hev
    refine ⟨cOut, hk, har, fun ca cb a0 a1 a2 b0 b1 b2 hca hcb => ?_⟩
    have h := hrun ca cb a0 a1 a2 b0 b1 b2 hca hcb
    have he0 : ({ ab00 := 1, ab12 := 1, ab21 := 1 } : BiPoly).eval (a0 : GLF) (a1 : GLF) (a2 : GLF)
        (b0 : GLF) (b1 : GLF) (b2 : GLF) =
        extMulC0 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF) := by
      simp only [BiPoly.eval, extMulC0, Int.cast_zero, Int.cast_one]
      ring
    have he1 : ({ ab01 := 1, ab10 := 1, ab12 := 1, ab21 := 1, ab22 := 1 } : BiPoly).eval
        (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF) =
        extMulC1 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF) := by
      simp only [BiPoly.eval, extMulC1, Int.cast_zero, Int.cast_one]
      ring
    have he2 : ({ ab02 := 1, ab20 := 1, ab11 := 1, ab22 := 1 } : BiPoly).eval
        (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF) =
        extMulC2 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF) := by
      simp only [BiPoly.eval, extMulC2, Int.cast_zero, Int.cast_one]
      ring
    simpa only [he0, he1, he2] using h

/-! ## Section 2: Operational Contracts for Guarded `ExtGl` Wrappers -/

private abbrev E := Aiur.Generic.Expr GLF
private abbrev V := SourceValue GLF
private abbrev Loc := Environment GLF Nat

/-- Non-shadowing condition on the two parameter names of a guarded `ExtGl` wrapper. -/
def extParamNamesOk (a b : String) : Bool :=
  a != b && b != "_gl_a0p" && b != "_gl_a1p" && b != "_gl_a2p"

private theorem constructorName_named_nil (nm : String) :
    constructorName [] (.named nm []) = nm := by
  simp [constructorName, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]

private theorem readVar {world : World GLF} {env : Loc} {name : String} {v r : V}
    {h h' : Heap GLF}
    (lookup : env.find? (·.1 == name) = some (name, v))
    (ev : EvalExpr world [] env (.var name) h r h') : r = v ∧ h' = h := by
  obtain ⟨look, same⟩ := Gadgets.evalExpr_var_inv ev
  exact ⟨by simpa using (lookup.symm.trans look).symm, same⟩

private theorem callVar {world : World GLF} {env : Loc} {name fnName : String} {v r : V}
    {h h' : Heap GLF} (lookup : env.find? (·.1 == name) = some (name, v))
    (ev : EvalExpr world [] env (.call fnName (some []) [.var name]) h r h') :
    EvalFn world fnName [v] h r h' := by
  obtain ⟨_, _, get, call⟩ := Gadgets.evalExpr_call1_inv ev
  obtain ⟨rfl, rfl⟩ := readVar lookup get
  exact call

private theorem evalExpr_construct3_inv {world : World GLF} {locals : Loc}
    {en ctor : String} {e0 e1 e2 : E} {h h' : Heap GLF} {r : V}
    (ev : EvalExpr world [] locals (.construct en (some []) ctor [e0, e1, e2]) h r h') :
    ∃ v0 v1 v2 h1 h2,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h' ∧
      r = .construct en ctor [v0, v1, v2] := by
  cases ev with
  | construct hargs =>
    cases hargs with | cons h0 t1 =>
    cases t1 with | cons h1 t2 =>
    cases t2 with | cons h2 t3 =>
    cases t3
    exact ⟨_, _, _, _, _, h0, h1, h2, by simp [instanceName, Instance.symbol]⟩

private theorem matchExtCtor3_inv {world : World GLF} {locals : Loc}
    {nm en ctor n0 n1 n2 : String} {v0 v1 v2 r : V} {body : E} {h h' : Heap GLF}
    (ev : EvalExpr world [] locals
      (.matchValue (.var nm)
        [(.construct (.named en []) ctor [.bind n0, .bind n1, .bind n2], body)]) h r h')
    (hlook : locals.find? (·.1 == nm) = some (nm, .construct en ctor [v0, v1, v2])) :
    EvalExpr world [] ((n0, v0) :: (n1, v1) :: (n2, v2) :: locals) body h r h' := by
  obtain ⟨v, _, bs, chosen, evVar, hsel, evBody⟩ := Blake3Spec.evalExpr_match_inv ev
  obtain ⟨rfl, rfl⟩ := readVar hlook evVar
  rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨_, hsel2⟩
  · simp [World.matchPattern, matchPatternWith, constructorName_named_nil, matchListWith,
      bind, Except.bind, pure, Except.pure] at hmatch
    subst hmatch
    simpa using evBody
  · simp [SourceSemantics.selectArm, pure, Except.pure] at hsel2

private theorem evalAddField {world : World GLF} {env : Loc} {e1 e2 : E} {x y : GLF}
    {r : V} {h h' : Heap GLF}
    (ev : EvalExpr world [] env (.binary .add e1 e2) h r h')
    (h1 : ∀ r1 h1, EvalExpr world [] env e1 h r1 h1 → r1 = .field x ∧ h1 = h)
    (h2 : ∀ r2 h2, EvalExpr world [] env e2 h r2 h2 → r2 = .field y ∧ h2 = h) :
    r = .field (x + y) ∧ h' = h := by
  obtain ⟨_, _, _, ev1, ev2, eq⟩ := Gadgets.evalExpr_binary_inv ev
  obtain ⟨rfl, rfl⟩ := h1 _ _ ev1
  obtain ⟨rfl, rfl⟩ := h2 _ _ ev2
  simp only [evalBinOp, Except.ok.injEq] at eq
  exact ⟨eq.symm, rfl⟩

private theorem evalSubField {world : World GLF} {env : Loc} {e1 e2 : E} {x y : GLF}
    {r : V} {h h' : Heap GLF}
    (ev : EvalExpr world [] env (.binary .sub e1 e2) h r h')
    (h1 : ∀ r1 h1, EvalExpr world [] env e1 h r1 h1 → r1 = .field x ∧ h1 = h)
    (h2 : ∀ r2 h2, EvalExpr world [] env e2 h r2 h2 → r2 = .field y ∧ h2 = h) :
    r = .field (x - y) ∧ h' = h := by
  obtain ⟨_, _, _, ev1, ev2, eq⟩ := Gadgets.evalExpr_binary_inv ev
  obtain ⟨rfl, rfl⟩ := h1 _ _ ev1
  obtain ⟨rfl, rfl⟩ := h2 _ _ ev2
  simp only [evalBinOp, Except.ok.injEq] at eq
  exact ⟨eq.symm, rfl⟩

private theorem evalMulField {world : World GLF} {env : Loc} {e1 e2 : E} {x y : GLF}
    {r : V} {h h' : Heap GLF}
    (ev : EvalExpr world [] env (.binary .mul e1 e2) h r h')
    (h1 : ∀ r1 h1, EvalExpr world [] env e1 h r1 h1 → r1 = .field x ∧ h1 = h)
    (h2 : ∀ r2 h2, EvalExpr world [] env e2 h r2 h2 → r2 = .field y ∧ h2 = h) :
    r = .field (x * y) ∧ h' = h := by
  obtain ⟨_, _, _, ev1, ev2, eq⟩ := Gadgets.evalExpr_binary_inv ev
  obtain ⟨rfl, rfl⟩ := h1 _ _ ev1
  obtain ⟨rfl, rfl⟩ := h2 _ _ ev2
  simp only [evalBinOp, Except.ok.injEq] at eq
  exact ⟨eq.symm, rfl⟩

/-- Shared prelude for `guardedExt{Add,Sub,Mul}Body`: destructures both `ExtGl` structs and
reduces all six limb fields via `GlLimbPrim::to_field`. -/
private theorem evalExtPrelude_world {world : World GLF}
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    {d idx : Nat} {cExt : Key.CtorKey} {aName bName : String}
    (hnames : extParamNamesOk aName bName = true)
    {a0 a1 a2 b0 b1 b2 : Nat} {pa0 pa1 pa2 pb0 pb1 pb2 out : V}
    {h h' : Heap GLF} {cont : E}
    (ra0 : RepLimbs h a0 pa0) (ra1 : RepLimbs h a1 pa1) (ra2 : RepLimbs h a2 pa2)
    (rb0 : RepLimbs h b0 pb0) (rb1 : RepLimbs h b1 pb1) (rb2 : RepLimbs h b2 pb2)
    (ev : EvalExpr world []
      [(aName, .construct (dataQName d) (ctorNameOf idx cExt) [pa0, pa1, pa2]),
       (bName, .construct (dataQName d) (ctorNameOf idx cExt) [pb0, pb1, pb2])]
      (.matchValue (.var aName)
        [(.construct (.named (dataQName d) []) (ctorNameOf idx cExt)
            [.bind "_gl_a0p", .bind "_gl_a1p", .bind "_gl_a2p"],
          .matchValue (.var bName)
            [(.construct (.named (dataQName d) []) (ctorNameOf idx cExt)
                [.bind "_gl_b0p", .bind "_gl_b1p", .bind "_gl_b2p"],
              .letValue (.bind "_gl_a0") (.call glToFieldName (some []) [.var "_gl_a0p"])
                (.letValue (.bind "_gl_a1") (.call glToFieldName (some []) [.var "_gl_a1p"])
                  (.letValue (.bind "_gl_a2") (.call glToFieldName (some []) [.var "_gl_a2p"])
                    (.letValue (.bind "_gl_b0") (.call glToFieldName (some []) [.var "_gl_b0p"])
                      (.letValue (.bind "_gl_b1") (.call glToFieldName (some []) [.var "_gl_b1p"])
                        (.letValue (.bind "_gl_b2") (.call glToFieldName (some []) [.var "_gl_b2p"])
                          cont))))))])])
      h out h') :
    ∃ (h6 : Heap GLF) (tail : Loc), Heap.Extends h h6 ∧
      EvalExpr world []
        (("_gl_b2", .field (b2 : GLF)) :: ("_gl_b1", .field (b1 : GLF)) ::
         ("_gl_b0", .field (b0 : GLF)) :: ("_gl_a2", .field (a2 : GLF)) ::
         ("_gl_a1", .field (a1 : GLF)) :: ("_gl_a0", .field (a0 : GLF)) :: tail)
        cont h6 out h' := by
  simp only [extParamNamesOk, Bool.and_eq_true, bne_iff_ne] at hnames
  obtain ⟨⟨⟨hab, hb0⟩, hb1⟩, hb2⟩ := hnames
  have ev1 := matchExtCtor3_inv (v0 := pa0) (v1 := pa1) (v2 := pa2) ev (by simp)
  have hlookB : (("_gl_a0p", pa0) :: ("_gl_a1p", pa1) :: ("_gl_a2p", pa2) ::
      [(aName, .construct (dataQName d) (ctorNameOf idx cExt) [pa0, pa1, pa2]),
       (bName, .construct (dataQName d) (ctorNameOf idx cExt) [pb0, pb1, pb2])] : Loc).find?
        (·.1 == bName) =
      some (bName, .construct (dataQName d) (ctorNameOf idx cExt) [pb0, pb1, pb2]) := by
    simp [Ne.symm hb0, Ne.symm hb1, Ne.symm hb2, hab]
  have ev2 := matchExtCtor3_inv ev1 hlookB
  obtain ⟨va0, h1, eva0, k1⟩ := Gadgets.evalExpr_let_bind_inv ev2
  obtain ⟨rfl, ext1⟩ := toField_world agree kw gw ra0 (callVar (by rfl) eva0)
  obtain ⟨va1, h2, eva1, k2⟩ := Gadgets.evalExpr_let_bind_inv k1
  obtain ⟨rfl, ext2⟩ := toField_world agree kw gw (KernelPrimSpec.repLimbs_mono ext1 ra1)
    (callVar (by rfl) eva1)
  have ext12 := ext1.trans ext2
  obtain ⟨va2, h3, eva2, k3⟩ := Gadgets.evalExpr_let_bind_inv k2
  obtain ⟨rfl, ext3⟩ := toField_world agree kw gw (KernelPrimSpec.repLimbs_mono ext12 ra2)
    (callVar (by rfl) eva2)
  have ext13 := ext12.trans ext3
  obtain ⟨vb0, h4, evb0, k4⟩ := Gadgets.evalExpr_let_bind_inv k3
  obtain ⟨rfl, ext4⟩ := toField_world agree kw gw (KernelPrimSpec.repLimbs_mono ext13 rb0)
    (callVar (by rfl) evb0)
  have ext14 := ext13.trans ext4
  obtain ⟨vb1, h5, evb1, k5⟩ := Gadgets.evalExpr_let_bind_inv k4
  obtain ⟨rfl, ext5⟩ := toField_world agree kw gw (KernelPrimSpec.repLimbs_mono ext14 rb1)
    (callVar (by rfl) evb1)
  have ext15 := ext14.trans ext5
  obtain ⟨vb2, h6, evb2, k6⟩ := Gadgets.evalExpr_let_bind_inv k5
  obtain ⟨rfl, ext6⟩ := toField_world agree kw gw (KernelPrimSpec.repLimbs_mono ext15 rb2)
    (callVar (by rfl) evb2)
  exact ⟨h6, _, ext15.trans ext6, k6⟩

/-- Shared epilogue for `guardedExt{Add,Sub,Mul}Body`: encodes `_gl_c0`, `_gl_c1`, `_gl_c2` into
canonical `Limbs` and constructs `D<d>::C<idx>_<k>`. -/
private theorem evalExtEpilogue_world {world : World GLF}
    (agree : Agree world W (· ∈ byteNames))
    (kernel : KernelPrimContracts world)
    {d idx : Nat} {cExt : Key.CtorKey} {env : Loc} {c0 c1 c2 : GLF} {out : V} {h h' : Heap GLF}
    (ev : EvalExpr world [] env
      (.construct (dataQName d) (some []) (ctorNameOf idx cExt)
        [qualifyExprF GLF (fastEncodeExpr (Lower.vE "_gl_c0")),
         qualifyExprF GLF (fastEncodeExpr (Lower.vE "_gl_c1")),
         qualifyExprF GLF (fastEncodeExpr (Lower.vE "_gl_c2"))]) h out h')
    (hc0 : env.find? (·.1 == "_gl_c0") = some ("_gl_c0", .field c0))
    (hc1 : env.find? (·.1 == "_gl_c1") = some ("_gl_c1", .field c1))
    (hc2 : env.find? (·.1 == "_gl_c2") = some ("_gl_c2", .field c2)) :
    ∃ q0 q1 q2 : V,
      Heap.Extends h h' ∧
      out = .construct (dataQName d) (ctorNameOf idx cExt) [q0, q1, q2] ∧
      RepLimbsC h' c0.val q0 ∧ RepLimbsC h' c1.val q1 ∧ RepLimbsC h' c2.val q2 := by
  obtain ⟨q0, q1, q2, h1, h2, e0, e1, e2, rfl⟩ := evalExpr_construct3_inv ev
  obtain ⟨ext1, hr0⟩ := fastEncodeVar_world agree kernel hc0 e0
  obtain ⟨ext2, hr1⟩ := fastEncodeVar_world agree kernel hc1 e1
  obtain ⟨ext3, hr2⟩ := fastEncodeVar_world agree kernel hc2 e2
  exact ⟨q0, q1, q2, (ext1.trans ext2).trans ext3, rfl,
    KernelPrimSpec.repLimbsC_mono (ext2.trans ext3) hr0,
    KernelPrimSpec.repLimbsC_mono ext3 hr1,
    hr2⟩

private theorem qualify_guardedExtAddBody (d idx : Nat) (cExt : Key.CtorKey) (aName bName : String) :
    qualifyExprF GLF (guardedExtAddBody (dataName d) (ctorNameOf idx cExt) aName bName) =
    .matchValue (.var aName)
      [(.construct (.named (dataQName d) []) (ctorNameOf idx cExt)
          [.bind "_gl_a0p", .bind "_gl_a1p", .bind "_gl_a2p"],
        .matchValue (.var bName)
          [(.construct (.named (dataQName d) []) (ctorNameOf idx cExt)
              [.bind "_gl_b0p", .bind "_gl_b1p", .bind "_gl_b2p"],
            .letValue (.bind "_gl_a0") (.call glToFieldName (some []) [.var "_gl_a0p"])
              (.letValue (.bind "_gl_a1") (.call glToFieldName (some []) [.var "_gl_a1p"])
                (.letValue (.bind "_gl_a2") (.call glToFieldName (some []) [.var "_gl_a2p"])
                  (.letValue (.bind "_gl_b0") (.call glToFieldName (some []) [.var "_gl_b0p"])
                    (.letValue (.bind "_gl_b1") (.call glToFieldName (some []) [.var "_gl_b1p"])
                      (.letValue (.bind "_gl_b2") (.call glToFieldName (some []) [.var "_gl_b2p"])
                        (.letValue (.bind "_gl_c0") (.binary .add (.var "_gl_a0") (.var "_gl_b0"))
                          (.letValue (.bind "_gl_c1") (.binary .add (.var "_gl_a1") (.var "_gl_b1"))
                            (.letValue (.bind "_gl_c2") (.binary .add (.var "_gl_a2") (.var "_gl_b2"))
                              (.construct (dataQName d) (some []) (ctorNameOf idx cExt)
                                [qualifyExprF GLF (fastEncodeExpr (Lower.vE "_gl_c0")),
                                 qualifyExprF GLF (fastEncodeExpr (Lower.vE "_gl_c1")),
                                 qualifyExprF GLF (fastEncodeExpr (Lower.vE "_gl_c2"))]))))))))))])] := by
  simp only [guardedExtAddBody, Lower.matchE, Lower.letE, Lower.callE, Lower.vE,
    Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
    TypedBackward.qualifyName_dataName, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map_cons, List.map_nil, Option.map_some]
  rfl

private theorem qualify_guardedExtSubBody (d idx : Nat) (cExt : Key.CtorKey) (aName bName : String) :
    qualifyExprF GLF (guardedExtSubBody (dataName d) (ctorNameOf idx cExt) aName bName) =
    .matchValue (.var aName)
      [(.construct (.named (dataQName d) []) (ctorNameOf idx cExt)
          [.bind "_gl_a0p", .bind "_gl_a1p", .bind "_gl_a2p"],
        .matchValue (.var bName)
          [(.construct (.named (dataQName d) []) (ctorNameOf idx cExt)
              [.bind "_gl_b0p", .bind "_gl_b1p", .bind "_gl_b2p"],
            .letValue (.bind "_gl_a0") (.call glToFieldName (some []) [.var "_gl_a0p"])
              (.letValue (.bind "_gl_a1") (.call glToFieldName (some []) [.var "_gl_a1p"])
                (.letValue (.bind "_gl_a2") (.call glToFieldName (some []) [.var "_gl_a2p"])
                  (.letValue (.bind "_gl_b0") (.call glToFieldName (some []) [.var "_gl_b0p"])
                    (.letValue (.bind "_gl_b1") (.call glToFieldName (some []) [.var "_gl_b1p"])
                      (.letValue (.bind "_gl_b2") (.call glToFieldName (some []) [.var "_gl_b2p"])
                        (.letValue (.bind "_gl_c0") (.binary .sub (.var "_gl_a0") (.var "_gl_b0"))
                          (.letValue (.bind "_gl_c1") (.binary .sub (.var "_gl_a1") (.var "_gl_b1"))
                            (.letValue (.bind "_gl_c2") (.binary .sub (.var "_gl_a2") (.var "_gl_b2"))
                              (.construct (dataQName d) (some []) (ctorNameOf idx cExt)
                                [qualifyExprF GLF (fastEncodeExpr (Lower.vE "_gl_c0")),
                                 qualifyExprF GLF (fastEncodeExpr (Lower.vE "_gl_c1")),
                                 qualifyExprF GLF (fastEncodeExpr (Lower.vE "_gl_c2"))]))))))))))])] := by
  simp only [guardedExtSubBody, Lower.matchE, Lower.letE, Lower.callE, Lower.vE,
    Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
    TypedBackward.qualifyName_dataName, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map_cons, List.map_nil, Option.map_some]
  rfl

private theorem qualify_guardedExtMulBody (d idx : Nat) (cExt : Key.CtorKey) (aName bName : String) :
    qualifyExprF GLF (guardedExtMulBody (dataName d) (ctorNameOf idx cExt) aName bName) =
    .matchValue (.var aName)
      [(.construct (.named (dataQName d) []) (ctorNameOf idx cExt)
          [.bind "_gl_a0p", .bind "_gl_a1p", .bind "_gl_a2p"],
        .matchValue (.var bName)
          [(.construct (.named (dataQName d) []) (ctorNameOf idx cExt)
              [.bind "_gl_b0p", .bind "_gl_b1p", .bind "_gl_b2p"],
            .letValue (.bind "_gl_a0") (.call glToFieldName (some []) [.var "_gl_a0p"])
              (.letValue (.bind "_gl_a1") (.call glToFieldName (some []) [.var "_gl_a1p"])
                (.letValue (.bind "_gl_a2") (.call glToFieldName (some []) [.var "_gl_a2p"])
                  (.letValue (.bind "_gl_b0") (.call glToFieldName (some []) [.var "_gl_b0p"])
                    (.letValue (.bind "_gl_b1") (.call glToFieldName (some []) [.var "_gl_b1p"])
                      (.letValue (.bind "_gl_b2") (.call glToFieldName (some []) [.var "_gl_b2p"])
                        (.letValue (.bind "_gl_v0") (.binary .mul (.var "_gl_a0") (.var "_gl_b0"))
                          (.letValue (.bind "_gl_v1") (.binary .mul (.var "_gl_a1") (.var "_gl_b1"))
                            (.letValue (.bind "_gl_v2") (.binary .mul (.var "_gl_a2") (.var "_gl_b2"))
                              (.letValue (.bind "_gl_m01")
                                (.binary .sub
                                  (.binary .sub
                                    (.binary .mul
                                      (.binary .add (.var "_gl_a0") (.var "_gl_a1"))
                                      (.binary .add (.var "_gl_b0") (.var "_gl_b1")))
                                    (.var "_gl_v0"))
                                  (.var "_gl_v1"))
                                (.letValue (.bind "_gl_m02")
                                  (.binary .sub
                                    (.binary .sub
                                      (.binary .mul
                                        (.binary .add (.var "_gl_a0") (.var "_gl_a2"))
                                        (.binary .add (.var "_gl_b0") (.var "_gl_b2")))
                                      (.var "_gl_v0"))
                                    (.var "_gl_v2"))
                                  (.letValue (.bind "_gl_m12")
                                    (.binary .sub
                                      (.binary .sub
                                        (.binary .mul
                                          (.binary .add (.var "_gl_a1") (.var "_gl_a2"))
                                          (.binary .add (.var "_gl_b1") (.var "_gl_b2")))
                                        (.var "_gl_v1"))
                                      (.var "_gl_v2"))
                                    (.letValue (.bind "_gl_c0")
                                      (.binary .add (.var "_gl_v0") (.var "_gl_m12"))
                                      (.letValue (.bind "_gl_c1")
                                        (.binary .add
                                          (.binary .add (.var "_gl_m01") (.var "_gl_m12"))
                                          (.var "_gl_v2"))
                                        (.letValue (.bind "_gl_c2")
                                          (.binary .add
                                            (.binary .add (.var "_gl_m02") (.var "_gl_v1"))
                                            (.var "_gl_v2"))
                                          (.construct (dataQName d) (some []) (ctorNameOf idx cExt)
                                            [qualifyExprF GLF (fastEncodeExpr (Lower.vE "_gl_c0")),
                                             qualifyExprF GLF (fastEncodeExpr (Lower.vE "_gl_c1")),
                                             qualifyExprF GLF (fastEncodeExpr (Lower.vE "_gl_c2"))]))))))))))))))))])] := by
  simp only [guardedExtMulBody, Lower.matchE, Lower.letE, Lower.callE, Lower.vE,
    Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
    TypedBackward.qualifyName_dataName, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map_cons, List.map_nil, Option.map_some]
  rfl

/-- Operational contract for `guardedExtAddBody` in an arbitrary `World GLF`. -/
theorem guarded_extAdd_world {world : World GLF}
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    {fnName : String} {d idx : Nat} {cExt : Key.CtorKey} {aName bName : String}
    (hnames : extParamNamesOk aName bName = true)
    (wfWrap : Gadgets.WorldHasFn world fnName [aName, bName]
      (qualifyExprF GLF (guardedExtAddBody (dataName d) (ctorNameOf idx cExt) aName bName)))
    {a0 a1 a2 b0 b1 b2 : Nat} {pa0 pa1 pa2 pb0 pb1 pb2 out : V} {h h' : Heap GLF}
    (ra0 : RepLimbs h a0 pa0) (ra1 : RepLimbs h a1 pa1) (ra2 : RepLimbs h a2 pa2)
    (rb0 : RepLimbs h b0 pb0) (rb1 : RepLimbs h b1 pb1) (rb2 : RepLimbs h b2 pb2)
    (ev : EvalFn world fnName
      [.construct (dataQName d) (ctorNameOf idx cExt) [pa0, pa1, pa2],
       .construct (dataQName d) (ctorNameOf idx cExt) [pb0, pb1, pb2]] h out h') :
    ∃ q0 q1 q2 : V,
      Heap.Extends h h' ∧
      out = .construct (dataQName d) (ctorNameOf idx cExt) [q0, q1, q2] ∧
      RepLimbsC h' ((a0 : GLF) + (b0 : GLF)).val q0 ∧
      RepLimbsC h' ((a1 : GLF) + (b1 : GLF)).val q1 ∧
      RepLimbsC h' ((a2 : GLF) + (b2 : GLF)).val q2 := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv wfWrap
    (by rw [Lower.isPlainExpr_qualifyExprF]; rfl) ev
  rw [qualify_guardedExtAddBody] at body
  obtain ⟨h6, tail, ext6, k0⟩ := evalExtPrelude_world agree kw gw hnames ra0 ra1 ra2 rb0 rb1 rb2 body
  obtain ⟨vc0, _, evc0, k1⟩ := Gadgets.evalExpr_let_bind_inv k0
  obtain ⟨rfl, rfl⟩ := evalAddField evc0 (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl))
  obtain ⟨vc1, _, evc1, k2⟩ := Gadgets.evalExpr_let_bind_inv k1
  obtain ⟨rfl, rfl⟩ := evalAddField evc1 (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl))
  obtain ⟨vc2, _, evc2, k3⟩ := Gadgets.evalExpr_let_bind_inv k2
  obtain ⟨rfl, rfl⟩ := evalAddField evc2 (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl))
  let kc := KernelPrimContracts.ofWorld Gadgets.goldilocks_fieldCompatible kw
  obtain ⟨q0, q1, q2, extE, hout, hr0, hr1, hr2⟩ :=
    evalExtEpilogue_world agree kc k3 (by rfl) (by rfl) (by rfl)
  exact ⟨q0, q1, q2, ext6.trans extE, hout, hr0, hr1, hr2⟩

/-- Operational contract for `guardedExtSubBody` in an arbitrary `World GLF`. -/
theorem guarded_extSub_world {world : World GLF}
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    {fnName : String} {d idx : Nat} {cExt : Key.CtorKey} {aName bName : String}
    (hnames : extParamNamesOk aName bName = true)
    (wfWrap : Gadgets.WorldHasFn world fnName [aName, bName]
      (qualifyExprF GLF (guardedExtSubBody (dataName d) (ctorNameOf idx cExt) aName bName)))
    {a0 a1 a2 b0 b1 b2 : Nat} {pa0 pa1 pa2 pb0 pb1 pb2 out : V} {h h' : Heap GLF}
    (ra0 : RepLimbs h a0 pa0) (ra1 : RepLimbs h a1 pa1) (ra2 : RepLimbs h a2 pa2)
    (rb0 : RepLimbs h b0 pb0) (rb1 : RepLimbs h b1 pb1) (rb2 : RepLimbs h b2 pb2)
    (ev : EvalFn world fnName
      [.construct (dataQName d) (ctorNameOf idx cExt) [pa0, pa1, pa2],
       .construct (dataQName d) (ctorNameOf idx cExt) [pb0, pb1, pb2]] h out h') :
    ∃ q0 q1 q2 : V,
      Heap.Extends h h' ∧
      out = .construct (dataQName d) (ctorNameOf idx cExt) [q0, q1, q2] ∧
      RepLimbsC h' ((a0 : GLF) - (b0 : GLF)).val q0 ∧
      RepLimbsC h' ((a1 : GLF) - (b1 : GLF)).val q1 ∧
      RepLimbsC h' ((a2 : GLF) - (b2 : GLF)).val q2 := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv wfWrap
    (by rw [Lower.isPlainExpr_qualifyExprF]; rfl) ev
  rw [qualify_guardedExtSubBody] at body
  obtain ⟨h6, tail, ext6, k0⟩ := evalExtPrelude_world agree kw gw hnames ra0 ra1 ra2 rb0 rb1 rb2 body
  obtain ⟨vc0, _, evc0, k1⟩ := Gadgets.evalExpr_let_bind_inv k0
  obtain ⟨rfl, rfl⟩ := evalSubField evc0 (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl))
  obtain ⟨vc1, _, evc1, k2⟩ := Gadgets.evalExpr_let_bind_inv k1
  obtain ⟨rfl, rfl⟩ := evalSubField evc1 (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl))
  obtain ⟨vc2, _, evc2, k3⟩ := Gadgets.evalExpr_let_bind_inv k2
  obtain ⟨rfl, rfl⟩ := evalSubField evc2 (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl))
  let kc := KernelPrimContracts.ofWorld Gadgets.goldilocks_fieldCompatible kw
  obtain ⟨q0, q1, q2, extE, hout, hr0, hr1, hr2⟩ :=
    evalExtEpilogue_world agree kc k3 (by rfl) (by rfl) (by rfl)
  exact ⟨q0, q1, q2, ext6.trans extE, hout, hr0, hr1, hr2⟩

/-- Operational contract for `guardedExtMulBody` in an arbitrary `World GLF`. -/
theorem guarded_extMul_world {world : World GLF}
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    {fnName : String} {d idx : Nat} {cExt : Key.CtorKey} {aName bName : String}
    (hnames : extParamNamesOk aName bName = true)
    (wfWrap : Gadgets.WorldHasFn world fnName [aName, bName]
      (qualifyExprF GLF (guardedExtMulBody (dataName d) (ctorNameOf idx cExt) aName bName)))
    {a0 a1 a2 b0 b1 b2 : Nat} {pa0 pa1 pa2 pb0 pb1 pb2 out : V} {h h' : Heap GLF}
    (ra0 : RepLimbs h a0 pa0) (ra1 : RepLimbs h a1 pa1) (ra2 : RepLimbs h a2 pa2)
    (rb0 : RepLimbs h b0 pb0) (rb1 : RepLimbs h b1 pb1) (rb2 : RepLimbs h b2 pb2)
    (ev : EvalFn world fnName
      [.construct (dataQName d) (ctorNameOf idx cExt) [pa0, pa1, pa2],
       .construct (dataQName d) (ctorNameOf idx cExt) [pb0, pb1, pb2]] h out h') :
    ∃ q0 q1 q2 : V,
      Heap.Extends h h' ∧
      out = .construct (dataQName d) (ctorNameOf idx cExt) [q0, q1, q2] ∧
      RepLimbsC h' (extMulC0 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val q0 ∧
      RepLimbsC h' (extMulC1 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val q1 ∧
      RepLimbsC h' (extMulC2 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val q2 := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv wfWrap
    (by rw [Lower.isPlainExpr_qualifyExprF]; rfl) ev
  rw [qualify_guardedExtMulBody] at body
  obtain ⟨h6, tail, ext6, k0⟩ := evalExtPrelude_world agree kw gw hnames ra0 ra1 ra2 rb0 rb1 rb2 body
  obtain ⟨vv0, _, ev0, k1⟩ := Gadgets.evalExpr_let_bind_inv k0
  obtain ⟨rfl, rfl⟩ := evalMulField ev0 (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl))
  obtain ⟨vv1, _, ev1, k2⟩ := Gadgets.evalExpr_let_bind_inv k1
  obtain ⟨rfl, rfl⟩ := evalMulField ev1 (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl))
  obtain ⟨vv2, _, ev2, k3⟩ := Gadgets.evalExpr_let_bind_inv k2
  obtain ⟨rfl, rfl⟩ := evalMulField ev2 (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl))
  obtain ⟨vm01, _, evm01, k4⟩ := Gadgets.evalExpr_let_bind_inv k3
  obtain ⟨rfl, rfl⟩ := evalSubField evm01
    (fun _ _ e => evalSubField e
      (fun _ _ e => evalMulField e
        (fun _ _ e => evalAddField e (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl)))
        (fun _ _ e => evalAddField e (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl))))
      (fun _ _ => readVar (by rfl)))
    (fun _ _ => readVar (by rfl))
  obtain ⟨vm02, _, evm02, k5⟩ := Gadgets.evalExpr_let_bind_inv k4
  obtain ⟨rfl, rfl⟩ := evalSubField evm02
    (fun _ _ e => evalSubField e
      (fun _ _ e => evalMulField e
        (fun _ _ e => evalAddField e (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl)))
        (fun _ _ e => evalAddField e (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl))))
      (fun _ _ => readVar (by rfl)))
    (fun _ _ => readVar (by rfl))
  obtain ⟨vm12, _, evm12, k6⟩ := Gadgets.evalExpr_let_bind_inv k5
  obtain ⟨rfl, rfl⟩ := evalSubField evm12
    (fun _ _ e => evalSubField e
      (fun _ _ e => evalMulField e
        (fun _ _ e => evalAddField e (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl)))
        (fun _ _ e => evalAddField e (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl))))
      (fun _ _ => readVar (by rfl)))
    (fun _ _ => readVar (by rfl))
  obtain ⟨vc0, _, evc0, k7⟩ := Gadgets.evalExpr_let_bind_inv k6
  obtain ⟨rfl, rfl⟩ := evalAddField evc0 (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl))
  obtain ⟨vc1, _, evc1, k8⟩ := Gadgets.evalExpr_let_bind_inv k7
  obtain ⟨rfl, rfl⟩ := evalAddField evc1
    (fun _ _ e => evalAddField e (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl)))
    (fun _ _ => readVar (by rfl))
  obtain ⟨vc2, _, evc2, k9⟩ := Gadgets.evalExpr_let_bind_inv k8
  obtain ⟨rfl, rfl⟩ := evalAddField evc2
    (fun _ _ e => evalAddField e (fun _ _ => readVar (by rfl)) (fun _ _ => readVar (by rfl)))
    (fun _ _ => readVar (by rfl))
  let kc := KernelPrimContracts.ofWorld Gadgets.goldilocks_fieldCompatible kw
  obtain ⟨q0, q1, q2, extE, hout, hr0, hr1, hr2⟩ :=
    evalExtEpilogue_world agree kc k9 (by rfl) (by rfl) (by rfl)
  obtain ⟨hkar0, hkar1, hkar2⟩ :=
    karatsuba_eq_extMul (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)
  exact ⟨q0, q1, q2, ext6.trans extE, hout, hkar0 ▸ hr0, hkar1 ▸ hr1, hkar2 ▸ hr2⟩

/-! ## Section 3: Relative FIR Clock Bounds (`0, 1`) and Decidable Checkers -/

/-- Generic `BigChipSpec` builder for binary operations on an unboxed 3-limb `ExtGl` struct. -/
private theorem extBinaryBigChip {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {plan : BigNatPlan} {world : World GLF} {g : Fir.FunId} {chip : String}
    {d idx : Nat} {cExt : Key.CtorKey} {cOut : Fir.CtorInfo}
    {f0 f1 f2 : GLF → GLF → GLF → GLF → GLF → GLF → GLF}
    (L : ExtLimbLayout P cert plan d cExt idx)
    (hcOut : cOut.key = cExt)
    (hargs : ∀ fd, P.fun? g = some fd →
      paramBigReps cert plan (bigFast P cert) g fd = [.base (.data d), .base (.data d)])
    (hret : retBigRep cert plan (bigFast P cert) g = .base (.data d))
    (hexec : ∀ {a0 a1 a2 b0 b1 b2 : Nat} {pa0 pa1 pa2 pb0 pb1 pb2 out : V} {h h' : Heap GLF},
      RepLimbs h a0 pa0 → RepLimbs h a1 pa1 → RepLimbs h a2 pa2 →
      RepLimbs h b0 pb0 → RepLimbs h b1 pb1 → RepLimbs h b2 pb2 →
      EvalFn world chip
        [.construct (dataQName d) (ctorNameOf idx cExt) [pa0, pa1, pa2],
         .construct (dataQName d) (ctorNameOf idx cExt) [pb0, pb1, pb2]] h out h' →
      ∃ q0 q1 q2 : V,
        out = .construct (dataQName d) (ctorNameOf idx cExt) [q0, q1, q2] ∧
        RepLimbsC h' (f0 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val q0 ∧
        RepLimbsC h' (f1 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val q1 ∧
        RepLimbsC h' (f2 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val q2) :
    BigChipSpec P cert plan world g chip (fun vs v =>
      ∃ (ca cb : Fir.CtorInfo) (a0 a1 a2 b0 b1 b2 : Nat),
        ca.key = cExt ∧ cb.key = cExt ∧
        vs = [.ctor ca [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)],
              .ctor cb [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2)]] ∧
        v = .ctor cOut [
          .lit (.nat (f0 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val),
          .lit (.nat (f1 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val),
          .lit (.nat (f2 (a0 : GLF) (a1 : GLF) (a2 : GLF) (b0 : GLF) (b1 : GLF) (b2 : GLF)).val)]) := by
  constructor
  intro fd fdAt vs ws h out h' inputs _ call
  rw [hargs fd fdAt] at inputs
  cases inputs with
  | cons left tail =>
    cases tail with
    | cons right endArgs =>
      cases endArgs
      obtain ⟨ca, a0, a1, a2, pa0, pa1, pa2, hca, rfl, rfl, ra0, ra1, ra2⟩ := L.btvr_inv left
      obtain ⟨cb, b0, b1, b2, pb0, pb1, pb2, hcb, rfl, rfl, rb0, rb1, rb2⟩ := L.btvr_inv right
      obtain ⟨q0, q1, q2, rfl, hr0, hr1, hr2⟩ := hexec ra0 ra1 ra2 rb0 rb1 rb2 call
      refine ⟨_, ⟨ca, cb, a0, a1, a2, b0, b1, b2, hca, hcb, rfl, rfl⟩, ?_⟩
      rw [hret]
      exact L.btvr_mk hcOut hr0 hr1 hr2

/-- Relative FIR clock bound (`slope = 0`, `slack = 1`) for guarded `ExtGl` addition in an
arbitrary `World GLF` (including `InlineFuseDriverBridge.unfusedWorldExcept`). -/
theorem guardedExtAddRelative_world {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {plan : BigNatPlan} {world : World GLF} {g : Fir.FunId} {fd : Fir.Fun}
    {d idx : Nat} {cExt : Key.CtorKey} {aName bName : String}
    {isAdd : Fir.FunId → Bool}
    (hfun : P.fun? g = some fd)
    (hAdd : ∀ f a b, isAdd f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) + (b : GLF)).val))))
    (hmatch : matchesExtAdd isAdd cExt fd = true)
    (L : ExtLimbLayout P cert plan d cExt idx)
    (hargs : paramBigReps cert plan (bigFast P cert) g fd = [.base (.data d), .base (.data d)])
    (hret : retBigRep cert plan (bigFast P cert) g = .base (.data d))
    (hnames : extParamNamesOk aName bName = true)
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    (wfWrap : Gadgets.WorldHasFn world (qualified (funName g)) [aName, bName]
      (qualifyExprF GLF (guardedExtAddBody (dataName d) (ctorNameOf idx cExt) aName bName))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) 0 1 := by
  obtain ⟨cOut, hcOut, _, hrun⟩ := matchesExtAdd_sound hfun hAdd hmatch
  have chip := extBinaryBigChip (cOut := cOut)
    (f0 := fun a0 _ _ b0 _ _ => a0 + b0)
    (f1 := fun _ a1 _ _ b1 _ => a1 + b1)
    (f2 := fun _ _ a2 _ _ b2 => a2 + b2)
    L hcOut (fun fd' found => by rw [hfun] at found; cases found; exact hargs) hret
    (fun ra0 ra1 ra2 rb0 rb1 rb2 call => by
      obtain ⟨q0, q1, q2, _, hout, hr0, hr1, hr2⟩ :=
        guarded_extAdd_world agree kw gw hnames wfWrap ra0 ra1 ra2 rb0 rb1 rb2 call
      exact ⟨q0, q1, q2, hout, hr0, hr1, hr2⟩)
  apply BigBoundSoundRelative.ofChipAndBody chip.toBigChipSpecN
  · intro d' vs v spec
    obtain ⟨ca, cb, a0, a1, a2, b0, b1, b2, hca, hcb, rfl, rfl⟩ := spec
    exact ⟨2, by omega, hrun ca cb a0 a1 a2 b0 b1 b2 hca hcb⟩
  · intro _ _ _ _ _ ev
    exact ev

/-- Relative FIR clock bound (`slope = 0`, `slack = 1`) for guarded `ExtGl` subtraction in an
arbitrary `World GLF` (including `InlineFuseDriverBridge.unfusedWorldExcept`). -/
theorem guardedExtSubRelative_world {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {plan : BigNatPlan} {world : World GLF} {g : Fir.FunId} {fd : Fir.Fun}
    {d idx : Nat} {cExt : Key.CtorKey} {aName bName : String}
    {isSub : Fir.FunId → Bool}
    (hfun : P.fun? g = some fd)
    (hSub : ∀ f a b, isSub f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) - (b : GLF)).val))))
    (hmatch : matchesExtSub isSub cExt fd = true)
    (L : ExtLimbLayout P cert plan d cExt idx)
    (hargs : paramBigReps cert plan (bigFast P cert) g fd = [.base (.data d), .base (.data d)])
    (hret : retBigRep cert plan (bigFast P cert) g = .base (.data d))
    (hnames : extParamNamesOk aName bName = true)
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    (wfWrap : Gadgets.WorldHasFn world (qualified (funName g)) [aName, bName]
      (qualifyExprF GLF (guardedExtSubBody (dataName d) (ctorNameOf idx cExt) aName bName))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) 0 1 := by
  obtain ⟨cOut, hcOut, _, hrun⟩ := matchesExtSub_sound hfun hSub hmatch
  have chip := extBinaryBigChip (cOut := cOut)
    (f0 := fun a0 _ _ b0 _ _ => a0 - b0)
    (f1 := fun _ a1 _ _ b1 _ => a1 - b1)
    (f2 := fun _ _ a2 _ _ b2 => a2 - b2)
    L hcOut (fun fd' found => by rw [hfun] at found; cases found; exact hargs) hret
    (fun ra0 ra1 ra2 rb0 rb1 rb2 call => by
      obtain ⟨q0, q1, q2, _, hout, hr0, hr1, hr2⟩ :=
        guarded_extSub_world agree kw gw hnames wfWrap ra0 ra1 ra2 rb0 rb1 rb2 call
      exact ⟨q0, q1, q2, hout, hr0, hr1, hr2⟩)
  apply BigBoundSoundRelative.ofChipAndBody chip.toBigChipSpecN
  · intro d' vs v spec
    obtain ⟨ca, cb, a0, a1, a2, b0, b1, b2, hca, hcb, rfl, rfl⟩ := spec
    exact ⟨2, by omega, hrun ca cb a0 a1 a2 b0 b1 b2 hca hcb⟩
  · intro _ _ _ _ _ ev
    exact ev

/-- Relative FIR clock bound (`slope = 0`, `slack = 1`) for guarded `ExtGl` multiplication in an
arbitrary `World GLF` (including `InlineFuseDriverBridge.unfusedWorldExcept`). -/
theorem guardedExtMulRelative_world {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {plan : BigNatPlan} {world : World GLF} {g : Fir.FunId} {fd : Fir.Fun}
    {d idx : Nat} {cExt : Key.CtorKey} {aName bName : String}
    {isAdd isSub isMul : Fir.FunId → Bool}
    (hfun : P.fun? g = some fd)
    (hAdd : ∀ f a b, isAdd f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) + (b : GLF)).val))))
    (hSub : ∀ f a b, isSub f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) - (b : GLF)).val))))
    (hMul : ∀ f a b, isMul f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) * (b : GLF)).val))))
    (hmatch : matchesExtMul isAdd isSub isMul cExt fd = true)
    (L : ExtLimbLayout P cert plan d cExt idx)
    (hargs : paramBigReps cert plan (bigFast P cert) g fd = [.base (.data d), .base (.data d)])
    (hret : retBigRep cert plan (bigFast P cert) g = .base (.data d))
    (hnames : extParamNamesOk aName bName = true)
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    (wfWrap : Gadgets.WorldHasFn world (qualified (funName g)) [aName, bName]
      (qualifyExprF GLF (guardedExtMulBody (dataName d) (ctorNameOf idx cExt) aName bName))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) 0 1 := by
  obtain ⟨cOut, hcOut, _, hrun⟩ := matchesExtMul_sound hfun hAdd hSub hMul hmatch
  have chip := extBinaryBigChip (cOut := cOut)
    (f0 := extMulC0) (f1 := extMulC1) (f2 := extMulC2)
    L hcOut (fun fd' found => by rw [hfun] at found; cases found; exact hargs) hret
    (fun ra0 ra1 ra2 rb0 rb1 rb2 call => by
      obtain ⟨q0, q1, q2, _, hout, hr0, hr1, hr2⟩ :=
        guarded_extMul_world agree kw gw hnames wfWrap ra0 ra1 ra2 rb0 rb1 rb2 call
      exact ⟨q0, q1, q2, hout, hr0, hr1, hr2⟩)
  apply BigBoundSoundRelative.ofChipAndBody chip.toBigChipSpecN
  · intro d' vs v spec
    obtain ⟨ca, cb, a0, a1, a2, b0, b1, b2, hca, hcb, rfl, rfl⟩ := spec
    exact ⟨2, by omega, hrun ca cb a0 a1 a2 b0 b1 b2 hca hcb⟩
  · intro _ _ _ _ _ ev
    exact ev

/-! ### Decidable `On` checkers for `unfusedWorldExcept` / `fnsRun` -/

/-- Decidable check that a lowered `Lower.Fn` has the expected signature and guarded `ExtGl` body. -/
def checkExtWrapperFn (bodyOf : String → String → String → String → Lower.Expr)
    (g : Fir.FunId) (d idx : Nat) (cExt : Key.CtorKey) (lfn : Lower.Fn) : Bool :=
  match lfn.params with
  | [(a, tyA), (b, tyB)] =>
    lfn.name == funName g &&
    lfn.typeParams.isEmpty &&
    extParamNamesOk a b &&
    tyA == .named (dataName d) [] &&
    tyB == .named (dataName d) [] &&
    lfn.result == .named (dataName d) [] &&
    lfn.body == bodyOf (dataName d) (ctorNameOf idx cExt) a b
  | _ => false

/-- Decidable check for guarded `ExtGl` addition on `fnsRun` (for `unfusedWorldExcept`). -/
def checkGuardedExtAddOn (P : Fir.Program) (cert : Fir.Shape.ShapeCert) (plan : BigNatPlan)
    (fnsRun : List Lower.Fn) (isAdd : Fir.FunId → Bool)
    (g : Fir.FunId) (d idx : Nat) (cExt : Key.CtorKey) : Bool :=
  match P.fun? g, fnsRun.find? (·.name == funName g) with
  | some fd, some lfn =>
    matchesExtAdd isAdd cExt fd &&
    checkExtLimbLayout P cert plan d cExt idx &&
    decide (paramBigReps cert plan (bigFast P cert) g fd = [.base (.data d), .base (.data d)]) &&
    decide (retBigRep cert plan (bigFast P cert) g = .base (.data d)) &&
    checkExtWrapperFn guardedExtAddBody g d idx cExt lfn
  | _, _ => false

/-- Decidable check for guarded `ExtGl` subtraction on `fnsRun` (for `unfusedWorldExcept`). -/
def checkGuardedExtSubOn (P : Fir.Program) (cert : Fir.Shape.ShapeCert) (plan : BigNatPlan)
    (fnsRun : List Lower.Fn) (isSub : Fir.FunId → Bool)
    (g : Fir.FunId) (d idx : Nat) (cExt : Key.CtorKey) : Bool :=
  match P.fun? g, fnsRun.find? (·.name == funName g) with
  | some fd, some lfn =>
    matchesExtSub isSub cExt fd &&
    checkExtLimbLayout P cert plan d cExt idx &&
    decide (paramBigReps cert plan (bigFast P cert) g fd = [.base (.data d), .base (.data d)]) &&
    decide (retBigRep cert plan (bigFast P cert) g = .base (.data d)) &&
    checkExtWrapperFn guardedExtSubBody g d idx cExt lfn
  | _, _ => false

/-- Decidable check for guarded `ExtGl` multiplication on `fnsRun` (for `unfusedWorldExcept`). -/
def checkGuardedExtMulOn (P : Fir.Program) (cert : Fir.Shape.ShapeCert) (plan : BigNatPlan)
    (fnsRun : List Lower.Fn) (isAdd isSub isMul : Fir.FunId → Bool)
    (g : Fir.FunId) (d idx : Nat) (cExt : Key.CtorKey) : Bool :=
  match P.fun? g, fnsRun.find? (·.name == funName g) with
  | some fd, some lfn =>
    matchesExtMul isAdd isSub isMul cExt fd &&
    checkExtLimbLayout P cert plan d cExt idx &&
    decide (paramBigReps cert plan (bigFast P cert) g fd = [.base (.data d), .base (.data d)]) &&
    decide (retBigRep cert plan (bigFast P cert) g = .base (.data d)) &&
    checkExtWrapperFn guardedExtMulBody g d idx cExt lfn
  | _, _ => false

private theorem checkExtWrapperFn_spec {bodyOf : String → String → String → String → Lower.Expr}
    {g : Fir.FunId} {d idx : Nat} {cExt : Key.CtorKey} {lfn : Lower.Fn}
    (h : checkExtWrapperFn bodyOf g d idx cExt lfn = true) :
    ∃ a b,
      lfn.name = funName g ∧
      lfn.params.map Prod.fst = [a, b] ∧
      extParamNamesOk a b = true ∧
      lfn.body = bodyOf (dataName d) (ctorNameOf idx cExt) a b := by
  unfold checkExtWrapperFn at h
  cases hp : lfn.params with
  | nil => simp [hp] at h
  | cons p1 rest =>
    cases rest with
    | nil => simp [hp] at h
    | cons p2 rest2 =>
      cases rest2 with
      | cons _ _ => simp [hp] at h
      | nil =>
        rcases p1 with ⟨a, tyA⟩
        rcases p2 with ⟨b, tyB⟩
        simp only [hp, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨hname, _⟩, hnames⟩, _⟩, _⟩, _⟩, hbody⟩ := h
        exact ⟨a, b, hname, by simp, hnames, hbody⟩

theorem guardedExtAddRelative_of_checkOn {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {plan : BigNatPlan} {world : World GLF} {fnsRun : List Lower.Fn}
    {isAdd : Fir.FunId → Bool} {g : Fir.FunId} {d idx : Nat} {cExt : Key.CtorKey}
    (hAdd : ∀ f a b, isAdd f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) + (b : GLF)).val))))
    (hasFns : InlineFuseProof.WorldHasFns world fnsRun)
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    (hcheck : checkGuardedExtAddOn P cert plan fnsRun isAdd g d idx cExt = true) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) 0 1 := by
  unfold checkGuardedExtAddOn at hcheck
  cases hfun : P.fun? g with
  | none => simp [hfun] at hcheck
  | some fd =>
    cases hfind : fnsRun.find? (·.name == funName g) with
    | none => simp [hfun, hfind] at hcheck
    | some lfn =>
      simp only [hfun, hfind, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨⟨⟨hmatch, hlay⟩, hargs⟩, hret⟩, hwrap⟩ := hcheck
      obtain ⟨a, b, hname, hps, hnames, hbody⟩ := checkExtWrapperFn_spec hwrap
      have wf := hasFns lfn (List.mem_of_find?_eq_some hfind)
      rw [hname, hps, hbody] at wf
      exact guardedExtAddRelative_world hfun hAdd hmatch (extLimbLayout_of_check hlay)
        hargs hret hnames agree kw gw wf

theorem guardedExtSubRelative_of_checkOn {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {plan : BigNatPlan} {world : World GLF} {fnsRun : List Lower.Fn}
    {isSub : Fir.FunId → Bool} {g : Fir.FunId} {d idx : Nat} {cExt : Key.CtorKey}
    (hSub : ∀ f a b, isSub f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) - (b : GLF)).val))))
    (hasFns : InlineFuseProof.WorldHasFns world fnsRun)
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    (hcheck : checkGuardedExtSubOn P cert plan fnsRun isSub g d idx cExt = true) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) 0 1 := by
  unfold checkGuardedExtSubOn at hcheck
  cases hfun : P.fun? g with
  | none => simp [hfun] at hcheck
  | some fd =>
    cases hfind : fnsRun.find? (·.name == funName g) with
    | none => simp [hfun, hfind] at hcheck
    | some lfn =>
      simp only [hfun, hfind, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨⟨⟨hmatch, hlay⟩, hargs⟩, hret⟩, hwrap⟩ := hcheck
      obtain ⟨a, b, hname, hps, hnames, hbody⟩ := checkExtWrapperFn_spec hwrap
      have wf := hasFns lfn (List.mem_of_find?_eq_some hfind)
      rw [hname, hps, hbody] at wf
      exact guardedExtSubRelative_world hfun hSub hmatch (extLimbLayout_of_check hlay)
        hargs hret hnames agree kw gw wf

theorem guardedExtMulRelative_of_checkOn {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {plan : BigNatPlan} {world : World GLF} {fnsRun : List Lower.Fn}
    {isAdd isSub isMul : Fir.FunId → Bool} {g : Fir.FunId} {d idx : Nat} {cExt : Key.CtorKey}
    (hAdd : ∀ f a b, isAdd f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) + (b : GLF)).val))))
    (hSub : ∀ f a b, isSub f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) - (b : GLF)).val))))
    (hMul : ∀ f a b, isMul f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) * (b : GLF)).val))))
    (hasFns : InlineFuseProof.WorldHasFns world fnsRun)
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    (hcheck : checkGuardedExtMulOn P cert plan fnsRun isAdd isSub isMul g d idx cExt = true) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) 0 1 := by
  unfold checkGuardedExtMulOn at hcheck
  cases hfun : P.fun? g with
  | none => simp [hfun] at hcheck
  | some fd =>
    cases hfind : fnsRun.find? (·.name == funName g) with
    | none => simp [hfun, hfind] at hcheck
    | some lfn =>
      simp only [hfun, hfind, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨⟨⟨hmatch, hlay⟩, hargs⟩, hret⟩, hwrap⟩ := hcheck
      obtain ⟨a, b, hname, hps, hnames, hbody⟩ := checkExtWrapperFn_spec hwrap
      have wf := hasFns lfn (List.mem_of_find?_eq_some hfind)
      rw [hname, hps, hbody] at wf
      exact guardedExtMulRelative_world hfun hAdd hSub hMul hmatch (extLimbLayout_of_check hlay)
        hargs hret hnames agree kw gw wf

/-! ### Decidable `Source` checkers via `World.checkFunction` -/

abbrev wrapperExtAddFn (g : Fir.FunId) (d idx : Nat) (cExt : Key.CtorKey)
    (aName bName : String) : Lower.Fn :=
  { name := funName g
    params := [(aName, .named (dataName d) []), (bName, .named (dataName d) [])]
    result := .named (dataName d) []
    isInline := false
    body := guardedExtAddBody (dataName d) (ctorNameOf idx cExt) aName bName }

abbrev wrapperExtSubFn (g : Fir.FunId) (d idx : Nat) (cExt : Key.CtorKey)
    (aName bName : String) : Lower.Fn :=
  { name := funName g
    params := [(aName, .named (dataName d) []), (bName, .named (dataName d) [])]
    result := .named (dataName d) []
    isInline := false
    body := guardedExtSubBody (dataName d) (ctorNameOf idx cExt) aName bName }

abbrev wrapperExtMulFn (g : Fir.FunId) (d idx : Nat) (cExt : Key.CtorKey)
    (aName bName : String) : Lower.Fn :=
  { name := funName g
    params := [(aName, .named (dataName d) []), (bName, .named (dataName d) [])]
    result := .named (dataName d) []
    isInline := false
    body := guardedExtMulBody (dataName d) (ctorNameOf idx cExt) aName bName }

def checkGuardedExtAdd (s : Source GLF) (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (plan : BigNatPlan) (isAdd : Fir.FunId → Bool)
    (g : Fir.FunId) (d idx : Nat) (cExt : Key.CtorKey) (aName bName : String) (fuel : Nat) : Bool :=
  match P.fun? g with
  | some fd =>
    matchesExtAdd isAdd cExt fd &&
    checkExtLimbLayout P cert plan d cExt idx &&
    decide (paramBigReps cert plan (bigFast P cert) g fd = [.base (.data d), .base (.data d)]) &&
    decide (retBigRep cert plan (bigFast P cert) g = .base (.data d)) &&
    extParamNamesOk aName bName &&
    NativeGlBytesProof.checkAgreement s fuel &&
    KernelPrimSpec.checkKernelPrimWorld s &&
    GlLimbPrimProof.checkGlToFieldPrim s &&
    World.checkFunction s (wrapperExtAddFn g d idx cExt aName bName)
  | none => false

def checkGuardedExtSub (s : Source GLF) (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (plan : BigNatPlan) (isSub : Fir.FunId → Bool)
    (g : Fir.FunId) (d idx : Nat) (cExt : Key.CtorKey) (aName bName : String) (fuel : Nat) : Bool :=
  match P.fun? g with
  | some fd =>
    matchesExtSub isSub cExt fd &&
    checkExtLimbLayout P cert plan d cExt idx &&
    decide (paramBigReps cert plan (bigFast P cert) g fd = [.base (.data d), .base (.data d)]) &&
    decide (retBigRep cert plan (bigFast P cert) g = .base (.data d)) &&
    extParamNamesOk aName bName &&
    NativeGlBytesProof.checkAgreement s fuel &&
    KernelPrimSpec.checkKernelPrimWorld s &&
    GlLimbPrimProof.checkGlToFieldPrim s &&
    World.checkFunction s (wrapperExtSubFn g d idx cExt aName bName)
  | none => false

def checkGuardedExtMul (s : Source GLF) (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (plan : BigNatPlan) (isAdd isSub isMul : Fir.FunId → Bool)
    (g : Fir.FunId) (d idx : Nat) (cExt : Key.CtorKey) (aName bName : String) (fuel : Nat) : Bool :=
  match P.fun? g with
  | some fd =>
    matchesExtMul isAdd isSub isMul cExt fd &&
    checkExtLimbLayout P cert plan d cExt idx &&
    decide (paramBigReps cert plan (bigFast P cert) g fd = [.base (.data d), .base (.data d)]) &&
    decide (retBigRep cert plan (bigFast P cert) g = .base (.data d)) &&
    extParamNamesOk aName bName &&
    NativeGlBytesProof.checkAgreement s fuel &&
    KernelPrimSpec.checkKernelPrimWorld s &&
    GlLimbPrimProof.checkGlToFieldPrim s &&
    World.checkFunction s (wrapperExtMulFn g d idx cExt aName bName)
  | none => false

theorem guardedExtAddRelative {s : Source GLF} {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {plan : BigNatPlan} {isAdd : Fir.FunId → Bool}
    {g : Fir.FunId} {d idx : Nat} {cExt : Key.CtorKey} {aName bName : String} {fuel : Nat}
    (hAdd : ∀ f a b, isAdd f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) + (b : GLF)).val))))
    (hcheck : checkGuardedExtAdd s P cert plan isAdd g d idx cExt aName bName fuel = true) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) 0 1 := by
  unfold checkGuardedExtAdd at hcheck
  cases hfun : P.fun? g with
  | none => simp [hfun] at hcheck
  | some fd =>
    simp only [hfun, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmatch, hlay⟩, hargs⟩, hret⟩, hnames⟩, hbytes⟩, hkern⟩, hgl⟩, hwrap⟩ := hcheck
    exact guardedExtAddRelative_world hfun hAdd hmatch (extLimbLayout_of_check hlay) hargs hret hnames
      (NativeGlBytesProof.agreement_of_check hbytes)
      (KernelPrimSpec.kernelPrimWorld_of_check Gadgets.goldilocks_fieldCompatible hkern)
      (GlLimbPrimProof.glToFieldWorld_of_check hgl)
      (World.worldHasFn_of_check s (by simp [qualified, Lower.moduleName, String.toList_append]) hwrap)

theorem guardedExtSubRelative {s : Source GLF} {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {plan : BigNatPlan} {isSub : Fir.FunId → Bool}
    {g : Fir.FunId} {d idx : Nat} {cExt : Key.CtorKey} {aName bName : String} {fuel : Nat}
    (hSub : ∀ f a b, isSub f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) - (b : GLF)).val))))
    (hcheck : checkGuardedExtSub s P cert plan isSub g d idx cExt aName bName fuel = true) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) 0 1 := by
  unfold checkGuardedExtSub at hcheck
  cases hfun : P.fun? g with
  | none => simp [hfun] at hcheck
  | some fd =>
    simp only [hfun, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmatch, hlay⟩, hargs⟩, hret⟩, hnames⟩, hbytes⟩, hkern⟩, hgl⟩, hwrap⟩ := hcheck
    exact guardedExtSubRelative_world hfun hSub hmatch (extLimbLayout_of_check hlay) hargs hret hnames
      (NativeGlBytesProof.agreement_of_check hbytes)
      (KernelPrimSpec.kernelPrimWorld_of_check Gadgets.goldilocks_fieldCompatible hkern)
      (GlLimbPrimProof.glToFieldWorld_of_check hgl)
      (World.worldHasFn_of_check s (by simp [qualified, Lower.moduleName, String.toList_append]) hwrap)

theorem guardedExtMulRelative {s : Source GLF} {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {plan : BigNatPlan} {isAdd isSub isMul : Fir.FunId → Bool}
    {g : Fir.FunId} {d idx : Nat} {cExt : Key.CtorKey} {aName bName : String} {fuel : Nat}
    (hAdd : ∀ f a b, isAdd f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) + (b : GLF)).val))))
    (hSub : ∀ f a b, isSub f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) - (b : GLF)).val))))
    (hMul : ∀ f a b, isMul f = true →
      Fir.run P 1 f [.lit (.nat a), .lit (.nat b)] =
        .ok (.lit (.nat (((a : GLF) * (b : GLF)).val))))
    (hcheck : checkGuardedExtMul s P cert plan isAdd isSub isMul g d idx cExt aName bName fuel = true) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) 0 1 := by
  unfold checkGuardedExtMul at hcheck
  cases hfun : P.fun? g with
  | none => simp [hfun] at hcheck
  | some fd =>
    simp only [hfun, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmatch, hlay⟩, hargs⟩, hret⟩, hnames⟩, hbytes⟩, hkern⟩, hgl⟩, hwrap⟩ := hcheck
    exact guardedExtMulRelative_world hfun hAdd hSub hMul hmatch (extLimbLayout_of_check hlay)
      hargs hret hnames
      (NativeGlBytesProof.agreement_of_check hbytes)
      (KernelPrimSpec.kernelPrimWorld_of_check Gadgets.goldilocks_fieldCompatible hkern)
      (GlLimbPrimProof.glToFieldWorld_of_check hgl)
      (World.worldHasFn_of_check s (by simp [qualified, Lower.moduleName, String.toList_append]) hwrap)

/-! ## Section 4: Concrete Matcher Controls and Axiom Locks -/

private def sampleExtKey : Key.CtorKey := .src 7

private def sampleExtCtor : Fir.CtorInfo :=
  { key := sampleExtKey, tag := 0, nobj := 3, fieldKinds := [.shared, .shared, .shared] }

private def sampleExtAddFun : Fir.Fun :=
  { key := .const 10 []
    params := [(0, .tobj), (1, .tobj)]
    body :=
      .bind 2 (.proj 0 sampleExtKey 0) <|
      .bind 3 (.proj 1 sampleExtKey 0) <|
      .bind 4 (.call 0 [.var 2, .var 3]) <|
      .bind 5 (.proj 0 sampleExtKey 1) <|
      .bind 6 (.proj 1 sampleExtKey 1) <|
      .bind 7 (.call 0 [.var 5, .var 6]) <|
      .bind 8 (.proj 0 sampleExtKey 2) <|
      .bind 9 (.proj 1 sampleExtKey 2) <|
      .bind 10 (.call 0 [.var 8, .var 9]) <|
      .bind 11 (.ctor sampleExtCtor [.var 4, .var 7, .var 10]) <|
      .ret (.var 11) }

private def sampleExtSubFun : Fir.Fun :=
  { key := .const 11 []
    params := [(0, .tobj), (1, .tobj)]
    body :=
      .case 0 [.mk sampleExtKey (
        .case 1 [.mk sampleExtKey (
          .bind 2 (.proj 0 sampleExtKey 0) <|
          .bind 3 (.proj 1 sampleExtKey 0) <|
          .bind 4 (.call 1 [.var 2, .var 3]) <|
          .bind 5 (.proj 0 sampleExtKey 1) <|
          .bind 6 (.proj 1 sampleExtKey 1) <|
          .bind 7 (.call 1 [.var 5, .var 6]) <|
          .bind 8 (.proj 0 sampleExtKey 2) <|
          .bind 9 (.proj 1 sampleExtKey 2) <|
          .bind 10 (.call 1 [.var 8, .var 9]) <|
          .bind 11 (.ctor sampleExtCtor [.var 4, .var 7, .var 10]) <|
          .ret (.var 11))] none)] none }

private def sampleExtMulFun : Fir.Fun :=
  { key := .const 12 []
    params := [(0, .tobj), (1, .tobj)]
    body :=
      .bind 2 (.proj 0 sampleExtKey 0) <|
      .bind 3 (.proj 0 sampleExtKey 1) <|
      .bind 4 (.proj 0 sampleExtKey 2) <|
      .bind 5 (.proj 1 sampleExtKey 0) <|
      .bind 6 (.proj 1 sampleExtKey 1) <|
      .bind 7 (.proj 1 sampleExtKey 2) <|
      .bind 8 (.call 2 [.var 2, .var 5]) <|
      .bind 9 (.call 2 [.var 3, .var 6]) <|
      .bind 10 (.call 2 [.var 4, .var 7]) <|
      .bind 11 (.call 0 [.var 2, .var 3]) <|
      .bind 12 (.call 0 [.var 5, .var 6]) <|
      .bind 13 (.call 2 [.var 11, .var 12]) <|
      .bind 14 (.call 1 [.var 13, .var 8]) <|
      .bind 15 (.call 1 [.var 14, .var 9]) <|
      .bind 16 (.call 0 [.var 2, .var 4]) <|
      .bind 17 (.call 0 [.var 5, .var 7]) <|
      .bind 18 (.call 2 [.var 16, .var 17]) <|
      .bind 19 (.call 1 [.var 18, .var 8]) <|
      .bind 20 (.call 1 [.var 19, .var 10]) <|
      .bind 21 (.call 0 [.var 3, .var 4]) <|
      .bind 22 (.call 0 [.var 6, .var 7]) <|
      .bind 23 (.call 2 [.var 21, .var 22]) <|
      .bind 24 (.call 1 [.var 23, .var 9]) <|
      .bind 25 (.call 1 [.var 24, .var 10]) <|
      .bind 26 (.call 0 [.var 8, .var 25]) <|
      .bind 27 (.call 0 [.var 15, .var 25]) <|
      .bind 28 (.call 0 [.var 27, .var 10]) <|
      .bind 29 (.call 0 [.var 20, .var 9]) <|
      .bind 30 (.call 0 [.var 29, .var 10]) <|
      .bind 31 (.ctor sampleExtCtor [.var 26, .var 28, .var 30]) <|
      .ret (.var 31) }

#guard matchesExtAdd (· == 0) sampleExtKey sampleExtAddFun == true
#guard matchesExtAdd (· == 0) sampleExtKey sampleExtSubFun == false
#guard matchesExtSub (· == 1) sampleExtKey sampleExtSubFun == true
#guard matchesExtSub (· == 1) sampleExtKey sampleExtAddFun == false
#guard matchesExtMul (· == 0) (· == 1) (· == 2) sampleExtKey sampleExtMulFun == true
#guard matchesExtMul (· == 0) (· == 1) (· == 2) sampleExtKey sampleExtAddFun == false

/-- info: 'IxCC.AiurBackend.BigNatExtGlProof.matchesExtAdd_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms matchesExtAdd_sound

/-- info: 'IxCC.AiurBackend.BigNatExtGlProof.matchesExtSub_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms matchesExtSub_sound

/-- info: 'IxCC.AiurBackend.BigNatExtGlProof.matchesExtMul_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms matchesExtMul_sound

/-- info: 'IxCC.AiurBackend.BigNatExtGlProof.guarded_extAdd_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guarded_extAdd_world

/-- info: 'IxCC.AiurBackend.BigNatExtGlProof.guarded_extSub_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guarded_extSub_world

/-- info: 'IxCC.AiurBackend.BigNatExtGlProof.guarded_extMul_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guarded_extMul_world

/-- info: 'IxCC.AiurBackend.BigNatExtGlProof.guardedExtAddRelative_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedExtAddRelative_world

/-- info: 'IxCC.AiurBackend.BigNatExtGlProof.guardedExtSubRelative_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedExtSubRelative_world

/-- info: 'IxCC.AiurBackend.BigNatExtGlProof.guardedExtMulRelative_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedExtMulRelative_world

/-- info: 'IxCC.AiurBackend.BigNatExtGlProof.guardedExtAddRelative_of_checkOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedExtAddRelative_of_checkOn

/-- info: 'IxCC.AiurBackend.BigNatExtGlProof.guardedExtSubRelative_of_checkOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedExtSubRelative_of_checkOn

/-- info: 'IxCC.AiurBackend.BigNatExtGlProof.guardedExtMulRelative_of_checkOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedExtMulRelative_of_checkOn

/-- info: 'IxCC.AiurBackend.BigNatExtGlProof.guardedExtAddRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedExtAddRelative

/-- info: 'IxCC.AiurBackend.BigNatExtGlProof.guardedExtSubRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedExtSubRelative

/-- info: 'IxCC.AiurBackend.BigNatExtGlProof.guardedExtMulRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedExtMulRelative

end IxCC.AiurBackend.BigNatExtGlProof
