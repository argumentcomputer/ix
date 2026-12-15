import IxCCAiur.GlLimbPrimProof
import IxCC.Src.Proof.NatMap

/-! # Guarded Goldilocks limb subtraction soundness and relative FIR clock bound

Certifies the `GlLimbPrim::to_field`-based Goldilocks limb-subtraction wrapper
(`GoldilocksLimbMul.guardedSubBody`):

1. **FIR matcher (`matchesSub`, `matchesSub_sound`)**: Recognizes straight-line FIR bodies
   computing Goldilocks modular subtraction (`(a + p - b % p) % p` as in `StarkWire.glSub`,
   as well as `(a % p + p - b % p) % p` and `(a + (p - b % p)) % p` across operand and
   binding orderings) and proves exact agreement with `((a : GLF) - (b : GLF)).val`.
2. **Wrapper soundness (`guarded_sub_world`)**: Reuses `GlLimbPrimProof.toField_world` and
   `GlLimbPrimProof.fastEncodeVar_world` to prove that `guardedSubBody` evaluates to the
   canonical `RepLimbsC` representative of `((a : GLF) - (b : GLF)).val` for arbitrary
   natural inputs `a, b` with no separate fallback function required.
3. **Relative FIR clock bound (`checkGuardedSubOn`, `guardedSubRelative_world`,
   `guardedSubRelative_of_checkOn`, `checkGuardedSubBindingOn`,
   `guardedSubRelative_of_bindingOn`)**: Produces `BigBoundSoundRelative P cert plan world g
   (qualified (funName g)) 0 0` for both direct `Source GLF` worlds and world-transferred
   `unfusedWorldExcept` worlds. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatGlSubProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Transfer
open CompressionIntrinsicsProof (GLF)
open Fir (Program FunId)
open Fir.Shape (ShapeCert)
open Lower (qualified funName qualifyExprF)
open GoldilocksLimbMul
open KernelPrimSpec (RepLimbs RepLimbsC KernelPrimWorld KernelPrimContracts)
open NativeGlBytesProof (byteNames)
open BigNatLower (BigNatPlan)
open BigNatWholeProof BigNatChainBridge

/-! ## Modular arithmetic bridge -/

theorem glPrime_pos : 0 < StarkWire.glPrime := by decide

theorem glSub_eq_zmod_val (a b : Nat) :
    StarkWire.glSub a b = ((a : GLF) - (b : GLF)).val := by
  have hmod : StarkWire.glPrime = CompressionIntrinsicsProof.glModulus := rfl
  have hb : b % StarkWire.glPrime < StarkWire.glPrime := Nat.mod_lt b glPrime_pos
  have hcast : ((StarkWire.glSub a b : Nat) : GLF) = (a : GLF) - (b : GLF) := by
    unfold StarkWire.glSub
    rw [hmod, ZMod.natCast_mod]
    have hadd : (a + CompressionIntrinsicsProof.glModulus - b % CompressionIntrinsicsProof.glModulus) +
        b % CompressionIntrinsicsProof.glModulus = a + CompressionIntrinsicsProof.glModulus := by
      rw [← hmod]; omega
    have hc := congrArg (Nat.cast : Nat → GLF) hadd
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod] at hc
    exact eq_sub_of_add_eq hc
  have hlt : StarkWire.glSub a b < CompressionIntrinsicsProof.glModulus := Nat.mod_lt _ glPrime_pos
  rw [← hcast]
  exact (ZMod.val_natCast_of_lt hlt).symm

theorem glSub_modLeft_eq (a b : Nat) :
    (a % StarkWire.glPrime + StarkWire.glPrime - b % StarkWire.glPrime) % StarkWire.glPrime =
      StarkWire.glSub a b := by
  have hb : b % StarkWire.glPrime < StarkWire.glPrime := Nat.mod_lt b glPrime_pos
  unfold StarkWire.glSub
  have h1 : a % StarkWire.glPrime + StarkWire.glPrime - b % StarkWire.glPrime =
      a % StarkWire.glPrime + (StarkWire.glPrime - b % StarkWire.glPrime) := by omega
  have h2 : a + StarkWire.glPrime - b % StarkWire.glPrime =
      a + (StarkWire.glPrime - b % StarkWire.glPrime) := by omega
  rw [h1, h2, Nat.mod_add_mod]

/-! ## Decidable FIR matcher for Goldilocks subtraction -/

private inductive Term where
  | left
  | right
  | modulus
  | leftMod
  | rightMod
  | leftPlusP
  | leftModPlusP
  | pMinusRightMod
  | diff
  | diffMod
  | residue
  deriving BEq

private instance : LawfulBEq Term where
  rfl := by intro t; cases t <;> rfl
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | contradiction

private def readArg (env : List (Fir.Var × Term)) : Fir.Arg → Option Term
  | .var v => (env.find? (·.1 == v)).map Prod.snd
  | .lit (.nat n) => if n == FieldLower.goldilocksModulus then some .modulus else none
  | _ => none

private def readMod (tu : Term) : Option Term :=
  if tu == .left then some .leftMod
  else if tu == .right then some .rightMod
  else if tu == .diff || tu == .diffMod || tu == .residue then some .residue
  else none

private def readAdd (tu tv : Term) : Option Term :=
  if (tu == .left && tv == .modulus) || (tu == .modulus && tv == .left) then some .leftPlusP
  else if (tu == .leftMod && tv == .modulus) || (tu == .modulus && tv == .leftMod) then some .leftModPlusP
  else if (tu == .left && tv == .pMinusRightMod) || (tu == .pMinusRightMod && tv == .left) then some .diff
  else if (tu == .leftMod && tv == .pMinusRightMod) || (tu == .pMinusRightMod && tv == .leftMod) then some .diffMod
  else none

private def readSub (tu tv : Term) : Option Term :=
  if tu == .leftPlusP && tv == .rightMod then some .diff
  else if tu == .leftModPlusP && tv == .rightMod then some .diffMod
  else if tu == .modulus && tv == .rightMod then some .pMinusRightMod
  else none

private def readRhs (env : List (Fir.Var × Term)) : Fir.Rhs → Option Term
  | .arg a => readArg env a
  | .prim .natMod [u, v] =>
    if readArg env v == some .modulus then
      (readArg env u).bind readMod
    else none
  | .prim .natAdd [u, v] =>
    match readArg env u, readArg env v with
    | some tu, some tv => readAdd tu tv
    | _, _ => none
  | .prim .natSub [u, v] =>
    match readArg env u, readArg env v with
    | some tu, some tv => readSub tu tv
    | _, _ => none
  | _ => none

private def matchesCode (env : List (Fir.Var × Term)) : Fir.Code → Bool
  | .bind x rhs k =>
    match readRhs env rhs with
    | some t => matchesCode ((x, t) :: env) k
    | none => false
  | .ret a => readArg env a == some .residue
  | _ => false

/-- Decidable matcher accepting straight-line FIR definitions of Goldilocks subtraction modulo
`p_GL = 2^64 - 2^32 + 1` (covering `StarkWire.glSub` and equivalent `natMod`/`natAdd`/`natSub`
orderings). -/
def matchesSub (fd : Fir.Fun) : Bool :=
  match fd.params with
  | [(a, _), (b, _)] => a != b && matchesCode [(a, .left), (b, .right)] fd.body
  | _ => false

private def termVal (a b : Nat) : Term → Nat
  | .left => a
  | .right => b
  | .modulus => StarkWire.glPrime
  | .leftMod => a % StarkWire.glPrime
  | .rightMod => b % StarkWire.glPrime
  | .leftPlusP => a + StarkWire.glPrime
  | .leftModPlusP => a % StarkWire.glPrime + StarkWire.glPrime
  | .pMinusRightMod => StarkWire.glPrime - b % StarkWire.glPrime
  | .diff => a + StarkWire.glPrime - b % StarkWire.glPrime
  | .diffMod => a % StarkWire.glPrime + StarkWire.glPrime - b % StarkWire.glPrime
  | .residue => StarkWire.glSub a b

private def EnvOk (a b : Nat) (terms : List (Fir.Var × Term)) (env : Fir.Env) : Prop :=
  ∀ v t, (terms.find? (·.1 == v)).map Prod.snd = some t →
    env.get? v = some (.lit (.nat (termVal a b t)))

private theorem envOk_extend {a b : Nat} {terms : List (Fir.Var × Term)} {env : Fir.Env}
    (ok : EnvOk a b terms env) (x : Fir.Var) (t : Term) :
    EnvOk a b ((x, t) :: terms) (env.insert x (.lit (.nat (termVal a b t)))) := by
  intro v u lookup
  by_cases eq : v = x
  · subst v
    have same : t = u := by simpa using lookup
    subst u
    exact Src.NatMap.get?_insert_self _ _ _
  · have rest : (terms.find? (·.1 == v)).map Prod.snd = some u := by
      simpa [Ne.symm eq] using lookup
    exact (Src.NatMap.get?_insert_ne _ _ eq).trans (ok v u rest)

private theorem readArg_value {a b : Nat} {terms : List (Fir.Var × Term)} {env : Fir.Env}
    (ok : EnvOk a b terms env) {arg : Fir.Arg} {t : Term} (matched : readArg terms arg = some t) :
    arg.eval env = some (.lit (.nat (termVal a b t))) := by
  cases arg with
  | var v => exact ok v t matched
  | erased => contradiction
  | lit lit =>
    cases lit with
    | str _ => contradiction
    | nat n =>
      by_cases h : n = FieldLower.goldilocksModulus
      · simp [readArg, h] at matched
        subst t n
        rfl
      · simp [readArg, h] at matched

private theorem readMod_val (a b : Nat) {tu t : Term} (h : readMod tu = some t) :
    termVal a b tu % StarkWire.glPrime = termVal a b t := by
  unfold readMod at h
  split at h
  · next hc => cases h; rw [beq_iff_eq.mp hc]; rfl
  · split at h
    · next hc => cases h; rw [beq_iff_eq.mp hc]; rfl
    · split at h
      · next hc =>
        cases h
        simp only [Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with (rfl | rfl) | rfl
        · rfl
        · exact glSub_modLeft_eq a b
        · exact Nat.mod_eq_of_lt (Nat.mod_lt _ glPrime_pos)
      · cases h

private theorem readAdd_val (a b : Nat) {tu tv t : Term} (h : readAdd tu tv = some t) :
    termVal a b tu + termVal a b tv = termVal a b t := by
  have hb : b % StarkWire.glPrime < StarkWire.glPrime := Nat.mod_lt b glPrime_pos
  unfold readAdd at h
  split at h
  · next hc =>
    cases h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · dsimp only [termVal]; omega
  · split at h
    · next hc =>
      cases h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · dsimp only [termVal]; omega
    · split at h
      · next hc =>
        cases h
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp only [termVal]; omega)
      · split at h
        · next hc =>
          cases h
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp only [termVal]; omega)
        · cases h

private theorem readSub_val (a b : Nat) {tu tv t : Term} (h : readSub tu tv = some t) :
    termVal a b tu - termVal a b tv = termVal a b t := by
  unfold readSub at h
  split at h
  · next hc =>
    cases h
    obtain ⟨rfl, rfl⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hc
    rfl
  · split at h
    · next hc =>
      cases h
      obtain ⟨rfl, rfl⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hc
      rfl
    · split at h
      · next hc =>
        cases h
        obtain ⟨rfl, rfl⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hc
        rfl
      · cases h

private theorem readRhs_value {a b : Nat} {terms : List (Fir.Var × Term)} {env : Fir.Env}
    (P : Fir.Program) (ok : EnvOk a b terms env) {rhs : Fir.Rhs} {t : Term}
    (matched : readRhs terms rhs = some t) :
    Fir.evalRhs P env rhs = .ok (.lit (.nat (termVal a b t))) := by
  unfold readRhs at matched
  split at matched
  · rename_i arg
    simp only [Fir.evalRhs, readArg_value ok matched]
    rfl
  · rename_i u v
    split at matched
    · next hv =>
      have hv' : readArg terms v = some .modulus := beq_iff_eq.mp hv
      cases hu : readArg terms u with
      | none => simp [hu] at matched
      | some tu =>
        rw [hu] at matched
        have hm : readMod tu = some t := by simpa using matched
        simp only [Fir.evalRhs, Fir.evalArgs, readArg_value ok hu, readArg_value ok hv']
        exact congrArg (fun n => Sem.Result.ok (Fir.Val.lit (Lam.Lit.nat n))) (readMod_val a b hm)
    · cases matched
  · rename_i u v
    cases hu : readArg terms u with
    | none => simp [hu] at matched
    | some tu =>
      cases hv : readArg terms v with
      | none => simp [hu, hv] at matched
      | some tv =>
        rw [hu, hv] at matched
        simp only [Fir.evalRhs, Fir.evalArgs, readArg_value ok hu, readArg_value ok hv]
        exact congrArg (fun n => Sem.Result.ok (Fir.Val.lit (Lam.Lit.nat n))) (readAdd_val a b matched)
  · rename_i u v
    cases hu : readArg terms u with
    | none => simp [hu] at matched
    | some tu =>
      cases hv : readArg terms v with
      | none => simp [hu, hv] at matched
      | some tv =>
        rw [hu, hv] at matched
        simp only [Fir.evalRhs, Fir.evalArgs, readArg_value ok hu, readArg_value ok hv]
        exact congrArg (fun n => Sem.Result.ok (Fir.Val.lit (Lam.Lit.nat n))) (readSub_val a b matched)
  · cases matched

private theorem matchedCode {a b : Nat} (P : Fir.Program) (k : Nat)
    (terms : List (Fir.Var × Term)) (env : Fir.Env) (ok : EnvOk a b terms env) :
    ∀ code, matchesCode terms code = true →
      Fir.eval P k env [] code = .ok (.lit (.nat (StarkWire.glSub a b)))
  | .bind x rhs tail, h => by
    cases hr : readRhs terms rhs with
    | none => simp [matchesCode, hr] at h
    | some t =>
      have ht : matchesCode ((x, t) :: terms) tail = true := by simpa [matchesCode, hr] using h
      have value := readRhs_value P ok hr
      have rest := matchedCode P k _ _ (envOk_extend ok x t) tail ht
      cases rhs <;> first | contradiction | simpa only [Fir.eval, value] using rest
  | .ret arg, h => by
    have ha : readArg terms arg = some Term.residue := beq_iff_eq.mp h
    rw [Fir.eval, readArg_value ok ha]
    rfl
  | .jp .., h | .case .., h | .jmp .., h | .tcall .., h | .trap, h => by contradiction
termination_by code => sizeOf code

theorem matchesSub_sound_glSub {P : Fir.Program} {fid : Fir.FunId} {fd : Fir.Fun}
    (source : P.fun? fid = some fd) (accepted : matchesSub fd = true) (a b fuel : Nat) :
    Fir.run P (fuel + 1) fid [.lit (.nat a), .lit (.nat b)] =
      .ok (.lit (.nat (StarkWire.glSub a b))) := by
  unfold matchesSub at accepted
  split at accepted <;> try contradiction
  next x xm y ym params =>
    simp only [Bool.and_eq_true, bne_iff_ne] at accepted
    obtain ⟨distinct, matched⟩ := accepted
    rw [Fir.run, Fir.evalCall, source]
    simp only [params, List.length_cons, List.length_nil, ↓reduceIte, List.map_cons, List.map_nil]
    apply matchedCode _ _ _ _ _ _ matched
    intro v t look
    by_cases left : v = x
    · subst v
      have eq : Term.left = t := by simpa using look
      subst t
      simp [Fir.bindAll, Src.NatMap.get?_insert, distinct, termVal]
    · by_cases right : v = y
      · subst v
        have eq : Term.right = t := by simpa [distinct] using look
        subst t
        simp [Fir.bindAll, Src.NatMap.get?_insert, termVal]
      · simp [Ne.symm left, Ne.symm right] at look

/-- Every FIR function accepted by `matchesSub` evaluates in one tick to
`((a : GLF) - (b : GLF)).val` for all natural inputs `a, b`. -/
theorem matchesSub_sound {P : Fir.Program} {fid : Fir.FunId} {fd : Fir.Fun}
    (source : P.fun? fid = some fd) (accepted : matchesSub fd = true) (a b : Nat) :
    Fir.run P 1 fid [.lit (.nat a), .lit (.nat b)] =
      .ok (.lit (.nat (((a : GLF) - (b : GLF)).val))) := by
  rw [← glSub_eq_zmod_val]
  exact matchesSub_sound_glSub source accepted a b 0

/-! ## Guarded subtraction wrapper soundness -/

private abbrev V := SourceValue GLF
private abbrev Loc := Environment GLF Nat

private theorem readVar {world : World GLF} {env : Loc} {name : String} {v r : V}
    {h h' : Heap GLF} (lookup : env.find? (·.1 == name) = some (name, v))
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

private theorem isPlain_guardedSubBody (x y : String) :
    Lower.isPlainExpr (qualifyExprF GLF (guardedSubBody x y)) = true := by
  rw [Lower.isPlainExpr_qualifyExprF]
  simp [guardedSubBody, fastEncodeExpr, Lower.letE, Lower.callE, Lower.vE, Lower.matchE,
    Lower.isPlainExpr, Lower.isPlainList]
  rfl

private theorem qualify_guardedSubBody (x y : String) :
    qualifyExprF GLF (guardedSubBody x y) =
      .letValue (.bind "_gl_a") (.call glToFieldName (some []) [.var x])
        (.letValue (.bind "_gl_b") (.call glToFieldName (some []) [.var y])
          (.letValue (.bind "_gl_res") (.binary .sub (.var "_gl_a") (.var "_gl_b"))
            (qualifyExprF GLF (fastEncodeExpr (Lower.vE "_gl_res"))))) := by
  simp only [guardedSubBody, Lower.letE, Lower.callE, Lower.vE, Lower.qualifyExprF,
    Lower.qualifyExpr, Lower.qualifyPat, Lower.qualifyName,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map_cons, List.map_nil,
    Option.map_some]
  rfl

/-- Function record for a guarded Goldilocks limb-subtraction wrapper with parameter names `x`, `y`. -/
def wrapperSubFn (id : Fir.FunId) (x y : String) : Lower.Fn :=
  { name := Lower.funName id
    params := [(x, BigNatLower.limbsTy), (y, BigNatLower.limbsTy)]
    result := BigNatLower.limbsTy
    isInline := false
    body := guardedSubBody x y }

/-- World-parameterized operational soundness of `guardedSubBody`: for any two arbitrary-precision
limb operands `a, b`, the wrapper reduces both via `GlLimbPrim::to_field`, subtracts natively in
`GLF`, and encodes the canonical residue via `fastEncodeExpr`, matching the FIR evaluation. -/
theorem guarded_sub_world {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlLimbPrimProof.GlToFieldWorld world)
    {P : Fir.Program} {id : Fir.FunId} {fd : Fir.Fun}
    (source : P.fun? id = some fd) (accepted : matchesSub fd = true)
    {x y : String} (hxy : x ≠ y) (hy : y ≠ "_gl_a")
    (wfWrap : Gadgets.WorldHasFn world (qualified (Lower.funName id)) [x, y]
      (qualifyExprF GLF (guardedSubBody x y)))
    {a b : Nat} {px py out : SourceValue GLF} {h h' : Heap GLF}
    (rx : RepLimbs h a px) (ry : RepLimbs h b py)
    (ev : EvalFn world (qualified (Lower.funName id)) [px, py] h out h') :
    Fir.run P 1 id [.lit (.nat a), .lit (.nat b)] =
      .ok (.lit (.nat (((a : GLF) - (b : GLF)).val))) ∧
    Heap.Extends h h' ∧ RepLimbsC h' (((a : GLF) - (b : GLF)).val) out := by
  refine ⟨matchesSub_sound source accepted a b, ev.heap_extends, ?_⟩
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv wfWrap (isPlain_guardedSubBody x y) ev
  rw [qualify_guardedSubBody] at body
  obtain ⟨va, _, evA, body1⟩ := Gadgets.evalExpr_let_bind_inv body
  have callA := callVar (v := px) (by simp) evA
  obtain ⟨rfl, extA⟩ := GlLimbPrimProof.toField_world agree kw gw rx callA
  obtain ⟨vb, _, evB, body2⟩ := Gadgets.evalExpr_let_bind_inv body1
  have lookY : ([("_gl_a", .field (a : GLF)), (x, px), (y, py)] : Loc).find? (·.1 == y) =
      some (y, py) := by
    simp [Ne.symm hy, hxy]
  have callB := callVar lookY evB
  obtain ⟨rfl, _⟩ := GlLimbPrimProof.toField_world agree kw gw
    (KernelPrimSpec.repLimbs_mono extA ry) callB
  obtain ⟨vres, _, evSub, body3⟩ := Gadgets.evalExpr_let_bind_inv body2
  obtain ⟨_, _, _, readA, readB, eqSub⟩ := Gadgets.evalExpr_binary_inv evSub
  obtain ⟨rfl, rfl⟩ := readVar (v := .field (a : GLF)) (by simp) readA
  obtain ⟨rfl, rfl⟩ := readVar (v := .field (b : GLF)) (by simp) readB
  simp only [evalBinOp, Except.ok.injEq] at eqSub
  subst vres
  have kernel := KernelPrimContracts.ofWorld Gadgets.goldilocks_fieldCompatible kw
  exact (GlLimbPrimProof.fastEncodeVar_world agree kernel
    (varName := "_gl_res") (v := (a : GLF) - (b : GLF)) (by simp) body3).2

/-! ## Chip specification, decidable checkers, and relative FIR clock bound -/

def subSpec (vs : List Fir.Val) (v : Fir.Val) : Prop :=
  ∃ a b : Nat, vs = [.lit (.nat a), .lit (.nat b)] ∧
    v = .lit (.nat (((a : GLF) - (b : GLF)).val))

/-- Explicit chip premise for two limb operands and a limb result computing Goldilocks
subtraction `((a : GLF) - (b : GLF)).val`. -/
theorem subBigChip {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String}
    (args : ∀ fd, P.fun? g = some fd →
      paramBigReps cert plan (bigFast P cert) g fd = [.bigNat, .bigNat])
    (ret : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (exec : ∀ {a b : Nat} {pa pb out : SourceValue F} {h h' : Heap F},
      RepLimbs h a pa → RepLimbs h b pb → EvalFn world chip [pa, pb] h out h' →
      RepLimbsC h' (((a : GLF) - (b : GLF)).val) out) :
    BigChipSpec P cert plan world g chip subSpec := by
  constructor
  intro fd fdAt vs ws h out h' inputs _ call
  rw [args fd fdAt] at inputs
  cases inputs with
  | cons left tail =>
    cases tail with
    | cons right endArgs =>
      cases endArgs
      obtain ⟨a, rfl, ha⟩ := BTVR_bigNat_inv left
      obtain ⟨b, rfl, hb⟩ := BTVR_bigNat_inv right
      refine ⟨_, ⟨a, b, rfl, rfl⟩, ?_⟩
      rw [ret]
      exact BTVR.bigNat (exec ha hb call).toRepLimbs

/-- World-parameterized relative FIR clock bound (slope `0`, slack `0`) for a guarded Goldilocks
limb-subtraction binding. Plugs directly into `CertifiedEntryLimbs.boundSound_of_checkGuardedLimbBindingsOn`. -/
theorem guardedSubRelative_world {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {g : FunId} {fd : Fir.Fun} {world : SourceSemantics.World GLF} {x y : String}
    (source : P.fun? g = some fd) (accepted : matchesSub fd = true)
    (args : paramBigReps cert plan (bigFast P cert) g fd = [.bigNat, .bigNat])
    (ret : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (hxy : x ≠ y) (hy : y ≠ "_gl_a")
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world)
    (gw : GlLimbPrimProof.GlToFieldWorld world)
    (wfWrap : Gadgets.WorldHasFn world (qualified (funName g)) [x, y]
      (qualifyExprF GLF (guardedSubBody x y))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) 0 0 := by
  have chip : BigChipSpec P cert plan world g (qualified (funName g)) subSpec :=
    subBigChip (fun fd' found => by rw [source] at found; cases found; exact args) ret
      (fun ha hb call => (guarded_sub_world agree kw gw source accepted hxy hy wfWrap
        ha hb call).2.2)
  apply BigBoundSoundRelative.ofChipAndBody chip.toBigChipSpecN
  · intro _ vs v spec
    obtain ⟨a, b, rfl, rfl⟩ := spec
    exact ⟨1, by omega, matchesSub_sound source accepted a b⟩
  · intro _ _ _ _ _ ev
    exact ev

/-- Decidable check validating a guarded Goldilocks limb-subtraction binding on `(P, cert, plan, g)`
against a prepared source `s`: checks `matchesSub fd`, limb parameter/return reps, native byte
agreement, `KernelPrimWorld`, `GlLimbPrim::to_field`, and `World.checkFunction s` against
`guardedSubBody`. -/
def checkGuardedSubOn (s : Source GLF) (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (g : FunId) (fuel : Nat) : Bool :=
  match P.fun? g with
  | none => false
  | some fd =>
    matchesSub fd &&
    decide (paramBigReps cert plan (bigFast P cert) g fd = [.bigNat, .bigNat]) &&
    decide (retBigRep cert plan (bigFast P cert) g = .bigNat) &&
    NativeGlBytesProof.checkAgreement s fuel &&
    KernelPrimSpec.checkKernelPrimWorld s &&
    GlLimbPrimProof.checkGlToFieldPrim s &&
    match s.program.findFunction? (qualified (funName g)) with
    | some f =>
      match f.params with
      | [(x, _), (y, _)] =>
        x != y && y != "_gl_a" && World.checkFunction s (wrapperSubFn g x y)
      | _ => false
    | none => false

/-- Relative FIR clock bound (slope `0`, slack `0`) from `checkGuardedSubOn` on a prepared
`Source GLF`. -/
theorem guardedSubRelative_of_checkOn {s : Source GLF} {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {g : FunId} {fuel : Nat}
    (checked : checkGuardedSubOn s P cert plan g fuel = true) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) 0 0 := by
  unfold checkGuardedSubOn at checked
  cases hfd : P.fun? g with
  | none => rw [hfd] at checked; cases checked
  | some fd =>
    rw [hfd] at checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨⟨hmatch, hargs⟩, hret⟩, hbytes⟩, hkern⟩, htoField⟩, hfn⟩ := checked
    cases hf : s.program.findFunction? (qualified (funName g)) with
    | none => rw [hf] at hfn; cases hfn
    | some f =>
      rw [hf] at hfn
      dsimp only at hfn
      cases hp : f.params with
      | nil => rw [hp] at hfn; cases hfn
      | cons p0 rest =>
        cases rest with
        | nil => rw [hp] at hfn; cases hfn
        | cons p1 tail =>
          cases tail with
          | cons _ _ => rw [hp] at hfn; cases hfn
          | nil =>
            obtain ⟨x, tx⟩ := p0
            obtain ⟨y, ty⟩ := p1
            rw [hp] at hfn
            simp only [Bool.and_eq_true, bne_iff_ne] at hfn
            obtain ⟨⟨hxy, hy⟩, hwrap⟩ := hfn
            have wfWrap : Gadgets.WorldHasFn s.world (qualified (funName g)) [x, y]
                (qualifyExprF GLF (guardedSubBody x y)) :=
              World.worldHasFn_of_check s
                (by simp [qualified, Lower.moduleName, String.toList_append]) hwrap
            exact guardedSubRelative_world hfd hmatch hargs hret hxy hy
              (NativeGlBytesProof.agreement_of_check hbytes)
              (KernelPrimSpec.kernelPrimWorld_of_check Gadgets.goldilocks_fieldCompatible hkern)
              (GlLimbPrimProof.glToFieldWorld_of_check htoField)
              wfWrap

/-- Decidable check that a lowered function `f` is a valid guarded subtraction wrapper for `g`. -/
def checkGuardedSubFn (g : FunId) (f : Lower.Fn) : Bool :=
  f.name == funName g &&
  f.typeParams.isEmpty &&
  match f.params with
  | [(x, _), (y, _)] => x != y && y != "_gl_a" && f.body == guardedSubBody x y
  | _ => false

/-- Per-binding decidable check on a pre-fusion function list `fnsRun` (for `unfusedWorldExcept`
world-transferred bindings). -/
def checkGuardedSubBindingOn (fnsRun : List Lower.Fn) (P : Program) (cert : ShapeCert)
    (plan : BigNatPlan) (g : FunId) : Bool :=
  match P.fun? g with
  | none => false
  | some fd =>
    matchesSub fd &&
    decide (paramBigReps cert plan (bigFast P cert) g fd = [.bigNat, .bigNat]) &&
    decide (retBigRep cert plan (bigFast P cert) g = .bigNat) &&
    fnsRun.any (checkGuardedSubFn g)

/-- Relative FIR clock bound (slope `0`, slack `0`) for a world satisfying `WorldHasFns world fnsRun`
(such as `InlineFuseDriverBridge.unfusedWorldExcept`). -/
theorem guardedSubRelative_of_bindingOn {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {g : FunId} {world : SourceSemantics.World GLF} {fnsRun : List Lower.Fn}
    (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world)
    (gw : GlLimbPrimProof.GlToFieldWorld world)
    (hasFns : InlineFuseProof.WorldHasFns world fnsRun)
    (checked : checkGuardedSubBindingOn fnsRun P cert plan g = true) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) 0 0 := by
  unfold checkGuardedSubBindingOn at checked
  cases hfd : P.fun? g with
  | none => rw [hfd] at checked; cases checked
  | some fd =>
    rw [hfd] at checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨hmatch, hargs⟩, hret⟩, hany⟩ := checked
    obtain ⟨f, hfMem, hfOk⟩ := List.any_eq_true.mp hany
    unfold checkGuardedSubFn at hfOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hfOk
    obtain ⟨⟨hname, _⟩, hparams⟩ := hfOk
    cases hp : f.params with
    | nil => rw [hp] at hparams; cases hparams
    | cons p0 rest =>
      cases rest with
      | nil => rw [hp] at hparams; cases hparams
      | cons p1 tail =>
        cases tail with
        | cons _ _ => rw [hp] at hparams; cases hparams
        | nil =>
          obtain ⟨x, tx⟩ := p0
          obtain ⟨y, ty⟩ := p1
          rw [hp] at hparams
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hparams
          obtain ⟨⟨hxy, hy⟩, hbody⟩ := hparams
          have wfWrap : Gadgets.WorldHasFn world (qualified (funName g)) [x, y]
              (qualifyExprF GLF (guardedSubBody x y)) := by
            have hf := hasFns f hfMem
            rw [hname, hp, hbody] at hf
            exact hf
          exact guardedSubRelative_world hfd hmatch hargs hret hxy hy agree kw gw wfWrap

/-! ## Concrete Matcher Controls and Axiom Locks -/

/-- Canonical FIR body of `StarkWire.glSub`: `(a + glPrime - (b % glPrime)) % glPrime`. -/
def firBody : Fir.Code :=
  .bind 2 (.prim .natAdd [.var 0, .lit (.nat StarkWire.glPrime)])
    (.bind 3 (.prim .natMod [.var 1, .lit (.nat StarkWire.glPrime)])
      (.bind 4 (.prim .natSub [.var 2, .var 3])
        (.bind 5 (.prim .natMod [.var 4, .lit (.nat StarkWire.glPrime)]) (.ret (.var 5)))))

private def firBodyModFirst : Fir.Code :=
  .bind 2 (.prim .natMod [.var 1, .lit (.nat StarkWire.glPrime)])
    (.bind 3 (.prim .natAdd [.var 0, .lit (.nat StarkWire.glPrime)])
      (.bind 4 (.prim .natSub [.var 3, .var 2])
        (.bind 5 (.prim .natMod [.var 4, .lit (.nat StarkWire.glPrime)]) (.ret (.var 5)))))

private def firBodyBothMod : Fir.Code :=
  .bind 2 (.prim .natMod [.var 0, .lit (.nat StarkWire.glPrime)])
    (.bind 3 (.prim .natAdd [.var 2, .lit (.nat StarkWire.glPrime)])
      (.bind 4 (.prim .natMod [.var 1, .lit (.nat StarkWire.glPrime)])
        (.bind 5 (.prim .natSub [.var 3, .var 4])
          (.bind 6 (.prim .natMod [.var 5, .lit (.nat StarkWire.glPrime)]) (.ret (.var 6))))))

private def firBodySharedPrime : Fir.Code :=
  .bind 2 (.arg (.lit (.nat StarkWire.glPrime)))
    (.bind 3 (.prim .natAdd [.var 0, .var 2])
      (.bind 4 (.prim .natMod [.var 1, .var 2])
        (.bind 5 (.prim .natSub [.var 3, .var 4])
          (.bind 6 (.prim .natMod [.var 5, .var 2]) (.ret (.var 6))))))

private def sampleSubFun (body : Fir.Code) : Fir.Fun :=
  { key := .const 0 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 7
    body }

private def sampleAddFun : Fir.Fun :=
  { key := .const 0 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 4
    body := BigNatGlAdd.firBody }

#guard matchesSub (sampleSubFun firBody) == true
#guard matchesSub (sampleSubFun firBodyModFirst) == true
#guard matchesSub (sampleSubFun firBodyBothMod) == true
#guard matchesSub (sampleSubFun firBodySharedPrime) == true
#guard matchesSub sampleAddFun == false

/-- info: 'IxCC.AiurBackend.BigNatGlSubProof.matchesSub_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms matchesSub_sound

/-- info: 'IxCC.AiurBackend.BigNatGlSubProof.guardedSubRelative_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedSubRelative_world

/-- info: 'IxCC.AiurBackend.BigNatGlSubProof.guardedSubRelative_of_checkOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedSubRelative_of_checkOn

/-- info: 'IxCC.AiurBackend.BigNatGlSubProof.guardedSubRelative_of_bindingOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedSubRelative_of_bindingOn

end IxCC.AiurBackend.BigNatGlSubProof
