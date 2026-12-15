import IxCCAiur.GoldilocksLimbMul
import IxCCAiur.BigNatGlMulProof
import IxCCAiur.Compression.StarkWire
import IxCC.Src.Proof.NatMap

/-! # Meaning of the Goldilocks multiplication matcher on FIR -/

set_option autoImplicit false

namespace IxCC.AiurBackend.GoldilocksLimbMul

open private Term Term.left Term.right Term.modulus Term.combination Term.residue readArg readRhs matchesCode from IxCCAiur.GoldilocksLimbMul

local instance : LawfulBEq Term where
  rfl := by intro t; cases t <;> rfl
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | contradiction

private def combination : Operation → Nat → Nat → Nat
  | .mul, a, b => a * b
  | .add, a, b => a + b

def sourceResult (op : Operation) (a b : Nat) := combination op a b % StarkWire.glPrime

private def number (op : Operation) (a b : Nat) (t : Term) : Nat :=
  if t == Term.left then a else if t == Term.right then b else
    if t == Term.modulus then StarkWire.glPrime else
      if t == Term.combination then combination op a b else sourceResult op a b

private def EnvOk (op : Operation) (a b : Nat) (terms : List (Fir.Var × Term)) (env : Fir.Env) : Prop :=
  ∀ v t, (terms.find? (·.1 == v)).map Prod.snd = some t →
    env.get? v = some (.lit (.nat (number op a b t)))

private theorem extend {op : Operation} {a b : Nat} {terms : List (Fir.Var × Term)} {env : Fir.Env} (ok : EnvOk op a b terms env)
    (x : Fir.Var) (t : Term) : EnvOk op a b ((x,t)::terms) (env.insert x (.lit (.nat (number op a b t)))) := by
  intro v u lookup
  by_cases eq : v = x
  · subst v
    have same : t = u := by simpa using lookup
    subst u
    exact Src.NatMap.get?_insert_self _ _ _
  · have rest : (terms.find? (·.1 == v)).map Prod.snd = some u := by simpa [Ne.symm eq] using lookup
    exact (Src.NatMap.get?_insert_ne _ _ eq).trans (ok v u rest)

private theorem readArg_value {op : Operation} {a b : Nat} {terms : List (Fir.Var × Term)} {env : Fir.Env}
    (ok : EnvOk op a b terms env) {arg : Fir.Arg} {t : Term} (matched : readArg terms arg = some t) :
    arg.eval env = some (.lit (.nat (number op a b t))) := by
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

private theorem readRhs_value {op : Operation} {a b : Nat} {terms : List (Fir.Var × Term)} {env : Fir.Env}
    (P : Fir.Program) (ok : EnvOk op a b terms env) {rhs : Fir.Rhs} {t : Term}
    (matched : readRhs op terms rhs = some t) :
    Fir.evalRhs P env rhs = .ok (.lit (.nat (number op a b t))) := by
  unfold readRhs at matched
  split at matched
  · rename_i arg
    simp [Fir.evalRhs, readArg_value ok matched]
    rfl
  · split at matched <;> try contradiction
    next yes =>
      cases matched
      simp only [Bool.and_eq_true, beq_iff_eq] at yes
      simp only [Fir.evalRhs, Fir.evalArgs, readArg_value ok yes.1, readArg_value ok yes.2]
      rfl
  · cases op <;> simp at matched
    all_goals
      obtain ⟨⟨⟨rfl, left⟩, right⟩, rfl⟩ := matched
      simp only [Fir.evalRhs, Fir.evalArgs, readArg_value ok left, readArg_value ok right]
      rfl
  · contradiction

private theorem matchedCode {op : Operation} {a b : Nat} (P : Fir.Program) (k : Nat)
    (terms : List (Fir.Var × Term)) (env : Fir.Env) (ok : EnvOk op a b terms env) :
    ∀ code, matchesCode op terms code = true → Fir.eval P k env [] code = .ok (.lit (.nat (sourceResult op a b)))
  | .bind x rhs tail, h => by
    cases hr : readRhs op terms rhs with
    | none => simp [matchesCode, hr] at h
    | some t =>
      have ht : matchesCode op ((x,t)::terms) tail = true := by simpa [matchesCode, hr] using h
      have value := readRhs_value P ok hr
      have rest := matchedCode P k _ _ (extend ok x t) tail ht
      cases rhs <;> first | contradiction | simpa only [Fir.eval, value] using rest
  | .ret arg, h => by
    have ha : readArg terms arg = some Term.residue := beq_iff_eq.mp h
    rw [Fir.eval, readArg_value ok ha]
    rfl
  | .jp .., h | .case .., h | .jmp .., h | .tcall .., h | .trap, h => by contradiction
termination_by code => sizeOf code

/-- Every successful match computes the source operation, including accepted local aliases
and arbitrary variable numbers. Only the call itself consumes fuel. -/
theorem matchesOp_sound {op : Operation} {P : Fir.Program} {id : Fir.FunId} {f : Fir.Fun}
    (source : P.fun? id = some f) (accepted : matchesOp op f = true) (a b fuel : Nat) :
    Fir.run P (fuel + 1) id [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (sourceResult op a b))) := by
  unfold matchesOp at accepted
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
      simp [Fir.bindAll, Src.NatMap.get?_insert, distinct, number]
    · by_cases right : v = y
      · subst v
        have eq : Term.right = t := by simpa [distinct] using look
        subst t
        simp [Fir.bindAll, Src.NatMap.get?_insert, number]
      · simp [Ne.symm left, Ne.symm right] at look

theorem matchesMul_sound {P : Fir.Program} {id : Fir.FunId} {f : Fir.Fun} (source : P.fun? id = some f)
    (accepted : matchesMul f = true) (a b fuel : Nat) :
    Fir.run P (fuel + 1) id [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glMul a b))) :=
  matchesOp_sound source accepted a b fuel

theorem matchesAdd_sound {P : Fir.Program} {id : Fir.FunId} {f : Fir.Fun} (source : P.fun? id = some f)
    (accepted : matchesAdd f = true) (a b fuel : Nat) :
    Fir.run P (fuel + 1) id [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glAdd a b))) :=
  matchesOp_sound source accepted a b fuel

theorem saved_mul_fallback_world {F : Type} [Field F] [DecidableEq F]
    {world : Aiur.Generic.SourceSemantics.World F}
    (fc : Gadgets.FieldCompatible F) {P : Fir.Program} {id : Fir.FunId} {f : Fir.Fun}
    (source : P.fun? id = some f) (accepted : matchesMul f = true)
    {raw : Lower.Fn} {layout : BigNatGlMul.Layout}
    (matched : BigNatGlMul.layout? raw = some layout)
    (kw : KernelPrimSpec.KernelPrimWorld world)
    (wfCopy : Gadgets.WorldHasFn world
      (Lower.qualified (Lower.funName id ++ "_goldilocks_limb_fallback"))
      (raw.params.map Prod.fst) (Lower.qualifyExprF F raw.body))
    {a b : Nat} {pa pb out : Aiur.SourceValue F} {h h' : Aiur.Heap F}
    (ha : KernelPrimSpec.RepLimbs h a pa) (hb : KernelPrimSpec.RepLimbs h b pb)
    (ev : Aiur.Generic.SourceSemantics.EvalFn world
      (Lower.qualified (Lower.funName id ++ "_goldilocks_limb_fallback")) [pa, pb] h out h') :
    Fir.run P 1 id [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glMul a b))) ∧
      BigNatGlMul.Result world a b h h' out := by
  have saved := (BigNatGlMul.layout_renamed_fallback raw (Lower.funName id ++ "_goldilocks_limb_fallback")).trans matched
  exact ⟨matchesMul_sound source accepted a b 0,
    BigNatGlMul.checkedFunction_world fc kw wfCopy (BigNatGlMul.layout_checked saved) ha hb ev⟩

/-- The saved fallback evaluates the matched FIR operation for arbitrary limb magnitudes.
The copied function's exact prepared body and the kernel functions are both checked. -/
theorem saved_mul_fallback {F : Type} [Field F] [DecidableEq F] {s : Aiur.Generic.Source F}
    (fc : Gadgets.FieldCompatible F) {P : Fir.Program} {id : Fir.FunId} {f : Fir.Fun}
    (source : P.fun? id = some f) (accepted : matchesMul f = true)
    {raw : Lower.Fn} {layout : BigNatGlMul.Layout}
    (matched : BigNatGlMul.layout? raw = some layout)
    (kernel : KernelPrimSpec.checkKernelPrimWorld s = true)
    (copied : World.checkFunction s
      { raw with name := Lower.funName id ++ "_goldilocks_limb_fallback", isInline := false } = true)
    {a b : Nat} {pa pb out : Aiur.SourceValue F} {h h' : Aiur.Heap F}
    (ha : KernelPrimSpec.RepLimbs h a pa) (hb : KernelPrimSpec.RepLimbs h b pb)
    (ev : Aiur.Generic.SourceSemantics.EvalFn s.world
      (Lower.qualified (Lower.funName id ++ "_goldilocks_limb_fallback")) [pa, pb] h out h') :
    Fir.run P 1 id [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glMul a b))) ∧
      BigNatGlMul.Result s.world a b h h' out :=
  saved_mul_fallback_world fc source accepted matched
    (KernelPrimSpec.kernelPrimWorld_of_check fc kernel)
    (World.worldHasFn_of_check s (by simp [Lower.qualified, Lower.moduleName, String.toList_append]) copied)
    ha hb ev

/-- Selection evidence for the real nonempty-plan lowering, before whole-program inlining. -/
structure RetainedMul (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (sched : Schedule.CircuitSchedule) (fid : Fir.FunId) where
  program : TypedLower.LoweredProgram
  plan : BigNatLower.BigNatPlan
  source : Fir.Fun
  lowered : Lower.Fn
  layout : BigNatGlMul.Layout
  compiled : BigNatLower.lowerProgramWithBigNat P cert sched true = .ok (program, plan)
  sourceAt : P.fun? fid = some source
  sourceChecked : matchesMul source = true
  nonempty : plan.isEmpty = false
  paramLimbs : source.params.all (fun p => plan.isBigVar fid p.1) = true
  resultLimbs : plan.isBigRet fid = true
  loweredAt : program.program.functions.find? (·.name == Lower.funName fid) = some lowered
  loweredChecked : BigNatGlMul.layout? lowered = some layout

def selectRetainedMul? (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (sched : Schedule.CircuitSchedule) (fid : Fir.FunId) : Option (RetainedMul P cert sched fid) :=
  match compiled : BigNatLower.lowerProgramWithBigNat P cert sched true with
  | .error _ => none
  | .ok (program, plan) => do
    match sourceAt : P.fun? fid with
    | none => none
    | some source =>
      if ok : matchesMul source = true ∧ plan.isEmpty = false ∧
          source.params.all (fun p => plan.isBigVar fid p.1) = true ∧ plan.isBigRet fid = true then
        match loweredAt : program.program.functions.find? (·.name == Lower.funName fid) with
        | none => none
        | some lowered =>
          match loweredChecked : BigNatGlMul.layout? lowered with
          | none => none
          | some layout => some ⟨program, plan, source, lowered, layout, compiled, sourceAt,
              ok.1, ok.2.1, ok.2.2.1, ok.2.2.2, loweredAt, loweredChecked⟩
      else none

/-- For a selected nonempty lowering, the source result and the canonical limb magnitude agree.
The result retains the actual internal Euclidean division witness. -/
theorem RetainedMul.correct {F : Type} [Field F] [DecidableEq F] {s : Aiur.Generic.Source F}
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {fid : Fir.FunId}
    (r : RetainedMul P cert sched fid) (fc : Gadgets.FieldCompatible F)
    (kernel : KernelPrimSpec.checkKernelPrimWorld s = true) (checked : World.checkFunction s r.lowered = true)
    {a b : Nat} {pa pb out : Aiur.SourceValue F} {h h' : Aiur.Heap F}
    (ha : KernelPrimSpec.RepLimbs h a pa) (hb : KernelPrimSpec.RepLimbs h b pb)
    (ev : Aiur.Generic.SourceSemantics.EvalFn s.world (Lower.qualified (Lower.funName fid)) [pa,pb] h out h') :
    Fir.run P 1 fid [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glMul a b))) ∧
      BigNatGlMul.Result s.world a b h h' out := by
  have found := List.find?_some r.loweredAt
  have name : r.lowered.name = Lower.funName fid := beq_iff_eq.mp found
  exact ⟨matchesMul_sound r.sourceAt r.sourceChecked a b 0,
    BigNatGlMul.checkedFunction fc kernel checked (BigNatGlMul.layout_checked r.loweredChecked) ha hb
      (by simpa [name] using ev)⟩

#guard Id.run do
  let body : Fir.Fun := { key := .const 0 [], params := [(0,.tobj), (1,.tobj)], vars := 4, body := BigNatGlMul.firBody }
  let cert : Fir.Shape.ShapeCert := { funs := Src.NatMap.ofDense [
    { params := [.nat,.nat], ret := .nat, vars := Src.NatMap.ofDense (List.replicate 4 .nat) },
    { params := [], ret := .nat, vars := .leaf }] }
  let sched : Schedule.CircuitSchedule := { byFun := [(0, { intrinsic := some "field.mul" })] }
  let selected := fun (n : Nat) => Id.run do
    let root : Fir.Fun := { key := .const 1 [], params := [], body := .tcall 0 [.lit (.nat n), .lit (.nat n)] }
    let P : Fir.Program := { funs := Src.NatMap.ofDense [body, root], size := 2, ctors := [], exports := [], known := {} }
    return (selectRetainedMul? P cert sched 0).isSome
  return selected (2^56) && !selected 2

/-- info: 'IxCC.AiurBackend.GoldilocksLimbMul.matchesOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms matchesOp_sound

/-- info: 'IxCC.AiurBackend.GoldilocksLimbMul.RetainedMul.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedMul.correct

end IxCC.AiurBackend.GoldilocksLimbMul
