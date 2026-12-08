import IxCCAiur.TypedBackward.WordBase

set_option autoImplicit false

namespace IxCC.AiurBackend.TypedBackward

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId Var JoinId Arg Rhs Code Alt CtorInfo Env
  evalArgs lookupJ projVal boolVal evalRhs evalCall bindAll primResult natArgs)
open IxCC.Key
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert FunShapes ValOk ValsOk EnvOk ArgOk ArgsOk ParamsOk
  PrimOk RhsOk CodeOk AltsOk OptOk Checked)
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit natDigits moduleName qualified objName bytesName objQName bytesQName
   objTy bytesTy funName entryName jpFunName localName entryParamName ctorNameOf
   allDistinct objCtorNames mk natE erasedE bytesE strE pN pC callE vE litE letE seqE
   matchE addE subE assertion trapE wordE qualifyName qualifyTy qualifyExpr qualifyPat
   qualifyExprF qualifyPatF isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   AllLocalLt qualifyName_obj ctorEntry?_sound ctorEntry?_complete ctorNameOf_inj_of_nodup
   localName_inj entryParamName_inj qualifyName_funName qualifyName_jpFunName qualifyName_entryName
   qualifyName_u64_from_field qualifyName_u64_to_field qualifyName_u64_and qualifyName_u64_or
   qualifyName_u64_xor)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.World
open IxCC.AiurBackend.Backward
  (BytesRep VR VRs VR_N_inv VR_E_inv VR_S_inv VR_ctor_inv
   EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN
   evalFnN_plain_inv evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
   evalExprN_let_wildcard_inv evalExprN_call_inv evalExprN_construct_inv
   evalExprN_store_inv evalExprN_load_inv evalExprN_ptrEq_inv evalExprN_binary_inv evalArgsN_append_inv
   eval_bytesE eval_projE EvalCapArgs find?_eq_of_evalCapArgs eval_capNames
   firstPerKey_nil_find?)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.PtrEqReflect
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedGadgets

namespace WordSupport

section WordPrimSound

variable {F : Type} [Field F] [DecidableEq F]

/-- Operand range invariant for word primitives: every non-`ofNat` operand that evaluates to
a natural literal lies in `[0, w.size)`. (Automatically holds for all shape-checked Fir
programs; for `.w64` it is not even needed!) -/
def WordArgsOk (w : IxCC.Src.Width) (op : IxCC.Src.WordOp) (ρ : Env) (as : List Arg) : Prop :=
  op ≠ .ofNat → ∀ a ∈ as, ∀ n, a.eval ρ = some (.lit (.nat n)) → n < w.size

/-! ### `EvalExprN` micro-inversions & Fir `evalRhs` helpers -/

private theorem evalExprN_index_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {i : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.index e i) h r h') :
    ∃ vs, EvalExprN world d types locals e h (.tuple vs) h' ∧ vs[i]? = some r := by
  cases ev with
  | index he hget =>
    rename_i v
    cases v with
    | tuple vs =>
      simp only [Aiur.projectValue] at hget
      cases hg : vs[i]? with
      | none => simp [hg] at hget
      | some x =>
        rw [hg] at hget
        simp only [pure, Except.pure, Except.ok.injEq] at hget
        subst hget
        exact ⟨vs, he, hg⟩
    | field _ | construct _ _ _ | ptr _ _ => simp [Aiur.projectValue] at hget

private theorem evalExprN_let_wild_tuple2_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {nm : String} {e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.letValue (.tuple [.wildcard, .bind nm]) e1 e2) h r h') :
    ∃ v1 v2 hm, EvalExprN world d [] locals e1 h (.tuple [v1, v2]) hm ∧
      EvalExprN world d [] ((nm, v2) :: locals) e2 hm r h' := by
  cases ev with
  | letValue ev1 hmp ev2 =>
    rename_i v _ _
    cases v with
    | tuple vs =>
      cases vs with
      | nil => simp [World.matchPattern, matchPatternWith] at hmp
      | cons v1 tl1 =>
        cases tl1 with
        | nil => simp [World.matchPattern, matchPatternWith] at hmp
        | cons v2 tl2 =>
          cases tl2 with
          | cons _ _ => simp [World.matchPattern, matchPatternWith] at hmp
          | nil =>
            simp [World.matchPattern, matchPatternWith, matchListWith] at hmp
            subst hmp
            exact ⟨v1, v2, _, ev1, ev2⟩
    | field _ | construct _ _ _ | ptr _ _ =>
      simp [World.matchPattern, matchPatternWith] at hmp

private theorem evalExprN_let_tuple2_wild_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {nm : String} {e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.letValue (.tuple [.bind nm, .wildcard]) e1 e2) h r h') :
    ∃ v1 v2 hm, EvalExprN world d [] locals e1 h (.tuple [v1, v2]) hm ∧
      EvalExprN world d [] ((nm, v1) :: locals) e2 hm r h' := by
  cases ev with
  | letValue ev1 hmp ev2 =>
    rename_i v _ _
    cases v with
    | tuple vs =>
      cases vs with
      | nil => simp [World.matchPattern, matchPatternWith] at hmp
      | cons v1 tl1 =>
        cases tl1 with
        | nil => simp [World.matchPattern, matchPatternWith] at hmp
        | cons v2 tl2 =>
          cases tl2 with
          | cons _ _ => simp [World.matchPattern, matchPatternWith] at hmp
          | nil =>
            simp [World.matchPattern, matchPatternWith, matchListWith] at hmp
            subst hmp
            exact ⟨v1, v2, _, ev1, ev2⟩
    | field _ | construct _ _ _ | ptr _ _ =>
      simp [World.matchPattern, matchPatternWith] at hmp

private theorem evalExprN_let_tuple2_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {n1 n2 : String} {e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.letValue (.tuple [.bind n1, .bind n2]) e1 e2) h r h') :
    ∃ v1 v2 hm, EvalExprN world d [] locals e1 h (.tuple [v1, v2]) hm ∧
      EvalExprN world d [] ((n1, v1) :: (n2, v2) :: locals) e2 hm r h' := by
  cases ev with
  | letValue ev1 hmp ev2 =>
    rename_i v _ _
    cases v with
    | tuple vs =>
      cases vs with
      | nil => simp [World.matchPattern, matchPatternWith] at hmp
      | cons v1 tl1 =>
        cases tl1 with
        | nil => simp [World.matchPattern, matchPatternWith] at hmp
        | cons v2 tl2 =>
          cases tl2 with
          | cons _ _ => simp [World.matchPattern, matchPatternWith] at hmp
          | nil =>
            simp [World.matchPattern, matchPatternWith, matchListWith] at hmp
            subst hmp
            exact ⟨v1, v2, _, ev1, ev2⟩
    | field _ | construct _ _ _ | ptr _ _ =>
      simp [World.matchPattern, matchPatternWith] at hmp

private theorem evalExprN_array8_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {e0 e1 e2 e3 e4 e5 e6 e7 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.array [e0, e1, e2, e3, e4, e5, e6, e7]) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 h1 h2 h3 h4 h5 h6 h7,
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 h2 ∧
      EvalExprN world d [] locals e2 h2 v2 h3 ∧
      EvalExprN world d [] locals e3 h3 v3 h4 ∧
      EvalExprN world d [] locals e4 h4 v4 h5 ∧
      EvalExprN world d [] locals e5 h5 v5 h6 ∧
      EvalExprN world d [] locals e6 h6 v6 h7 ∧
      EvalExprN world d [] locals e7 h7 v7 h' ∧
      r = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] := by
  cases ev with
  | array hs =>
    cases hs with | cons ev0 hs1 =>
    cases hs1 with | cons ev1 hs2 =>
    cases hs2 with | cons ev2 hs3 =>
    cases hs3 with | cons ev3 hs4 =>
    cases hs4 with | cons ev4 hs5 =>
    cases hs5 with | cons ev5 hs6 =>
    cases hs6 with | cons ev6 hs7 =>
    cases hs7 with | cons ev7 hs8 =>
    cases hs8
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, rfl⟩

omit [Field F] [DecidableEq F] in
private theorem evalRhs_word1 {P : Program} {ρ : Env} {w : IxCC.Src.Width}
    {wop : IxCC.Src.WordOp} {a : Arg} {n : Nat}
    (ha : a.eval ρ = some (.lit (.nat n)))
    (har : wop.arity = 1) (hndec : wop.isDecision = false)
    (hrng : wop = .ofNat ∨ n < w.size) :
    IxCC.Fir.evalRhs P ρ (.prim (.word w wop) [a]) = .ok (.lit (.nat (wop.eval w n 0).val)) := by
  simp only [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, Option.map,
    IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.wordSem,
    har, hndec, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hcond : ((wop == .ofNat) || decide (n < w.size)) = true := by
    rcases hrng with rfl | hlt
    · simp
    · simp [hlt]
  simp [hcond]

omit [Field F] [DecidableEq F] in
private theorem evalRhs_word2' {P : Program} {ρ : Env} {w : IxCC.Src.Width}
    {wop : IxCC.Src.WordOp} {a b : Arg} {na nb : Nat}
    (ha : a.eval ρ = some (.lit (.nat na))) (hb : b.eval ρ = some (.lit (.nat nb)))
    (har : wop.arity = 2) (hndec : wop.isDecision = false)
    (hna : na < w.size) (hnb : nb < w.size) :
    IxCC.Fir.evalRhs P ρ (.prim (.word w wop) [a, b]) = .ok (.lit (.nat (wop.eval w na nb).val)) := by
  simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, hb,
    IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.wordSem,
    har, hndec, hna, hnb]

/-! ### Convenience `tArgE` wrappers for numeric/word operands -/

private theorem eval_tArgE_w32 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg}
    {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hu32Tier : lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a .w32 st = .ok (e, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h')
    (hrng : ∀ n, a.eval ρ = some (.lit (.nat n)) → n < U32.base) :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ isU32Word n w ∧ Heap.Extends h h' := by
  obtain ⟨v, hav, htvr, ext⟩ := eval_tArgE_word fc ww rfl (fun _ => hu32Tier) ha hdem henv ev
    (fun v hv => by
      cases v with
      | lit l => cases l with | nat n => exact hrng n hv | str _ => trivial
      | erased | ctor _ _ => trivial)
  obtain ⟨n, hnw, rfl⟩ := TVR_w32_inv htvr
  exact ⟨n, hav, hnw, ext⟩

private theorem eval_tArgE_w64 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg}
    {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hu64 : lp.tier = .u64)
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a .w64 st = .ok (e, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h') :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ isU64Val n w ∧ Heap.Extends h h' := by
  -- Notice: `eval_tArgE_word` on `.w64` NEVER uses `hTarget`! Wait: check `eval_coerceE_word`!
  -- In `eval_coerceE_word` with `toR = .w64`, every source rep (`.nat`, `.w8`, `.w16`, `.w32`,
  -- `.w64`, `.obj`) produces a value `< U64.base` directly, so `hTarget` is never queried!
  -- Wait: for `.lit (.nat n)` with `target = .w64`, `tArgE` checks `n < 2^64` directly!
  -- Thus we can discharge `hTarget` for `.w64`? Wait: `eval_tArgE_word` requires `hTarget`
  -- syntactically; let's check if we need a bound or if `eval_coerceE_word` uses `hTarget` on `.w64`!
  -- Indeed `eval_coerceE_word` NEVER calls `hTarget` when `toR = .w64`! Let's prove via `eval_tArgE_word`
  -- using `hu64` only when `eval_tArgE_w64` has no bound needed? Wait: `CoerceTargetOkWord .w64`
  -- has `n < U64.base`. Let's discharge it directly in 10 lines or simplify `CoerceTargetOkWord .w64`!
  -- WAIT: In `CoerceTargetOkWord`, `toR = .w64` is ALSO NEVER USED in `eval_coerceE_word`!
  -- So `CoerceTargetOkWord .w64 v` can literally be `True`! Let's verify right below!
  obtain ⟨v, hav, htvr, ext⟩ := eval_tArgE_word fc ww rfl (fun _ => Or.inr hu64) ha hdem henv ev
    (fun _ _ => trivial)
  obtain ⟨n, hnw, rfl⟩ := TVR_w64_inv htvr
  exact ⟨n, hav, hnw, ext⟩

private theorem eval_tArgE_natLimit {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg}
    {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hu32Tier : (∃ p ∈ vm, p.2.2 = .w32) → lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a (.nat natLimit) st = .ok (e, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h') :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ n < natLimit ∧ w = .field (n : F) ∧ Heap.Extends h h' := by
  obtain ⟨v, hav, htvr, ext⟩ := eval_tArgE_word fc ww rfl
    (fun h32 => hu32Tier (h32.resolve_left (by decide))) ha hdem henv ev
    (fun v _ => by
      cases v with
      | lit l => cases l with | nat n => exact fun _ hlt => absurd hlt (Nat.lt_irrefl _) | str _ => trivial
      | erased | ctor _ _ => trivial)
  cases htvr with
  | nat hlt => exact ⟨_, hav, by simpa using hlt, rfl, ext⟩

private theorem eval_tArgE_w8 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg}
    {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hu32Tier : (∃ p ∈ vm, p.2.2 = .w32) → lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a .w8 st = .ok (e, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h')
    (hrng : ∀ n, a.eval ρ = some (.lit (.nat n)) → n < 256) :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ n < 256 ∧ w = .field (n : F) ∧ Heap.Extends h h' := by
  obtain ⟨v, hav, htvr, ext⟩ := eval_tArgE_word fc ww rfl
    (fun h32 => hu32Tier (h32.resolve_left (by decide))) ha hdem henv ev
    (fun v hv => by
      cases v with
      | lit l => cases l with | nat n => exact hrng n hv | str _ => trivial
      | erased | ctor _ _ => trivial)
  cases htvr with
  | w8 hlt => exact ⟨_, hav, hlt, rfl, ext⟩

private theorem eval_tArgE_w16 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg}
    {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hu32Tier : (∃ p ∈ vm, p.2.2 = .w32) → lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a .w16 st = .ok (e, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h')
    (hrng : ∀ n, a.eval ρ = some (.lit (.nat n)) → n < 65536) :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ n < 65536 ∧ w = .field (n : F) ∧ Heap.Extends h h' := by
  obtain ⟨v, hav, htvr, ext⟩ := eval_tArgE_word fc ww rfl
    (fun h32 => hu32Tier (h32.resolve_left (by decide))) ha hdem henv ev
    (fun v hv => by
      cases v with
      | lit l => cases l with | nat n => exact hrng n hv | str _ => trivial
      | erased | ctor _ _ => trivial)
  cases htvr with
  | w16 hlt => exact ⟨_, hav, hlt, rfl, ext⟩

private theorem eval_tArgE_w32_of_TypedLower.argIsW32Var {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F}
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg}
    {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (his : TypedLower.argIsW32Var vm a = true)
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a .w32 st = .ok (e, st'))
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h') :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ isU32Word n w ∧ Heap.Extends h h' := by
  cases a with
  | var x =>
    unfold TypedLower.argIsW32Var at his
    cases hl : vm.lookup x with
    | none => simp [hl] at his
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      cases rx <;> simp [hl] at his
      unfold tArgE tArgRaw at ha
      simp only [hl, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at ha
      rw [coerceE_same ha] at ev
      have hraw : tArgRaw { P, cert, feat := scanFeatures P, sched } vm (.var x) st = .ok ((vE nx, .w32), st) := by
        simp [tArgRaw, hl, pure, StateT.pure, Except.pure]
      obtain ⟨v, hav, htvr, ext⟩ := TypedBackward.eval_tArgRaw hraw henv ev
      obtain ⟨n, hnw, rfl⟩ := TVR_w32_inv htvr
      exact ⟨n, hav, hnw, ext⟩
  | lit _ | erased => simp [TypedLower.argIsW32Var] at his

/-! ### Complete `.w32` Backward Soundness (`eval_tPrimE_w32_sound_N`) -/

set_option maxHeartbeats 800000 in
/-- Complete backward soundness of `TypedLower.tPrimE` for ALL `.w32` (`UInt32`) primitives:
`add`, `sub`, `mul`, `div`, `mod`, `land`, `lor`, `xor`, `shiftLeft`, `shiftRight`,
`complement`, `neg`, `ofNat`, `toNat`, and `convert` to all 4 widths. -/
theorem eval_tPrimE_w32_sound_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap}
    {wop : IxCC.Src.WordOp} {as : List Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hu32Tier : lp.tier = .u32 ∨ lp.tier = .u64)
    (hargsOk : WordArgsOk .w32 wop ρ as)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm (.word .w32 wop) as target st = .ok (res, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w32 wop) as) = .ok v →
      CoerceTargetOkWord target v) :
    ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w32 wop) as) = .ok v ∧
      TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
  have lib := ww.u32Lib hu32Tier
  have u32 := u32Contracts_of_lib lib
  have hneNone : lp.tier ≠ .none := by rcases hu32Tier with h32 | h64 <;> simp [*]
  have hbc := ww.lw.byteCheck hneNone
  unfold tPrimE at hprim
  cases wop with
  | add =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::add" = "UInt32::add" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨hsumW, rfl⟩ := lib.add na nb wa wb h2 w0 hm hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat ((na + nb) % U32.base)), ?_, .w32 hsumW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | sub =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::sub" = "UInt32::sub" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨hsubW, rfl⟩ := lib.sub na nb wa wb h2 w0 hm hnaW hnbW cal.toEvalFn
      have hsubEq : (na + U32.base - nb) % U32.base = (U32.base - nb + na) % U32.base := by
        have hnbLt : nb < 2 ^ 32 := isU32Word_lt hnbW; unfold U32.base; congr 1; omega
      rw [hsubEq] at hsubW
      refine ⟨.lit (.nat ((U32.base - nb + na) % U32.base)), ?_, .w32 hsubW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | mul =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_mul" = Lower.qualified "u32_mul" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨rfl, hmulW⟩ := TypedBackward.eval_u32_mul fc u32 (hasU32Mul ww.lw (hdem3.needU32Mul rfl))
        hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat ((na * nb) % U32.base)), ?_, .w32 hmulW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | div =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_div" = Lower.qualified "u32_div" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨rfl, hdivW⟩ := TypedGadgets.eval_u32_div fc hbc u32
        (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
        (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
        (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
        (hasU32Div ww.lw (hdem3.needU32Div rfl)) hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na / nb)), ?_, .w32 hdivW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | mod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_mod" = Lower.qualified "u32_mod" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨rfl, hmodW⟩ := TypedGadgets.eval_u32_mod fc hbc u32
        (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
        (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
        (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
        (hasU32Mod ww.lw (hdem3.needU32Mod rfl)) hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na % nb)), ?_, .w32 hmodW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | land =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::and" = "UInt32::and" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨handW, rfl⟩ := lib.and na nb wa wb h2 w0 hm hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na &&& nb)), ?_, .w32 handW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | lor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::or" = "UInt32::or" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨horW, rfl⟩ := lib.or na nb wa wb h2 w0 hm hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na ||| nb)), ?_, .w32 horW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | xor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::xor" = "UInt32::xor" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨hxorW, rfl⟩ := lib.xor na nb wa wb h2 w0 hm hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na ^^^ nb)), ?_, .w32 hxorW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | shiftLeft =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_shl" = Lower.qualified "u32_shl" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨rfl, hshlW⟩ := TypedBackward.eval_u32_shl fc hbc u32
        (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
        (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
        (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
        (ww.lw.hasPow56Loop (hdem3.needPow56 rfl)) (ww.lw.hasPow56 (hdem3.needPow56 rfl))
        (hasU32Mul ww.lw (hdem3.needU32Mul rfl)) (hasU32Shl ww.lw (hdem3.needU32Shl rfl))
        hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat ((na <<< (nb % 32)) % U32.base)), ?_, .w32 hshlW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | shiftRight =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_shr" = Lower.qualified "u32_shr" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32 fc ww hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨rfl, hshrW⟩ := TypedGadgets.eval_u32_shr fc hbc u32
        (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
        (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
        (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
        (ww.lw.hasPow56Loop (hdem3.needPow56 rfl)) (ww.lw.hasPow56 (hdem3.needPow56 rfl))
        (hasU32Shr ww.lw (hdem3.needU32Shr rfl)) hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na >>> (nb % 32))), ?_, .w32 hshrW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU32Word_lt hnaW) (isU32Word_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | complement =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := hleM.trans hdem2
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_complement" = Lower.qualified "u32_complement" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, h1, _, eva, cal⟩ := TypedBackward.evalExprN_call1_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨rfl, hcompW⟩ := TypedGadgets.eval_u32_complement fc u32
        (hasU32Comp ww.lw (hdem2.needU32Comp rfl)) hnaW cal.toEvalFn
      have hxorEq : (U32.base - 1) ^^^ na = U32.base - 1 - na :=
        allOnes_xor_eq_sub (k := 32) (isU32Word_lt hnaW)
      rw [← hxorEq] at hcompW
      refine ⟨.lit (.nat ((U32.base - 1) ^^^ na)), ?_, .w32 hcompW, ext1⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
        evalRhs_word1 (P := P) (w := .w32) haEv rfl rfl (Or.inr (isU32Word_lt hnaW))
    · exact False.elim (tLift_throw_false hprim)
  | neg =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, Lower.litE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::sub" = "UInt32::sub" from rfl,
        show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map, Nat.cast_zero] at ev0
      obtain ⟨_, wz, wa, h1, h2, _, evz, eva, csub⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨_, vz0, h0, _, evLit, cff⟩ := TypedBackward.evalExprN_call1_inv evz
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evLit
      obtain ⟨zn, hznLt, hzfEq, hznW, rfl⟩ := lib.from_field _ _ _ _ cff.toEvalFn
      have hzn0 : zn = 0 := (fc.natCast_inj56 (by unfold natLimit; omega) (lt_trans hznLt (by decide))
        (by simpa using Value.field.inj hzfEq)).symm
      subst hzn0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨hnegW, rfl⟩ := lib.sub 0 na wz wa h2 w0 hm hznW hnaW csub.toEvalFn
      simp only [Nat.zero_add] at hnegW
      refine ⟨.lit (.nat ((U32.base - na) % U32.base)), ?_, .w32 hnegW, ext1⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
        evalRhs_word1 (P := P) (w := .w32) haEv rfl rfl (Or.inr (isU32Word_lt hnaW))
    · exact False.elim (tLift_throw_false hprim)
  | ofNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · cases a with
      | lit l =>
        cases l with
        | nat n =>
          dsimp only at hprim
          refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hprim hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          obtain ⟨hw0, rfl⟩ := eval_u32LitExpr fc lib ev0
          refine ⟨.lit (.nat (n % U32.base)), ?_, .w32 hw0, Heap.Extends.refl _⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
            evalRhs_word1 (P := P) (w := .w32) (a := .lit (.nat n)) rfl rfl rfl (Or.inl rfl)
        | str s =>
          dsimp only [TypedLower.argIsW64Var, TypedLower.argIsW32Var, Bool.false_eq_true, ↓reduceIte] at hprim
          obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
          obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
          obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
          have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
          have hdem1 := hleM.trans hdem2
          refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "u32_of_field" = Lower.qualified "u32_of_field" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
          obtain ⟨_, wa, h1, _, eva, cal⟩ := TypedBackward.evalExprN_call1_inv ev0
          obtain ⟨na, haEv, _, _, _⟩ := eval_tArgE_natLimit fc ww (fun _ => hu32Tier) hxa hdem1 henv eva
          cases haEv
      | var x =>
        dsimp only at hprim
        by_cases h64 : TypedLower.argIsW64Var vm (.var x) = true
        · simp only [h64, ↓reduceIte] at hprim
          obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
          obtain ⟨e32, s2, hco32, hcoT⟩ := bind_ok_inv hprim
          have hdem2 := (TypedBackward.coerceE_spec hcoT).1.demand.trans hdem
          have hdem1 := (TypedBackward.coerceE_spec hco32).1.demand.trans hdem2
          have hu64 : lp.tier = .u64 := by
            unfold coerceE at hco32
            simp only [show (Rep.w64 == Rep.w32) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hco32
            obtain ⟨_, sa, hma, hco32'⟩ := bind_ok_inv hco32
            have hsa := tMark_ok_inv hma; subst hsa
            obtain ⟨_, sb, hfb, hco32''⟩ := bind_ok_inv hco32'
            obtain ⟨_, rfl⟩ := tFreshLocal_ok_inv hfb
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco32''
            obtain ⟨_, rfl⟩ := hco32''
            exact TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem2.needU64Bitwise rfl)
          refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hcoT hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          obtain ⟨na, haEv, hres, ext⟩ := eval_coerceE_w64_to_w32_mod ww hco32 hdem2 ev0
            (Q := fun n => (Arg.var x).eval ρ = some (.lit (.nat n)))
            (fun w1 hm1 ev1 => eval_tArgE_w64 fc ww hu64 hxa hdem1 henv ev1)
          refine ⟨.lit (.nat (na % U32.base)), ?_, .w32 hres, ext⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
            evalRhs_word1 (P := P) (w := .w32) haEv rfl rfl (Or.inl rfl)
        · simp only [h64, Bool.false_eq_true, ↓reduceIte] at hprim
          by_cases h32 : TypedLower.argIsW32Var vm (.var x) = true
          · simp only [h32, ↓reduceIte] at hprim
            obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
            refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w32_of_TypedLower.argIsW32Var h32 hxa henv ev0
            rw [← Nat.mod_eq_of_lt (isU32Word_lt hnaW)] at hnaW
            refine ⟨.lit (.nat (na % U32.base)), ?_, .w32 hnaW, ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
              evalRhs_word1 (P := P) (w := .w32) haEv rfl rfl (Or.inl rfl)
          · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hprim
            obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
            obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
            obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
            have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
            have hdem1 := hleM.trans hdem2
            refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            simp only [callE, qualifyExprF, qualifyExpr,
              show qualifyName "u32_of_field" = Lower.qualified "u32_of_field" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
            obtain ⟨_, wa, h1, _, eva, cal⟩ := TypedBackward.evalExprN_call1_inv ev0
            obtain ⟨na, haEv, hnaLt, rfl, ext⟩ :=
              eval_tArgE_natLimit fc ww (fun _ => hu32Tier) hxa hdem1 henv eva
            obtain ⟨rfl, hres⟩ := TypedGadgets.eval_u32_of_field fc u32
              (hasU32OfField ww.lw (hdem2.needU32OfField rfl)) hnaLt cal.toEvalFn
            refine ⟨.lit (.nat (na % U32.base)), ?_, .w32 hres, ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
              evalRhs_word1 (P := P) (w := .w32) haEv rfl rfl (Or.inl rfl)
      | erased =>
        dsimp only [TypedLower.argIsW64Var, TypedLower.argIsW32Var, Bool.false_eq_true, ↓reduceIte] at hprim
        obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
        obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
        obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
        have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem1 := hleM.trans hdem2
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [callE, qualifyExprF, qualifyExpr,
          show qualifyName "u32_of_field" = Lower.qualified "u32_of_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
        obtain ⟨_, wa, h1, _, eva, _⟩ := TypedBackward.evalExprN_call1_inv ev0
        obtain ⟨_, haEv, _, _, _⟩ := eval_tArgE_natLimit fc ww (fun _ => hu32Tier) hxa hdem1 henv eva
        cases haEv
    · exact False.elim (tLift_throw_false hprim)
  | toNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      change EvalExprN world dDepth [] locals (qualifyExprF F (u32ToFieldE' xa)) h w0 hm at ev0
      simp only [u32ToFieldE', callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
        show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, vc, h1, _, evC, calCf⟩ := TypedBackward.evalExprN_call1_inv ev0
      obtain ⟨_, wa, h0, _, eva, calC⟩ := TypedBackward.evalExprN_call1_inv evC
      obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨rfl, rfl⟩ := lib.compact na wa h0 vc h1 hnaW calC.toEvalFn
      obtain ⟨rfl, rfl⟩ := lib.compact_field _ h1 w0 hm calCf.toEvalFn
      have hnaLt : na < min (2 ^ 32) natLimit := lt_min (isU32Word_lt hnaW) (lt_trans (isU32Word_lt hnaW) (by decide))
      refine ⟨.lit (.nat na), ?_, .nat hnaLt, ext⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word1 (P := P) (w := .w32) haEv rfl rfl (Or.inr (isU32Word_lt hnaW))
    · exact False.elim (tLift_throw_false hprim)
  | convert w' =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      cases w' with
      | w8 =>
        have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hprim hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [callE, qualifyExprF, qualifyExpr,
          show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
          show qualifyName "UInt32::to_bytes" = "UInt32::to_bytes" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
        obtain ⟨_, vi, h2, _, evi, cu8⟩ := TypedBackward.evalExprN_call1_inv ev0
        obtain ⟨vs, evtb, hget⟩ := evalExprN_index_inv evi
        obtain ⟨_, wa, h1, _, eva, ctb⟩ := TypedBackward.evalExprN_call1_inv evtb
        obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨rfl, rfl⟩ := lib.to_bytes na wa h1 (.tuple vs) h2 hnaW ctb.toEvalFn
        obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, hvsEq⟩ := hnaW
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ h2 w0 hm cu8.toEvalFn
        have hmod : U32.pack b0 b1 b2 b3 % 256 = b0 := by unfold U32.pack; omega
        have hpackLt : U32.pack b0 b1 b2 b3 < U32.base := U32.pack_lt hb0 hb1 hb2 hb3
        rw [← hmod] at hb0 ⊢
        refine ⟨.lit (.nat (U32.pack b0 b1 b2 b3 % 256)), ?_, .w8 hb0, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w32) (wop := .convert .w8) haEv rfl rfl (Or.inr hpackLt)
      | w16 =>
        obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hprim
        obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
        have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, Lower.addE, TypedLower.mulE, Lower.litE, callE, vE, qualifyExprF, qualifyExpr,
          Lower.qualifyPat,
          show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
          show qualifyName "UInt32::to_bytes" = "UInt32::to_bytes" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
        obtain ⟨vtb, h1, evtb, evAdd⟩ := evalExprN_let_bind_inv ev0
        obtain ⟨_, wa, h0, _, eva, ctb⟩ := TypedBackward.evalExprN_call1_inv evtb
        obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem2 henv eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨rfl, rfl⟩ := lib.to_bytes na wa h0 vtb h1 hnaW ctb.toEvalFn
        obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hnaW
        obtain ⟨vl, vr, h2, evL, evR, hadd⟩ := evalExprN_binary_inv evAdd
        obtain ⟨_, vi0, h1', _, evi0, cu0⟩ := TypedBackward.evalExprN_call1_inv evL
        obtain ⟨vs0, evt0, hg0⟩ := evalExprN_index_inv evi0
        obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evt0
        simp at hl0; subst hl0
        simp at hg0; subst hg0
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ vl h2 cu0.toEvalFn
        obtain ⟨v256, vhi, h3, ev256, evHi, hmul⟩ := evalExprN_binary_inv evR
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        obtain ⟨_, vi1, h2', _, evi1, cu1⟩ := TypedBackward.evalExprN_call1_inv evHi
        obtain ⟨vs1, evt1, hg1⟩ := evalExprN_index_inv evi1
        obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evt1
        simp at hl1; subst hl1
        simp at hg1; subst hg1
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ vhi _ cu1.toEvalFn
        simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
        simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
        have hmod : U32.pack b0 b1 b2 b3 % 65536 = b0 + 256 * b1 := by unfold U32.pack; omega
        have hlt16 : U32.pack b0 b1 b2 b3 % 65536 < 65536 := by omega
        have hcast : ((b0 : F) + (256 : Nat) * (b1 : F)) = ((U32.pack b0 b1 b2 b3 % 65536 : Nat) : F) := by
          rw [hmod]; push_cast; ring
        rw [hcast]
        refine ⟨.lit (.nat (U32.pack b0 b1 b2 b3 % 65536)), ?_, .w16 hlt16, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w32) (wop := .convert .w16) haEv rfl rfl (Or.inr (U32.pack_lt hb0 hb1 hb2 hb3))
      | w32 =>
        have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hprim hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv ev0
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        refine ⟨.lit (.nat na), ?_, .w32 hnaW, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w32) (wop := .convert .w32) haEv rfl rfl (Or.inr (isU32Word_lt hnaW))
      | w64 =>
        obtain ⟨e64, s2, hco64, hcoT⟩ := bind_ok_inv hprim
        have hdem2 := (TypedBackward.coerceE_spec hcoT).1.demand.trans hdem
        have hdem1 := (TypedBackward.coerceE_spec hco64).1.demand.trans hdem2
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hcoT hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        exact eval_coerceE_word fc ww (Or.inl rfl) (fun _ => hu32Tier) hco64 hdem2 ev0
          (fun w1 hm1 ev1 => by
            obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w32 fc ww hu32Tier hxa hdem1 henv ev1
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            refine ⟨.lit (.nat na), ?_, .w32 hnaW, ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word1 (P := P) (w := .w32) (wop := .convert .w64) haEv rfl rfl (Or.inr (isU32Word_lt hnaW)))
          (fun _ _ => trivial)
    · exact False.elim (tLift_throw_false hprim)
  | decEq | decLt | decLe | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR
  | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
    dsimp only at hprim
    exact False.elim (tLift_throw_false hprim)

/-! ### Complete `.w64` Backward Soundness (`eval_tPrimE_w64_sound_N`) -/

set_option maxHeartbeats 1200000 in
/-- Complete backward soundness of `TypedLower.tPrimE` for ALL `.w64` (`UInt64`) primitives:
`add`, `sub`, `mul`, `div`, `mod`, `land`, `lor`, `xor`, `shiftRight` (both fast `.lit 32` and
general `u64_shr`), `shiftLeft` (`u64_shl`), `complement`, `neg`, `ofNat`, `toNat`,
`mulWideLo`, `mulWideHi`, and `convert` to all 4 widths.
Needs ZERO `WordArgsOk` hypothesis because every `.w64` operand lowering enforces `< 2^64` directly! -/
theorem eval_tPrimE_w64_sound_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap}
    {wop : IxCC.Src.WordOp} {as : List Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hlocVm : Lower.AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm (.word .w64 wop) as target st = .ok (res, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w64 wop) as) = .ok v →
      CoerceTargetOkWord target v) :
    ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w64 wop) as) = .ok v ∧
      TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
  have localName_ne : ∀ {i j : Nat}, i ≠ j → Lower.localName i ≠ Lower.localName j :=
    fun hij heq => hij (Lower.localName_inj heq)
  unfold tPrimE at hprim
  dsimp only at hprim
  obtain ⟨_, s0, hm0, hprim⟩ := bind_ok_inv hprim
  have hs0 := tMark_ok_inv hm0; subst hs0
  have tierOf : ∀ {sx : TState}, TypedBackward.DemandLe { st with demand := { st.demand with needU64Bitwise := true } }.demand sx.demand →
      TypedBackward.DemandLe sx.demand lp.demand → lp.tier = .u64 :=
    fun h1 h2 => TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered
      (h2.needU64Bitwise (h1.needU64Bitwise rfl))
  cases wop with
  | add =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64Extra := ww.u64Extra hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::add" = "UInt64::add" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨ws, hsumW, hvsEq, rfl⟩ := u64Extra.add na nb wa wb h2 (.tuple vs) hm hnaW hnbW cal.toEvalFn
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((na + nb) % U64.base)), ?_, .w64 hsumW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | sub =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::sub_with_borrow" = "UInt64::sub_with_borrow" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨wd, hsubW, hvsEq, rfl⟩ := u64.sub_with_borrow na nb wa wb h2 (.tuple vs) hm hnaW hnbW cal.toEvalFn
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      have hsubEq : (na + U64.base - nb) % U64.base = (U64.base - nb + na) % U64.base := by
        have hnbLt : nb < 2 ^ 64 := isU64Val_lt hnbW; unfold U64.base; congr 1; omega
      rw [hsubEq] at hsubW
      refine ⟨.lit (.nat ((U64.base - nb + na) % U64.base)), ?_, .w64 hsubW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | mul =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::mul" = "UInt64::mul" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨wlo, whi, hloW, _, hvsEq, rfl⟩ := u64.mul na nb wa wb h2 (.tuple vs) hm hnaW hnbW cal.toEvalFn
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((na * nb) % U64.base)), ?_, .w64 hloW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | div =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hprim⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      obtain ⟨tx, s4, htx, hprim⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv htx
      obtain ⟨ty, s5, hty, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hty
      have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem5
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      have hneedDM : lp.demand.needU64DivMod = true := hdem5.needU64DivMod rfl
      have hnext : st.nextLocal ≤ s2.nextLocal :=
        Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.letE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev0
      obtain ⟨wa, h1, eva, evLetY⟩ := evalExprN_let_bind_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨wb, h2, evb, evMatch⟩ := evalExprN_let_bind_inv evLetY
      have henv1 := (henv.extend ext1).cons_unused (w := wa) (hlocVm.not_mem hnext)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 henv1 evb
      obtain ⟨vscr, h3, evScr, hbr⟩ := TypedBackward.evalExprN_match_lit_wild_inv evMatch
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::is_zero" = "UInt64::is_zero" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evScr
      obtain ⟨_, vty, h2', _, evTy, ciz⟩ := TypedBackward.evalExprN_call1_inv evScr
      obtain ⟨hlTy, rfl⟩ := evalExprN_var_inv evTy
      simp at hlTy; subst hlTy
      obtain ⟨rfl, rfl⟩ := u64.is_zero nb wb _ vscr h3 hnbW ciz.toEvalFn
      rcases hbr with ⟨h1Eq, evZero⟩ | ⟨h1Ne, evDiv⟩
      · have hnb0 : nb = 0 := by
          by_contra hne
          simp only [hne, ↓reduceIte, Value.field.injEq] at h1Eq
          have := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
            (show ((0 : Nat) : F) = ((1 : Nat) : F) by simp [h1Eq])
          omega
        subst hnb0
        simp only [callE, Lower.litE, qualifyExprF, qualifyExpr,
          show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map, Nat.cast_zero] at evZero
        obtain ⟨_, v0, h3', _, evLit0, cff⟩ := TypedBackward.evalExprN_call1_inv evZero
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evLit0
        obtain ⟨zn, hznLt, hzf, hznW, rfl⟩ := u64.from_field _ _ _ _ cff.toEvalFn
        have hzn0 : zn = 0 := (fc.natCast_inj56 (by unfold natLimit; omega) hznLt
          (by simpa using Value.field.inj hzf)).symm
        subst hzn0
        refine ⟨.lit (.nat (na / 0)), ?_, .w64 (by simpa using hznW), ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word2' (P := P) (w := .w64) (wop := .div) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
      · have hnbNe0 : nb ≠ 0 := by
          intro h0; subst h0; simp at h1Ne
        simp only [callE, vE, qualifyExprF, qualifyExpr,
          show qualifyName "w_divmod" = Lower.qualified "w_divmod" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evDiv
        obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv evDiv
        obtain ⟨_, vtx, vty', h2a, h2b, _, evTx, evTy', cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
        obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evTx
        have hneTxTy : (Lower.localName (s2.nextLocal + 1) == Lower.localName s2.nextLocal) = false :=
          beq_false_of_ne (localName_ne (by omega))
        simp [hneTxTy] at hlTx; subst hlTx
        obtain ⟨hlTy', rfl⟩ := evalExprN_var_inv evTy'
        simp at hlTy'; subst hlTy'
        obtain ⟨_, wq, wr, hqW, _, hvsEq, rfl⟩ := eval_w_divmod fc.toFieldCompatible u64 (hasWAdd ww.lw hneedDM)
          (hasWDivmod ww.lw hneedDM) hnaW hnbW cdm.toEvalFn
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        refine ⟨.lit (.nat (na / nb)), ?_, .w64 hqW, ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | mod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hprim⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      obtain ⟨tx, s4, htx, hprim⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv htx
      obtain ⟨ty, s5, hty, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hty
      have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem5
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      have hneedDM : lp.demand.needU64DivMod = true := hdem5.needU64DivMod rfl
      have hnext : st.nextLocal ≤ s2.nextLocal :=
        Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.letE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev0
      obtain ⟨wa, h1, eva, evLetY⟩ := evalExprN_let_bind_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨wb, h2, evb, evMatch⟩ := evalExprN_let_bind_inv evLetY
      have henv1 := (henv.extend ext1).cons_unused (w := wa) (hlocVm.not_mem hnext)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 henv1 evb
      obtain ⟨vscr, h3, evScr, hbr⟩ := TypedBackward.evalExprN_match_lit_wild_inv evMatch
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::is_zero" = "UInt64::is_zero" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evScr
      obtain ⟨_, vty, h2', _, evTy, ciz⟩ := TypedBackward.evalExprN_call1_inv evScr
      obtain ⟨hlTy, rfl⟩ := evalExprN_var_inv evTy
      simp at hlTy; subst hlTy
      obtain ⟨rfl, rfl⟩ := u64.is_zero nb wb _ vscr h3 hnbW ciz.toEvalFn
      have hneTxTy : (Lower.localName (s2.nextLocal + 1) == Lower.localName s2.nextLocal) = false :=
        beq_false_of_ne (localName_ne (by omega))
      rcases hbr with ⟨h1Eq, evZero⟩ | ⟨h1Ne, evMod⟩
      · have hnb0 : nb = 0 := by
          by_contra hne
          simp only [hne, ↓reduceIte, Value.field.injEq] at h1Eq
          have := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
            (show ((0 : Nat) : F) = ((1 : Nat) : F) by simp [h1Eq])
          omega
        subst hnb0
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evZero
        obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evZero
        simp [hneTxTy] at hlTx; subst hlTx
        refine ⟨.lit (.nat (na % 0)), ?_, .w64 (by simpa using hnaW), ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word2' (P := P) (w := .w64) (wop := .mod) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
      · have hnbNe0 : nb ≠ 0 := by
          intro h0; subst h0; simp at h1Ne
        simp only [callE, vE, qualifyExprF, qualifyExpr,
          show qualifyName "w_divmod" = Lower.qualified "w_divmod" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evMod
        obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv evMod
        obtain ⟨_, vtx, vty', h2a, h2b, _, evTx, evTy', cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
        obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evTx
        simp [hneTxTy] at hlTx; subst hlTx
        obtain ⟨hlTy', rfl⟩ := evalExprN_var_inv evTy'
        simp at hlTy'; subst hlTy'
        obtain ⟨_, wq, wr, _, hrW, hvsEq, rfl⟩ := eval_w_divmod fc.toFieldCompatible u64 (hasWAdd ww.lw hneedDM)
          (hasWDivmod ww.lw hneedDM) hnaW hnbW cdm.toEvalFn
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        refine ⟨.lit (.nat (na % nb)), ?_, .w64 hrW, ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | land =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::and" = "UInt64::and" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨handW, rfl⟩ := u64.and na nb wa wb h2 w0 hm hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na &&& nb)), ?_, .w64 handW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | lor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::or" = "UInt64::or" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨horW, rfl⟩ := u64.or na nb wa wb h2 w0 hm hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na ||| nb)), ?_, .w64 horW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | xor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::xor" = "UInt64::xor" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨hxorW, rfl⟩ := u64.xor na nb wa wb h2 w0 hm hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat (na ^^^ nb)), ?_, .w64 hxorW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | shiftRight =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      have hGen : ∀ {s1' : TState},
          (tArgE { P, cert, feat := scanFeatures P, sched } vm b .w64 >>= fun xb =>
           (fun s => .ok ((), { s with demand := { s.demand with needU64Shr := true, needDivMod56 := true, needPow56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
           coerceE { P, cert, feat := scanFeatures P, sched } .w64 target (callE "u64_shr" [xa, xb])) s1' = .ok (res, st') →
          TypedBackward.DemandLe { st with demand := { st.demand with needU64Bitwise := true } }.demand s1'.demand →
          (∀ w1 h1, EvalExprN world dDepth [] locals (qualifyExprF F xa) h w1 h1 →
            ∃ na, a.eval ρ = some (.lit (.nat na)) ∧ isU64Val na w1 ∧ Heap.Extends h h1) →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w64 .shiftRight) [a, b]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro s1' hrem hle01' hxaEval
        obtain ⟨xb, s2, hxb, hrem⟩ := bind_ok_inv hrem
        obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hrem
        simp only [Except.ok.injEq, Prod.mk.injEq] at hm3
        obtain ⟨_, rfl⟩ := hm3
        have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needU64Shr := true, needDivMod56 := true, needPow56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
          constructor <;> intro hd <;> first | exact hd | rfl
        have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem2 := hleM.trans hdem3
        have hu64 := tierOf (hle01'.trans (TypedBackward.tArgE_spec hxb).1.demand) hdem2
        have hneNone : lp.tier ≠ .none := by simp [hu64]
        have lib := ww.u32Lib (Or.inr hu64)
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [callE, qualifyExprF, qualifyExpr,
          show qualifyName "u64_shr" = Lower.qualified "u64_shr" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
        obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
        obtain ⟨na, haEv, hnaW, ext1⟩ := hxaEval wa h1 eva
        obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
        obtain ⟨rfl, hshrW⟩ := eval_u64_shr fc (ww.lw.byteCheck hneNone) lib
          (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
          (ww.lw.hasPow56Loop (hdem3.needPow56 rfl)) (ww.lw.hasPow56 (hdem3.needPow56 rfl))
          (hasU64Shr ww.lw (hdem3.needU64Shr rfl)) hnaW hnbW cal.toEvalFn
        refine ⟨.lit (.nat (na >>> (nb % 64))), ?_, .w64 hshrW, ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
      -- Split on `b = .lit (.nat 32)` vs general `b`
      split at hprim
      · obtain ⟨tmp, s2, htmp, hprim⟩ := bind_ok_inv hprim
        obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv htmp
        obtain ⟨z0, s3, hz0, hco⟩ := bind_ok_inv hprim
        obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hz0
        have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
        have lib := ww.u32Lib (Or.inr hu64)
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, callE, Lower.litE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
          show qualifyName "UInt8::from_fields" = "UInt8::from_fields" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
          Nat.cast_zero] at ev0
        obtain ⟨wa, h1, eva, evLetZ⟩ := evalExprN_let_bind_inv ev0
        obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
        obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩ := hnaW
        obtain ⟨vz0, _, h2, evZ0, evArr⟩ := evalExprN_let_tuple2_wild_inv evLetZ
        obtain ⟨_, v0a, v0b, h1a, h1b, _, ev0a, ev0b, cz0⟩ := TypedBackward.evalExprN_call2_inv evZ0
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0a
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0b
        obtain ⟨hzTup, rfl, _⟩ := lib.u8_from_fields _ _ _ _ _ cz0.toEvalFn
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hzTup
        obtain ⟨rfl, _⟩ := hzTup
        obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _,
          er0, er1, er2, er3, er4, er5, er6, er7, rfl⟩ := evalExprN_array8_inv evArr
        have hneTmpZ0 : (Lower.localName (s1.nextLocal + 1) == Lower.localName s1.nextLocal) = false :=
          beq_false_of_ne (localName_ne (by omega))
        have idxTmp : ∀ {i} {vi} {ha hb},
            EvalExprN world dDepth []
              ((Lower.localName (s1.nextLocal + 1), Value.field 0) ::
               (Lower.localName s1.nextLocal, Value.tuple
                 [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
                  .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)]) :: locals)
              (.index (.var (Lower.localName s1.nextLocal)) i) ha vi hb →
            ([Value.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
              .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)] :
              List (SourceValue F))[i]? = some vi ∧ hb = ha := by
          intro i vi ha hb evi
          obtain ⟨vs, evv, hg⟩ := evalExprN_index_inv evi
          obtain ⟨hl, rfl⟩ := evalExprN_var_inv evv
          simp [hneTmpZ0] at hl; subst hl
          exact ⟨hg, rfl⟩
        obtain ⟨hg0, rfl⟩ := idxTmp er0; simp at hg0; subst hg0
        obtain ⟨hg1, rfl⟩ := idxTmp er1; simp at hg1; subst hg1
        obtain ⟨hg2, rfl⟩ := idxTmp er2; simp at hg2; subst hg2
        obtain ⟨hg3, rfl⟩ := idxTmp er3; simp at hg3; subst hg3
        obtain ⟨hl4, rfl⟩ := evalExprN_var_inv er4; simp at hl4; subst hl4
        obtain ⟨hl5, rfl⟩ := evalExprN_var_inv er5; simp at hl5; subst hl5
        obtain ⟨hl6, rfl⟩ := evalExprN_var_inv er6; simp at hl6; subst hl6
        obtain ⟨hl7, rfl⟩ := evalExprN_var_inv er7; simp at hl7; subst hl7
        have hshr32 : U64.pack a0 a1 a2 a3 a4 a5 a6 a7 >>> (32 % 64) = U64.pack a4 a5 a6 a7 0 0 0 0 := by
          rw [show (32 : Nat) % 64 = 32 from rfl, u64_pack_split32,
            u64_shr_ge32 (U32.pack_lt ha0 ha1 ha2 ha3) (Nat.le_refl 32)]
          simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one]
          unfold U64.pack U32.pack; omega
        have hresW : isU64Val (U64.pack a0 a1 a2 a3 a4 a5 a6 a7 >>> (32 % 64))
            (.tuple [.field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F),
                     .field 0, .field 0, .field 0, .field 0]) := by
          refine ⟨a4, a5, a6, a7, 0, 0, 0, 0, ha4, ha5, ha6, ha7, by decide, by decide, by decide, by decide,
            hshr32, ?_⟩
          simp
        refine ⟨.lit (.nat (U64.pack a0 a1 a2 a3 a4 a5 a6 a7 >>> (32 % 64))), ?_, .w64 hresW, ext1⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word2' (P := P) (w := .w64) haEv (b := .lit (.nat 32)) rfl rfl rfl
            (U64.pack_lt ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7) (by decide)
      · have hprim' : (tArgE { P, cert, feat := scanFeatures P, sched } vm b .w64 >>= fun xb =>
            (fun s => .ok ((), { s with demand := { s.demand with needU64Shr := true, needDivMod56 := true, needPow56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
            coerceE { P, cert, feat := scanFeatures P, sched } .w64 target (callE "u64_shr" [xa, xb])) s1 = .ok (res, st') := hprim
        have hu64' : lp.tier = .u64 := by
          obtain ⟨xb, s2, hxb, hrem⟩ := bind_ok_inv hprim'
          obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hrem
          simp only [Except.ok.injEq, Prod.mk.injEq] at hm3
          obtain ⟨_, rfl⟩ := hm3
          have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needU64Shr := true, needDivMod56 := true, needPow56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
            constructor <;> intro hd <;> first | exact hd | rfl
          exact tierOf ((TypedBackward.tArgE_spec hxa).1.demand.trans (TypedBackward.tArgE_spec hxb).1.demand)
            (hleM.trans ((TypedBackward.coerceE_spec hco).1.demand.trans hdem))
        have hdem1' : TypedBackward.DemandLe s1.demand lp.demand := by
          obtain ⟨xb, s2, hxb, hrem⟩ := bind_ok_inv hprim'
          obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hrem
          simp only [Except.ok.injEq, Prod.mk.injEq] at hm3
          obtain ⟨_, rfl⟩ := hm3
          have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needU64Shr := true, needDivMod56 := true, needPow56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
            constructor <;> intro hd <;> first | exact hd | rfl
          exact (TypedBackward.tArgE_spec hxb).1.demand.trans
            (hleM.trans ((TypedBackward.coerceE_spec hco).1.demand.trans hdem))
        exact hGen hprim' (TypedBackward.tArgE_spec hxa).1.demand
          (fun w1 h1 ev1 => eval_tArgE_w64 fc ww hu64' hxa hdem1' henv ev1)
    · exact False.elim (tLift_throw_false hprim)
  | shiftLeft =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have hneNone : lp.tier ≠ .none := by simp [hu64]
      have lib := ww.u32Lib (Or.inr hu64)
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u64_shl" = Lower.qualified "u64_shl" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨rfl, hshlW⟩ := eval_u64_shl fc (ww.lw.byteCheck hneNone) lib
        (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
        (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
        (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
        (ww.lw.hasPow56Loop (hdem3.needPow56 rfl)) (ww.lw.hasPow56 (hdem3.needPow56 rfl))
        (hasU32Mul ww.lw (hdem3.needU32Mul rfl)) (hasU64Shl ww.lw (hdem3.needU64Shl rfl))
        hnaW hnbW cal.toEvalFn
      refine ⟨.lit (.nat ((na <<< (nb % 64)) % U64.base)), ?_, .w64 hshlW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | complement =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨tmp, s2, htmp, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv htmp
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have lib := ww.u32Lib (Or.inr hu64)
      have u64Extra := ww.u64Extra hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.letE, Lower.subE, Lower.litE, callE, vE, qualifyExprF, qualifyExpr,
        Lower.qualifyPat,
        show qualifyName "UInt64::from_fields" = "UInt64::from_fields" from rfl,
        show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
      obtain ⟨wa, h1, eva, evCall⟩ := evalExprN_let_bind_inv ev0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩ := hnaW
      obtain ⟨_, varr, h2, _, evArr, cff⟩ := TypedBackward.evalExprN_call1_inv evCall
      obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _,
        er0, er1, er2, er3, er4, er5, er6, er7, rfl⟩ := evalExprN_array8_inv evArr
      have subByte : ∀ {i bi : Nat} {ri : SourceValue F} {ha hb},
          ([Value.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
            .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)] :
            List (SourceValue F))[i]? = some (.field (bi : F)) →
          bi < 256 →
          EvalExprN world dDepth []
            ((Lower.localName s1.nextLocal, Value.tuple
              [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
               .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)]) :: locals)
            (.binary .sub (.literal ((255 : Nat) : F))
              (.call "UInt8::to_field" (some []) [.index (.var (Lower.localName s1.nextLocal)) i]))
            ha ri hb →
          ri = .field (((255 - bi : Nat) : F)) ∧ hb = ha := by
        intro i bi ri ha hb hget hbi evSub
        obtain ⟨v255, vu, hm0, ev255, evu, hsub⟩ := evalExprN_binary_inv evSub
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev255
        obtain ⟨_, vi, hm1, _, evi, cu8⟩ := TypedBackward.evalExprN_call1_inv evu
        obtain ⟨vs, evv, hg⟩ := evalExprN_index_inv evi
        obtain ⟨hl, rfl⟩ := evalExprN_var_inv evv
        simp at hl; subst hl
        rw [hget] at hg; simp at hg; subst hg
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cu8.toEvalFn
        simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
        exact ⟨by rw [← Nat.cast_sub (by omega : bi ≤ 255)], rfl⟩
      obtain ⟨rfl, rfl⟩ := subByte (i := 0) (bi := a0) rfl ha0 er0
      obtain ⟨rfl, rfl⟩ := subByte (i := 1) (bi := a1) rfl ha1 er1
      obtain ⟨rfl, rfl⟩ := subByte (i := 2) (bi := a2) rfl ha2 er2
      obtain ⟨rfl, rfl⟩ := subByte (i := 3) (bi := a3) rfl ha3 er3
      obtain ⟨rfl, rfl⟩ := subByte (i := 4) (bi := a4) rfl ha4 er4
      obtain ⟨rfl, rfl⟩ := subByte (i := 5) (bi := a5) rfl ha5 er5
      obtain ⟨rfl, rfl⟩ := subByte (i := 6) (bi := a6) rfl ha6 er6
      obtain ⟨rfl, rfl⟩ := subByte (i := 7) (bi := a7) rfl ha7 er7
      obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
        he0, he1, he2, he3, he4, he5, he6, he7, _, hresW, rfl⟩ :=
        u64Extra.from_fields _ _ _ _ _ _ _ _ _ _ _ cff.toEvalFn
      have hinj : ∀ {x y : Nat}, x < 256 → y < 256 → (Value.field (x : F) : SourceValue F) = Value.field (y : F) → x = y :=
        fun hx hy hfeq => fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega) (Value.field.inj hfeq)
      have eq0 := hinj (by omega) hc0 he0; subst eq0
      have eq1 := hinj (by omega) hc1 he1; subst eq1
      have eq2 := hinj (by omega) hc2 he2; subst eq2
      have eq3 := hinj (by omega) hc3 he3; subst eq3
      have eq4 := hinj (by omega) hc4 he4; subst eq4
      have eq5 := hinj (by omega) hc5 he5; subst eq5
      have eq6 := hinj (by omega) hc6 he6; subst eq6
      have eq7 := hinj (by omega) hc7 he7; subst eq7
      have hcompEq : U64.pack (255 - a0) (255 - a1) (255 - a2) (255 - a3)
          (255 - a4) (255 - a5) (255 - a6) (255 - a7) =
          (2 ^ 64 - 1) ^^^ U64.pack a0 a1 a2 a3 a4 a5 a6 a7 := by
        rw [u64_complement_pack ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7,
          allOnes_xor_eq_sub (k := 64) (U64.pack_lt ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7)]
        rfl
      rw [hcompEq] at hresW
      refine ⟨.lit (.nat ((2 ^ 64 - 1) ^^^ U64.pack a0 a1 a2 a3 a4 a5 a6 a7)), ?_, .w64 hresW, ext1⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word1 (P := P) (w := .w64) (wop := .complement) haEv rfl rfl (Or.inr (U64.pack_lt ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7))
    · exact False.elim (tLift_throw_false hprim)
  | neg =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, Lower.litE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::sub_with_borrow" = "UInt64::sub_with_borrow" from rfl,
        show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map, Nat.cast_zero] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, wz, wa, h1, h2, _, evz, eva, csub⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨_, vz0, h0, _, evLit, cff⟩ := TypedBackward.evalExprN_call1_inv evz
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evLit
      obtain ⟨zn, hznLt, hzf, hznW, rfl⟩ := u64.from_field _ _ _ _ cff.toEvalFn
      have hzn0 : zn = 0 := (fc.natCast_inj56 (by unfold natLimit; omega) hznLt
        (by simpa using Value.field.inj hzf)).symm
      subst hzn0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨wd, hnegW, hvsEq, rfl⟩ := u64.sub_with_borrow 0 na wz wa h2 (.tuple vs) hm hznW hnaW csub.toEvalFn
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp only [Nat.zero_add] at hnegW
      refine ⟨.lit (.nat ((U64.base - na) % U64.base)), ?_, .w64 hnegW, ext1⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
        evalRhs_word1 (P := P) (w := .w64) haEv rfl rfl (Or.inr (isU64Val_lt hnaW))
    · exact False.elim (tLift_throw_false hprim)
  | ofNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · cases a with
      | lit l =>
        cases l with
        | nat n =>
          dsimp only at hprim
          have hu64 := tierOf (TypedBackward.DemandLe.refl _) ((TypedBackward.coerceE_spec hprim).1.demand.trans hdem)
          have u64Extra := ww.u64Extra hu64
          refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hprim hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          obtain ⟨hw0, rfl⟩ := eval_u64LitExpr fc u64Extra ev0
          refine ⟨.lit (.nat (n % U64.base)), ?_, .w64 hw0, Heap.Extends.refl _⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
            evalRhs_word1 (P := P) (w := .w64) (a := .lit (.nat n)) rfl rfl rfl (Or.inl rfl)
        | str s =>
          dsimp only [TypedLower.argIsW64Var, Bool.false_eq_true, ↓reduceIte] at hprim
          obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
          have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
          have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
          refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
          obtain ⟨_, wa, h1, _, eva, _⟩ := TypedBackward.evalExprN_call1_inv ev0
          obtain ⟨_, haEv, _, _, _⟩ := eval_tArgE_natLimit fc ww (fun _ => Or.inr hu64) hxa hdem1 henv eva
          cases haEv
      | var x =>
        dsimp only at hprim
        by_cases h64 : TypedLower.argIsW64Var vm (.var x) = true
        · simp only [h64, ↓reduceIte] at hprim
          obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
          have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
          have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
          refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv ev0
          rw [← Nat.mod_eq_of_lt (isU64Val_lt hnaW)] at hnaW
          refine ⟨.lit (.nat (na % U64.base)), ?_, .w64 hnaW, ext⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
            evalRhs_word1 (P := P) (w := .w64) haEv rfl rfl (Or.inl rfl)
        · simp only [h64, Bool.false_eq_true, ↓reduceIte] at hprim
          obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
          have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
          have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
          have u64 := ww.lw.u64 hu64
          refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
          obtain ⟨_, wa, h1, _, eva, cff⟩ := TypedBackward.evalExprN_call1_inv ev0
          obtain ⟨na, haEv, hnaLt, rfl, ext⟩ :=
            eval_tArgE_natLimit fc ww (fun _ => Or.inr hu64) hxa hdem1 henv eva
          obtain ⟨m, hmLt, hfeq, hu, rfl⟩ := u64.from_field _ _ _ _ cff.toEvalFn
          have hnm : na = m := fc.natCast_inj56 hnaLt hmLt (Value.field.inj hfeq)
          subst hnm
          rw [← Nat.mod_eq_of_lt (lt_trans hnaLt (by decide) : na < U64.base)] at hu
          refine ⟨.lit (.nat (na % U64.base)), ?_, .w64 hu, ext⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
            evalRhs_word1 (P := P) (w := .w64) haEv rfl rfl (Or.inl rfl)
      | erased =>
        dsimp only [TypedLower.argIsW64Var, Bool.false_eq_true, ↓reduceIte] at hprim
        obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
        have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [callE, qualifyExprF, qualifyExpr,
          show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
        obtain ⟨_, wa, h1, _, eva, _⟩ := TypedBackward.evalExprN_call1_inv ev0
        obtain ⟨_, haEv, _, _, _⟩ := eval_tArgE_natLimit fc ww (fun _ => Or.inr hu64) hxa hdem1 henv eva
        cases haEv
    · exact False.elim (tLift_throw_false hprim)
  | toNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      by_cases ht64 : target = .w64
      · subst ht64
        simp only [beq_self_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at hprim
        obtain ⟨rfl, rfl⟩ := hprim
        have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem
        obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem henv ev
        refine ⟨.lit (.nat na), ?_, .w64 hnaW, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word1 (P := P) (w := .w64) haEv rfl rfl (Or.inr (isU64Val_lt hnaW))
      · have hne : (target == .w64) = false := beq_false_of_ne ht64
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hprim
        have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
        have u64 := ww.lw.u64 hu64
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hprim hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [callE, qualifyExprF, qualifyExpr,
          show qualifyName "UInt64::to_field" = "UInt64::to_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
        obtain ⟨_, wa, h1, _, eva, ctf⟩ := TypedBackward.evalExprN_call1_inv ev0
        obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
        obtain ⟨hnLt, rfl, rfl⟩ := u64.to_field na wa h1 w0 hm hnaW ctf.toEvalFn
        refine ⟨.lit (.nat na), ?_, .nat (by simpa using hnLt), ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word1 (P := P) (w := .w64) haEv rfl rfl (Or.inr (isU64Val_lt hnaW))
    · exact False.elim (tLift_throw_false hprim)
  | mulWideLo =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::mul" = "UInt64::mul" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨wlo, whi, hloW, _, hvsEq, rfl⟩ := u64.mul na nb wa wb h2 (.tuple vs) hm hnaW hnbW cal.toEvalFn
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((na * nb) % U64.base)), ?_, .w64 hloW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | mulWideHi =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := bind_ok_inv hprim
      have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
      have u64 := ww.lw.u64 hu64
      refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::mul" = "UInt64::mul" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64 fc ww hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨wlo, whi, _, hhiW, hvsEq, rfl⟩ := u64.mul na nb wa wb h2 (.tuple vs) hm hnaW hnbW cal.toEvalFn
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((na * nb) / U64.base)), ?_, .w64 hhiW, ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
        evalRhs_word2' (P := P) haEv hbEv rfl rfl (isU64Val_lt hnaW) (isU64Val_lt hnbW)
    · exact False.elim (tLift_throw_false hprim)
  | convert w' =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      cases w' with
      | w8 =>
        have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
        have lib := ww.u32Lib (Or.inr hu64)
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hprim hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [callE, qualifyExprF, qualifyExpr,
          show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
        obtain ⟨_, vi, h1, _, evi, cu8⟩ := TypedBackward.evalExprN_call1_inv ev0
        obtain ⟨vs, eva, hget⟩ := evalExprN_index_inv evi
        obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
        obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, hvsEq⟩ := hnaW
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cu8.toEvalFn
        have hmod : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 256 = b0 := by unfold U64.pack; omega
        have hpackLt : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 < U64.base :=
          U64.pack_lt hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
        rw [← hmod] at hb0 ⊢
        refine ⟨.lit (.nat (U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 256)), ?_, .w8 hb0, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w64) (wop := .convert .w8) haEv rfl rfl (Or.inr hpackLt)
      | w16 =>
        obtain ⟨tmp, s2, hfr, hco⟩ := bind_ok_inv hprim
        obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hfr
        have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
        have lib := ww.u32Lib (Or.inr hu64)
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, Lower.addE, TypedLower.mulE, Lower.litE, callE, vE, qualifyExprF, qualifyExpr,
          Lower.qualifyPat,
          show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
        obtain ⟨wa, h1, eva, evAdd⟩ := evalExprN_let_bind_inv ev0
        obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv eva
        obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hnaW
        obtain ⟨vl, vr, h2, evL, evR, hadd⟩ := evalExprN_binary_inv evAdd
        obtain ⟨_, vi0, h1', _, evi0, cu0⟩ := TypedBackward.evalExprN_call1_inv evL
        obtain ⟨vs0, evt0, hg0⟩ := evalExprN_index_inv evi0
        obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evt0
        simp at hl0; subst hl0
        simp at hg0; subst hg0
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cu0.toEvalFn
        obtain ⟨v256, vhi, h3, ev256, evHi, hmul⟩ := evalExprN_binary_inv evR
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        obtain ⟨_, vi1, h2', _, evi1, cu1⟩ := TypedBackward.evalExprN_call1_inv evHi
        obtain ⟨vs1, evt1, hg1⟩ := evalExprN_index_inv evi1
        obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evt1
        simp at hl1; subst hl1
        simp at hg1; subst hg1
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cu1.toEvalFn
        simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
        simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
        have hmod : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 65536 = b0 + 256 * b1 := by unfold U64.pack; omega
        have hlt16 : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 65536 < 65536 := by omega
        have hcast : ((b0 : F) + (256 : Nat) * (b1 : F)) =
            ((U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 65536 : Nat) : F) := by
          rw [hmod]; push_cast; ring
        rw [hcast]
        refine ⟨.lit (.nat (U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 65536)), ?_, .w16 hlt16, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w64) (wop := .convert .w16) haEv rfl rfl
            (Or.inr (U64.pack_lt hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7))
      | w32 =>
        obtain ⟨e32, s2, hco32, hcoT⟩ := bind_ok_inv hprim
        have hdem2 := (TypedBackward.coerceE_spec hcoT).1.demand.trans hdem
        have hdem1 := (TypedBackward.coerceE_spec hco32).1.demand.trans hdem2
        have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hcoT hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        obtain ⟨na, haEv, hres, ext⟩ := eval_coerceE_w64_to_w32_mod ww hco32 hdem2 ev0
          (Q := fun n => a.eval ρ = some (.lit (.nat n)) ∧ n < U64.base)
          (fun w1 hm1 ev1 => by
            obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv ev1
            exact ⟨na, ⟨haEv, isU64Val_lt hnaW⟩, hnaW, ext1⟩)
        refine ⟨.lit (.nat (na % U32.base)), ?_, .w32 hres, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
          evalRhs_word1 (P := P) (w := .w64) (wop := .convert .w32) haEv.1 rfl rfl (Or.inr haEv.2)
      | w64 =>
        have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        have hu64 := tierOf (TypedBackward.tArgE_spec hxa).1.demand hdem1
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => Or.inr hu64) hprim hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        obtain ⟨na, haEv, hnaW, ext⟩ := eval_tArgE_w64 fc ww hu64 hxa hdem1 henv ev0
        refine ⟨.lit (.nat na), ?_, .w64 hnaW, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w64) (wop := .convert .w64) haEv rfl rfl (Or.inr (isU64Val_lt hnaW))
    · exact False.elim (tLift_throw_false hprim)
  | decEq | decLt | decLe | clz64 | divWideQ | divWideR
  | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
    dsimp only at hprim
    exact False.elim (tLift_throw_false hprim)

/-! ### Complete `.w8` Backward Soundness (`eval_tPrimE_w8_sound_N`) -/

private theorem tArgRaw_w32_mem {cx : TCx} {vm : TVarMap} {a : Arg} {st st' : TState}
    {ea : Lower.Expr} {ra : Rep}
    (hraw : tArgRaw cx vm a st = .ok ((ea, ra), st')) (hra : ra = .w32) :
    ∃ p ∈ vm, p.2.2 = .w32 := by
  cases a with
  | var x =>
    unfold tArgRaw at hraw
    cases hl : vm.lookup x with
    | none => simp only [hl] at hraw; exact False.elim (tLift_throw_false hraw)
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hraw
      subst hra
      have hmem : ∀ (l : TVarMap), l.lookup x = some (nx, .w32) → (x, (nx, .w32)) ∈ l := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons p tl ih =>
          rcases p with ⟨k, v⟩
          simp only [List.lookup]
          split
          · next heq =>
            intro h; simp only [Option.some.injEq] at h
            have hk : x = k := beq_iff_eq.mp heq
            subst hk h; exact List.mem_cons_self ..
          · intro h; exact List.mem_cons_of_mem _ (ih h)
      exact ⟨(x, (nx, .w32)), hmem vm hl, rfl⟩
  | lit l =>
    cases l with
    | nat n =>
      unfold tArgRaw at hraw
      by_cases hlt : n < natLimit
      · simp only [hlt, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hraw
        obtain ⟨⟨_, rfl⟩, _⟩ := hraw; cases hra
      · simp only [hlt, ↓reduceIte] at hraw; exact False.elim (tLift_throw_false hraw)
    | str s =>
      unfold tArgRaw at hraw
      obtain ⟨_, _, _, hraw⟩ := bind_ok_inv hraw
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
      obtain ⟨⟨_, rfl⟩, _⟩ := hraw; cases hra
  | erased =>
    unfold tArgRaw at hraw
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
    obtain ⟨⟨_, rfl⟩, _⟩ := hraw; cases hra

set_option maxHeartbeats 1200000 in
/-- Complete backward soundness of `TypedLower.tPrimE` for ALL `.w8` (`UInt8`) primitives:
`ofNat`, `toNat`, `add`, `sub`, `mul`, `div`, `mod`, `land`, `lor`, `xor`,
`shiftLeft`, `shiftRight`, `complement`, `neg`, and `convert` to all 4 widths. -/
theorem eval_tPrimE_w8_sound_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap}
    {wop : IxCC.Src.WordOp} {as : List Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hu32Tier : (wop.resultWidth .w8 = .w32 ∨ target = .w32 ∨ ∃ p ∈ vm, p.2.2 = .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (hlocVm : Lower.AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (hargsOk : WordArgsOk .w8 wop ρ as)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm (.word .w8 wop) as target st = .ok (res, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w8 wop) as) = .ok v →
      CoerceTargetOkWord target v) :
    ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w8 wop) as) = .ok v ∧
      TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
  have localName_ne : ∀ {i j : Nat}, i ≠ j → Lower.localName i ≠ Lower.localName j :=
    fun hij heq => hij (Lower.localName_inj heq)
  have hu32Vm : (∃ p ∈ vm, p.2.2 = .w32) → lp.tier = .u32 ∨ lp.tier = .u64 :=
    fun hvm => hu32Tier (Or.inr (Or.inr hvm))
  have hu32Tgt : (Rep.w8 = .w32 ∨ target = .w32) → lp.tier = .u32 ∨ lp.tier = .u64 :=
    fun h32 => hu32Tier (Or.inr (Or.inl (h32.resolve_left (by decide))))
  unfold tPrimE at hprim
  cases wop with
  | ofNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · have hNonLit :
          (tArgRaw { P, cert, feat := scanFeatures P, sched } vm a >>= fun (ea, ra) =>
           coerceE { P, cert, feat := scanFeatures P, sched } ra (.nat natLimit) ea >>= fun xa =>
           if ra.isFieldNat && ra.fieldBound ≤ 256 then
             coerceE { P, cert, feat := scanFeatures P, sched } .w8 target xa
           else
             (fun s => .ok ((), { s with demand := { s.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
             coerceE { P, cert, feat := scanFeatures P, sched } .w8 target
               (.project (callE "divmod_256_56" [xa]) 1)) st = .ok (res, st') →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [a]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hnl
        obtain ⟨⟨ea, ra⟩, s1, hraw, hnl⟩ := bind_ok_inv hnl
        obtain ⟨xa, s2, hcoNat, hnl⟩ := bind_ok_inv hnl
        by_cases hfast : (ra.isFieldNat && ra.fieldBound ≤ 256) = true
        · simp only [hfast, ↓reduceIte] at hnl
          have hdem2 := (TypedBackward.coerceE_spec hnl).1.demand.trans hdem
          refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hnl hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          have hQraw : ∀ w1 hm1, EvalExprN world dDepth [] locals (qualifyExprF F ea) h w1 hm1 →
              ∃ v, (a.eval ρ = some v ∧ ∀ n, v = .lit (.nat n) → n < 256) ∧
                TVR P cert (scanFeatures P) hm1 ra v w1 ∧ Heap.Extends h hm1 := by
            intro w1 hm1 ev1
            obtain ⟨v, hav, htvr, ext⟩ := TypedBackward.eval_tArgRaw hraw henv ev1
            have hlt256 : ∀ n, v = .lit (.nat n) → n < 256 := by
              intro n hvn; subst hvn
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
              cases htvr with
              | nat hlt =>
                simp only [Rep.fieldBound] at hfast
                omega
              | w8 hlt => exact hlt
              | w16 _ => simp [Rep.fieldBound] at hfast
              | _ => simp [Rep.isFieldNat] at hfast
            exact ⟨v, ⟨hav, hlt256⟩, htvr, ext⟩
          obtain ⟨v, ⟨hav, hlt256⟩, htvr, ext⟩ := eval_coerceE_word fc ww (Or.inr rfl)
            (fun h32 => hu32Vm (tArgRaw_w32_mem hraw (h32.resolve_right (by decide))))
            hcoNat hdem2 ev0 hQraw
            (fun v _ => by
              cases v with
              | lit l => cases l with | nat n => exact fun _ hlt => absurd hlt (Nat.lt_irrefl _) | str _ => trivial
              | erased | ctor _ _ => trivial)
          cases htvr with
          | nat hnaLt =>
            rename_i na
            have _ := hnaLt
            have hna256 : na < 256 := hlt256 na rfl
            refine ⟨.lit (.nat (na % 256)), ?_, by rw [Nat.mod_eq_of_lt hna256]; exact .w8 hna256, ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
              evalRhs_word1 (P := P) (w := .w8) (wop := .ofNat) hav rfl rfl (Or.inl rfl)
        · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hnl
          obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hnl
          simp only [Except.ok.injEq, Prod.mk.injEq] at hm3
          obtain ⟨_, rfl⟩ := hm3
          have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
            constructor <;> intro hd <;> first | exact hd | rfl
          have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
          have hdem2 := hleM.trans hdem3
          have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
            (by simp [hdem3.needDivMod56 rfl])
          refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "divmod_256_56" = Lower.qualified "divmod_256_56" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
          obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
          obtain ⟨_, wa, h1, _, eva, cdm⟩ := TypedBackward.evalExprN_call1_inv evCall
          obtain ⟨v, hav, htvr, ext⟩ := eval_coerceE_word fc ww (Or.inr rfl)
            (fun h32 => hu32Vm (tArgRaw_w32_mem hraw (h32.resolve_right (by decide))))
            hcoNat hdem2 eva (fun w1 hm1 ev1 => TypedBackward.eval_tArgRaw hraw henv ev1)
            (fun v _ => by
              cases v with
              | lit l => cases l with | nat n => exact fun _ hlt => absurd hlt (Nat.lt_irrefl _) | str _ => trivial
              | erased | ctor _ _ => trivial)
          cases htvr with
          | nat hnaLt =>
            rename_i na
            have hnaLim : na < natLimit := by simpa using hnaLt
            obtain ⟨rfl, hvsEq⟩ := TypedGadgets.eval_divmod_256_56 fc (ww.lw.byteCheck hneNone)
              (ww.lw.hasDivMod256_56 (hdem3.needDivMod56 rfl)) hnaLim cdm.toEvalFn
            simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
            refine ⟨.lit (.nat (na % 256)), ?_, .w8 (Nat.mod_lt na (by decide)), ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
              evalRhs_word1 (P := P) (w := .w8) (wop := .ofNat) hav rfl rfl (Or.inl rfl)
      cases a with
      | var _ | erased => exact hNonLit hprim
      | lit l =>
        cases l with
        | str _ => exact hNonLit hprim
        | nat n =>
          dsimp only at hprim
          refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          simp only [Lower.litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
          refine ⟨.lit (.nat (n % 256)), ?_, .w8 (Nat.mod_lt n (by decide)), Heap.Extends.refl _⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
            evalRhs_word1 (P := P) (w := .w8) (wop := .ofNat) (a := .lit (.nat n)) rfl rfl rfl (Or.inl rfl)
    · exact False.elim (tLift_throw_false hprim)
  | toNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      obtain ⟨na, haEv, hna256, rfl, ext⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev0
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      refine ⟨.lit (.nat na), ?_, .w8 hna256, ext⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word1 (P := P) (w := .w8) (wop := .toNat) haEv rfl rfl (Or.inr hna256)
    · exact False.elim (tLift_throw_false hprim)
  | add =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
        (by simp [hdem3.needDivMod56 rfl])
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.addE, Lower.litE, callE, qualifyExprF, qualifyExpr,
        show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, vsum, v256, h1, h2, _, evSum, ev256, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨wa, wb, h0, eva, evb, haddBin⟩ := evalExprN_binary_inv evSum
      obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnb256, rfl, ext2⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      simp only [evalBinOp, Except.ok.injEq] at haddBin; subst haddBin
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
      obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
        (ww.lw.hasDivModU8 (hdem3.needDivMod56 rfl))
        (a := na + nb) (b := 256) (by unfold TypedGadgets.fieldBound64; omega) (Nat.le_refl 256)
        (by simpa [Nat.cast_add] using cdm.toEvalFn)
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((na + nb) % 256)), ?_, .w8 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
    · exact False.elim (tLift_throw_false hprim)
  | sub =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
        (by simp [hdem3.needDivMod56 rfl])
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.subE, Lower.addE, Lower.litE, callE, qualifyExprF, qualifyExpr,
        show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, vdiff, v256, h1, h2, _, evDiff, ev256, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨vadd, wb, h0, evAdd, evb, hsubBin⟩ := evalExprN_binary_inv evDiff
      obtain ⟨wa, v256a, h0a, eva, ev256a, haddBin⟩ := evalExprN_binary_inv evAdd
      obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256a
      simp only [evalBinOp, Except.ok.injEq] at haddBin; subst haddBin
      obtain ⟨nb, hbEv, hnb256, rfl, ext2⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      simp only [evalBinOp, Except.ok.injEq] at hsubBin; subst hsubBin
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
      have hcast : ((na : F) + ((256 : Nat) : F) - (nb : F)) = (((256 - nb + na : Nat) : F)) := by
        have : 256 - nb + na = (na + 256) - nb := by omega
        rw [this, Nat.cast_sub (by omega : nb ≤ na + 256), Nat.cast_add]
      obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
        (ww.lw.hasDivModU8 (hdem3.needDivMod56 rfl))
        (a := 256 - nb + na) (b := 256) (by unfold TypedGadgets.fieldBound64; omega) (Nat.le_refl 256)
        (by rw [hcast] at cdm; exact cdm.toEvalFn)
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((256 - nb + na) % 256)), ?_, .w8 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
    · exact False.elim (tLift_throw_false hprim)
  | mul =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
        (by simp [hdem3.needDivMod56 rfl])
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [TypedLower.mulE, Lower.litE, callE, qualifyExprF, qualifyExpr,
        show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, vprod, v256, h1, h2, _, evProd, ev256, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨wa, wb, h0, eva, evb, hmulBin⟩ := evalExprN_binary_inv evProd
      obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnb256, rfl, ext2⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      simp only [evalBinOp, Except.ok.injEq] at hmulBin; subst hmulBin
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
      have hmulBound : na * nb < TypedGadgets.fieldBound64 := by
        have h1 : na * nb ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
        unfold TypedGadgets.fieldBound64; omega
      obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
        (ww.lw.hasDivModU8 (hdem3.needDivMod56 rfl)) hmulBound (Nat.le_refl 256)
        (by simpa [Nat.cast_mul] using cdm.toEvalFn)
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((na * nb) % 256)), ?_, .w8 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
    · exact False.elim (tLift_throw_false hprim)
  | div =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      have hNonLit :
          (tArgE { P, cert, feat := scanFeatures P, sched } vm b .w8 >>= fun xb =>
           (fun s => .ok ((), { s with demand := { s.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tx =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun ty =>
           coerceE { P, cert, feat := scanFeatures P, sched } .w8 target
             (Lower.letE tx xa (Lower.letE ty xb
               (Lower.matchE (vE ty) [(.literal 0, Lower.litE 0), (.wildcard, .project (callE "divmod_u8" [vE tx, vE ty]) 0)])))) s1 = .ok (res, st') →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w8 .div) [a, b]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hnl
        obtain ⟨xb, s2, hxb, hnl⟩ := bind_ok_inv hnl
        obtain ⟨_, s3, hm3, hnl⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at hm3; obtain ⟨_, rfl⟩ := hm3
        have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
          constructor <;> intro hd <;> first | exact hd | rfl
        obtain ⟨tx, s4, htx, hnl⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at htx; obtain ⟨rfl, rfl⟩ := htx
        obtain ⟨ty, s5, hty, hco⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at hty; obtain ⟨rfl, rfl⟩ := hty
        have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem2 := hleM.trans hdem5
        have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
          (by simp [hdem5.needDivMod56 rfl])
        have hnext : st.nextLocal ≤ s2.nextLocal :=
          Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev0
        obtain ⟨wa, h1, eva, evLetY⟩ := evalExprN_let_bind_inv ev0
        obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨wb, h2, evb, evMatch⟩ := evalExprN_let_bind_inv evLetY
        obtain ⟨nb, hbEv, hnb256, rfl, ext2⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2
          ((henv.extend ext1).cons_unused (hlocVm.not_mem hnext)) evb
          (fun n hn => hargsOk (by decide) b (by simp) n hn)
        obtain ⟨vscr, h3, evScr, hbr⟩ := TypedBackward.evalExprN_match_lit_wild_inv evMatch
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScr
        obtain ⟨hlTy, rfl⟩ := evalExprN_var_inv evScr
        simp at hlTy; subst hlTy
        rcases hbr with ⟨hnb0F, evZero⟩ | ⟨hnbNe0F, evDiv⟩
        · have hnb0 : nb = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
            (by simpa using Value.field.inj hnb0F)
          subst hnb0
          simp only [Lower.litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Nat.cast_zero] at evZero
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
          refine ⟨.lit (.nat (na / 0)), ?_,
            by rw [Nat.div_zero]; simpa using (TVR.w8 (n := 0) (by decide) : TVR P cert (scanFeatures P) _ .w8 _ _), ext1.trans ext2⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
            evalRhs_word2' (P := P) (w := .w8) (wop := .div) haEv hbEv rfl rfl hna256 hnb256
        · simp only [callE, vE, qualifyExprF, qualifyExpr,
            show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evDiv
          obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv evDiv
          obtain ⟨_, vtx, vty', h2a, h2b, _, evTx, evTy', cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
          have hneTxTy : (Lower.localName (s2.nextLocal + 1) == Lower.localName s2.nextLocal) = false :=
            beq_false_of_ne (localName_ne (by omega))
          obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evTx
          simp [hneTxTy] at hlTx; subst hlTx
          obtain ⟨hlTy', rfl⟩ := evalExprN_var_inv evTy'
          simp at hlTy'; subst hlTy'
          obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
            (ww.lw.hasDivModU8 (hdem5.needDivMod56 rfl))
            (by unfold TypedGadgets.fieldBound64; omega) (by omega) cdm.toEvalFn
          simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          refine ⟨.lit (.nat (na / nb)), ?_, .w8 (lt_of_le_of_lt (Nat.div_le_self _ _) hna256), ext1.trans ext2⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
            evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
      cases b with
      | var _ | erased => exact hNonLit hprim
      | lit l =>
        cases l with
        | str _ => exact hNonLit hprim
        | nat k =>
          dsimp only at hprim
          have hk256 : k < 256 := hargsOk (by decide) (.lit (.nat k)) (by simp) k rfl
          have hmEq : k % 256 = k := Nat.mod_eq_of_lt hk256
          rw [hmEq] at hprim
          by_cases hk0 : k = 0
          · subst hk0
            simp only [beq_self_eq_true, ↓reduceIte] at hprim
            have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            simp only [Lower.seqE, Lower.litE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
              Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Nat.cast_zero] at ev0
            obtain ⟨_, h1, eva, ev0'⟩ := evalExprN_let_wildcard_inv ev0
            obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0'
            refine ⟨.lit (.nat (na / 0)), ?_,
              by rw [Nat.div_zero]; simpa using (TVR.w8 (n := 0) (by decide) : TVR P cert (scanFeatures P) _ .w8 _ _), ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
              evalRhs_word2' (P := P) (w := .w8) (wop := .div) haEv (b := .lit (.nat 0)) rfl rfl rfl hna256 hk256
          · have hk0B : (k == 0) = false := beq_false_of_ne hk0
            simp only [hk0B, Bool.false_eq_true, ↓reduceIte] at hprim
            by_cases hk1 : k = 1
            · subst hk1
              simp only [beq_self_eq_true, ↓reduceIte] at hprim
              have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
              refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
                (fun w0 hm ev0 => ?_) hTarget
              obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev0
                (fun n hn => hargsOk (by decide) a (by simp) n hn)
              refine ⟨.lit (.nat (na / 1)), ?_, by rw [Nat.div_one]; exact .w8 hna256, ext1⟩
              simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
                evalRhs_word2' (P := P) (w := .w8) (wop := .div) haEv (b := .lit (.nat 1)) rfl rfl rfl hna256 hk256
            · have hk1B : (k == 1) = false := beq_false_of_ne hk1
              simp only [hk1B, Bool.false_eq_true, ↓reduceIte] at hprim
              obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
              obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
              have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
              have hdem1 := hleM.trans hdem2
              have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
                (by simp [hdem2.needDivMod56 rfl])
              refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
                (fun w0 hm ev0 => ?_) hTarget
              simp only [callE, Lower.litE, qualifyExprF, qualifyExpr,
                show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
                Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
              obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
              obtain ⟨_, wa, vk, h1, h2, _, eva, evk, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
              obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
                (fun n hn => hargsOk (by decide) a (by simp) n hn)
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evk
              obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
                (ww.lw.hasDivModU8 (hdem2.needDivMod56 rfl))
                (by unfold TypedGadgets.fieldBound64; omega) (by omega) cdm.toEvalFn
              simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
              refine ⟨.lit (.nat (na / k)), ?_, .w8 (lt_of_le_of_lt (Nat.div_le_self _ _) hna256), ext1⟩
              simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
                evalRhs_word2' (P := P) (w := .w8) haEv (b := .lit (.nat k)) rfl rfl rfl hna256 hk256
    · exact False.elim (tLift_throw_false hprim)
  | mod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      have hNonLit :
          (tArgE { P, cert, feat := scanFeatures P, sched } vm b .w8 >>= fun xb =>
           (fun s => .ok ((), { s with demand := { s.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tx =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun ty =>
           coerceE { P, cert, feat := scanFeatures P, sched } .w8 target
             (Lower.letE tx xa (Lower.letE ty xb
               (Lower.matchE (vE ty) [(.literal 0, vE tx), (.wildcard, .project (callE "divmod_u8" [vE tx, vE ty]) 1)])))) s1 = .ok (res, st') →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w8 .mod) [a, b]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hnl
        obtain ⟨xb, s2, hxb, hnl⟩ := bind_ok_inv hnl
        obtain ⟨_, s3, hm3, hnl⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at hm3; obtain ⟨_, rfl⟩ := hm3
        have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
          constructor <;> intro hd <;> first | exact hd | rfl
        obtain ⟨tx, s4, htx, hnl⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at htx; obtain ⟨rfl, rfl⟩ := htx
        obtain ⟨ty, s5, hty, hco⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at hty; obtain ⟨rfl, rfl⟩ := hty
        have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem2 := hleM.trans hdem5
        have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
          (by simp [hdem5.needDivMod56 rfl])
        have hnext : st.nextLocal ≤ s2.nextLocal :=
          Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev0
        obtain ⟨wa, h1, eva, evLetY⟩ := evalExprN_let_bind_inv ev0
        obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨wb, h2, evb, evMatch⟩ := evalExprN_let_bind_inv evLetY
        obtain ⟨nb, hbEv, hnb256, rfl, ext2⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2
          ((henv.extend ext1).cons_unused (hlocVm.not_mem hnext)) evb
          (fun n hn => hargsOk (by decide) b (by simp) n hn)
        obtain ⟨vscr, h3, evScr, hbr⟩ := TypedBackward.evalExprN_match_lit_wild_inv evMatch
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScr
        obtain ⟨hlTy, rfl⟩ := evalExprN_var_inv evScr
        simp at hlTy; subst hlTy
        have hneTxTy : (Lower.localName (s2.nextLocal + 1) == Lower.localName s2.nextLocal) = false :=
          beq_false_of_ne (localName_ne (by omega))
        rcases hbr with ⟨hnb0F, evZero⟩ | ⟨hnbNe0F, evMod⟩
        · have hnb0 : nb = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
            (by simpa using Value.field.inj hnb0F)
          subst hnb0
          simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evZero
          obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evZero
          simp [hneTxTy] at hlTx; subst hlTx
          refine ⟨.lit (.nat (na % 0)), ?_, by rw [Nat.mod_zero]; exact .w8 hna256, ext1.trans ext2⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
            evalRhs_word2' (P := P) (w := .w8) (wop := .mod) haEv hbEv rfl rfl hna256 hnb256
        · simp only [callE, vE, qualifyExprF, qualifyExpr,
            show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evMod
          obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv evMod
          obtain ⟨_, vtx, vty', h2a, h2b, _, evTx, evTy', cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
          obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evTx
          simp [hneTxTy] at hlTx; subst hlTx
          obtain ⟨hlTy', rfl⟩ := evalExprN_var_inv evTy'
          simp at hlTy'; subst hlTy'
          obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
            (ww.lw.hasDivModU8 (hdem5.needDivMod56 rfl))
            (by unfold TypedGadgets.fieldBound64; omega) (by omega) cdm.toEvalFn
          simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          refine ⟨.lit (.nat (na % nb)), ?_, .w8 (lt_of_le_of_lt (Nat.mod_le _ _) hna256), ext1.trans ext2⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
            evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
      cases b with
      | var _ | erased => exact hNonLit hprim
      | lit l =>
        cases l with
        | str _ => exact hNonLit hprim
        | nat k =>
          dsimp only at hprim
          have hk256 : k < 256 := hargsOk (by decide) (.lit (.nat k)) (by simp) k rfl
          have hmEq : k % 256 = k := Nat.mod_eq_of_lt hk256
          rw [hmEq] at hprim
          by_cases hk0 : k = 0
          · subst hk0
            simp only [beq_self_eq_true, ↓reduceIte] at hprim
            have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev0
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            refine ⟨.lit (.nat (na % 0)), ?_, by rw [Nat.mod_zero]; exact .w8 hna256, ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
              evalRhs_word2' (P := P) (w := .w8) (wop := .mod) haEv (b := .lit (.nat 0)) rfl rfl rfl hna256 hk256
          · have hk0B : (k == 0) = false := beq_false_of_ne hk0
            simp only [hk0B, Bool.false_eq_true, ↓reduceIte] at hprim
            by_cases hk1 : k = 1
            · subst hk1
              simp only [beq_self_eq_true, ↓reduceIte] at hprim
              have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
              refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
                (fun w0 hm ev0 => ?_) hTarget
              simp only [Lower.seqE, Lower.litE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
                Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Nat.cast_zero] at ev0
              obtain ⟨_, h1, eva, ev0'⟩ := evalExprN_let_wildcard_inv ev0
              obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
                (fun n hn => hargsOk (by decide) a (by simp) n hn)
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0'
              refine ⟨.lit (.nat (na % 1)), ?_,
                by rw [Nat.mod_one]; simpa using (TVR.w8 (n := 0) (by decide) : TVR P cert (scanFeatures P) _ .w8 _ _), ext1⟩
              simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
                evalRhs_word2' (P := P) (w := .w8) (wop := .mod) haEv (b := .lit (.nat 1)) rfl rfl rfl hna256 hk256
            · have hk1B : (k == 1) = false := beq_false_of_ne hk1
              simp only [hk1B, Bool.false_eq_true, ↓reduceIte] at hprim
              obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
              obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
              have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
              have hdem1 := hleM.trans hdem2
              have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
                (by simp [hdem2.needDivMod56 rfl])
              refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
                (fun w0 hm ev0 => ?_) hTarget
              simp only [callE, Lower.litE, qualifyExprF, qualifyExpr,
                show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
                Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
              obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
              obtain ⟨_, wa, vk, h1, h2, _, eva, evk, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
              obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
                (fun n hn => hargsOk (by decide) a (by simp) n hn)
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evk
              obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
                (ww.lw.hasDivModU8 (hdem2.needDivMod56 rfl))
                (by unfold TypedGadgets.fieldBound64; omega) (by omega) cdm.toEvalFn
              simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
              refine ⟨.lit (.nat (na % k)), ?_, .w8 (lt_of_le_of_lt (Nat.mod_le _ _) hna256), ext1⟩
              simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
                evalRhs_word2' (P := P) (w := .w8) haEv (b := .lit (.nat k)) rfl rfl rfl hna256 hk256
    · exact False.elim (tLift_throw_false hprim)
  | land =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem3.needU64Bitwise rfl)
      have lib := ww.u32Lib (Or.inr hu64)
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
        show qualifyName "UInt8::raw_and" = "UInt8::raw_and" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, vr, h2, _, evR, cu8⟩ := TypedBackward.evalExprN_call1_inv ev0
      obtain ⟨_, wa, wb, h1, h1', _, eva, evb, cand⟩ := TypedBackward.evalExprN_call2_inv evR
      obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnb256, rfl, ext2⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨rfl, rfl⟩ := lib.u8_raw_and na nb h1' vr h2 hna256 hnb256 cand.toEvalFn
      obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ w0 hm cu8.toEvalFn
      refine ⟨.lit (.nat (na &&& nb)), ?_, .w8 (lt_of_le_of_lt Nat.and_le_left hna256), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
    · exact False.elim (tLift_throw_false hprim)
  | lor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem3.needU64Bitwise rfl)
      have lib := ww.u32Lib (Or.inr hu64)
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
        show qualifyName "UInt8::raw_or" = "UInt8::raw_or" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, vr, h2, _, evR, cu8⟩ := TypedBackward.evalExprN_call1_inv ev0
      obtain ⟨_, wa, wb, h1, h1', _, eva, evb, cor⟩ := TypedBackward.evalExprN_call2_inv evR
      obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnb256, rfl, ext2⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨rfl, rfl⟩ := lib.u8_raw_or na nb h1' vr h2 hna256 hnb256 cor.toEvalFn
      obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ w0 hm cu8.toEvalFn
      refine ⟨.lit (.nat (na ||| nb)), ?_, .w8 (Nat.or_lt_two_pow (n := 8) hna256 hnb256), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
    · exact False.elim (tLift_throw_false hprim)
  | xor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem3.needU64Bitwise rfl)
      have lib := ww.u32Lib (Or.inr hu64)
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
        show qualifyName "UInt8::raw_xor" = "UInt8::raw_xor" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨_, vr, h2, _, evR, cu8⟩ := TypedBackward.evalExprN_call1_inv ev0
      obtain ⟨_, wa, wb, h1, h1', _, eva, evb, cxor⟩ := TypedBackward.evalExprN_call2_inv evR
      obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnb256, rfl, ext2⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨rfl, rfl⟩ := lib.u8_raw_xor na nb h1' vr h2 hna256 hnb256 cxor.toEvalFn
      obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ w0 hm cu8.toEvalFn
      refine ⟨.lit (.nat (na ^^^ nb)), ?_, .w8 (Nat.xor_lt_two_pow (n := 8) hna256 hnb256), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
    · exact False.elim (tLift_throw_false hprim)
  | shiftLeft =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      have hVar :
          (tArgE { P, cert, feat := scanFeatures P, sched } vm b .w8 >>= fun xb =>
           (fun s => .ok ((), { s with demand := { s.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tk =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tp =>
           coerceE { P, cert, feat := scanFeatures P, sched } .w8 target
             (.letValue (.tuple [.wildcard, .bind tk]) (callE "divmod_u8" [xb, Lower.litE 8])
               (Lower.letE tp (callE "pow_56" [Lower.litE 2, vE tk])
                 (.project (callE "divmod_u8" [TypedLower.mulE xa (vE tp), Lower.litE 256]) 1)))) s1 = .ok (res, st') →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w8 .shiftLeft) [a, b]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hv
        obtain ⟨xb, s2, hxb, hv⟩ := bind_ok_inv hv
        obtain ⟨_, s3, hm3, hv⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at hm3; obtain ⟨_, rfl⟩ := hm3
        have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
          constructor <;> intro hd <;> first | exact hd | rfl
        obtain ⟨tk, s4, htk, hv⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at htk; obtain ⟨rfl, rfl⟩ := htk
        obtain ⟨tp, s5, htp, hco⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at htp; obtain ⟨rfl, rfl⟩ := htp
        have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem2 := hleM.trans hdem5
        have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
          (by simp [hdem5.needDivMod56 rfl])
        have hnext : st.nextLocal ≤ s2.nextLocal :=
          Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, TypedLower.mulE, Lower.litE, callE, vE, qualifyExprF, qualifyExpr,
          Lower.qualifyPat,
          show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
          show qualifyName "pow_56" = Lower.qualified "pow_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
        obtain ⟨_, vk, h1, evDm8, evLetP⟩ := evalExprN_let_wild_tuple2_inv ev0
        obtain ⟨_, wb, v8, h0a, h0b, _, evb, ev8, cdm8⟩ := TypedBackward.evalExprN_call2_inv evDm8
        obtain ⟨nb, hbEv, hnb256, rfl, extB⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2 henv evb
          (fun n hn => hargsOk (by decide) b (by simp) n hn)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev8
        obtain ⟨rfl, _, hdm8Eq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasDivModU8 (hdem5.needDivMod56 rfl))
          (by unfold TypedGadgets.fieldBound64; omega) (by omega) cdm8.toEvalFn
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdm8Eq
        obtain ⟨_, rfl⟩ := hdm8Eq
        obtain ⟨vp, h2, evPow, evProj⟩ := evalExprN_let_bind_inv evLetP
        obtain ⟨_, v2, vk', h1a, h1b, _, ev2, evk', cpow⟩ := TypedBackward.evalExprN_call2_inv evPow
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
        obtain ⟨hlk, rfl⟩ := evalExprN_var_inv evk'
        simp at hlk; subst hlk
        obtain ⟨rfl, _, rfl⟩ := TypedGadgets.eval_pow_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (ww.lw.hasPow56Loop (hdem5.needPow56 rfl)) (ww.lw.hasPow56 (hdem5.needPow56 rfl))
          (a := 2) (b := nb % 8) (by unfold natLimit; omega) (by unfold natLimit; omega) cpow.toEvalFn
        obtain ⟨vs, evCall2, hget⟩ := TypedBackward.evalExprN_project_inv evProj
        obtain ⟨_, vmul, v256, h3a, h3b, _, evMul, ev256, cdm256⟩ := TypedBackward.evalExprN_call2_inv evCall2
        obtain ⟨wa, vp', h2a, eva, evp', hmulBin⟩ := evalExprN_binary_inv evMul
        obtain ⟨na, haEv, hna256, rfl, extA⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1
          (((henv.extend extB).cons_unused (hlocVm.not_mem hnext)).cons_unused
            (hlocVm.not_mem (by omega : st.nextLocal ≤ s2.nextLocal + 1))) eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨hlp, rfl⟩ := evalExprN_var_inv evp'
        simp at hlp; subst hlp
        simp only [evalBinOp, Except.ok.injEq] at hmulBin; subst hmulBin
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        have hpowLe : 2 ^ (nb % 8) ≤ 128 := Nat.pow_le_pow_right (by decide) (by omega : nb % 8 ≤ 7)
        have hmulBound : na * 2 ^ (nb % 8) < TypedGadgets.fieldBound64 := by
          have := Nat.mul_le_mul (by omega : na ≤ 255) hpowLe
          unfold TypedGadgets.fieldBound64; omega
        obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasDivModU8 (hdem5.needDivMod56 rfl)) hmulBound (Nat.le_refl 256)
          (by simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using cdm256.toEvalFn)
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        rw [← Nat.shiftLeft_eq]
        refine ⟨.lit (.nat ((na <<< (nb % 8)) % 256)), ?_, .w8 (Nat.mod_lt _ (by decide)), extB.trans extA⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
      cases b with
      | var _ | erased => exact hVar hprim
      | lit l =>
        cases l with
        | str _ => exact hVar hprim
        | nat k =>
          dsimp only at hprim
          have hk256 : k < 256 := hargsOk (by decide) (.lit (.nat k)) (by simp) k rfl
          simp only [hk256, ↓reduceIte] at hprim
          by_cases hs0 : k % 8 = 0
          · simp only [hs0, beq_self_eq_true, ↓reduceIte] at hprim
            have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev0
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            have hsh0 : (na <<< (k % 8)) % 256 = na := by rw [hs0, Nat.shiftLeft_zero, Nat.mod_eq_of_lt hna256]
            refine ⟨.lit (.nat ((na <<< (k % 8)) % 256)), ?_, by rw [hsh0]; exact .w8 hna256, ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
              evalRhs_word2' (P := P) (w := .w8) haEv (b := .lit (.nat k)) rfl rfl rfl hna256 hk256
          · have hs0B : (k % 8 == 0) = false := beq_false_of_ne hs0
            simp only [hs0B, Bool.false_eq_true, ↓reduceIte] at hprim
            obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
            obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
            have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
            have hdem1 := hleM.trans hdem2
            have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
              (by simp [hdem2.needDivMod56 rfl])
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            simp only [TypedLower.mulE, Lower.litE, callE, qualifyExprF, qualifyExpr,
              show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
            obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
            obtain ⟨_, vmul, v256, h1, h2, _, evMul, ev256, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
            obtain ⟨wa, vp, h0, eva, evp, hmulBin⟩ := evalExprN_binary_inv evMul
            obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evp
            simp only [evalBinOp, Except.ok.injEq] at hmulBin; subst hmulBin
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
            have hpowLe : 2 ^ (k % 8) ≤ 128 := Nat.pow_le_pow_right (by decide) (by omega : k % 8 ≤ 7)
            have hmulBound : na * 2 ^ (k % 8) < TypedGadgets.fieldBound64 := by
              have := Nat.mul_le_mul (by omega : na ≤ 255) hpowLe
              unfold TypedGadgets.fieldBound64; omega
            obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
              (ww.lw.hasDivModU8 (hdem2.needDivMod56 rfl)) hmulBound (Nat.le_refl 256)
              (by simpa [Nat.cast_mul] using cdm.toEvalFn)
            simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
            rw [← Nat.shiftLeft_eq]
            refine ⟨.lit (.nat ((na <<< (k % 8)) % 256)), ?_, .w8 (Nat.mod_lt _ (by decide)), ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
              evalRhs_word2' (P := P) (w := .w8) haEv (b := .lit (.nat k)) rfl rfl rfl hna256 hk256
    · exact False.elim (tLift_throw_false hprim)
  | shiftRight =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      have hVar :
          (tArgE { P, cert, feat := scanFeatures P, sched } vm b .w8 >>= fun xb =>
           (fun s => .ok ((), { s with demand := { s.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tk =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tp =>
           coerceE { P, cert, feat := scanFeatures P, sched } .w8 target
             (.letValue (.tuple [.wildcard, .bind tk]) (callE "divmod_u8" [xb, Lower.litE 8])
               (Lower.letE tp (callE "pow_56" [Lower.litE 2, vE tk])
                 (.project (callE "divmod_u8" [xa, vE tp]) 0)))) s1 = .ok (res, st') →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w8 .shiftRight) [a, b]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hv
        obtain ⟨xb, s2, hxb, hv⟩ := bind_ok_inv hv
        obtain ⟨_, s3, hm3, hv⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at hm3; obtain ⟨_, rfl⟩ := hm3
        have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
          constructor <;> intro hd <;> first | exact hd | rfl
        obtain ⟨tk, s4, htk, hv⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at htk; obtain ⟨rfl, rfl⟩ := htk
        obtain ⟨tp, s5, htp, hco⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at htp; obtain ⟨rfl, rfl⟩ := htp
        have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem2 := hleM.trans hdem5
        have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
          (by simp [hdem5.needDivMod56 rfl])
        have hnext : st.nextLocal ≤ s2.nextLocal :=
          Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, Lower.litE, callE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
          show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
          show qualifyName "pow_56" = Lower.qualified "pow_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
        obtain ⟨_, vk, h1, evDm8, evLetP⟩ := evalExprN_let_wild_tuple2_inv ev0
        obtain ⟨_, wb, v8, h0a, h0b, _, evb, ev8, cdm8⟩ := TypedBackward.evalExprN_call2_inv evDm8
        obtain ⟨nb, hbEv, hnb256, rfl, extB⟩ := eval_tArgE_w8 fc ww hu32Vm hxb hdem2 henv evb
          (fun n hn => hargsOk (by decide) b (by simp) n hn)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev8
        obtain ⟨rfl, _, hdm8Eq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasDivModU8 (hdem5.needDivMod56 rfl))
          (by unfold TypedGadgets.fieldBound64; omega) (by omega) cdm8.toEvalFn
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdm8Eq
        obtain ⟨_, rfl⟩ := hdm8Eq
        obtain ⟨vp, h2, evPow, evProj⟩ := evalExprN_let_bind_inv evLetP
        obtain ⟨_, v2, vk', h1a, h1b, _, ev2, evk', cpow⟩ := TypedBackward.evalExprN_call2_inv evPow
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
        obtain ⟨hlk, rfl⟩ := evalExprN_var_inv evk'
        simp at hlk; subst hlk
        obtain ⟨rfl, _, rfl⟩ := TypedGadgets.eval_pow_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (ww.lw.hasPow56Loop (hdem5.needPow56 rfl)) (ww.lw.hasPow56 (hdem5.needPow56 rfl))
          (a := 2) (b := nb % 8) (by unfold natLimit; omega) (by unfold natLimit; omega) cpow.toEvalFn
        obtain ⟨vs, evCall2, hget⟩ := TypedBackward.evalExprN_project_inv evProj
        obtain ⟨_, wa, vp', h3a, h3b, _, eva, evp', cdmP⟩ := TypedBackward.evalExprN_call2_inv evCall2
        obtain ⟨na, haEv, hna256, rfl, extA⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1
          (((henv.extend extB).cons_unused (hlocVm.not_mem hnext)).cons_unused
            (hlocVm.not_mem (by omega : st.nextLocal ≤ s2.nextLocal + 1))) eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨hlp, rfl⟩ := evalExprN_var_inv evp'
        simp at hlp; subst hlp
        have hpowLe : 2 ^ (nb % 8) ≤ 256 :=
          le_trans (Nat.pow_le_pow_right (by decide) (by omega : nb % 8 ≤ 7)) (by decide)
        obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasDivModU8 (hdem5.needDivMod56 rfl))
          (a := na) (by unfold TypedGadgets.fieldBound64; omega) hpowLe
          (by simpa [Nat.cast_pow, Nat.cast_ofNat] using cdmP.toEvalFn)
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        rw [← Nat.shiftRight_eq_div_pow]
        refine ⟨.lit (.nat (na >>> (nb % 8))), ?_,
          .w8 (lt_of_le_of_lt (Nat.shiftRight_le _ _) hna256), extB.trans extA⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word2' (P := P) (w := .w8) haEv hbEv rfl rfl hna256 hnb256
      cases b with
      | var _ | erased => exact hVar hprim
      | lit l =>
        cases l with
        | str _ => exact hVar hprim
        | nat k =>
          dsimp only at hprim
          have hk256 : k < 256 := hargsOk (by decide) (.lit (.nat k)) (by simp) k rfl
          simp only [hk256, ↓reduceIte] at hprim
          by_cases hs0 : k % 8 = 0
          · simp only [hs0, beq_self_eq_true, ↓reduceIte] at hprim
            have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev0
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            have hsh0 : na >>> (k % 8) = na := by rw [hs0, Nat.shiftRight_zero]
            refine ⟨.lit (.nat (na >>> (k % 8))), ?_, by rw [hsh0]; exact .w8 hna256, ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word2' (P := P) (w := .w8) haEv (b := .lit (.nat k)) rfl rfl rfl hna256 hk256
          · have hs0B : (k % 8 == 0) = false := beq_false_of_ne hs0
            simp only [hs0B, Bool.false_eq_true, ↓reduceIte] at hprim
            obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
            obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
            have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
            have hdem1 := hleM.trans hdem2
            have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
              (by simp [hdem2.needDivMod56 rfl])
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            simp only [Lower.litE, callE, qualifyExprF, qualifyExpr,
              show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
            obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
            obtain ⟨_, wa, vp, h1, h2, _, eva, evp, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
            obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evp
            have hpowLe : 2 ^ (k % 8) ≤ 256 :=
              le_trans (Nat.pow_le_pow_right (by decide) (by omega : k % 8 ≤ 7)) (by decide)
            obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
              (ww.lw.hasDivModU8 (hdem2.needDivMod56 rfl))
              (by unfold TypedGadgets.fieldBound64; omega) hpowLe cdm.toEvalFn
            simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
            rw [← Nat.shiftRight_eq_div_pow]
            refine ⟨.lit (.nat (na >>> (k % 8))), ?_,
              .w8 (lt_of_le_of_lt (Nat.shiftRight_le _ _) hna256), ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word2' (P := P) (w := .w8) haEv (b := .lit (.nat k)) rfl rfl rfl hna256 hk256
    · exact False.elim (tLift_throw_false hprim)
  | complement =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.subE, Lower.litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
      obtain ⟨v255, wa, h1, ev255, eva, hsub⟩ := evalExprN_binary_inv ev0
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev255
      obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
      have hxor : (255 : Nat) ^^^ na = 255 - na := allOnes_xor_eq_sub (k := 8) hna256
      have hcast : ((255 : Nat) : F) - (na : F) = (((255 ^^^ na : Nat) : F)) := by
        rw [hxor, Nat.cast_sub (by omega : na ≤ 255)]
      rw [hcast]
      refine ⟨.lit (.nat (255 ^^^ na)), ?_, .w8 (by omega), ext1⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word1 (P := P) (w := .w8) (wop := .complement) haEv rfl rfl (Or.inr hna256)
    · exact False.elim (tLift_throw_false hprim)
  | neg =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨tmp, s2, htmp, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv htmp
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.letE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev0
      obtain ⟨wa, h1, eva, evMatch⟩ := evalExprN_let_bind_inv ev0
      obtain ⟨na, haEv, hna256, rfl, ext1⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨vscr, h2, evScr, hbr⟩ := TypedBackward.evalExprN_match_lit_wild_inv evMatch
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScr
      obtain ⟨hl, rfl⟩ := evalExprN_var_inv evScr
      simp at hl; subst hl
      rcases hbr with ⟨hna0F, evZero⟩ | ⟨hnaNe0F, evSub⟩
      · have hna0 : na = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
          (by simpa using Value.field.inj hna0F)
        subst hna0
        simp only [Lower.litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Nat.cast_zero] at evZero
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
        refine ⟨.lit (.nat ((256 - 0) % 256)), ?_,
          by simpa using (TVR.w8 (n := 0) (by decide) : TVR P cert (scanFeatures P) _ .w8 _ _), ext1⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w8) (wop := .neg) haEv rfl rfl (Or.inr hna256)
      · have hnaPos : 0 < na := by
          by_contra h0
          have : na = 0 := by omega
          subst this; simp at hnaNe0F
        simp only [Lower.subE, Lower.litE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
        obtain ⟨v256, vtmp, h3, ev256, evTmp, hsub⟩ := evalExprN_binary_inv evSub
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        obtain ⟨hl', rfl⟩ := evalExprN_var_inv evTmp
        simp at hl'; subst hl'
        simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
        have hmod : (256 - na) % 256 = 256 - na := Nat.mod_eq_of_lt (by omega)
        have hcast : ((256 : Nat) : F) - (na : F) = ((((256 - na) % 256 : Nat) : F)) := by
          rw [hmod, Nat.cast_sub (by omega : na ≤ 256)]
        rw [hcast]
        refine ⟨.lit (.nat ((256 - na) % 256)), ?_, .w8 (by omega), ext1⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w8) (wop := .neg) haEv rfl rfl (Or.inr hna256)
    · exact False.elim (tLift_throw_false hprim)
  | convert w' =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      cases w' with
      | w8 =>
        have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        obtain ⟨na, haEv, hna256, rfl, ext⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev0
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        refine ⟨.lit (.nat na), ?_, .w8 hna256, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w8) (wop := .convert .w8) haEv rfl rfl (Or.inr hna256)
      | w16 =>
        have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        refine eval_coerceE_word fc ww (Or.inl rfl)
          (fun h32 => hu32Tier (Or.inr (Or.inl (h32.resolve_left (by decide))))) hprim hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        obtain ⟨na, haEv, hna256, rfl, ext⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev0
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        refine ⟨.lit (.nat na), ?_, .w16 (by omega), ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w8) (wop := .convert .w16) haEv rfl rfl (Or.inr hna256)
      | w32 =>
        obtain ⟨e32, s2, hco32, hcoT⟩ := bind_ok_inv hprim
        have hdem2 := (TypedBackward.coerceE_spec hcoT).1.demand.trans hdem
        have hdem1 := (TypedBackward.coerceE_spec hco32).1.demand.trans hdem2
        have h32Tier : lp.tier = .u32 ∨ lp.tier = .u64 := hu32Tier (Or.inl rfl)
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => h32Tier) hcoT hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        exact eval_coerceE_word fc ww (Or.inl rfl) (fun _ => h32Tier) hco32 hdem2 ev0
          (fun w1 hm1 ev1 => by
            obtain ⟨na, haEv, hna256, rfl, ext⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev1
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            refine ⟨.lit (.nat na), ?_, .w8 hna256, ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word1 (P := P) (w := .w8) (wop := .convert .w32) haEv rfl rfl (Or.inr hna256))
          (fun v hv => by
            cases v with
            | lit l =>
              cases l with
              | nat n =>
                -- Extract `n < 256 < U32.base` from `evalRhs`!
                simp only [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs] at hv
                cases ha : a.eval ρ with
                | none => simp [ha] at hv
                | some va =>
                  cases va with
                  | lit la =>
                    cases la with
                    | nat na =>
                      have hna256 : na < 256 := hargsOk (by decide) a (by simp) na ha
                      simp only [ha, Option.map, IxCC.Fir.primResult, IxCC.Fir.natArgs,
                        IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, IxCC.Src.WordOp.arity,
                        IxCC.Src.WordOp.isDecision, IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val,
                        IxCC.Src.Width.size, IxCC.Src.Width.bits, hna256] at hv
                      simp at hv; subst hv; unfold CoerceTargetOkWord; dsimp only; unfold U32.base; omega
                    | str _ => simp [ha, IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Fir.arrResult] at hv
                  | erased | ctor _ _ => simp [ha, IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Fir.arrResult] at hv
              | str _ => trivial
            | erased | ctor _ _ => trivial)
      | w64 =>
        obtain ⟨e64, s2, hco64, hcoT⟩ := bind_ok_inv hprim
        have hdem2 := (TypedBackward.coerceE_spec hcoT).1.demand.trans hdem
        have hdem1 := (TypedBackward.coerceE_spec hco64).1.demand.trans hdem2
        refine eval_coerceE_word fc ww (Or.inl rfl)
          (fun h32 => hu32Tier (Or.inr (Or.inl (h32.resolve_left (by decide))))) hcoT hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        exact eval_coerceE_word fc ww (Or.inl rfl) (fun h32 => by rcases h32 with h | h <;> cases h)
          hco64 hdem2 ev0
          (fun w1 hm1 ev1 => by
            obtain ⟨na, haEv, hna256, rfl, ext⟩ := eval_tArgE_w8 fc ww hu32Vm hxa hdem1 henv ev1
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            refine ⟨.lit (.nat na), ?_, .w8 hna256, ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word1 (P := P) (w := .w8) (wop := .convert .w64) haEv rfl rfl (Or.inr hna256))
          (fun _ _ => trivial)
    · exact False.elim (tLift_throw_false hprim)
  | decEq | decLt | decLe | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR
  | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
    dsimp only at hprim
    exact False.elim (tLift_throw_false hprim)

/-! ### Complete `.w16` Backward Soundness (`eval_tPrimE_w16_sound_N`) -/

set_option maxHeartbeats 1200000 in
/-- Complete backward soundness of `TypedLower.tPrimE` for ALL `.w16` (`UInt16`) primitives:
`ofNat`, `toNat`, `add`, `sub`, `mul`, `div`, `mod`, `land`, `lor`, `xor`,
`shiftLeft`, `shiftRight`, `complement`, `neg`, and `convert` to all 4 widths. -/
theorem eval_tPrimE_w16_sound_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap}
    {wop : IxCC.Src.WordOp} {as : List Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hu32Tier : (wop.resultWidth .w16 = .w32 ∨ target = .w32 ∨ ∃ p ∈ vm, p.2.2 = .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (hlocVm : Lower.AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (hargsOk : WordArgsOk .w16 wop ρ as)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm (.word .w16 wop) as target st = .ok (res, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w16 wop) as) = .ok v →
      CoerceTargetOkWord target v) :
    ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w16 wop) as) = .ok v ∧
      TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
  have localName_ne : ∀ {i j : Nat}, i ≠ j → Lower.localName i ≠ Lower.localName j :=
    fun hij heq => hij (Lower.localName_inj heq)
  have hu32Vm : (∃ p ∈ vm, p.2.2 = .w32) → lp.tier = .u32 ∨ lp.tier = .u64 :=
    fun hvm => hu32Tier (Or.inr (Or.inr hvm))
  have hu32Tgt : (Rep.w16 = .w32 ∨ target = .w32) → lp.tier = .u32 ∨ lp.tier = .u64 :=
    fun h32 => hu32Tier (Or.inr (Or.inl (h32.resolve_left (by decide))))
  -- Shared helper for `.w16` byte-split bitwise ops (`land`, `lor`, `xor`)
  have hBitwise16 : ∀ {a b : Arg} {u8Op : String} {natOp : Nat → Nat → Nat}
      (hneOf : wop ≠ .ofNat)
      (hqOp : qualifyName u8Op = u8Op)
      (hspec : ∀ (hu64 : lp.tier = .u64) (x y : Nat) (h0 : Heap F) (r0 : SourceValue F) (h1 : Heap F),
        x < 256 → y < 256 →
        EvalFn world u8Op [.field (x : F), .field (y : F)] h0 r0 h1 →
        r0 = .field ((natOp x y : Nat) : F) ∧ h1 = h0)
      (hsplit : ∀ x y, natOp (x % 256) (y % 256) + 256 * natOp (x / 256) (y / 256) = natOp x y)
      (hlt16 : ∀ x y, x < 65536 → y < 65536 → natOp x y < 65536)
      (heval : ∀ na nb, na < 65536 → nb < 65536 →
        a.eval ρ = some (.lit (.nat na)) → b.eval ρ = some (.lit (.nat nb)) →
        IxCC.Fir.evalRhs P ρ (.prim (.word .w16 wop) [a, b]) = .ok (.lit (.nat (natOp na nb)))),
      (tArgE { P, cert, feat := scanFeatures P, sched } vm a .w16 >>= fun xa =>
       tArgE { P, cert, feat := scanFeatures P, sched } vm b .w16 >>= fun xb =>
       (fun s => .ok ((), { s with demand := { s.demand with needU64Bitwise := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
       (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun ahi =>
       (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun alo =>
       (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun bhi =>
       (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun blo =>
       coerceE { P, cert, feat := scanFeatures P, sched } .w16 target
         (.letValue (.tuple [.bind ahi, .bind alo]) (callE "divmod_u8" [xa, Lower.litE 256])
           (.letValue (.tuple [.bind bhi, .bind blo]) (callE "divmod_u8" [xb, Lower.litE 256])
             (Lower.addE (callE "UInt8::to_field" [callE u8Op [vE alo, vE blo]])
               (TypedLower.mulE (Lower.litE 256)
                 (callE "UInt8::to_field" [callE u8Op [vE ahi, vE bhi]])))))) st = .ok (res, st') →
      as = [a, b] →
      ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w16 wop) as) = .ok v ∧
        TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
    intro a b u8Op natOp hneOf hqOp hspec hsplit hlt16 heval hbw hasEq
    subst hasEq
    obtain ⟨xa, s1, hxa, hbw⟩ := bind_ok_inv hbw
    obtain ⟨xb, s2, hxb, hbw⟩ := bind_ok_inv hbw
    obtain ⟨_, s3, hm3, hbw⟩ := bind_ok_inv hbw
    simp only [Except.ok.injEq, Prod.mk.injEq] at hm3; obtain ⟨_, rfl⟩ := hm3
    have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needU64Bitwise := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
      constructor <;> intro hd <;> first | exact hd | rfl
    obtain ⟨ahi, s4, h1f, hbw⟩ := bind_ok_inv hbw
    simp only [Except.ok.injEq, Prod.mk.injEq] at h1f; obtain ⟨rfl, rfl⟩ := h1f
    obtain ⟨alo, s5, h2f, hbw⟩ := bind_ok_inv hbw
    simp only [Except.ok.injEq, Prod.mk.injEq] at h2f; obtain ⟨rfl, rfl⟩ := h2f
    obtain ⟨bhi, s6, h3f, hbw⟩ := bind_ok_inv hbw
    simp only [Except.ok.injEq, Prod.mk.injEq] at h3f; obtain ⟨rfl, rfl⟩ := h3f
    obtain ⟨blo, s7, h4f, hco⟩ := bind_ok_inv hbw
    simp only [Except.ok.injEq, Prod.mk.injEq] at h4f; obtain ⟨rfl, rfl⟩ := h4f
    have hdem7 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
    have hdem2 := hleM.trans hdem7
    have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
    have hu64 := TypedBackward.tier_eq_u64_of_needU64Bitwise ww.lw.lowered (hdem7.needU64Bitwise rfl)
    have hneNone : lp.tier ≠ .none := by simp [hu64]
    have lib := ww.u32Lib (Or.inr hu64)
    have hnext : st.nextLocal ≤ s2.nextLocal :=
      Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
    refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
      (fun w0 hm ev0 => ?_) hTarget
    simp only [Lower.addE, TypedLower.mulE, Lower.litE, callE, vE, qualifyExprF, qualifyExpr,
      Lower.qualifyPat, hqOp,
      show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
      show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
      Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
    obtain ⟨vahi, valo, h1, evDmA, evLetB⟩ := evalExprN_let_tuple2_inv ev0
    obtain ⟨_, wa, v256a, h0a, h0b, _, eva, ev256a, cdmA⟩ := TypedBackward.evalExprN_call2_inv evDmA
    obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
      (fun n hn => hargsOk hneOf a (by simp) n hn)
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256a
    obtain ⟨rfl, _, hdmAEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
      (ww.lw.hasDivModU8 (hdem7.needDivMod56 rfl))
      (by unfold TypedGadgets.fieldBound64; omega) (Nat.le_refl 256) cdmA.toEvalFn
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdmAEq
    obtain ⟨rfl, rfl⟩ := hdmAEq
    obtain ⟨vbhi, vblo, h2, evDmB, evAdd⟩ := evalExprN_let_tuple2_inv evLetB
    obtain ⟨_, wb, v256b, h1a, h1b, _, evb, ev256b, cdmB⟩ := TypedBackward.evalExprN_call2_inv evDmB
    obtain ⟨nb, hbEv, hnb16, rfl, ext2⟩ := eval_tArgE_w16 fc ww hu32Vm hxb hdem2
      (((henv.extend ext1).cons_unused (hlocVm.not_mem (by omega : st.nextLocal ≤ s2.nextLocal + 1))).cons_unused
        (hlocVm.not_mem hnext)) evb
      (fun n hn => hargsOk hneOf b (by simp) n hn)
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256b
    obtain ⟨rfl, _, hdmBEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
      (ww.lw.hasDivModU8 (hdem7.needDivMod56 rfl))
      (by unfold TypedGadgets.fieldBound64; omega) (Nat.le_refl 256) cdmB.toEvalFn
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdmBEq
    obtain ⟨rfl, rfl⟩ := hdmBEq
    have hne31 : (Lower.localName (s2.nextLocal + 3) == Lower.localName (s2.nextLocal + 1)) = false :=
      beq_false_of_ne (localName_ne (by omega))
    have hne21 : (Lower.localName (s2.nextLocal + 2) == Lower.localName (s2.nextLocal + 1)) = false :=
      beq_false_of_ne (localName_ne (by omega))
    have hne01 : (Lower.localName s2.nextLocal == Lower.localName (s2.nextLocal + 1)) = false :=
      beq_false_of_ne (localName_ne (by omega))
    have hne23 : (Lower.localName (s2.nextLocal + 2) == Lower.localName (s2.nextLocal + 3)) = false :=
      beq_false_of_ne (localName_ne (by omega))
    have hne20 : (Lower.localName (s2.nextLocal + 2) == Lower.localName s2.nextLocal) = false :=
      beq_false_of_ne (localName_ne (by omega))
    have hne30 : (Lower.localName (s2.nextLocal + 3) == Lower.localName s2.nextLocal) = false :=
      beq_false_of_ne (localName_ne (by omega))
    obtain ⟨vloR, vhiR, h3, evLo, evHi, haddBin⟩ := evalExprN_binary_inv evAdd
    obtain ⟨_, vloOp, h2', _, evLoOp, cuLo⟩ := TypedBackward.evalExprN_call1_inv evLo
    obtain ⟨_, v1, v2, h2a, h2b, _, ev1, ev2, copLo⟩ := TypedBackward.evalExprN_call2_inv evLoOp
    obtain ⟨hl1, rfl⟩ := evalExprN_var_inv ev1
    simp [hne21, hne31, hne01] at hl1; subst hl1
    obtain ⟨hl2, rfl⟩ := evalExprN_var_inv ev2
    simp [hne23] at hl2; subst hl2
    obtain ⟨rfl, rfl⟩ := hspec hu64 (na % 256) (nb % 256) _ _ _ (by omega) (by omega) copLo.toEvalFn
    obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cuLo.toEvalFn
    obtain ⟨v256c, vhiU, h4, ev256c, evHiU, hmulBin⟩ := evalExprN_binary_inv evHi
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256c
    obtain ⟨_, vhiOp, h3', _, evHiOp, cuHi⟩ := TypedBackward.evalExprN_call1_inv evHiU
    obtain ⟨_, v3, v4, h3a, h3b, _, ev3, ev4, copHi⟩ := TypedBackward.evalExprN_call2_inv evHiOp
    obtain ⟨hl3, rfl⟩ := evalExprN_var_inv ev3
    simp [hne20, hne30] at hl3; subst hl3
    obtain ⟨hl4, rfl⟩ := evalExprN_var_inv ev4
    simp at hl4; subst hl4
    obtain ⟨rfl, rfl⟩ := hspec hu64 (na / 256) (nb / 256) _ _ _ (by omega) (by omega) copHi.toEvalFn
    obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cuHi.toEvalFn
    simp only [evalBinOp, Except.ok.injEq] at hmulBin; subst hmulBin
    simp only [evalBinOp, Except.ok.injEq] at haddBin; subst haddBin
    have hcast : ((natOp (na % 256) (nb % 256) : Nat) : F) +
        ((256 : Nat) : F) * ((natOp (na / 256) (nb / 256) : Nat) : F) = ((natOp na nb : Nat) : F) := by
      rw [← hsplit na nb]; push_cast; ring
    rw [hcast]
    exact ⟨.lit (.nat (natOp na nb)), heval na nb hna16 hnb16 haEv hbEv,
      .w16 (hlt16 na nb hna16 hnb16), ext1.trans ext2⟩
  unfold tPrimE at hprim
  cases wop with
  | ofNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · have hNonLit :
          (tArgE { P, cert, feat := scanFeatures P, sched } vm a (.nat natLimit) >>= fun xa =>
           (fun s => .ok ((), { s with demand := { s.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
           coerceE { P, cert, feat := scanFeatures P, sched } .w16 target
             (.project (callE "divmod_56" [xa, Lower.litE 65536]) 1)) st = .ok (res, st') →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w16 .ofNat) [a]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hnl
        obtain ⟨xa, s1, hxa, hnl⟩ := bind_ok_inv hnl
        obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at hm2; obtain ⟨_, rfl⟩ := hm2
        have hleM : TypedBackward.DemandLe s1.demand { s1 with demand := { s1.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
          constructor <;> intro hd <;> first | exact hd | rfl
        have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem1 := hleM.trans hdem2
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
          (by simp [hdem2.needDivMod56 rfl])
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [callE, Lower.litE, qualifyExprF, qualifyExpr,
          show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
        obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
        obtain ⟨_, wa, v65, h1, h2, _, eva, ev65, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
        obtain ⟨na, haEv, hnaLim, rfl, ext⟩ := eval_tArgE_natLimit fc ww hu32Vm hxa hdem1 henv eva
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
        obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem2.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem2.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem2.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem2.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem2.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem2.needDivMod56 rfl))
          hnaLim (by unfold natLimit; omega) cdm.toEvalFn
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        refine ⟨.lit (.nat (na % 65536)), ?_, .w16 (Nat.mod_lt na (by decide)), ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w16) (wop := .ofNat) haEv rfl rfl (Or.inl rfl)
      cases a with
      | var _ | erased => exact hNonLit hprim
      | lit l =>
        cases l with
        | str _ => exact hNonLit hprim
        | nat n =>
          dsimp only at hprim
          refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
            (fun w0 hm ev0 => ?_) hTarget
          simp only [Lower.litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
          refine ⟨.lit (.nat (n % 65536)), ?_, .w16 (Nat.mod_lt n (by decide)), Heap.Extends.refl _⟩
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
            evalRhs_word1 (P := P) (w := .w16) (wop := .ofNat) (a := .lit (.nat n)) rfl rfl rfl (Or.inl rfl)
    · exact False.elim (tLift_throw_false hprim)
  | toNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      obtain ⟨na, haEv, hna16, rfl, ext⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv ev0
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      refine ⟨.lit (.nat na), ?_, .w16 hna16, ext⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
        evalRhs_word1 (P := P) (w := .w16) (wop := .toNat) haEv rfl rfl (Or.inr hna16)
    · exact False.elim (tLift_throw_false hprim)
  | add =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
        (by simp [hdem3.needDivMod56 rfl])
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.addE, Lower.litE, callE, qualifyExprF, qualifyExpr,
        show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, vsum, v65, h1, h2, _, evSum, ev65, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨wa, wb, h0, eva, evb, haddBin⟩ := evalExprN_binary_inv evSum
      obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnb16, rfl, ext2⟩ := eval_tArgE_w16 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      simp only [evalBinOp, Except.ok.injEq] at haddBin; subst haddBin
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
      obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
        (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
        (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
        (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
        (a := na + nb) (b := 65536) (by unfold natLimit; omega) (by unfold natLimit; omega)
        (by simpa [Nat.cast_add] using cdm.toEvalFn)
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((na + nb) % 65536)), ?_, .w16 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word2' (P := P) (w := .w16) haEv hbEv rfl rfl hna16 hnb16
    · exact False.elim (tLift_throw_false hprim)
  | sub =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
        (by simp [hdem3.needDivMod56 rfl])
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.subE, Lower.addE, Lower.litE, callE, qualifyExprF, qualifyExpr,
        show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, vdiff, v65, h1, h2, _, evDiff, ev65, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨vadd, wb, h0, evAdd, evb, hsubBin⟩ := evalExprN_binary_inv evDiff
      obtain ⟨wa, v65a, h0a, eva, ev65a, haddBin⟩ := evalExprN_binary_inv evAdd
      obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65a
      simp only [evalBinOp, Except.ok.injEq] at haddBin; subst haddBin
      obtain ⟨nb, hbEv, hnb16, rfl, ext2⟩ := eval_tArgE_w16 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      simp only [evalBinOp, Except.ok.injEq] at hsubBin; subst hsubBin
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
      have hcast : ((na : F) + ((65536 : Nat) : F) - (nb : F)) = (((65536 - nb + na : Nat) : F)) := by
        have : 65536 - nb + na = (na + 65536) - nb := by omega
        rw [this, Nat.cast_sub (by omega : nb ≤ na + 65536), Nat.cast_add]
      obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
        (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
        (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
        (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
        (a := 65536 - nb + na) (b := 65536) (by unfold natLimit; omega) (by unfold natLimit; omega)
        (by rw [hcast] at cdm; exact cdm.toEvalFn)
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((65536 - nb + na) % 65536)), ?_, .w16 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word2' (P := P) (w := .w16) haEv hbEv rfl rfl hna16 hnb16
    · exact False.elim (tLift_throw_false hprim)
  | mul =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      have hdem3 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
        (by simp [hdem3.needDivMod56 rfl])
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [TypedLower.mulE, Lower.litE, callE, qualifyExprF, qualifyExpr,
        show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
      obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
      obtain ⟨_, vprod, v65, h1, h2, _, evProd, ev65, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
      obtain ⟨wa, wb, h0, eva, evb, hmulBin⟩ := evalExprN_binary_inv evProd
      obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨nb, hbEv, hnb16, rfl, ext2⟩ := eval_tArgE_w16 fc ww hu32Vm hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      simp only [evalBinOp, Except.ok.injEq] at hmulBin; subst hmulBin
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
      have hmulBound : na * nb < natLimit := by
        have := Nat.mul_le_mul (by omega : na ≤ 65535) (by omega : nb ≤ 65535)
        unfold natLimit; omega
      obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
        (ww.lw.hasSplit32_24 (hdem3.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem3.needCheckU24 rfl)))
        (ww.lw.hasCheckU56 (Or.inl (hdem3.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem3.needSubBorrow56 rfl))
        (ww.lw.hasMul56 (hdem3.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem3.needDivMod56 rfl))
        (b := 65536) hmulBound (by unfold natLimit; omega) (by simpa [Nat.cast_mul] using cdm.toEvalFn)
      simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      refine ⟨.lit (.nat ((na * nb) % 65536)), ?_, .w16 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word2' (P := P) (w := .w16) haEv hbEv rfl rfl hna16 hnb16
    · exact False.elim (tLift_throw_false hprim)
  | div =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hprim⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      obtain ⟨tx, s4, htx, hprim⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv htx
      obtain ⟨ty, s5, hty, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hty
      have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem5
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
        (by simp [hdem5.needDivMod56 rfl])
      have hnext : st.nextLocal ≤ s2.nextLocal :=
        Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.letE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev0
      obtain ⟨wa, h1, eva, evLetY⟩ := evalExprN_let_bind_inv ev0
      obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨wb, h2, evb, evMatch⟩ := evalExprN_let_bind_inv evLetY
      obtain ⟨nb, hbEv, hnb16, rfl, ext2⟩ := eval_tArgE_w16 fc ww hu32Vm hxb hdem2
        ((henv.extend ext1).cons_unused (hlocVm.not_mem hnext)) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨vscr, h3, evScr, hbr⟩ := TypedBackward.evalExprN_match_lit_wild_inv evMatch
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScr
      obtain ⟨hlTy, rfl⟩ := evalExprN_var_inv evScr
      simp at hlTy; subst hlTy
      rcases hbr with ⟨hnb0F, evZero⟩ | ⟨_, evDiv⟩
      · have hnb0 : nb = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
          (by simpa using Value.field.inj hnb0F)
        subst hnb0
        simp only [Lower.litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Nat.cast_zero] at evZero
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
        refine ⟨.lit (.nat (na / 0)), ?_,
          by rw [Nat.div_zero]; simpa using (TVR.w16 (n := 0) (by decide) : TVR P cert (scanFeatures P) _ .w16 _ _), ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word2' (P := P) (w := .w16) (wop := .div) haEv hbEv rfl rfl hna16 hnb16
      · simp only [callE, vE, qualifyExprF, qualifyExpr,
          show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evDiv
        obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv evDiv
        obtain ⟨_, vtx, vty', h2a, h2b, _, evTx, evTy', cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
        have hneTxTy : (Lower.localName (s2.nextLocal + 1) == Lower.localName s2.nextLocal) = false :=
          beq_false_of_ne (localName_ne (by omega))
        obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evTx
        simp [hneTxTy] at hlTx; subst hlTx
        obtain ⟨hlTy', rfl⟩ := evalExprN_var_inv evTy'
        simp at hlTy'; subst hlTy'
        obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (by unfold natLimit; omega) (by unfold natLimit; omega) cdm.toEvalFn
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        refine ⟨.lit (.nat (na / nb)), ?_, .w16 (lt_of_le_of_lt (Nat.div_le_self _ _) hna16), ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word2' (P := P) (w := .w16) haEv hbEv rfl rfl hna16 hnb16
    · exact False.elim (tLift_throw_false hprim)
  | mod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := bind_ok_inv hprim
      obtain ⟨_, s3, hm3, hprim⟩ := bind_ok_inv hprim
      obtain ⟨rfl, hleM⟩ := tMark_demandLe hm3
      obtain ⟨tx, s4, htx, hprim⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv htx
      obtain ⟨ty, s5, hty, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hty
      have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdem2 := hleM.trans hdem5
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
        (by simp [hdem5.needDivMod56 rfl])
      have hnext : st.nextLocal ≤ s2.nextLocal :=
        Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.letE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev0
      obtain ⟨wa, h1, eva, evLetY⟩ := evalExprN_let_bind_inv ev0
      obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨wb, h2, evb, evMatch⟩ := evalExprN_let_bind_inv evLetY
      obtain ⟨nb, hbEv, hnb16, rfl, ext2⟩ := eval_tArgE_w16 fc ww hu32Vm hxb hdem2
        ((henv.extend ext1).cons_unused (hlocVm.not_mem hnext)) evb
        (fun n hn => hargsOk (by decide) b (by simp) n hn)
      obtain ⟨vscr, h3, evScr, hbr⟩ := TypedBackward.evalExprN_match_lit_wild_inv evMatch
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScr
      obtain ⟨hlTy, rfl⟩ := evalExprN_var_inv evScr
      simp at hlTy; subst hlTy
      have hneTxTy : (Lower.localName (s2.nextLocal + 1) == Lower.localName s2.nextLocal) = false :=
        beq_false_of_ne (localName_ne (by omega))
      rcases hbr with ⟨hnb0F, evZero⟩ | ⟨_, evMod⟩
      · have hnb0 : nb = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
          (by simpa using Value.field.inj hnb0F)
        subst hnb0
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evZero
        obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evZero
        simp [hneTxTy] at hlTx; subst hlTx
        refine ⟨.lit (.nat (na % 0)), ?_, by rw [Nat.mod_zero]; exact .w16 hna16, ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word2' (P := P) (w := .w16) (wop := .mod) haEv hbEv rfl rfl hna16 hnb16
      · simp only [callE, vE, qualifyExprF, qualifyExpr,
          show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evMod
        obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv evMod
        obtain ⟨_, vtx, vty', h2a, h2b, _, evTx, evTy', cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
        obtain ⟨hlTx, rfl⟩ := evalExprN_var_inv evTx
        simp [hneTxTy] at hlTx; subst hlTx
        obtain ⟨hlTy', rfl⟩ := evalExprN_var_inv evTy'
        simp at hlTy'; subst hlTy'
        obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (by unfold natLimit; omega) (by unfold natLimit; omega) cdm.toEvalFn
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        refine ⟨.lit (.nat (na % nb)), ?_, .w16 (lt_of_le_of_lt (Nat.mod_le _ _) hna16), ext1.trans ext2⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word2' (P := P) (w := .w16) haEv hbEv rfl rfl hna16 hnb16
    · exact False.elim (tLift_throw_false hprim)
  | land =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · exact hBitwise16 (u8Op := "UInt8::raw_and") (natOp := (· &&& ·)) (by decide) rfl
        (fun hu64 x y h0 r0 h1 hx hy e => (ww.u32Lib (Or.inr hu64)).u8_raw_and x y h0 r0 h1 hx hy e)
        (fun _ _ => u16_land_split)
        (fun _ _ hx _ => lt_of_le_of_lt Nat.and_le_left hx)
        (fun _ _ hx hy ha hb => by
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
            evalRhs_word2' (P := P) (w := .w16) (wop := .land) ha hb rfl rfl hx hy)
        hprim rfl
    · exact False.elim (tLift_throw_false hprim)
  | lor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · exact hBitwise16 (u8Op := "UInt8::raw_or") (natOp := (· ||| ·)) (by decide) rfl
        (fun hu64 x y h0 r0 h1 hx hy e => (ww.u32Lib (Or.inr hu64)).u8_raw_or x y h0 r0 h1 hx hy e)
        (fun _ _ => u16_lor_split)
        (fun _ _ hx hy => Nat.or_lt_two_pow (n := 16) hx hy)
        (fun _ _ hx hy ha hb => by
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
            evalRhs_word2' (P := P) (w := .w16) (wop := .lor) ha hb rfl rfl hx hy)
        hprim rfl
    · exact False.elim (tLift_throw_false hprim)
  | xor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · exact hBitwise16 (u8Op := "UInt8::raw_xor") (natOp := (· ^^^ ·)) (by decide) rfl
        (fun hu64 x y h0 r0 h1 hx hy e => (ww.u32Lib (Or.inr hu64)).u8_raw_xor x y h0 r0 h1 hx hy e)
        (fun _ _ => u16_xor_split)
        (fun _ _ hx hy => Nat.xor_lt_two_pow (n := 16) hx hy)
        (fun _ _ hx hy ha hb => by
          simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
            evalRhs_word2' (P := P) (w := .w16) (wop := .xor) ha hb rfl rfl hx hy)
        hprim rfl
    · exact False.elim (tLift_throw_false hprim)
  | shiftLeft =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      have hVar :
          (tArgE { P, cert, feat := scanFeatures P, sched } vm b .w16 >>= fun xb =>
           (fun s => .ok ((), { s with demand := { s.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tk =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tp =>
           coerceE { P, cert, feat := scanFeatures P, sched } .w16 target
             (.letValue (.tuple [.wildcard, .bind tk]) (callE "divmod_56" [xb, Lower.litE 16])
               (Lower.letE tp (callE "pow_56" [Lower.litE 2, vE tk])
                 (.project (callE "divmod_56" [TypedLower.mulE xa (vE tp), Lower.litE 65536]) 1)))) s1 = .ok (res, st') →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w16 .shiftLeft) [a, b]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hv
        obtain ⟨xb, s2, hxb, hv⟩ := bind_ok_inv hv
        obtain ⟨_, s3, hm3, hv⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at hm3; obtain ⟨_, rfl⟩ := hm3
        have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
          constructor <;> intro hd <;> first | exact hd | rfl
        obtain ⟨tk, s4, htk, hv⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at htk; obtain ⟨rfl, rfl⟩ := htk
        obtain ⟨tp, s5, htp, hco⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at htp; obtain ⟨rfl, rfl⟩ := htp
        have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem2 := hleM.trans hdem5
        have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
          (by simp [hdem5.needDivMod56 rfl])
        have hnext : st.nextLocal ≤ s2.nextLocal :=
          Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, TypedLower.mulE, Lower.litE, callE, vE, qualifyExprF, qualifyExpr,
          Lower.qualifyPat,
          show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
          show qualifyName "pow_56" = Lower.qualified "pow_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
        obtain ⟨_, vk, h1, evDm16, evLetP⟩ := evalExprN_let_wild_tuple2_inv ev0
        obtain ⟨_, wb, v16, h0a, h0b, _, evb, ev16, cdm16⟩ := TypedBackward.evalExprN_call2_inv evDm16
        obtain ⟨nb, hbEv, hnb16, rfl, extB⟩ := eval_tArgE_w16 fc ww hu32Vm hxb hdem2 henv evb
          (fun n hn => hargsOk (by decide) b (by simp) n hn)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev16
        obtain ⟨rfl, _, hdm16Eq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (by unfold natLimit; omega) (by unfold natLimit; omega) cdm16.toEvalFn
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdm16Eq
        obtain ⟨_, rfl⟩ := hdm16Eq
        obtain ⟨vp, h2, evPow, evProj⟩ := evalExprN_let_bind_inv evLetP
        obtain ⟨_, v2, vk', h1a, h1b, _, ev2, evk', cpow⟩ := TypedBackward.evalExprN_call2_inv evPow
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
        obtain ⟨hlk, rfl⟩ := evalExprN_var_inv evk'
        simp at hlk; subst hlk
        obtain ⟨rfl, _, rfl⟩ := TypedGadgets.eval_pow_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (ww.lw.hasPow56Loop (hdem5.needPow56 rfl)) (ww.lw.hasPow56 (hdem5.needPow56 rfl))
          (a := 2) (b := nb % 16) (by unfold natLimit; omega) (by unfold natLimit; omega) cpow.toEvalFn
        obtain ⟨vs, evCall2, hget⟩ := TypedBackward.evalExprN_project_inv evProj
        obtain ⟨_, vmul, v65, h3a, h3b, _, evMul, ev65, cdm65⟩ := TypedBackward.evalExprN_call2_inv evCall2
        obtain ⟨wa, vp', h2a, eva, evp', hmulBin⟩ := evalExprN_binary_inv evMul
        obtain ⟨na, haEv, hna16, rfl, extA⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1
          (((henv.extend extB).cons_unused (hlocVm.not_mem hnext)).cons_unused
            (hlocVm.not_mem (by omega : st.nextLocal ≤ s2.nextLocal + 1))) eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨hlp, rfl⟩ := evalExprN_var_inv evp'
        simp at hlp; subst hlp
        simp only [evalBinOp, Except.ok.injEq] at hmulBin; subst hmulBin
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
        have hpowLe : 2 ^ (nb % 16) ≤ 32768 := Nat.pow_le_pow_right (by decide) (by omega : nb % 16 ≤ 15)
        have hmulBound : na * 2 ^ (nb % 16) < natLimit := by
          have := Nat.mul_le_mul (by omega : na ≤ 65535) hpowLe
          unfold natLimit; omega
        obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (b := 65536) hmulBound (by unfold natLimit; omega)
          (by simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using cdm65.toEvalFn)
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        rw [← Nat.shiftLeft_eq]
        refine ⟨.lit (.nat ((na <<< (nb % 16)) % 65536)), ?_, .w16 (Nat.mod_lt _ (by decide)), extB.trans extA⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word2' (P := P) (w := .w16) haEv hbEv rfl rfl hna16 hnb16
      cases b with
      | var _ | erased => exact hVar hprim
      | lit l =>
        cases l with
        | str _ => exact hVar hprim
        | nat k =>
          dsimp only at hprim
          have hk16 : k < 65536 := hargsOk (by decide) (.lit (.nat k)) (by simp) k rfl
          simp only [hk16, ↓reduceIte] at hprim
          by_cases hs0 : k % 16 = 0
          · simp only [hs0, beq_self_eq_true, ↓reduceIte] at hprim
            have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv ev0
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            have hsh0 : (na <<< (k % 16)) % 65536 = na := by
              rw [hs0, Nat.shiftLeft_zero, Nat.mod_eq_of_lt hna16]
            refine ⟨.lit (.nat ((na <<< (k % 16)) % 65536)), ?_, by rw [hsh0]; exact .w16 hna16, ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
              evalRhs_word2' (P := P) (w := .w16) haEv (b := .lit (.nat k)) rfl rfl rfl hna16 hk16
          · have hs0B : (k % 16 == 0) = false := beq_false_of_ne hs0
            simp only [hs0B, Bool.false_eq_true, ↓reduceIte] at hprim
            obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
            obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
            have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
            have hdem1 := hleM.trans hdem2
            have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
              (by simp [hdem2.needDivMod56 rfl])
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            simp only [TypedLower.mulE, Lower.litE, callE, qualifyExprF, qualifyExpr,
              show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
            obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
            obtain ⟨_, vmul, v65, h1, h2, _, evMul, ev65, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
            obtain ⟨wa, vp, h0, eva, evp, hmulBin⟩ := evalExprN_binary_inv evMul
            obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evp
            simp only [evalBinOp, Except.ok.injEq] at hmulBin; subst hmulBin
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
            have hpowLe : 2 ^ (k % 16) ≤ 32768 := Nat.pow_le_pow_right (by decide) (by omega : k % 16 ≤ 15)
            have hmulBound : na * 2 ^ (k % 16) < natLimit := by
              have := Nat.mul_le_mul (by omega : na ≤ 65535) hpowLe
              unfold natLimit; omega
            obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
              (ww.lw.hasSplit32_24 (hdem2.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem2.needCheckU24 rfl)))
              (ww.lw.hasCheckU56 (Or.inl (hdem2.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem2.needSubBorrow56 rfl))
              (ww.lw.hasMul56 (hdem2.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem2.needDivMod56 rfl))
              (b := 65536) hmulBound (by unfold natLimit; omega) (by simpa [Nat.cast_mul] using cdm.toEvalFn)
            simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
            rw [← Nat.shiftLeft_eq]
            refine ⟨.lit (.nat ((na <<< (k % 16)) % 65536)), ?_, .w16 (Nat.mod_lt _ (by decide)), ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
              evalRhs_word2' (P := P) (w := .w16) haEv (b := .lit (.nat k)) rfl rfl rfl hna16 hk16
    · exact False.elim (tLift_throw_false hprim)
  | shiftRight =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      have hVar :
          (tArgE { P, cert, feat := scanFeatures P, sched } vm b .w16 >>= fun xb =>
           (fun s => .ok ((), { s with demand := { s.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tk =>
           (fun s => .ok (Lower.localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) >>= fun tp =>
           coerceE { P, cert, feat := scanFeatures P, sched } .w16 target
             (.letValue (.tuple [.wildcard, .bind tk]) (callE "divmod_56" [xb, Lower.litE 16])
               (Lower.letE tp (callE "pow_56" [Lower.litE 2, vE tk])
                 (.project (callE "divmod_56" [xa, vE tp]) 0)))) s1 = .ok (res, st') →
          ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word .w16 .shiftRight) [a, b]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hv
        obtain ⟨xb, s2, hxb, hv⟩ := bind_ok_inv hv
        obtain ⟨_, s3, hm3, hv⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at hm3; obtain ⟨_, rfl⟩ := hm3
        have hleM : TypedBackward.DemandLe s2.demand { s2 with demand := { s2.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }.demand := by
          constructor <;> intro hd <;> first | exact hd | rfl
        obtain ⟨tk, s4, htk, hv⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at htk; obtain ⟨rfl, rfl⟩ := htk
        obtain ⟨tp, s5, htp, hco⟩ := bind_ok_inv hv
        simp only [Except.ok.injEq, Prod.mk.injEq] at htp; obtain ⟨rfl, rfl⟩ := htp
        have hdem5 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem2 := hleM.trans hdem5
        have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
          (by simp [hdem5.needDivMod56 rfl])
        have hnext : st.nextLocal ≤ s2.nextLocal :=
          Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [Lower.letE, Lower.litE, callE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
          show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
          show qualifyName "pow_56" = Lower.qualified "pow_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
        obtain ⟨_, vk, h1, evDm16, evLetP⟩ := evalExprN_let_wild_tuple2_inv ev0
        obtain ⟨_, wb, v16, h0a, h0b, _, evb, ev16, cdm16⟩ := TypedBackward.evalExprN_call2_inv evDm16
        obtain ⟨nb, hbEv, hnb16, rfl, extB⟩ := eval_tArgE_w16 fc ww hu32Vm hxb hdem2 henv evb
          (fun n hn => hargsOk (by decide) b (by simp) n hn)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev16
        obtain ⟨rfl, _, hdm16Eq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (by unfold natLimit; omega) (by unfold natLimit; omega) cdm16.toEvalFn
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdm16Eq
        obtain ⟨_, rfl⟩ := hdm16Eq
        obtain ⟨vp, h2, evPow, evProj⟩ := evalExprN_let_bind_inv evLetP
        obtain ⟨_, v2, vk', h1a, h1b, _, ev2, evk', cpow⟩ := TypedBackward.evalExprN_call2_inv evPow
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
        obtain ⟨hlk, rfl⟩ := evalExprN_var_inv evk'
        simp at hlk; subst hlk
        obtain ⟨rfl, hpLt, rfl⟩ := TypedGadgets.eval_pow_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (ww.lw.hasPow56Loop (hdem5.needPow56 rfl)) (ww.lw.hasPow56 (hdem5.needPow56 rfl))
          (a := 2) (b := nb % 16) (by unfold natLimit; omega) (by unfold natLimit; omega) cpow.toEvalFn
        obtain ⟨vs, evCall2, hget⟩ := TypedBackward.evalExprN_project_inv evProj
        obtain ⟨_, wa, vp', h3a, h3b, _, eva, evp', cdmP⟩ := TypedBackward.evalExprN_call2_inv evCall2
        obtain ⟨na, haEv, hna16, rfl, extA⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1
          (((henv.extend extB).cons_unused (hlocVm.not_mem hnext)).cons_unused
            (hlocVm.not_mem (by omega : st.nextLocal ≤ s2.nextLocal + 1))) eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨hlp, rfl⟩ := evalExprN_var_inv evp'
        simp at hlp; subst hlp
        obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasSplit32_24 (hdem5.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem5.needCheckU24 rfl)))
          (ww.lw.hasCheckU56 (Or.inl (hdem5.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem5.needSubBorrow56 rfl))
          (ww.lw.hasMul56 (hdem5.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem5.needDivMod56 rfl))
          (a := na) (by unfold natLimit; omega) hpLt
          (by simpa [Nat.cast_pow, Nat.cast_ofNat] using cdmP.toEvalFn)
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        rw [← Nat.shiftRight_eq_div_pow]
        refine ⟨.lit (.nat (na >>> (nb % 16))), ?_,
          .w16 (lt_of_le_of_lt (Nat.shiftRight_le _ _) hna16), extB.trans extA⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word2' (P := P) (w := .w16) haEv hbEv rfl rfl hna16 hnb16
      cases b with
      | var _ | erased => exact hVar hprim
      | lit l =>
        cases l with
        | str _ => exact hVar hprim
        | nat k =>
          dsimp only at hprim
          have hk16 : k < 65536 := hargsOk (by decide) (.lit (.nat k)) (by simp) k rfl
          simp only [hk16, ↓reduceIte] at hprim
          by_cases hs0 : k % 16 = 0
          · simp only [hs0, beq_self_eq_true, ↓reduceIte] at hprim
            have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv ev0
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            have hsh0 : na >>> (k % 16) = na := by rw [hs0, Nat.shiftRight_zero]
            refine ⟨.lit (.nat (na >>> (k % 16))), ?_, by rw [hsh0]; exact .w16 hna16, ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word2' (P := P) (w := .w16) haEv (b := .lit (.nat k)) rfl rfl rfl hna16 hk16
          · have hs0B : (k % 16 == 0) = false := beq_false_of_ne hs0
            simp only [hs0B, Bool.false_eq_true, ↓reduceIte] at hprim
            obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
            obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
            have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
            have hdem1 := hleM.trans hdem2
            have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
              (by simp [hdem2.needDivMod56 rfl])
            refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
              (fun w0 hm ev0 => ?_) hTarget
            simp only [Lower.litE, callE, qualifyExprF, qualifyExpr,
              show qualifyName "divmod_56" = Lower.qualified "divmod_56" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
            obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
            obtain ⟨_, wa, vp, h1, h2, _, eva, evp, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
            obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evp
            have hpowLim : 2 ^ (k % 16) < natLimit := by
              have : 2 ^ (k % 16) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
              unfold natLimit; omega
            obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_56 fc (ww.lw.byteCheck hneNone)
              (ww.lw.hasSplit32_24 (hdem2.needMul56 rfl)) (ww.lw.hasCheckU24 (Or.inl (hdem2.needCheckU24 rfl)))
              (ww.lw.hasCheckU56 (Or.inl (hdem2.needCheckU56 rfl))) (ww.lw.hasSubBorrow56 (hdem2.needSubBorrow56 rfl))
              (ww.lw.hasMul56 (hdem2.needMul56 rfl)) (ww.lw.hasDivMod56 (hdem2.needDivMod56 rfl))
              (by unfold natLimit; omega) hpowLim cdm.toEvalFn
            simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
            rw [← Nat.shiftRight_eq_div_pow]
            refine ⟨.lit (.nat (na >>> (k % 16))), ?_,
              .w16 (lt_of_le_of_lt (Nat.shiftRight_le _ _) hna16), ext1⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word2' (P := P) (w := .w16) haEv (b := .lit (.nat k)) rfl rfl rfl hna16 hk16
    · exact False.elim (tLift_throw_false hprim)
  | complement =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hco⟩ := bind_ok_inv hprim
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.subE, Lower.litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
      obtain ⟨v65535, wa, h1, ev65535, eva, hsub⟩ := evalExprN_binary_inv ev0
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65535
      obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
      have hxor : (65535 : Nat) ^^^ na = 65535 - na := allOnes_xor_eq_sub (k := 16) hna16
      have hcast : ((65535 : Nat) : F) - (na : F) = (((65535 ^^^ na : Nat) : F)) := by
        rw [hxor, Nat.cast_sub (by omega : na ≤ 65535)]
      rw [hcast]
      refine ⟨.lit (.nat (65535 ^^^ na)), ?_, .w16 (by omega), ext1⟩
      simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
        evalRhs_word1 (P := P) (w := .w16) (wop := .complement) haEv rfl rfl (Or.inr hna16)
    · exact False.elim (tLift_throw_false hprim)
  | neg =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      obtain ⟨tmp, s2, htmp, hco⟩ := bind_ok_inv hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv htmp
      have hdem1 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hco hdem ev
        (fun w0 hm ev0 => ?_) hTarget
      simp only [Lower.letE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev0
      obtain ⟨wa, h1, eva, evMatch⟩ := evalExprN_let_bind_inv ev0
      obtain ⟨na, haEv, hna16, rfl, ext1⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a (by simp) n hn)
      obtain ⟨vscr, h2, evScr, hbr⟩ := TypedBackward.evalExprN_match_lit_wild_inv evMatch
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScr
      obtain ⟨hl, rfl⟩ := evalExprN_var_inv evScr
      simp at hl; subst hl
      rcases hbr with ⟨hna0F, evZero⟩ | ⟨hnaNe0F, evSub⟩
      · have hna0 : na = 0 := fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
          (by simpa using Value.field.inj hna0F)
        subst hna0
        simp only [Lower.litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Nat.cast_zero] at evZero
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
        refine ⟨.lit (.nat ((65536 - 0) % 65536)), ?_,
          by simpa using (TVR.w16 (n := 0) (by decide) : TVR P cert (scanFeatures P) _ .w16 _ _), ext1⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w16) (wop := .neg) haEv rfl rfl (Or.inr hna16)
      · have hnaPos : 0 < na := by
          by_contra h0
          have : na = 0 := by omega
          subst this; simp at hnaNe0F
        simp only [Lower.subE, Lower.litE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
        obtain ⟨v65, vtmp, h3, ev65, evTmp, hsub⟩ := evalExprN_binary_inv evSub
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
        obtain ⟨hl', rfl⟩ := evalExprN_var_inv evTmp
        simp at hl'; subst hl'
        simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
        have hmod : (65536 - na) % 65536 = 65536 - na := Nat.mod_eq_of_lt (by omega)
        have hcast : ((65536 : Nat) : F) - (na : F) = ((((65536 - na) % 65536 : Nat) : F)) := by
          rw [hmod, Nat.cast_sub (by omega : na ≤ 65536)]
        rw [hcast]
        refine ⟨.lit (.nat ((65536 - na) % 65536)), ?_, .w16 (by omega), ext1⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w16) (wop := .neg) haEv rfl rfl (Or.inr hna16)
    · exact False.elim (tLift_throw_false hprim)
  | convert w' =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_false hprim)
    · obtain ⟨xa, s1, hxa, hprim⟩ := bind_ok_inv hprim
      cases w' with
      | w8 =>
        obtain ⟨_, s2, hm2, hco⟩ := bind_ok_inv hprim
        obtain ⟨rfl, hleM⟩ := tMark_demandLe hm2
        have hdem2 := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdem1 := hleM.trans hdem2
        have hneNone := TypedBackward.tier_ne_none_of_usesRangeCheck ww.lw.lowered
          (by simp [hdem2.needDivMod56 rfl])
        refine eval_coerceE_word fc ww (Or.inl rfl)
          (fun h32 => hu32Tier (Or.inr (Or.inl (h32.resolve_left (by decide))))) hco hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        simp only [callE, Lower.litE, qualifyExprF, qualifyExpr,
          show qualifyName "divmod_u8" = Lower.qualified "divmod_u8" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
        obtain ⟨vs, evCall, hget⟩ := TypedBackward.evalExprN_project_inv ev0
        obtain ⟨_, wa, v256, h1, h2, _, eva, ev256, cdm⟩ := TypedBackward.evalExprN_call2_inv evCall
        obtain ⟨na, haEv, hna16, rfl, ext⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv eva
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        obtain ⟨rfl, _, hvsEq⟩ := TypedGadgets.eval_divmod_u8 fc (ww.lw.byteCheck hneNone)
          (ww.lw.hasDivModU8 (hdem2.needDivMod56 rfl))
          (by unfold TypedGadgets.fieldBound64; omega) (Nat.le_refl 256) cdm.toEvalFn
        simp only [Value.tuple.injEq] at hvsEq; subst hvsEq
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        refine ⟨.lit (.nat (na % 256)), ?_, .w8 (Nat.mod_lt na (by decide)), ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w16) (wop := .convert .w8) haEv rfl rfl (Or.inr hna16)
      | w16 =>
        have hdem1 := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        refine eval_coerceE_word fc ww (Or.inl rfl) hu32Tgt hprim hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        obtain ⟨na, haEv, hna16, rfl, ext⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv ev0
          (fun n hn => hargsOk (by decide) a (by simp) n hn)
        refine ⟨.lit (.nat na), ?_, .w16 hna16, ext⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
          evalRhs_word1 (P := P) (w := .w16) (wop := .convert .w16) haEv rfl rfl (Or.inr hna16)
      | w32 =>
        obtain ⟨e32, s2, hco32, hcoT⟩ := bind_ok_inv hprim
        have hdem2 := (TypedBackward.coerceE_spec hcoT).1.demand.trans hdem
        have hdem1 := (TypedBackward.coerceE_spec hco32).1.demand.trans hdem2
        have h32Tier : lp.tier = .u32 ∨ lp.tier = .u64 := hu32Tier (Or.inl rfl)
        refine eval_coerceE_word fc ww (Or.inl rfl) (fun _ => h32Tier) hcoT hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        exact eval_coerceE_word fc ww (Or.inl rfl) (fun _ => h32Tier) hco32 hdem2 ev0
          (fun w1 hm1 ev1 => by
            obtain ⟨na, haEv, hna16, rfl, ext⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv ev1
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            refine ⟨.lit (.nat na), ?_, .w16 hna16, ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word1 (P := P) (w := .w16) (wop := .convert .w32) haEv rfl rfl (Or.inr hna16))
          (fun v hv => by
            cases v with
            | lit l =>
              cases l with
              | nat n =>
                simp only [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs] at hv
                cases ha : a.eval ρ with
                | none => simp [ha] at hv
                | some va =>
                  cases va with
                  | lit la =>
                    cases la with
                    | nat na =>
                      have hna16 : na < 65536 := hargsOk (by decide) a (by simp) na ha
                      simp only [ha, Option.map, IxCC.Fir.primResult, IxCC.Fir.natArgs,
                        IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, IxCC.Src.WordOp.arity,
                        IxCC.Src.WordOp.isDecision, IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val,
                        IxCC.Src.Width.size, IxCC.Src.Width.bits, hna16] at hv
                      simp at hv; subst hv; unfold CoerceTargetOkWord; dsimp only; unfold U32.base; omega
                    | str _ => simp [ha, IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Fir.arrResult] at hv
                  | erased | ctor _ _ => simp [ha, IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Fir.arrResult] at hv
              | str _ => trivial
            | erased | ctor _ _ => trivial)
      | w64 =>
        obtain ⟨e64, s2, hco64, hcoT⟩ := bind_ok_inv hprim
        have hdem2 := (TypedBackward.coerceE_spec hcoT).1.demand.trans hdem
        have hdem1 := (TypedBackward.coerceE_spec hco64).1.demand.trans hdem2
        refine eval_coerceE_word fc ww (Or.inl rfl)
          (fun h32 => hu32Tier (Or.inr (Or.inl (h32.resolve_left (by decide))))) hcoT hdem ev
          (fun w0 hm ev0 => ?_) hTarget
        exact eval_coerceE_word fc ww (Or.inl rfl) (fun h32 => by rcases h32 with h | h <;> cases h)
          hco64 hdem2 ev0
          (fun w1 hm1 ev1 => by
            obtain ⟨na, haEv, hna16, rfl, ext⟩ := eval_tArgE_w16 fc ww hu32Vm hxa hdem1 henv ev1
              (fun n hn => hargsOk (by decide) a (by simp) n hn)
            refine ⟨.lit (.nat na), ?_, .w16 hna16, ext⟩
            simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.bits] using
              evalRhs_word1 (P := P) (w := .w16) (wop := .convert .w64) haEv rfl rfl (Or.inr hna16))
          (fun _ _ => trivial)
    · exact False.elim (tLift_throw_false hprim)
  | decEq | decLt | decLe | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR
  | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
    dsimp only at hprim
    exact False.elim (tLift_throw_false hprim)

/-! ### Unified Word-Primitive Backward Soundness Dispatcher (`eval_tPrimE_word_sound_N`) -/

/-- **Unified backward soundness dispatcher for ALL fixed-width word primitives in
`TypedLower.tPrimE`** across `.w8`, `.w16`, `.w32`, and `.w64`, for arbitrary `as : List Arg`,
arbitrary `vm : TVarMap`, and arbitrary `target : Rep` (ZERO `isNatCoreRep`/`datasNatCoreReps`
restrictions!). Ready to drop straight into `TypedBackward.eval_tPrimE` and `BigNatWholeProof`. -/
theorem eval_tPrimE_word_sound_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap}
    {w : IxCC.Src.Width} {wop : IxCC.Src.WordOp} {as : List Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hu32Tier : (w = .w32 ∨ wop.resultWidth w = .w32 ∨ target = .w32 ∨ ∃ p ∈ vm, p.2.2 = .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (hlocVm : Lower.AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (hargsOk : WordArgsOk w wop ρ as)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm (.word w wop) as target st = .ok (res, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, IxCC.Fir.evalRhs P ρ (.prim (.word w wop) as) = .ok v →
      CoerceTargetOkWord target v) :
    ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word w wop) as) = .ok v ∧
      TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
  cases w with
  | w8 =>
    exact eval_tPrimE_w8_sound_N fc ww (fun h32 => hu32Tier (Or.inr h32))
      hlocVm hargsOk hprim hdem henv ev hTarget
  | w16 =>
    exact eval_tPrimE_w16_sound_N fc ww (fun h32 => hu32Tier (Or.inr h32))
      hlocVm hargsOk hprim hdem henv ev hTarget
  | w32 =>
    exact eval_tPrimE_w32_sound_N fc ww (hu32Tier (Or.inl rfl))
      hargsOk hprim hdem henv ev hTarget
  | w64 =>
    exact eval_tPrimE_w64_sound_N fc ww hlocVm hprim hdem henv ev hTarget

/-- Convenience drop-in corollary of `eval_tPrimE_word_sound_N` accepting
`TypedBackward.CoerceTargetOk` directly (matching `TypedBackward.eval_tPrimE`'s `hTarget`). -/
theorem eval_tPrimE_word_sound_N_of_coerceTargetOk {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (fc : TypedGadgets.FieldCompatible64 F) (ww : WordWorld P cert sched lp world)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap}
    {w : IxCC.Src.Width} {wop : IxCC.Src.WordOp} {as : List Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hu32Tier : (w = .w32 ∨ wop.resultWidth w = .w32 ∨ target = .w32 ∨ ∃ p ∈ vm, p.2.2 = .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (hlocVm : Lower.AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (hargsOk : WordArgsOk w wop ρ as)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm (.word w wop) as target st = .ok (res, st'))
    (hdem : TypedBackward.DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, IxCC.Fir.evalRhs P ρ (.prim (.word w wop) as) = .ok v →
      TypedBackward.CoerceTargetOk P cert (scanFeatures P) target v) :
    ∃ v, IxCC.Fir.evalRhs P ρ (.prim (.word w wop) as) = .ok v ∧
      TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' :=
  eval_tPrimE_word_sound_N fc ww hu32Tier hlocVm hargsOk hprim hdem henv ev
    (fun v hv => coerceTargetOk_toWord (hTarget v hv))

end WordPrimSound


end WordSupport

end IxCC.AiurBackend.TypedBackward
