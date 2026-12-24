import IxCCAiur.TypedForward.Coerce

set_option autoImplicit false

namespace IxCC.AiurBackend.TypedForward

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
  (BytesRep VR VRs EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN EvalCapArgs)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.PtrEqReflect
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.InlineFuseProof
  (isEnumFreeCoreTy isEnumFreeCoreTyList isEnumFreeCoreTyList_iff wellFormed_of_enumFreeCoreTy
   WorldProvidesFnTyped worldProvidesFnTyped_of_findFunction)
open IxCC.AiurBackend.InlineFuseDriverBridge
  (u32CoreTy checkFnTyped worldProvidesFnTyped_of_checkFnTyped
   source_typed_array4 source_typed_array8 source_typed_tuple2
   prepare_u8_range_pair_source evalFnN_u8_range_pair_source
   prepare_u8_raw_xor_source evalFnN_u8_raw_xor_source)

section ForwardCore2

variable {F : Type} [Field F] [DecidableEq F]

/-- Every Aiur local name `nm` is bound in the runtime local environment `locals`. -/
def LocalsBound (locals : Environment F Nat) (nm : String) : Prop :=
  ∃ w, locals.find? (·.1 == nm) = some (nm, w)

/-- Forward coverage of an operand `a`: if `a = .var x` and `vm` maps `x` to `(nx, r)`,
then `nx` is bound in `locals`. -/
def ArgCovered (vm : TVarMap) (locals : Environment F Nat) : Arg → Prop
  | .var x => ∀ nx r, vm.lookup x = some (nx, r) → LocalsBound locals nx
  | _ => True

/-- Forward coverage of an argument list. -/
def ArgsCovered (vm : TVarMap) (locals : Environment F Nat) (as : List Arg) : Prop :=
  ∀ a ∈ as, ArgCovered vm locals a

/-- Every entry in `vm` has a core `isNatCoreRep` representation. -/
def TVarMapNatCore (vm : TVarMap) : Prop :=
  ∀ x nx r, vm.lookup x = some (nx, r) → isNatCoreRep r = true

theorem argIsW64Var_eq_false_of_natCore {vm : TVarMap} (hvm : TVarMapNatCore vm) (a : Arg) :
    argIsW64Var vm a = false := by
  cases a with
  | var x =>
    simp only [argIsW64Var]
    cases hl : vm.lookup x with
    | none => rfl
    | some p =>
      rcases p with ⟨nx, r⟩
      have hcore := hvm x nx r hl
      cases r <;> first | rfl | (simp [isNatCoreRep] at hcore)
  | lit _ | erased => rfl

omit [DecidableEq F] in
theorem TVR_fieldBound_fwd {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {r : Rep} {n : Nat} {w : SourceValue F}
    (hfn : r.isFieldNat = true) (htvr : TVR P cert feat h r (.lit (.nat n)) w) :
    n < r.fieldBound ∧ n < natLimit := by
  cases r with
  | nat b =>
    obtain ⟨m, hsm, hlim, hEq, _⟩ := TVR_nat_inv htvr
    cases hEq
    exact ⟨hsm, hlim⟩
  | w8 =>
    obtain ⟨m, h8, hEq, _⟩ := TVR_w8_inv htvr
    cases hEq
    exact ⟨h8, lt_trans h8 (by unfold natLimit; omega)⟩
  | w16 =>
    obtain ⟨m, h16, hEq, _⟩ := TVR_w16_inv htvr
    cases hEq
    exact ⟨h16, lt_trans h16 (by unfold natLimit; omega)⟩
  | irr | w32 | w64 | «enum» _ | data _ | obj => simp [Rep.isFieldNat] at hfn

/-- Constructive forward simulation for `TypedLower.tArgRaw`. -/
theorem eval_tArgRaw_complete {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F} {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {a : Arg} {v : Fir.Val} {e : Lower.Expr} {r : Rep} {st st' : TState}
    (hvm : TVarMapNatCore vm)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hcov : ArgCovered vm locals a)
    (harg : tArgRaw { P, cert, feat := scanFeatures P, sched } vm a st = .ok ((e, r), st'))
    (heval : a.eval ρ = some v) :
    isNatCoreRep r = true ∧ DemandLe st.demand st'.demand ∧
    ∃ w h', Heap.Extends h h' ∧
      EvalExprN world 0 [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' r v w := by
  cases a with
  | var x =>
    unfold tArgRaw at harg
    cases hl : vm.lookup x with
    | none =>
      simp only [hl] at harg
      cases harg
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := harg
      obtain ⟨w, hloc⟩ := hcov nx rx hl
      obtain ⟨v', hρ', htvr⟩ := henv.rel x nx rx w hl hloc
      simp only [Fir.Arg.eval] at heval
      rw [heval, Option.some.injEq] at hρ'
      subst hρ'
      exact ⟨hvm x nx rx hl, DemandLe.refl _, w, h, Heap.Extends.refl h,
        by simpa [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using
          EvalExprN.var (world := world) (d := 0) (types := []) hloc, htvr⟩
  | lit l =>
    cases l with
    | nat n =>
      unfold tArgRaw at harg
      by_cases hn : n < natLimit
      · simp only [hn, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := harg
        simp only [Fir.Arg.eval, Option.some.injEq] at heval
        subst heval
        refine ⟨rfl, DemandLe.refl _, .field (n : F), h, Heap.Extends.refl h, ?_,
          .nat (Nat.lt_min.mpr ⟨by omega, hn⟩)⟩
        simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
        exact .literal
      · simp only [hn, ↓reduceIte] at harg; cases harg
    | str s =>
      unfold tArgRaw at harg
      have hgo : ∀ (fM : (Demand → Demand) → TLowerM Unit),
          (∀ u s0, fM u s0 = .ok ((), { s0 with demand := u s0.demand })) →
          (do fM fun d => { d with needObj := true, needBytes := true }; pure (strE s, Rep.obj)) st =
            .ok ((e, r), st') →
          e = strE s ∧ r = .obj ∧ DemandLe st.demand st'.demand := by
        intro fM hfM h0
        simp only [bind, StateT.bind, Except.bind, hfM, pure, StateT.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
        refine ⟨rfl, rfl, ?_⟩
        constructor <;> first | exact id | (intro _; rfl)
      obtain ⟨rfl, rfl, hle⟩ := hgo _ (fun _ _ => rfl) harg
      simp only [Fir.Arg.eval, Option.some.injEq] at heval
      subst heval
      obtain ⟨w, h', ext', evS, hvrS⟩ := evalExprN_strE_fwd (P := P) (world := world) (d := 0) (locals := locals) s h
      exact ⟨rfl, hle, w, h', ext', evS, .obj hvrS⟩
  | erased =>
    unfold tArgRaw at harg
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := harg
    simp only [Fir.Arg.eval, Option.some.injEq] at heval
    subst heval
    refine ⟨rfl, DemandLe.refl _, .tuple [], h, Heap.Extends.refl h, ?_, .irr⟩
    simpa [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using
      (EvalExprN.tuple (world := world) (d := 0) (types := []) (locals := locals) (before := h) .nil)

/-- **Constructive Forward Simulation of `TypedLower.tArgE`**:
every core operand lowering simulates `Fir.Arg.eval` forward into `EvalExprN` + `TVR`. -/
theorem eval_tArgE_complete {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {a : Arg} {target : Rep} {v : Fir.Val} {e : Lower.Expr} {st st' : TState}
    (hvm : TVarMapNatCore vm)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hcov : ArgCovered vm locals a)
    (htarg : isNatCoreRep target = true)
    (harg : tArgE { P, cert, feat := scanFeatures P, sched } vm a target st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (heval : a.eval ρ = some v)
    (htok : FwdTargetOk P cert (scanFeatures P) target v) :
    DemandLe st.demand st'.demand ∧
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target v w := by
  have hne64 : target ≠ .w64 := fun hEq => by subst hEq; simp [isNatCoreRep] at htarg
  have hbind : (do let p ← tArgRaw { P, cert, feat := scanFeatures P, sched } vm a
                   coerceE { P, cert, feat := scanFeatures P, sched } p.2 target p.1) st = .ok (e, st') := by
    unfold tArgE at harg
    cases a with
    | lit l =>
      cases l with
      | nat n =>
        cases target with
        | w64 => exact absurd rfl hne64
        | _ => exact harg
      | str _ => exact harg
    | var _ | erased => exact harg
  obtain ⟨⟨e0, r0⟩, st1, hraw, hco⟩ := tBind_ok_inv hbind
  obtain ⟨hr0Core, hle01, w0, h1, ext01, ev0, htvr0⟩ :=
    eval_tArgRaw_complete (world := world) hvm henv hcov hraw heval
  have hle12 : DemandLe st1.demand st'.demand := (coerceE_spec hco).1.demand
  have hlim : ValWithinLimit v := TVR_valWithinLimit hdatas hr0Core htvr0
  obtain ⟨d1, w', h', _, ext12, ev', htvr'⟩ :=
    eval_coerceE_complete fw hwfCert hdatas hco hdem hr0Core htarg hlim htok ev0 htvr0
  exact ⟨hle01.trans hle12, d1, w', h', ext01.trans ext12, ev', htvr'⟩

/-- Constructive forward simulation of lowering a list of typed arguments `(as.zip targets).mapM`. -/
theorem eval_tArgEs_complete {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    (hvm : TVarMapNatCore vm) :
    ∀ {as : List Arg} {targets : List Rep} {vs : List Fir.Val} {es : List Lower.Expr}
      {st st' : TState} {h : Heap F},
      as.length = targets.length →
      TEnvRel P cert (scanFeatures P) h fsh vm ρ locals →
      ArgsCovered vm locals as →
      (∀ r ∈ targets, isNatCoreRep r = true) →
      (as.zip targets).mapM (m := TLowerM)
        (fun p => tArgE { P, cert, feat := scanFeatures P, sched } vm p.1 p.2) st = .ok (es, st') →
      DemandLe st'.demand lp.demand →
      Fir.evalArgs ρ as = some vs →
      (∀ i (hi : i < targets.length) (hvi : i < vs.length),
        FwdTargetOk P cert (scanFeatures P) targets[i] vs[i]) →
      DemandLe st.demand st'.demand ∧
      ∃ d ws h', Heap.Extends h h' ∧
        EvalArgsN world d [] locals (es.map (qualifyExprF F)) h ws h' ∧
        TVRs P cert (scanFeatures P) h' targets vs ws
  | [], [], vs, es, st, st', h, _, _, _, _, hmap, _, heval, _ => by
    simp only [List.zip_nil_left, List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    simp only [Fir.evalArgs, Option.some.injEq] at heval
    subst heval
    exact ⟨DemandLe.refl _, 0, [], h, Heap.Extends.refl h, .nil, .nil⟩
  | [], _ :: _, _, _, _, _, _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | a :: atl, r :: rtl, vs, es, st, st', h, hlen, henv, hcov, hrt, hmap, hdem, heval, htoks => by
    simp only [List.zip_cons_cons, List.mapM_cons] at hmap
    obtain ⟨e0, st1, ha0, hmap⟩ := tBind_ok_inv hmap
    obtain ⟨etl, st2, htl, hmap⟩ := tBind_ok_inv hmap
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    simp only [Fir.evalArgs] at heval
    cases hv0 : a.eval ρ with
    | none => simp [hv0] at heval
    | some v0 =>
      cases hvtl : Fir.evalArgs ρ atl with
      | none => simp [hv0, hvtl] at heval
      | some vtl =>
        simp only [hv0, hvtl, Option.some.injEq] at heval
        subst heval
        have hdemTl : ∀ (xs : List (Arg × Rep)) (s0 s1 : TState) (rs : List Lower.Expr),
            xs.mapM (m := TLowerM)
              (fun p => tArgE { P, cert, feat := scanFeatures P, sched } vm p.1 p.2) s0 = .ok (rs, s1) →
            DemandLe s0.demand s1.demand := by
          intro xs; induction xs with
          | nil =>
            intro s0 s1 rs hm
            simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at hm
            obtain ⟨_, rfl⟩ := hm; exact DemandLe.refl _
          | cons hd tl ih =>
            intro s0 s1 rs hm
            rw [List.mapM_cons] at hm
            obtain ⟨_, sa, h1, hm⟩ := tBind_ok_inv hm
            obtain ⟨_, sb, h2, hm⟩ := tBind_ok_inv hm
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
            obtain ⟨_, rfl⟩ := hm
            exact (tArgE_spec h1).1.demand.trans (ih sa sb _ h2)
        have hle12 := hdemTl (atl.zip rtl) st1 st2 etl htl
        obtain ⟨hle01, d0, w0, h1, ext01, ev0, htvr0⟩ :=
          eval_tArgE_complete fw hwfCert hdatas hvm henv (hcov a List.mem_cons_self)
            (hrt r List.mem_cons_self) ha0 (hle12.trans hdem) hv0
            (htoks 0 (by simp) (by simp))
        obtain ⟨_, d1, wtl, h2, ext12, evTl, htvrsTl⟩ :=
          eval_tArgEs_complete fw hwfCert hdatas hvm (by simpa using hlen)
            (henv.extend ext01) (fun a' ha' => hcov a' (List.mem_cons_of_mem _ ha'))
            (fun r' hr' => hrt r' (List.mem_cons_of_mem _ hr')) htl hdem hvtl
            (fun i hi hvi => by
              have := htoks (i + 1) (by simp; omega) (by simp; omega)
              simpa using this)
        let dMax := max d0 d1
        refine ⟨hle01.trans hle12, dMax, w0 :: wtl, h2, ext01.trans ext12, ?_,
          .cons (htvr0.extend ext12) htvrsTl⟩
        simp only [List.map_cons]
        exact .cons (ev0.mono (Nat.le_max_left _ _)) (evTl.mono (Nat.le_max_right _ _))

/-! #### Boolean Wrapping & Constant Match Forward Helpers -/

private theorem boolEnum?_sound_fwd {cx : TCx} {ind : Src.CId} {ttNm ffNm : String}
    (h : cx.boolEnum? = some (ind, ttNm, ffNm)) :
    ∃ tt ff it et if_ ef,
      cx.P.known.boolTrue = some tt ∧ cx.P.known.boolFalse = some ff ∧
      cx.ctorEntry? tt = some (it, et) ∧ cx.ctorEntry? ff = some (if_, ef) ∧
      et.arity = 0 ∧ ef.arity = 0 ∧
      ttNm = ctorNameOf it et.key ∧ ffNm = ctorNameOf if_ ef.key := by
  unfold TCx.boolEnum? at h
  cases htt : cx.P.known.boolTrue with
  | none => simp [htt] at h
  | some tt =>
    cases hff : cx.P.known.boolFalse with
    | none => simp [htt, hff] at h
    | some ff =>
      cases hct : cx.ctorEntry? tt with
      | none => simp [htt, hff, hct] at h
      | some pit =>
        rcases pit with ⟨it, et⟩
        cases hcf : cx.ctorEntry? ff with
        | none => simp [htt, hff, hcf] at h
        | some pif =>
          rcases pif with ⟨if_, ef⟩
          simp only [htt, hff, hct, hcf, bind, Option.bind] at h
          by_cases har : (et.arity == 0 && ef.arity == 0) = true
          · simp only [har, ↓reduceIte] at h
            cases hfind : cx.cert.enums.find? (fun e => validEnum cx.P cx.cert e.1 && e.2.contains tt && e.2.contains ff) with
            | none => rw [hfind] at h; cases h
            | some pk =>
              rw [hfind] at h
              simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              simp only [Bool.and_eq_true, beq_iff_eq] at har
              exact ⟨tt, ff, it, et, if_, ef, rfl, rfl, hct, hcf, har.1, har.2, rfl, rfl⟩
          · simp [har] at h

private theorem boolNames_sound_fwd {P : Program} {ttNm ffNm : String}
    (h : (Lower.Cx.mk P).boolNames = some (ttNm, ffNm)) :
    ∃ tt ff it et if_ ef,
      P.known.boolTrue = some tt ∧ P.known.boolFalse = some ff ∧
      Lower.ctorEntry? P tt = some (it, et) ∧ Lower.ctorEntry? P ff = some (if_, ef) ∧
      et.arity = 0 ∧ ef.arity = 0 ∧
      ttNm = ctorNameOf it et.key ∧ ffNm = ctorNameOf if_ ef.key := by
  unfold Lower.Cx.boolNames at h
  cases htt : P.known.boolTrue with
  | none => simp [htt] at h
  | some tt =>
    cases hff : P.known.boolFalse with
    | none => simp [htt, hff] at h
    | some ff =>
      cases hct : (Lower.Cx.mk P).ctorEntry? tt with
      | none => simp [htt, hff, hct] at h
      | some pit =>
        rcases pit with ⟨it, et⟩
        cases hcf : (Lower.Cx.mk P).ctorEntry? ff with
        | none => simp [htt, hff, hcf] at h
        | some pif =>
          rcases pif with ⟨if_, ef⟩
          simp only [htt, hff, hct, hcf, bind, Option.bind] at h
          by_cases har : (et.arity == 0 && ef.arity == 0) = true
          · simp only [har, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [Bool.and_eq_true, beq_iff_eq] at har
            exact ⟨tt, ff, it, et, if_, ef, rfl, rfl, hct, hcf, har.1, har.2, rfl, rfl⟩
          · simp [har] at h

private theorem boolVal_ctor_key_eq {P : Program} {b : Bool} {k : CtorKey} {c : CtorInfo}
    (hk : (if b then P.known.boolTrue else P.known.boolFalse) = some k)
    (hbv : Fir.boolVal P b = some (.ctor c [])) :
    c.key = k := by
  unfold Fir.boolVal at hbv
  rw [hk] at hbv
  cases hci : P.ctorInfo? k with
  | none => simp [hci] at hbv
  | some c0 =>
    simp only [hci, Option.map_some, Option.some.injEq, Fir.Val.ctor.injEq] at hbv
    obtain ⟨rfl, _⟩ := hbv
    unfold Fir.Program.ctorInfo? Fir.CtorInfo.ofKey at hci
    cases hfind : P.ctors.find? (·.key == k) with
    | none => simp [hfind] at hci
    | some e =>
      simp only [hfind, Option.map_some, Option.some.injEq] at hci
      rw [← hci]

/-- Constructive forward builder for `TypedLower.boolPairExpr`. -/
theorem eval_boolPairExpr_complete {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F} {d : Nat} {locals : Environment F Nat} {h : Heap F}
    {target : Rep} {ttE ffE : Lower.Expr} {st st' : TState} {b : Bool} {v : Fir.Val}
    (hbp : boolPairExpr { P, cert, feat := scanFeatures P, sched } target st = .ok ((ttE, ffE), st'))
    (hbv : Fir.boolVal P b = some v)
    (htok : FwdTargetOk P cert (scanFeatures P) target v) :
    DemandLe st.demand st'.demand ∧
    ∃ w, EvalExprN world d [] locals (qualifyExprF F (if b then ttE else ffE)) h w h ∧
      TVR P cert (scanFeatures P) h target v w := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  have hgo :
      ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fM : (Demand → Demand) → TLowerM Unit),
        (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        (match target with
        | .enum ind =>
          match cx.boolEnum? with
          | some (bind, tt, ff) =>
            if bind == ind then
              pure (Aiur.Generic.Expr.construct (enumName ind) (some []) tt [],
                    Aiur.Generic.Expr.construct (enumName ind) (some []) ff [])
            else fL (throw "wrapBool: enum mismatch")
          | none => fL (throw "wrapBool: Bool enum missing")
        | .obj => do
          fM fun d0 => { d0 with needObj := true }
          let some (tt, ff) := (Lower.Cx.mk cx.P).boolNames | fL (throw "wrapBool: Bool pins missing")
          pure (mk tt [], mk ff [])
        | _ => fL (throw s!"wrapBool: unexpected target rep {reprStr target}")) st = .ok ((ttE, ffE), st') →
        DemandLe st.demand st'.demand ∧
        ∃ w, EvalExprN world d [] locals (qualifyExprF F (if b then ttE else ffE)) h w h ∧
          TVR P cert (scanFeatures P) h target v w := by
    intro fL fM hfL hfM h0
    cases target with
    | «enum» ind =>
      cases hbe : cx.boolEnum? with
      | none => simp [hbe, hfL] at h0
      | some triple =>
        rcases triple with ⟨bind, ttNm, ffNm⟩
        simp only [hbe] at h0
        by_cases hbi : (bind == ind) = true
        · simp only [hbi, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
          have hbiEq : bind = ind := beq_iff_eq.mp hbi
          subst bind
          obtain ⟨tt, ff, it, et, if_, ef, htt, hff, hct, hcf, hart, harf, rfl, rfl⟩ := boolEnum?_sound_fwd hbe
          obtain ⟨ks, c, henum, hmem, rfl⟩ := htok.toCoerceTargetOk.enum_inv
          cases b with
          | true =>
            have hck : c.key = tt := boolVal_ctor_key_eq (b := true) htt hbv
            obtain ⟨atIdx, keyEq⟩ := ctorEntry?_sound hct
            have keyEq' : et.key = c.key := keyEq.trans hck.symm
            refine ⟨DemandLe.refl _, .construct (enumQName ind) (ctorNameOf it et.key) [], ?_, ?_⟩
            · simpa [qualifyExprF, qualifyExpr, qualifyName_enumName, Aiur.Generic.Expr.map,
                instanceName, Instance.symbol] using
                (EvalExprN.construct (world := world) (d := d) (types := []) (locals := locals)
                  (name := enumQName ind) (typeArgs := some []) (ctor := ctorNameOf it et.key) (before := h) .nil)
            · rw [keyEq']
              exact .enumVal henum hmem atIdx keyEq' hart
          | false =>
            have hck : c.key = ff := boolVal_ctor_key_eq (b := false) hff hbv
            obtain ⟨atIdx, keyEq⟩ := ctorEntry?_sound hcf
            have keyEq' : ef.key = c.key := keyEq.trans hck.symm
            refine ⟨DemandLe.refl _, .construct (enumQName ind) (ctorNameOf if_ ef.key) [], ?_, ?_⟩
            · simpa [qualifyExprF, qualifyExpr, qualifyName_enumName, Aiur.Generic.Expr.map,
                instanceName, Instance.symbol] using
                (EvalExprN.construct (world := world) (d := d) (types := []) (locals := locals)
                  (name := enumQName ind) (typeArgs := some []) (ctor := ctorNameOf if_ ef.key) (before := h) .nil)
            · rw [keyEq']
              exact .enumVal henum hmem atIdx keyEq' harf
        · simp [hbi, hfL] at h0
    | obj =>
      obtain ⟨_, st1, hm, h0⟩ := tBind_ok_inv h0
      rw [hfM] at hm; cases hm
      cases hbn : (Lower.Cx.mk P).boolNames with
      | none => simp [cx, hbn, hfL] at h0
      | some pr =>
        rcases pr with ⟨ttNm, ffNm⟩
        simp only [cx, hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
        obtain ⟨tt, ff, it, et, if_, ef, htt, hff, hct, hcf, hart, harf, rfl, rfl⟩ := boolNames_sound_fwd hbn
        have hle : DemandLe st.demand { st.demand with needObj := true } := by
          constructor <;> first | exact id | (intro _; rfl)
        have hvCtor : ∃ c, v = .ctor c [] := by
          unfold Fir.boolVal at hbv
          cases hk : (if b then P.known.boolTrue else P.known.boolFalse) with
          | none => simp [hk] at hbv
          | some k0 =>
            rw [hk] at hbv
            cases hci : P.ctorInfo? k0 with
            | none => simp [hci] at hbv
            | some c0 => simp only [hci, Option.map_some, Option.some.injEq] at hbv; exact ⟨c0, hbv.symm⟩
        obtain ⟨c, rfl⟩ := hvCtor
        cases b with
        | true =>
          have hck : c.key = tt := boolVal_ctor_key_eq (b := true) htt hbv
          obtain ⟨atIdx, keyEq⟩ := ctorEntry?_sound hct
          have keyEq' : et.key = c.key := keyEq.trans hck.symm
          refine ⟨hle, .construct objQName (ctorNameOf it et.key) [], ?_, ?_⟩
          · simpa [mk, qualifyExprF, qualifyExpr, qualifyName_obj, Aiur.Generic.Expr.map,
              instanceName, Instance.symbol] using
              (EvalExprN.construct (world := world) (d := d) (types := []) (locals := locals)
                (name := objQName) (typeArgs := some []) (ctor := ctorNameOf it et.key) (before := h) .nil)
          · rw [keyEq']
            exact .obj (.ctor atIdx keyEq' hart.symm .nil)
        | false =>
          have hck : c.key = ff := boolVal_ctor_key_eq (b := false) hff hbv
          obtain ⟨atIdx, keyEq⟩ := ctorEntry?_sound hcf
          have keyEq' : ef.key = c.key := keyEq.trans hck.symm
          refine ⟨hle, .construct objQName (ctorNameOf if_ ef.key) [], ?_, ?_⟩
          · simpa [mk, qualifyExprF, qualifyExpr, qualifyName_obj, Aiur.Generic.Expr.map,
              instanceName, Instance.symbol] using
              (EvalExprN.construct (world := world) (d := d) (types := []) (locals := locals)
                (name := objQName) (typeArgs := some []) (ctor := ctorNameOf if_ ef.key) (before := h) .nil)
          · rw [keyEq']
            exact .obj (.ctor atIdx keyEq' harf.symm .nil)
    | _ => simp [hfL] at h0
  refine hgo _ _ ?_ ?_ hbp
  · intro α r s; cases r <;> rfl
  · intro _ _; rfl

/-- Constructive forward builder for private `TypedLower.wrapBool` (polymorphic in private helpers). -/
private theorem eval_wrapBool_poly {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    (_fc : FieldCompatible64 F) {world : World F} {d : Nat} {locals : Environment F Nat}
    {h h1 : Heap F} {condExpr e' : Lower.Expr} {target : Rep} {st st' : TState}
    {b : Bool} {v : Fir.Val}
    (fL : ∀ {α : Type}, Except String α → TLowerM α) (fM : (Demand → Demand) → TLowerM Unit)
    (hfL : ∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e)
    (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand }))
    (hwb :
      (let cx : TCx := { P, cert, feat := scanFeatures P, sched }
       match target with
       | .enum ind =>
         match cx.boolEnum? with
         | some (bind, tt, ff) =>
           if bind == ind then
             pure (matchE condExpr
               [(.literal 0, Aiur.Generic.Expr.construct (enumName ind) (some []) ff []),
                (.wildcard, Aiur.Generic.Expr.construct (enumName ind) (some []) tt [])])
           else fL (throw "wrapBool: enum mismatch")
         | none => fL (throw "wrapBool: Bool enum missing")
       | .obj => do
         fM fun d0 => { d0 with needObj := true }
         let some (tt, ff) := (Lower.Cx.mk cx.P).boolNames | fL (throw "wrapBool: Bool pins missing")
         pure (matchE condExpr [(.literal 0, mk ff []), (.wildcard, mk tt [])])
       | _ => fL (throw s!"wrapBool: unexpected target rep {reprStr target}")) st = .ok (e', st'))
    (evCond : EvalExprN world d [] locals (qualifyExprF F condExpr) h
      (.field ((if b then 1 else 0 : Nat) : F)) h1)
    (hbv : Fir.boolVal P b = some v)
    (htok : FwdTargetOk P cert (scanFeatures P) target v) :
    DemandLe st.demand st'.demand ∧
    ∃ w, EvalExprN world d [] locals (qualifyExprF F e') h w h1 ∧
      TVR P cert (scanFeatures P) h1 target v w := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  have hThrow : ∀ {α : Type} (msg : String), (throw msg : Except String α) = .error msg := fun _ => rfl
  cases target with
  | «enum» ind =>
    cases hbe : cx.boolEnum? with
    | none => simp only [cx, hbe, hfL, hThrow] at hwb; cases hwb
    | some triple =>
      rcases triple with ⟨bind, ttNm, ffNm⟩
      simp only [cx, hbe] at hwb
      by_cases hbi : (bind == ind) = true
      · simp only [hbi, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwb
        obtain ⟨rfl, rfl⟩ := hwb
        have hbiEq : bind = ind := beq_iff_eq.mp hbi
        subst bind
        obtain ⟨tt, ff, it, et, if_, ef, htt, hff, hct, hcf, hart, harf, rfl, rfl⟩ := boolEnum?_sound_fwd hbe
        obtain ⟨ks, c, henum, hmem, rfl⟩ := htok.toCoerceTargetOk.enum_inv
        cases b with
        | true =>
          have hck : c.key = tt := boolVal_ctor_key_eq (b := true) htt hbv
          obtain ⟨atIdx, keyEq⟩ := ctorEntry?_sound hct
          have keyEq' : et.key = c.key := keyEq.trans hck.symm
          refine ⟨DemandLe.refl _, .construct (enumQName ind) (ctorNameOf it et.key) [], ?_, ?_⟩
          · have evT : EvalExprN world d [] locals
                (.construct (enumQName ind) (some []) (ctorNameOf it et.key) []) h1
                (.construct (enumQName ind) (ctorNameOf it et.key) []) h1 := by
              simpa [instanceName, Instance.symbol] using
                (EvalExprN.construct (world := world) (d := d) (types := []) (locals := locals)
                  (name := enumQName ind) (typeArgs := some []) (ctor := ctorNameOf it et.key) (before := h1) .nil)
            have h1ne0 : ((1 : Nat) : F) ≠ ((0 : Nat) : F) := by
              simp
            simpa [matchE, qualifyExprF, qualifyExpr, qualifyPat, qualifyName_enumName,
              Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] using
              mkF_match_lit_miss h1ne0 (by simpa [qualifyExprF] using evCond) evT
          · rw [keyEq']; exact .enumVal henum hmem atIdx keyEq' hart
        | false =>
          have hck : c.key = ff := boolVal_ctor_key_eq (b := false) hff hbv
          obtain ⟨atIdx, keyEq⟩ := ctorEntry?_sound hcf
          have keyEq' : ef.key = c.key := keyEq.trans hck.symm
          refine ⟨DemandLe.refl _, .construct (enumQName ind) (ctorNameOf if_ ef.key) [], ?_, ?_⟩
          · have evF : EvalExprN world d [] locals
                (.construct (enumQName ind) (some []) (ctorNameOf if_ ef.key) []) h1
                (.construct (enumQName ind) (ctorNameOf if_ ef.key) []) h1 := by
              simpa [instanceName, Instance.symbol] using
                (EvalExprN.construct (world := world) (d := d) (types := []) (locals := locals)
                  (name := enumQName ind) (typeArgs := some []) (ctor := ctorNameOf if_ ef.key) (before := h1) .nil)
            simpa [matchE, qualifyExprF, qualifyExpr, qualifyPat, qualifyName_enumName,
              Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] using
              mkF_match_lit_hit (by simpa [qualifyExprF] using evCond) evF
          · rw [keyEq']; exact .enumVal henum hmem atIdx keyEq' harf
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte, hfL, hThrow] at hwb; cases hwb
  | obj =>
    obtain ⟨_, st1, hm, hwb⟩ := tBind_ok_inv hwb
    rw [hfM] at hm; cases hm
    cases hbn : (Lower.Cx.mk P).boolNames with
    | none => simp only [hbn, hfL, hThrow] at hwb; cases hwb
    | some pr =>
      rcases pr with ⟨ttNm, ffNm⟩
      simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwb
      obtain ⟨rfl, rfl⟩ := hwb
      obtain ⟨tt, ff, it, et, if_, ef, htt, hff, hct, hcf, hart, harf, rfl, rfl⟩ := boolNames_sound_fwd hbn
      have hle : DemandLe st.demand { st.demand with needObj := true } := by
        constructor <;> first | exact id | (intro _; rfl)
      have hvCtor : ∃ c, v = .ctor c [] := by
        unfold Fir.boolVal at hbv
        cases hk : (if b then P.known.boolTrue else P.known.boolFalse) with
        | none => simp [hk] at hbv
        | some k0 =>
          rw [hk] at hbv
          cases hci : P.ctorInfo? k0 with
          | none => simp [hci] at hbv
          | some c0 => simp only [hci, Option.map_some, Option.some.injEq] at hbv; exact ⟨c0, hbv.symm⟩
      obtain ⟨c, rfl⟩ := hvCtor
      cases b with
      | true =>
        have hck : c.key = tt := boolVal_ctor_key_eq (b := true) htt hbv
        obtain ⟨atIdx, keyEq⟩ := ctorEntry?_sound hct
        have keyEq' : et.key = c.key := keyEq.trans hck.symm
        refine ⟨hle, .construct objQName (ctorNameOf it et.key) [], ?_, ?_⟩
        · have evT : EvalExprN world d [] locals
              (.construct objQName (some []) (ctorNameOf it et.key) []) h1
              (.construct objQName (ctorNameOf it et.key) []) h1 := by
            simpa [instanceName, Instance.symbol] using
              (EvalExprN.construct (world := world) (d := d) (types := []) (locals := locals)
                (name := objQName) (typeArgs := some []) (ctor := ctorNameOf it et.key) (before := h1) .nil)
          have h1ne0 : ((1 : Nat) : F) ≠ ((0 : Nat) : F) := by
            simp
          simpa [matchE, mk, qualifyExprF, qualifyExpr, qualifyPat, qualifyName_obj,
            Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] using
            mkF_match_lit_miss h1ne0 (by simpa [qualifyExprF] using evCond) evT
        · rw [keyEq']; exact .obj (.ctor atIdx keyEq' hart.symm .nil)
      | false =>
        have hck : c.key = ff := boolVal_ctor_key_eq (b := false) hff hbv
        obtain ⟨atIdx, keyEq⟩ := ctorEntry?_sound hcf
        have keyEq' : ef.key = c.key := keyEq.trans hck.symm
        refine ⟨hle, .construct objQName (ctorNameOf if_ ef.key) [], ?_, ?_⟩
        · have evF : EvalExprN world d [] locals
              (.construct objQName (some []) (ctorNameOf if_ ef.key) []) h1
              (.construct objQName (ctorNameOf if_ ef.key) []) h1 := by
            simpa [instanceName, Instance.symbol] using
              (EvalExprN.construct (world := world) (d := d) (types := []) (locals := locals)
                (name := objQName) (typeArgs := some []) (ctor := ctorNameOf if_ ef.key) (before := h1) .nil)
          simpa [matchE, mk, qualifyExprF, qualifyExpr, qualifyPat, qualifyName_obj,
            Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] using
            mkF_match_lit_hit (by simpa [qualifyExprF] using evCond) evF
        · rw [keyEq']; exact .obj (.ctor atIdx keyEq' harf.symm .nil)
  | _ => simp only [hfL, hThrow] at hwb; cases hwb

/-- Helper: `selectArm` over literal arms `(List.range bound).map (fun i => (.literal i, hitE)) ++ [(.wildcard, missE)]`. -/
private theorem selectArm_litRange_wild_fwd (fc : FieldCompatible64 F) {world : World F} {h : Heap F}
    {n bound : Nat} (hn : n < natLimit) (hb : bound ≤ natLimit)
    (hitE missE : Aiur.Generic.Expr F) :
    SourceSemantics.selectArm world [] h (.field (n : F))
      (((List.range bound).map fun (i : Nat) => (Aiur.Generic.Pattern.literal (i : F), hitE)) ++
       [(.wildcard, missE)]) =
      .ok (some ([], if n < bound then hitE else missE)) := by
  have hgo : ∀ (xs : List Nat),
      (∀ i ∈ xs, i < natLimit) →
      SourceSemantics.selectArm world [] h (.field (n : F))
        ((xs.map fun (i : Nat) => (Aiur.Generic.Pattern.literal (i : F), hitE)) ++ [(.wildcard, missE)]) =
        .ok (some ([], if n ∈ xs then hitE else missE)) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith]
    | cons a tl ih =>
      intro hxs
      have ha : a < natLimit := hxs a List.mem_cons_self
      by_cases hna : n = a
      · subst hna
        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
      · have hneF : (a : F) ≠ (n : F) := fun hEq => hna (fc.natCast_inj56 ha hn hEq).symm
        have hmp : world.matchPattern [] h (.literal (a : F)) (.field (n : F)) = .ok none := by
          simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hneF]
        simp only [List.map_cons, List.cons_append, SourceSemantics.selectArm, bind, Except.bind, hmp]
        have hmemEq : (n ∈ a :: tl) ↔ (n ∈ tl) := by simp [hna]
        rw [ih (fun i hi => hxs i (List.mem_cons_of_mem _ hi))]
        simp [hmemEq]
  have h1 := hgo (List.range bound) (fun i hi => lt_of_lt_of_le (List.mem_range.mp hi) hb)
  simpa [List.mem_range] using h1

/-- Constructive forward builder for `constSubMatch (vE nm) k`. -/
private theorem eval_constSubMatch_var_fwd (fc : FieldCompatible64 F) {world : World F} {d : Nat}
    {locals : Environment F Nat} {h : Heap F} {nm : String} {n k : Nat}
    (hloc : locals.find? (·.1 == nm) = some (nm, .field (n : F)))
    (hn : n < natLimit) (hk : k ≤ natLimit) :
    EvalExprN world d [] locals
      (qualifyExprF F (matchE (vE nm)
        (((List.range k).map fun i => (.literal i, litE 0)) ++ [(.wildcard, subE (vE nm) (litE k))])))
      h (.field ((n - k : Nat) : F)) h := by
  have hmap :
      List.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2))
        (((List.range k).map fun i => (Aiur.Generic.Pattern.literal i, litE 0)) ++
          [(.wildcard, subE (vE nm) (litE k))]) =
      (((List.range k).map fun (i : Nat) => (Aiur.Generic.Pattern.literal (i : F), Aiur.Generic.Expr.literal (0 : F))) ++
        [(.wildcard, .binary .sub (.var nm) (.literal (k : F)))]) := by
    simp [List.map_append, List.map_map, Function.comp_def, qualifyPatF, qualifyPat,
      qualifyExprF, qualifyExpr, litE, subE, vE, Aiur.Generic.Pattern.map, Aiur.Generic.Expr.map,
      Nat.cast_zero]
  have hsel := selectArm_litRange_wild_fwd fc (world := world) (h := h) hn hk
    (.literal (0 : F)) (.binary .sub (.var nm) (.literal (k : F)))
  have evBody : EvalExprN world d [] ([] ++ locals)
      (if n < k then .literal (0 : F) else .binary .sub (.var nm) (.literal (k : F)))
      h (.field ((n - k : Nat) : F)) h := by
    by_cases hnk : n < k
    · simp only [hnk, ↓reduceIte, Nat.sub_eq_zero_of_le (Nat.le_of_lt hnk), Nat.cast_zero]
      exact .literal
    · simp only [hnk, ↓reduceIte]
      have hsubF : (n : F) - (k : F) = ((n - k : Nat) : F) := by
        have hadd : (n - k) + k = n := Nat.sub_add_cancel (by omega)
        have hc := congrArg (Nat.cast : Nat → F) hadd
        simp only [Nat.cast_add] at hc
        exact eq_sub_of_add_eq hc |>.symm
      rw [← hsubF]
      exact mkF_sub (.var hloc) .literal
  simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
  refine .matchValue (.var hloc) ?_ evBody
  dsimp only [vE] at hmap
  rw [map_qualifyArmsF_fwd, hmap]
  exact hsel

/-- Constructive forward builder for `TypedLower.constCmpExpr`. -/
theorem eval_constCmpExpr_fwd (fc : FieldCompatible64 F) {world : World F} {d : Nat}
    {locals : Environment F Nat} {h h1 : Heap F} {xExpr hitE missE : Lower.Expr}
    {n bound : Nat} {wHit wMiss : SourceValue F}
    (hn : n < natLimit) (hb : bound ≤ natLimit)
    (evX : EvalExprN world d [] locals (qualifyExprF F xExpr) h (.field (n : F)) h1)
    (evHit : n < bound → EvalExprN world d [] locals (qualifyExprF F hitE) h1 wHit h1)
    (evMiss : ¬ n < bound → EvalExprN world d [] locals (qualifyExprF F missE) h1 wMiss h1) :
    EvalExprN world d [] locals (qualifyExprF F (constCmpExpr xExpr bound hitE missE)) h
      (if n < bound then wHit else wMiss) h1 := by
  unfold constCmpExpr
  by_cases hb0 : (bound == 0) = true
  · have hbEq : bound = 0 := beq_iff_eq.mp hb0
    subst hbEq
    simp only [beq_self_eq_true, ↓reduceIte, Nat.not_lt_zero, seqE, qualifyExprF, qualifyExpr,
      qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
    exact mkF_let_wild evX (evMiss (Nat.not_lt_zero n))
  · simp only [hb0, Bool.false_eq_true, ↓reduceIte, matchE, qualifyExprF, qualifyExpr,
      Aiur.Generic.Expr.map]
    have hmap :
        List.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2))
          (((List.range bound).map fun i => (Aiur.Generic.Pattern.literal i, hitE)) ++ [(.wildcard, missE)]) =
        (((List.range bound).map fun (i : Nat) => (Aiur.Generic.Pattern.literal (i : F), qualifyExprF F hitE)) ++
          [(.wildcard, qualifyExprF F missE)]) := by
      simp [List.map_append, List.map_map, Function.comp_def, qualifyPatF, qualifyPat,
        Aiur.Generic.Pattern.map]
    have hsel := selectArm_litRange_wild_fwd fc (world := world) (h := h1) hn hb
      (qualifyExprF F hitE) (qualifyExprF F missE)
    have evBody : EvalExprN world d [] ([] ++ locals)
        (if n < bound then qualifyExprF F hitE else qualifyExprF F missE)
        h1 (if n < bound then wHit else wMiss) h1 := by
      by_cases hlt : n < bound
      · simp only [hlt, ↓reduceIte]; exact evHit hlt
      · simp only [hlt, ↓reduceIte]; exact evMiss hlt
    refine EvalExprN.matchValue (by simpa [qualifyExprF] using evX) ?_ evBody
    rw [map_qualifyArmsF_fwd, hmap]
    exact hsel

/-! #### `subBorrowFnName`, `tDivModE`, and `tPrimE` Forward Simulation -/

/-- Forward builder dispatching across `subBorrowFnName ra rb` (`sub_borrow_{u8,u16,u32,56}`). -/
private theorem eval_subBorrowFnName_fwd {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hsb : lp.demand.needSubBorrow56 = true)
    {ra rb : Rep} {x y : Nat}
    (hxLim : x < natLimit) (hyLim : y < natLimit)
    (hxB : ra.isFieldNat = true → x < ra.fieldBound)
    (hyB : rb.isFieldNat = true → y < rb.fieldBound)
    (h : Heap F) :
    EvalFnN world 2 (qualifyName (subBorrowFnName ra rb)) [.field (x : F), .field (y : F)] h
      (.tuple [.field ((x - y : Nat) : F), .field ((if y ≤ x then 1 else 0 : Nat) : F)]) h := by
  have hne : lp.tier ≠ .none := lp_tier_ne_none_of_usesRangeCheck fw.lowered (by simp [hsb])
  unfold subBorrowFnName
  by_cases h8 : (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256)) = true
  · simp only [h8, ↓reduceIte, qualifyName_sub_borrow_u8]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h8
    exact evalFnN_sub_borrow_u8_mk fw.hints (fw.byteCheck hne) (fw.providesSubBorrowU8 hsb)
      (lt_of_lt_of_le (hxB h8.1.1.1) h8.1.2) (lt_of_lt_of_le (hyB h8.1.1.2) h8.2) h
  · simp only [h8, Bool.false_eq_true, ↓reduceIte]
    by_cases h16 : (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 65536) && decide (rb.fieldBound ≤ 65536)) = true
    · simp only [h16, ↓reduceIte, qualifyName_sub_borrow_u16]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h16
      exact evalFnN_sub_borrow_u16_mk fw.hints (fw.byteCheck hne) (fw.providesSubBorrowU16 hsb)
        (lt_of_lt_of_le (hxB h16.1.1.1) h16.1.2) (lt_of_lt_of_le (hyB h16.1.1.2) h16.2) h
    · simp only [h16, Bool.false_eq_true, ↓reduceIte]
      by_cases h32 : (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 4294967296) && decide (rb.fieldBound ≤ 4294967296)) = true
      · simp only [h32, ↓reduceIte, qualifyName_sub_borrow_u32]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h32
        exact evalFnN_sub_borrow_u32_mk fw.hints (fw.byteCheck hne) (fw.providesSubBorrowU32 hsb)
          (lt_of_lt_of_le (hxB h32.1.1.1) h32.1.2) (lt_of_lt_of_le (hyB h32.1.1.2) h32.2) h
      · simp only [h32, Bool.false_eq_true, ↓reduceIte, qualifyName_sub_borrow_56]
        exact evalFnN_sub_borrow_56_mk fw.hints (fw.byteCheck hne) (fw.providesSubBorrow56 hsb) hxLim hyLim h

/-- Helper: `EvalExprN` of `.project (callE fnNm [e1, e2]) idx` from `EvalFnN`. -/
private theorem mkF_proj2_call {world : World F} {d dCall : Nat} {locals : Environment F Nat}
    {fnNm : String} {e1 e2 : Aiur.Generic.Expr F} {h h1 h2 : Heap F}
    {w1 w2 r0 r1 : SourceValue F} {idx : Nat}
    (ev1 : EvalExprN world d [] locals e1 h w1 h1)
    (ev2 : EvalExprN world d [] locals e2 h1 w2 h2)
    (evFn : EvalFnN world dCall fnNm [w1, w2] h2 (.tuple [r0, r1]) h2)
    (hlt : dCall < d) (hi : idx = 0 ∨ idx = 1) :
    EvalExprN world d [] locals (.project (.call fnNm (some []) [e1, e2]) idx) h
      (if idx = 0 then r0 else r1) h2 := by
  have hcall : EvalExprN world d [] locals (.call fnNm (some []) [e1, e2]) h (.tuple [r0, r1]) h2 :=
    mkF_call evFn (.cons ev1 (.cons ev2 .nil)) hlt
  rcases hi with rfl | rfl
  · exact .project hcall (by simp [projectValue])
  · exact .project hcall (by simp [projectValue])

/-! #### Freshness Invariant `NamesBelow`, Bitwise Bounds, `tDivModE`, and `tPrimE` -/

/-- Every Aiur local name in `nms` is strictly disjoint from all fresh locals
`localName k` with `k ≥ n`. -/
def NamesBelow (nms : List String) (n : Nat) : Prop :=
  ∀ nm ∈ nms, ∀ k, n ≤ k → nm ≠ localName k

theorem NamesBelow.nil (n : Nat) : NamesBelow [] n :=
  fun _ h => by cases h

theorem NamesBelow.mono {nms : List String} {n₁ n₂ : Nat}
    (h : NamesBelow nms n₁) (hle : n₁ ≤ n₂) : NamesBelow nms n₂ :=
  fun nm hm k hk => h nm hm k (le_trans hle hk)

theorem NamesBelow.not_mem {nms : List String} {n k : Nat}
    (h : NamesBelow nms n) (hk : n ≤ k) : localName k ∉ nms :=
  fun hm => h (localName k) hm k hk rfl

theorem NamesBelow.cons {nm : String} {nms : List String} {n : Nat}
    (hnm : ∀ k, n ≤ k → nm ≠ localName k) (h : NamesBelow nms n) :
    NamesBelow (nm :: nms) n := by
  intro x hx k hk
  rcases List.mem_cons.mp hx with rfl | htl
  · exact hnm k hk
  · exact h x htl k hk

theorem NamesBelow.cons_local {nms : List String} {n : Nat}
    (h : NamesBelow nms n) : NamesBelow (localName n :: nms) (n + 1) := by
  refine NamesBelow.cons (fun k hk heq => ?_) (h.mono (Nat.le_succ n))
  have := localName_inj heq
  omega

theorem NamesBelow.append {a b : List String} {n : Nat}
    (h1 : NamesBelow a n) (h2 : NamesBelow b n) : NamesBelow (a ++ b) n := by
  intro x hx k hk
  rcases List.mem_append.mp hx with ha | hb
  · exact h1 x ha k hk
  · exact h2 x hb k hk

theorem NamesBelow.subset {a b : List String} {n : Nat}
    (h : NamesBelow b n) (hsub : ∀ x ∈ a, x ∈ b) : NamesBelow a n :=
  fun x hx k hk => h x (hsub x hx) k hk

theorem mem_of_lookup_eq_some_fwd {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {k : α} {v : β}, xs.lookup k = some v → (k, v) ∈ xs
  | [], _, _, h => by simp at h
  | (a, b) :: tl, k, v, h => by
    simp only [List.lookup] at h
    by_cases hka : (k == a) = true
    · simp only [hka, Option.some.injEq] at h
      have hEq : k = a := beq_iff_eq.mp hka
      subst hEq h; exact List.mem_cons_self
    · have hkf : (k == a) = false := Bool.eq_false_iff.mpr hka
      simp only [hkf] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some_fwd h)

omit [Field F] [DecidableEq F] in
theorem ArgCovered.cons_fresh {vm : TVarMap} {locals : Environment F Nat} {a : Arg}
    {nm : String} {w : SourceValue F}
    (hcov : ArgCovered vm locals a) (hfresh : nm ∉ vm.map (fun p => p.2.1)) :
    ArgCovered vm ((nm, w) :: locals) a := by
  cases a with
  | var x =>
    intro nx rx hlook
    obtain ⟨w0, hloc⟩ := hcov nx rx hlook
    have hmem : nx ∈ vm.map (fun p => p.2.1) :=
      List.mem_map.mpr ⟨(x, (nx, rx)), mem_of_lookup_eq_some_fwd hlook, rfl⟩
    have hne : nm ≠ nx := fun heq => hfresh (heq ▸ hmem)
    exact ⟨w0, by simp [beq_false_of_ne hne, hloc]⟩
  | lit _ | erased => trivial

omit [Field F] [DecidableEq F] in
theorem ArgsCovered.cons_fresh {vm : TVarMap} {locals : Environment F Nat} {as : List Arg}
    {nm : String} {w : SourceValue F}
    (hcov : ArgsCovered vm locals as) (hfresh : nm ∉ vm.map (fun p => p.2.1)) :
    ArgsCovered vm ((nm, w) :: locals) as :=
  fun a ha => (hcov a ha).cons_fresh hfresh

omit [DecidableEq F] in
theorem TVR_fieldBound_core_fwd {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {r : Rep} {n : Nat} {w : SourceValue F}
    (hcore : isNatCoreRep r = true) (htvr : TVR P cert feat h r (.lit (.nat n)) w) :
    n < min r.fieldBound natLimit := by
  cases r with
  | nat b =>
    obtain ⟨m, hsm, hlim, hEq, _⟩ := TVR_nat_inv htvr
    cases hEq
    exact Nat.lt_min.mpr ⟨hsm, hlim⟩
  | w8 =>
    obtain ⟨m, h8, hEq, _⟩ := TVR_w8_inv htvr
    cases hEq
    exact Nat.lt_min.mpr ⟨h8, lt_trans h8 (by unfold natLimit; omega)⟩
  | w16 =>
    obtain ⟨m, h16, hEq, _⟩ := TVR_w16_inv htvr
    cases hEq
    exact Nat.lt_min.mpr ⟨h16, lt_trans h16 (by unfold natLimit; omega)⟩
  | obj =>
    have hvr := TVR_obj_inv htvr
    cases hvr with
    | nat hn => exact Nat.lt_min.mpr ⟨hn, hn⟩
  | irr => cases htvr
  | «enum» _ => cases htvr
  | data _ => cases htvr
  | w32 | w64 => simp [isNatCoreRep] at hcore

private theorem subBorrowFnName_comm (ra rb : Rep) :
    subBorrowFnName ra rb = subBorrowFnName rb ra := by
  unfold subBorrowFnName
  simp only [Bool.and_assoc]
  have hswap : ∀ (a b c d : Bool), (a && (b && (c && d))) = (b && (a && (d && c))) := by
    intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
  rw [hswap ra.isFieldNat rb.isFieldNat (decide (ra.fieldBound ≤ 256)) (decide (rb.fieldBound ≤ 256)),
      hswap ra.isFieldNat rb.isFieldNat (decide (ra.fieldBound ≤ 65536)) (decide (rb.fieldBound ≤ 65536)),
      hswap ra.isFieldNat rb.isFieldNat (decide (ra.fieldBound ≤ 4294967296)) (decide (rb.fieldBound ≤ 4294967296))]

private theorem nat_land_lt_two_pow (k a b : Nat) (_ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    Nat.land a b < 2 ^ k :=
  Nat.and_lt_two_pow a hb

private theorem nat_lor_lt_two_pow (k a b : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    Nat.lor a b < 2 ^ k :=
  Nat.or_lt_two_pow ha hb

private theorem nat_xor_lt_two_pow (k a b : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    Nat.xor a b < 2 ^ k :=
  Nat.xor_lt_two_pow ha hb

/-- **Constructive Forward Simulation of `TypedLower.tDivModE`** (all 6 divmod paths). -/
theorem eval_tDivModE_complete {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F)
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {isMod : Bool} {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {a b : Arg} {target : Rep} {na nb : Nat} {e : Lower.Expr} {st st' : TState}
    (hvm : TVarMapNatCore vm)
    (hfreshVm : NamesBelow (vm.map (fun p => p.2.1)) st.nextLocal)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hcovA : ArgCovered vm locals a) (hcovB : ArgCovered vm locals b)
    (htarg : isNatCoreRep target = true)
    (hdm : tDivModE isMod { P, cert, feat := scanFeatures P, sched } vm a b target st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (heA : a.eval ρ = some (.lit (.nat na))) (heB : b.eval ρ = some (.lit (.nat nb)))
    (htok : FwdTargetOk P cert (scanFeatures P) target (.lit (.nat (if isMod then na % nb else na / nb)))) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target (.lit (.nat (if isMod then na % nb else na / nb))) w := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  let resN := if isMod then na % nb else na / nb
  have hgo :
      ∀ (fF : TLowerM String) (fM : (Demand → Demand) → TLowerM Unit),
        (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        (do
          let (ea, ra) ← tArgRaw cx vm a
          let xa ← coerceE cx ra (.nat natLimit) ea
          let projIdx := if isMod then 1 else 0
          match b with
          | .lit (.nat k) =>
            if 1 ≤ k && k < natLimit then
              if k == 1 then
                if isMod then coerceE cx (.nat 1) target (seqE xa (litE 0))
                else coerceE cx (.nat ra.fieldBound) target xa
              else if ra.isFieldNat && ra.fieldBound ≤ 256 && k ≤ 256 then
                fM fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                                     needCheckU24 := true, needSubBorrow56 := true }
                let outBound := if isMod then min k 256 else 256
                coerceE cx (.nat outBound) target (.project (callE "divmod_u8" [xa, litE k]) projIdx)
              else if k == 256 then
                fM fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                                     needCheckU24 := true, needSubBorrow56 := true }
                let outBound := if isMod then 256 else natLimit
                coerceE cx (.nat outBound) target (.project (callE "divmod_256_56" [xa]) projIdx)
              else if k ≤ 255 then
                fM fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                                     needCheckU24 := true, needSubBorrow56 := true }
                let outBound := if isMod then k else natLimit
                coerceE cx (.nat outBound) target (.project (callE "divmod_small_56" [xa, litE k]) projIdx)
              else
                fM fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                                     needCheckU24 := true, needSubBorrow56 := true }
                coerceE cx (.nat natLimit) target (.project (callE "divmod_56" [xa, litE k]) projIdx)
            else
              let (eb, rb) ← tArgRaw cx vm b
              let xb ← coerceE cx rb (.nat natLimit) eb
              fM fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                                   needCheckU24 := true, needSubBorrow56 := true }
              let tx ← fF
              let ty ← fF
              let res := letE tx xa <| letE ty xb <|
                matchE (vE ty)
                  [(.literal 0, if isMod then vE tx else litE 0),
                   (.wildcard, .project (callE "divmod_56" [vE tx, vE ty]) projIdx)]
              coerceE cx (.nat natLimit) target res
          | _ =>
            let (eb, rb) ← tArgRaw cx vm b
            let xb ← coerceE cx rb (.nat natLimit) eb
            fM fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                                 needCheckU24 := true, needSubBorrow56 := true }
            let tx ← fF
            let ty ← fF
            let dmName :=
              if ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then "divmod_u8"
              else if rb.isFieldNat && rb.fieldBound ≤ 256 then "divmod_small_56"
              else "divmod_56"
            let outBound :=
              if ra.isFieldNat && ra.fieldBound ≤ 256 then 256 else natLimit
            let res := letE tx xa <| letE ty xb <|
              matchE (vE ty)
                [(.literal 0, if isMod then vE tx else litE 0),
                 (.wildcard, .project (callE dmName [vE tx, vE ty]) projIdx)]
            coerceE cx (.nat outBound) target res) st = .ok (e, st') →
        ∃ d w h', Heap.Extends h h' ∧
          EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
          TVR P cert (scanFeatures P) h' target (.lit (.nat resN)) w := by
    intro fF fM hfF hfM h0_raw
    obtain ⟨⟨ea, ra⟩, st1, hrawA, h0_co⟩ := tBind_ok_inv h0_raw
    obtain ⟨xa, st2, hcoA, h0⟩ := tBind_ok_inv h0_co
    have hle02 : TStateLe st st2 := (tArgRaw_spec hrawA).1.trans (coerceE_spec hcoA).1
    obtain ⟨hraCore, _, wa0, h1, ext01, evA0, htvrA0⟩ := eval_tArgRaw_complete (world := world) hvm henv hcovA hrawA heA
    have hnaLim : na < natLimit := by cases TVR_valWithinLimit hdatas hraCore htvrA0 with | nat hn => exact hn
    have hnaCoreB : na < min ra.fieldBound natLimit := TVR_fieldBound_core_fwd hraCore htvrA0
    have hresLim : resN < natLimit := by
      dsimp only [resN]
      cases isMod
      · exact lt_of_le_of_lt (Nat.div_le_self na nb) hnaLim
      · exact lt_of_le_of_lt (Nat.mod_le na nb) hnaLim
    have hFinishCoerce : ∀ {outB d0 : Nat} {resE : Lower.Expr} {s0 : TState} {hM : Heap F},
        Heap.Extends h hM →
        coerceE cx (.nat outB) target resE s0 = .ok (e, st') →
        resN < min outB natLimit →
        EvalExprN world d0 [] locals (qualifyExprF F resE) h (.field (resN : F)) hM →
        ∃ d w h', Heap.Extends h h' ∧
          EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
          TVR P cert (scanFeatures P) h' target (.lit (.nat resN)) w := by
      intro outB d0 resE s0 hM extM hcoF hltB evRes
      obtain ⟨d1, w', h', _, extM', ev', htvr'⟩ :=
        eval_coerceE_complete fw hwfCert hdatas hcoF hdem rfl htarg (.nat hresLim) htok evRes (.nat hltB)
      exact ⟨d1, w', h', extM.trans extM', ev', htvr'⟩
    have hCoA_eval : ∀ (hdem2 : DemandLe st2.demand lp.demand),
        ∃ da ha', Heap.Extends h1 ha' ∧
          EvalExprN world da [] locals (qualifyExprF F xa) h (.field (na : F)) ha' := by
      intro hdem2
      obtain ⟨da, wa', ha', _, ext1a, eva', htvra'⟩ :=
        eval_coerceE_complete fw hwfCert hdatas hcoA hdem2 hraCore rfl (.nat hnaLim) FwdTargetOk.natLimit evA0 htvrA0
      obtain ⟨n', _, _, hEq, rfl⟩ := TVR_nat_inv htvra'
      cases hEq
      exact ⟨da, ha', ext1a, eva'⟩
    -- Helper for dynamic fallback body (`let tx = xa; let ty = xb; match ty | 0 => ... | _ => proj(dmName(tx, ty))`)
    have hDynRun :
        ∀ (dmName : String) (outBound : Nat) (sMid : TState)
          {eb : Lower.Expr} {rb : Rep} {s3 : TState} {xb : Lower.Expr} {s4 : TState}
          (hrawB : tArgRaw cx vm b st2 = .ok ((eb, rb), s3))
          (hcoB : coerceE cx rb (.nat natLimit) eb s3 = .ok (xb, s4))
          (hsMid : sMid = { s4 with demand := { s4.demand with
            needDivMod56 := true, needMul56 := true, needCheckU56 := true,
            needCheckU24 := true, needSubBorrow56 := true } })
          (hdmCase : (dmName = "divmod_u8" ∧ ra.isFieldNat = true ∧ rb.isFieldNat = true ∧
                        ra.fieldBound ≤ 256 ∧ rb.fieldBound ≤ 256) ∨
                     (dmName = "divmod_small_56" ∧ rb.isFieldNat = true ∧ rb.fieldBound ≤ 256) ∨
                     dmName = "divmod_56")
          (houtB : resN < min outBound natLimit)
          (hcoEnd : coerceE cx (.nat outBound) target
            (letE (localName sMid.nextLocal) xa <| letE (localName (sMid.nextLocal + 1)) xb <|
              matchE (vE (localName (sMid.nextLocal + 1)))
                [(.literal 0, if isMod then vE (localName sMid.nextLocal) else litE 0),
                 (.wildcard, .project (callE dmName [vE (localName sMid.nextLocal), vE (localName (sMid.nextLocal + 1))]) (if isMod then 1 else 0))])
            { sMid with nextLocal := sMid.nextLocal + 2 } = .ok (e, st')),
        ∃ d w h', Heap.Extends h h' ∧
          EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
          TVR P cert (scanFeatures P) h' target (.lit (.nat resN)) w := by
      intro dmName outBound sMid eb rb s3 xb s4 hrawB hcoB hsMid hdmCase houtB hcoEnd
      have hle24 : TStateLe st2 s4 := (tArgRaw_spec hrawB).1.trans (coerceE_spec hcoB).1
      have hle0M : st.nextLocal ≤ sMid.nextLocal := by
        rw [hsMid]; exact le_trans hle02.nextLocal hle24.nextLocal
      have hleEnd : DemandLe sMid.demand st'.demand := by
        have := (coerceE_spec hcoEnd).1.demand; simpa using this
      have hle4M : DemandLe s4.demand sMid.demand := by
        rw [hsMid]; constructor <;> first | exact id | (intro _; rfl)
      have hdemMid : DemandLe sMid.demand lp.demand := hleEnd.trans hdem
      have hdem4 : DemandLe s4.demand lp.demand := hle4M.trans hdemMid
      have hdem2 : DemandLe st2.demand lp.demand := hle24.demand.trans hdem4
      obtain ⟨da, ha', ext1a, eva'⟩ := hCoA_eval hdem2
      let tx := localName sMid.nextLocal
      let ty := localName (sMid.nextLocal + 1)
      have htxNotVm : tx ∉ vm.map (fun p => p.2.1) := hfreshVm.not_mem hle0M
      have hneTxTy : ty ≠ tx := fun hEq => by have := localName_inj hEq; omega
      have henvTx : TEnvRel P cert (scanFeatures P) ha' fsh vm ρ ((tx, .field (na : F)) :: locals) :=
        (henv.extend (ext01.trans ext1a)).cons_unused htxNotVm
      have hcovBTx : ArgCovered vm ((tx, .field (na : F)) :: locals) b :=
        hcovB.cons_fresh htxNotVm
      obtain ⟨hrbCore, _, wb0, hb1, extab, evB0, htvrB0⟩ :=
        eval_tArgRaw_complete (world := world) hvm henvTx hcovBTx hrawB heB
      have hnbLim : nb < natLimit := by cases TVR_valWithinLimit hdatas hrbCore htvrB0 with | nat hn => exact hn
      obtain ⟨db, wb', hb', _, extb', evb', htvrb'⟩ :=
        eval_coerceE_complete fw hwfCert hdatas hcoB hdem4 hrbCore rfl (.nat hnbLim) FwdTargetOk.natLimit evB0 htvrB0
      obtain ⟨n', _, _, hEq, rfl⟩ := TVR_nat_inv htvrb'
      cases hEq
      have hneedDM : lp.demand.needDivMod56 = true := hdemMid.needDivMod56 (by rw [hsMid])
      have hneedM : lp.demand.needMul56 = true := hdemMid.needMul56 (by rw [hsMid])
      have hneedU56 : lp.demand.needCheckU56 = true := hdemMid.needCheckU56 (by rw [hsMid])
      have hneedU24 : lp.demand.needCheckU24 = true := hdemMid.needCheckU24 (by rw [hsMid])
      have hneedSB : lp.demand.needSubBorrow56 = true := hdemMid.needSubBorrow56 (by rw [hsMid])
      have hne : lp.tier ≠ .none := lp_tier_ne_none_of_usesRangeCheck fw.lowered (by simp [hneedDM])
      let dRun := max (max da db) 10
      have hlocTy : ((ty, .field (nb : F)) :: (tx, .field (na : F)) :: locals).find? (·.1 == ty) =
          some (ty, .field (nb : F)) := by simp
      have hlocTx : ((ty, .field (nb : F)) :: (tx, .field (na : F)) :: locals).find? (·.1 == tx) =
          some (tx, .field (na : F)) := by simp [beq_false_of_ne hneTxTy]
      have evBody : EvalExprN world dRun [] locals
          (qualifyExprF F (letE tx xa <| letE ty xb <|
            matchE (vE ty)
              [(.literal 0, if isMod then vE tx else litE 0),
               (.wildcard, .project (callE dmName [vE tx, vE ty]) (if isMod then 1 else 0))]))
          h (.field (resN : F)) hb' := by
        simp only [letE, matchE, vE, litE, callE, qualifyExprF, qualifyExpr, qualifyPat,
          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Option.map_some, List.map_cons, List.map_nil]
        refine mkF_let_bind (eva'.mono (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) ?_
        refine mkF_let_bind (evb'.mono (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) ?_
        by_cases hnb0 : nb = 0
        · subst hnb0
          have hres0 : (if isMod then na % 0 else na / 0) = if isMod then na else 0 := by
            cases isMod <;> simp
          have evHit : EvalExprN world dRun [] ((ty, .field ((0 : Nat) : F)) :: (tx, .field (na : F)) :: locals)
              ((qualifyExpr (if isMod then .var tx else .literal 0)).map Nat.cast) hb'
              (.field (resN : F)) hb' := by
            dsimp only [resN]
            rw [hres0]
            cases isMod
            · simp only [Bool.false_eq_true, ↓reduceIte, qualifyExpr, Aiur.Generic.Expr.map, Nat.cast_zero]
              exact .literal
            · simp only [↓reduceIte, qualifyExpr, Aiur.Generic.Expr.map]
              exact .var hlocTx
          simpa [Nat.cast_zero] using mkF_match_lit_hit (.var hlocTy) evHit
        · have hnbPos : 0 < nb := Nat.pos_of_ne_zero hnb0
          have hnbNeF : (nb : F) ≠ (0 : F) := fc.ne_zero_of_pos56 hnbPos hnbLim
          refine mkF_match_lit_miss (by simpa using hnbNeF) (.var hlocTy) ?_
          have hCall : ∃ dC, dC < dRun ∧
              EvalFnN world dC (qualifyName dmName) [.field (na : F), .field (nb : F)] hb'
                (.tuple [.field ((na / nb : Nat) : F), .field ((na % nb : Nat) : F)]) hb' := by
            rcases hdmCase with ⟨rfl, hraF, hrbF, hraLe, hrbLe⟩ | ⟨rfl, hrbF, hrbLe⟩ | rfl
            · have hnaB : na < 256 := lt_of_lt_of_le (TVR_fieldBound_fwd hraF htvrA0).1 hraLe
              have hnbB : nb < 256 := lt_of_lt_of_le (TVR_fieldBound_fwd hrbF htvrB0).1 hrbLe
              refine ⟨2, by dsimp only [dRun]; omega, ?_⟩
              rw [qualifyName_divmod_u8]
              exact evalFnN_divmod_u8_mk fw.hints (fw.byteCheck hne) (fw.providesDivModU8 hneedDM)
                (by omega) hnbPos (by omega) hb'
            · have hnbB : nb < 256 := lt_of_lt_of_le (TVR_fieldBound_fwd hrbF htvrB0).1 hrbLe
              refine ⟨3, by dsimp only [dRun]; omega, ?_⟩
              rw [qualifyName_divmod_small_56]
              exact evalFnN_divmod_small_56_mk fw.hints (fw.byteCheck hne)
                (fw.providesCheckU56 (by simp [hneedU56])) (fw.providesDivModSmall56 hneedDM)
                hnaLim hnbPos (by omega) hb'
            · refine ⟨4, by dsimp only [dRun]; omega, ?_⟩
              rw [qualifyName_divmod_56]
              exact evalFnN_divmod_56_mk fw.hints (fw.byteCheck hne)
                (fw.providesSplit32_24 hneedM) (fw.providesCheckU24 (by simp [hneedU24]))
                (fw.providesCheckU56 (by simp [hneedU56])) (fw.providesSubBorrow56 hneedSB)
                (fw.providesMul56 hneedM) (fw.providesDivMod56 hneedDM)
                hnaLim hnbPos hnbLim hb'
          obtain ⟨dC, hdC, evFn⟩ := hCall
          have hproj := mkF_proj2_call (d := dRun) (idx := if isMod then 1 else 0)
            (.var hlocTx) (.var hlocTy) evFn hdC (by cases isMod <;> simp)
          cases isMod
          · simpa [resN] using hproj
          · simpa [resN] using hproj
      exact hFinishCoerce ((ext01.trans ext1a).trans (extab.trans extb')) hcoEnd houtB evBody
    -- Dispatch on `b`
    cases hbCase : b with
    | lit l =>
      cases l with
      | nat k =>
        subst hbCase
        simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at heB
        subst heB
        simp only at h0
        by_cases hkRange : (1 ≤ k && k < natLimit) = true
        · simp only [hkRange, ↓reduceIte] at h0
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hkRange
          by_cases hk1 : (k == 1) = true
          · simp only [hk1, ↓reduceIte] at h0
            have hkEq : k = 1 := beq_iff_eq.mp hk1
            subst hkEq
            have hdem2 : DemandLe st2.demand lp.demand := by
              cases isMod
              · exact (coerceE_spec h0).1.demand.trans hdem
              · exact (coerceE_spec h0).1.demand.trans hdem
            obtain ⟨da, ha', ext1a, eva'⟩ := hCoA_eval hdem2
            cases isMod
            · simp only [Bool.false_eq_true, ↓reduceIte] at h0
              have hresEq : resN = na := by simp [resN]
              refine hFinishCoerce (ext01.trans ext1a) h0 ?_ (by simpa [hresEq] using eva')
              rw [hresEq]; exact hnaCoreB
            · simp only [↓reduceIte] at h0
              have hresEq : resN = 0 := by simp [resN, Nat.mod_one]
              have evSeq : EvalExprN world da [] locals (qualifyExprF F (seqE xa (litE 0))) h (.field (resN : F)) ha' := by
                simp only [seqE, litE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
                  Nat.cast_zero, hresEq]
                exact mkF_let_wild eva' .literal
              refine hFinishCoerce (ext01.trans ext1a) h0 ?_ evSeq
              rw [hresEq]; unfold natLimit; omega
          · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at h0
            by_cases hU8 : (ra.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (k ≤ 256)) = true
            · simp only [hU8, ↓reduceIte] at h0
              obtain ⟨_, s3, hm3, hcoEnd⟩ := tBind_ok_inv h0
              rw [hfM] at hm3; cases hm3
              have hle23 : DemandLe st2.demand { st2.demand with
                  needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                  needCheckU24 := true, needSubBorrow56 := true } := by
                constructor <;> first | exact id | (intro _; rfl)
              have hdem3 : DemandLe { st2.demand with
                  needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                  needCheckU24 := true, needSubBorrow56 := true } lp.demand :=
                (coerceE_spec hcoEnd).1.demand.trans hdem
              obtain ⟨da, ha', ext1a, eva'⟩ := hCoA_eval (hle23.trans hdem3)
              have hneedDM : lp.demand.needDivMod56 = true := hdem3.needDivMod56 rfl
              have hne : lp.tier ≠ .none := lp_tier_ne_none_of_usesRangeCheck fw.lowered (by simp [hneedDM])
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hU8
              have hnaB : na < 256 := lt_of_lt_of_le (TVR_fieldBound_fwd hU8.1.1 htvrA0).1 hU8.1.2
              have evFn : EvalFnN world 2 (qualifyName "divmod_u8") [.field (na : F), .field (k : F)] ha'
                  (.tuple [.field ((na / k : Nat) : F), .field ((na % k : Nat) : F)]) ha' := by
                rw [qualifyName_divmod_u8]
                exact evalFnN_divmod_u8_mk fw.hints (fw.byteCheck hne) (fw.providesDivModU8 hneedDM)
                  (by omega) (by omega) hU8.2 ha'
              have evProj : EvalExprN world (max da 3) [] locals
                  (qualifyExprF F (.project (callE "divmod_u8" [xa, litE k]) (if isMod then 1 else 0)))
                  h (.field (resN : F)) ha' := by
                simp only [callE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
                  List.map_cons, List.map_nil]
                have hp := mkF_proj2_call (d := max da 3) (idx := if isMod then 1 else 0)
                  (eva'.mono (Nat.le_max_left _ _)) .literal evFn (by omega)
                  (by cases isMod <;> simp)
                cases isMod <;> simpa [resN, qualifyExprF] using hp
              refine hFinishCoerce (ext01.trans ext1a) hcoEnd ?_ evProj
              cases isMod
              · have : na / k ≤ na := Nat.div_le_self na k
                change na / k < min 256 natLimit
                exact Nat.lt_min.mpr ⟨by omega, by unfold natLimit; omega⟩
              · have h1 : na % k < k := Nat.mod_lt na (by omega)
                have h2 : na % k ≤ na := Nat.mod_le na k
                change na % k < min (min k 256) natLimit
                exact Nat.lt_min.mpr ⟨Nat.lt_min.mpr ⟨h1, by omega⟩, by unfold natLimit; omega⟩
            · simp only [hU8, Bool.false_eq_true, ↓reduceIte] at h0
              by_cases hk256 : (k == 256) = true
              · simp only [hk256, ↓reduceIte] at h0
                have hkEq : k = 256 := beq_iff_eq.mp hk256
                subst hkEq
                obtain ⟨_, s3, hm3, hcoEnd⟩ := tBind_ok_inv h0
                rw [hfM] at hm3; cases hm3
                have hle23 : DemandLe st2.demand { st2.demand with
                    needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                    needCheckU24 := true, needSubBorrow56 := true } := by
                  constructor <;> first | exact id | (intro _; rfl)
                have hdem3 : DemandLe { st2.demand with
                    needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                    needCheckU24 := true, needSubBorrow56 := true } lp.demand :=
                  (coerceE_spec hcoEnd).1.demand.trans hdem
                obtain ⟨da, ha', ext1a, eva'⟩ := hCoA_eval (hle23.trans hdem3)
                have hneedDM : lp.demand.needDivMod56 = true := hdem3.needDivMod56 rfl
                have hne : lp.tier ≠ .none := lp_tier_ne_none_of_usesRangeCheck fw.lowered (by simp [hneedDM])
                have evFn : EvalFnN world 2 (qualifyName "divmod_256_56") [.field (na : F)] ha'
                    (.tuple [.field ((na / 256 : Nat) : F), .field ((na % 256 : Nat) : F)]) ha' := by
                  rw [qualifyName_divmod_256_56]
                  exact evalFnN_divmod_256_56_mk fw.hints (fw.byteCheck hne) (fw.providesDivMod256_56 hneedDM) hnaLim ha'
                have evProj : EvalExprN world (max da 3) [] locals
                    (qualifyExprF F (.project (callE "divmod_256_56" [xa]) (if isMod then 1 else 0)))
                    h (.field (resN : F)) ha' := by
                  simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
                    List.map_cons, List.map_nil]
                  have hcall := mkF_call (d := max da 3) evFn (.cons (eva'.mono (Nat.le_max_left _ _)) .nil) (by omega)
                  cases isMod
                  · simpa [resN, qualifyExprF] using EvalExprN.project (index := 0) hcall (by simp [projectValue])
                  · simpa [resN, qualifyExprF] using EvalExprN.project (index := 1) hcall (by simp [projectValue])
                refine hFinishCoerce (ext01.trans ext1a) hcoEnd ?_ evProj
                cases isMod
                · dsimp only [resN]; exact Nat.lt_min.mpr ⟨hresLim, hresLim⟩
                · have h1 : na % 256 < 256 := Nat.mod_lt na (by omega)
                  change na % 256 < min 256 natLimit
                  exact Nat.lt_min.mpr ⟨h1, by unfold natLimit; omega⟩
              · simp only [hk256, Bool.false_eq_true, ↓reduceIte] at h0
                by_cases hk255 : k ≤ 255
                · simp only [hk255, ↓reduceIte] at h0
                  obtain ⟨_, s3, hm3, hcoEnd⟩ := tBind_ok_inv h0
                  rw [hfM] at hm3; cases hm3
                  have hle23 : DemandLe st2.demand { st2.demand with
                      needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                      needCheckU24 := true, needSubBorrow56 := true } := by
                    constructor <;> first | exact id | (intro _; rfl)
                  have hdem3 : DemandLe { st2.demand with
                      needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                      needCheckU24 := true, needSubBorrow56 := true } lp.demand :=
                    (coerceE_spec hcoEnd).1.demand.trans hdem
                  obtain ⟨da, ha', ext1a, eva'⟩ := hCoA_eval (hle23.trans hdem3)
                  have hneedDM : lp.demand.needDivMod56 = true := hdem3.needDivMod56 rfl
                  have hneedU56 : lp.demand.needCheckU56 = true := hdem3.needCheckU56 rfl
                  have hne : lp.tier ≠ .none := lp_tier_ne_none_of_usesRangeCheck fw.lowered (by simp [hneedDM])
                  have evFn : EvalFnN world 3 (qualifyName "divmod_small_56") [.field (na : F), .field (k : F)] ha'
                      (.tuple [.field ((na / k : Nat) : F), .field ((na % k : Nat) : F)]) ha' := by
                    rw [qualifyName_divmod_small_56]
                    exact evalFnN_divmod_small_56_mk fw.hints (fw.byteCheck hne)
                      (fw.providesCheckU56 (by simp [hneedU56])) (fw.providesDivModSmall56 hneedDM)
                      hnaLim (by omega) hk255 ha'
                  have evProj : EvalExprN world (max da 4) [] locals
                      (qualifyExprF F (.project (callE "divmod_small_56" [xa, litE k]) (if isMod then 1 else 0)))
                      h (.field (resN : F)) ha' := by
                    simp only [callE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
                      List.map_cons, List.map_nil]
                    have hp := mkF_proj2_call (d := max da 4) (idx := if isMod then 1 else 0)
                      (eva'.mono (Nat.le_max_left _ _)) .literal evFn (by omega)
                      (by cases isMod <;> simp)
                    cases isMod <;> simpa [resN, qualifyExprF] using hp
                  refine hFinishCoerce (ext01.trans ext1a) hcoEnd ?_ evProj
                  cases isMod
                  · dsimp only [resN]; exact Nat.lt_min.mpr ⟨hresLim, hresLim⟩
                  · have h1 : na % k < k := Nat.mod_lt na (by omega)
                    change na % k < min k natLimit
                    exact Nat.lt_min.mpr ⟨h1, by unfold natLimit; omega⟩
                · simp only [hk255, ↓reduceIte] at h0
                  obtain ⟨_, s3, hm3, hcoEnd⟩ := tBind_ok_inv h0
                  rw [hfM] at hm3; cases hm3
                  have hle23 : DemandLe st2.demand { st2.demand with
                      needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                      needCheckU24 := true, needSubBorrow56 := true } := by
                    constructor <;> first | exact id | (intro _; rfl)
                  have hdem3 : DemandLe { st2.demand with
                      needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                      needCheckU24 := true, needSubBorrow56 := true } lp.demand :=
                    (coerceE_spec hcoEnd).1.demand.trans hdem
                  obtain ⟨da, ha', ext1a, eva'⟩ := hCoA_eval (hle23.trans hdem3)
                  have hneedDM : lp.demand.needDivMod56 = true := hdem3.needDivMod56 rfl
                  have hneedM : lp.demand.needMul56 = true := hdem3.needMul56 rfl
                  have hneedU56 : lp.demand.needCheckU56 = true := hdem3.needCheckU56 rfl
                  have hneedU24 : lp.demand.needCheckU24 = true := hdem3.needCheckU24 rfl
                  have hneedSB : lp.demand.needSubBorrow56 = true := hdem3.needSubBorrow56 rfl
                  have hne : lp.tier ≠ .none := lp_tier_ne_none_of_usesRangeCheck fw.lowered (by simp [hneedDM])
                  have evFn : EvalFnN world 4 (qualifyName "divmod_56") [.field (na : F), .field (k : F)] ha'
                      (.tuple [.field ((na / k : Nat) : F), .field ((na % k : Nat) : F)]) ha' := by
                    rw [qualifyName_divmod_56]
                    exact evalFnN_divmod_56_mk fw.hints (fw.byteCheck hne)
                      (fw.providesSplit32_24 hneedM) (fw.providesCheckU24 (by simp [hneedU24]))
                      (fw.providesCheckU56 (by simp [hneedU56])) (fw.providesSubBorrow56 hneedSB)
                      (fw.providesMul56 hneedM) (fw.providesDivMod56 hneedDM)
                      hnaLim (by omega) hkRange.2 ha'
                  have evProj : EvalExprN world (max da 5) [] locals
                      (qualifyExprF F (.project (callE "divmod_56" [xa, litE k]) (if isMod then 1 else 0)))
                      h (.field (resN : F)) ha' := by
                    simp only [callE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
                      List.map_cons, List.map_nil]
                    have hp := mkF_proj2_call (d := max da 5) (idx := if isMod then 1 else 0)
                      (eva'.mono (Nat.le_max_left _ _)) .literal evFn (by omega)
                      (by cases isMod <;> simp)
                    cases isMod <;> simpa [resN, qualifyExprF] using hp
                  refine hFinishCoerce (ext01.trans ext1a) hcoEnd ?_ evProj
                  exact Nat.lt_min.mpr ⟨hresLim, hresLim⟩
        · simp only [hkRange, Bool.false_eq_true, ↓reduceIte] at h0
          obtain ⟨⟨eb, rb⟩, s3, hrawB, h0⟩ := tBind_ok_inv h0
          obtain ⟨xb, s4, hcoB, h0⟩ := tBind_ok_inv h0
          obtain ⟨_, sMid, hm, h0⟩ := tBind_ok_inv h0
          rw [hfM] at hm; cases hm
          obtain ⟨tx, s5, htx, h0⟩ := tBind_ok_inv h0
          rw [hfF] at htx; cases htx
          obtain ⟨ty, s6, hty, hcoEnd⟩ := tBind_ok_inv h0
          rw [hfF] at hty; cases hty
          exact hDynRun "divmod_56" natLimit _ hrawB hcoB rfl (Or.inr (Or.inr rfl))
            (Nat.lt_min.mpr ⟨hresLim, hresLim⟩) hcoEnd
      | str s =>
        subst hbCase; simp [Arg.eval] at heB
    | var x =>
      subst hbCase
      simp only at h0
      obtain ⟨⟨eb, rb⟩, s3, hrawB, h0⟩ := tBind_ok_inv h0
      obtain ⟨xb, s4, hcoB, h0⟩ := tBind_ok_inv h0
      obtain ⟨_, sMid, hm, h0⟩ := tBind_ok_inv h0
      rw [hfM] at hm; cases hm
      obtain ⟨tx, s5, htx, h0⟩ := tBind_ok_inv h0
      rw [hfF] at htx; cases htx
      obtain ⟨ty, s6, hty, hcoEnd⟩ := tBind_ok_inv h0
      rw [hfF] at hty; cases hty
      let dmName :=
        if ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then "divmod_u8"
        else if rb.isFieldNat && rb.fieldBound ≤ 256 then "divmod_small_56"
        else "divmod_56"
      let outBound := if ra.isFieldNat && ra.fieldBound ≤ 256 then 256 else natLimit
      have hdmCase : (dmName = "divmod_u8" ∧ ra.isFieldNat = true ∧ rb.isFieldNat = true ∧
                        ra.fieldBound ≤ 256 ∧ rb.fieldBound ≤ 256) ∨
                     (dmName = "divmod_small_56" ∧ rb.isFieldNat = true ∧ rb.fieldBound ≤ 256) ∨
                     dmName = "divmod_56" := by
        dsimp only [dmName]
        by_cases h1 : (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256)) = true
        · simp only [h1, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          exact Or.inl ⟨trivial, h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (rb.isFieldNat && decide (rb.fieldBound ≤ 256)) = true
          · simp only [h2, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
            exact Or.inr (Or.inl ⟨trivial, h2.1, h2.2⟩)
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            exact Or.inr (Or.inr trivial)
      have houtB : resN < min outBound natLimit := by
        dsimp only [outBound]
        by_cases ha8 : (ra.isFieldNat && decide (ra.fieldBound ≤ 256)) = true
        · simp only [ha8, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ha8
          have hnaB : na < 256 := lt_of_lt_of_le (TVR_fieldBound_fwd ha8.1 htvrA0).1 ha8.2
          have hresLe : resN ≤ na := by
            dsimp only [resN]; cases isMod
            · exact Nat.div_le_self na nb
            · exact Nat.mod_le na nb
          unfold natLimit; omega
        · simp only [ha8, Bool.false_eq_true, ↓reduceIte]
          exact Nat.lt_min.mpr ⟨hresLim, hresLim⟩
      exact hDynRun dmName outBound _ hrawB hcoB rfl hdmCase houtB hcoEnd
    | erased =>
      subst hbCase; simp [Arg.eval] at heB
  refine hgo _ _ ?_ ?_ hdm
  · intro _; rfl
  · intro _ _; rfl

private theorem tLift_throw_false_fwd {α : Type} {msg : String} {st st' : TState} {a : α}
    (fL : ∀ {β : Type}, Except String β → TLowerM β)
    (hfL : ∀ {β} (r : Except String β) s, fL r s = match r with | .ok x => .ok (x, s) | .error e => .error e)
    (h : fL (throw msg) st = .ok (a, st')) : False := by
  simp [hfL] at h

private theorem prim_eval2_inv {P : Program} {ρ : Env} {op : Prim} {a b : Arg} {v : Fir.Val}
    (hev : evalRhs P ρ (.prim op [a, b]) = .ok v) :
    ∃ va vb, a.eval ρ = some va ∧ b.eval ρ = some vb ∧ primResult P op [va, vb] = .ok v := by
  simp only [evalRhs, evalArgs] at hev
  cases ha : a.eval ρ with
  | none => simp [ha] at hev
  | some va =>
    cases hb : b.eval ρ with
    | none => simp [ha, hb] at hev
    | some vb =>
      simp only [ha, hb] at hev
      exact ⟨va, vb, rfl, rfl, hev⟩

private theorem prim_natOp2_inv {P : Program} {op : Prim} {va vb v : Fir.Val}
    (hna : op.isArr = false) (hpr : primResult P op [va, vb] = .ok v) :
    ∃ na nb, va = .lit (.nat na) ∧ vb = .lit (.nat nb) ∧
      match op.sem [na, nb] with
      | some (.nat n) => v = .lit (.nat n)
      | some (.bool b) => Fir.boolVal P b = some v
      | none => False := by
  obtain ⟨ns, hns, hsem⟩ := Fir.Proof.Shape.primResult_ok_inv hna hpr
  cases va with
  | lit la =>
    cases la with
    | nat na =>
      cases vb with
      | lit lb =>
        cases lb with
        | nat nb =>
          simp only [natArgs, Option.map_some, Option.some.injEq] at hns
          subst hns
          refine ⟨na, nb, rfl, rfl, ?_⟩
          rcases hsem with ⟨n, hs, rfl⟩ | ⟨b, hs⟩
          · rw [hs]
          · rw [hs]
            simp only [primResult, natArgs, Option.map_some, hs] at hpr
            exact Fir.Proof.Shape.ofOption_ok hpr
        | str _ => simp [natArgs] at hns
      | ctor _ _ | erased => simp [natArgs] at hns
    | str _ => simp [natArgs] at hns
  | ctor _ _ | erased => simp [natArgs] at hns

private theorem smallLitNat?_eval_inv {ρ : Env} {maxK k n : Nat} {a : Arg}
    (hs : smallLitNat? maxK a = some k) (hev : a.eval ρ = some (.lit (.nat n))) :
    n = k ∧ k ≤ maxK := by
  cases a with
  | lit l =>
    cases l with
    | nat m =>
      simp only [smallLitNat?] at hs
      split at hs
      · simp only [Option.some.injEq] at hs; subst hs
        simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at hev
        exact ⟨hev.symm, by assumption⟩
      · cases hs
    | str _ => simp [smallLitNat?] at hs
  | var _ | erased => simp [smallLitNat?] at hs

private theorem natShr_sem_eq_shiftRight (na nb : Nat) :
    (if na.log2 < nb then 0 else na / 2 ^ nb) = Nat.shiftRight na nb := by
  change (if na.log2 < nb then 0 else na / 2 ^ nb) = na >>> nb
  rw [Nat.shiftRight_eq_div_pow]
  split
  · rename_i hlt
    symm
    apply Nat.div_eq_of_lt
    by_cases h0 : na = 0
    · subst h0; exact Nat.two_pow_pos nb
    · exact (Nat.log2_lt h0).mp hlt
  · rfl

private theorem eval_tPrimE_bitwise_aux {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {target : Rep} {v : Fir.Val} {e : Lower.Expr} {st st' : TState}
    (hvm : TVarMapNatCore vm)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (htarg : isNatCoreRep target = true)
    (hdem : DemandLe st'.demand lp.demand)
    (htok : FwdTargetOk P cert (scanFeatures P) target v)
    (u8Op u64Op : String) (natOp : Nat → Nat → Nat) (a b : Arg) (na nb : Nat)
    (fM : (Demand → Demand) → TLowerM Unit)
    (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand }))
    (hlt8 : ∀ x y, x < 256 → y < 256 → natOp x y < 256)
    (hlt56 : ∀ x y, x < natLimit → y < natLimit → natOp x y < natLimit)
    (hu8Spec : ∀ (_hu : U8U64FwdContracts world) (x y : Nat) (h0 : Heap F), x < 256 → y < 256 →
      ∃ d1, d1 ≤ 2 ∧ EvalFnN world d1 u8Op [.field (x : F), .field (y : F)] h0 (.field ((natOp x y : Nat) : F)) h0)
    (hu64Spec : ∀ (_hu : U8U64FwdContracts world) (x y : Nat) (wa wb : SourceValue F) (h0 : Heap F), isU64Val x wa → isU64Val y wb →
      EvalFnN world 3 u64Op [wa, wb] h0 (u64WordOfNat F (natOp x y)) h0)
    (hq8 : qualifyName u8Op = u8Op)
    (hq64 : qualifyName u64Op = u64Op)
    (hcovA : ArgCovered vm locals a) (hcovB : ArgCovered vm locals b)
    (heA : a.eval ρ = some (.lit (.nat na))) (heB : b.eval ρ = some (.lit (.nat nb)))
    (hvEq : v = .lit (.nat (natOp na nb)))
    (h0 :
      (let cx : TCx := { P, cert, feat := scanFeatures P, sched }
       do
        let (ea, ra) ← tArgRaw cx vm a
        let (eb, rb) ← tArgRaw cx vm b
        let xa ← coerceE cx ra (.nat natLimit) ea
        let xb ← coerceE cx rb (.nat natLimit) eb
        fM fun d => { d with needU64Bitwise := true }
        if ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then
          let res := callE "UInt8::to_field" [callE u8Op [xa, xb]]
          coerceE cx (.nat 256) target res
        else
          let res := callE "UInt64::to_field" [callE u64Op [wordE xa, wordE xb]]
          coerceE cx (.nat natLimit) target res) st = .ok (e, st')) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target v w := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  subst hvEq
  obtain ⟨⟨ea, ra⟩, s1, hrawA, h0⟩ := tBind_ok_inv h0
  obtain ⟨⟨eb, rb⟩, s2, hrawB, h0⟩ := tBind_ok_inv h0
  obtain ⟨xa, s3, hcoA, h0⟩ := tBind_ok_inv h0
  obtain ⟨xb, s4, hcoB, h0⟩ := tBind_ok_inv h0
  obtain ⟨_, s5, hm5, h0⟩ := tBind_ok_inv h0
  rw [hfM] at hm5; cases hm5
  have hle45 : DemandLe s4.demand { s4.demand with needU64Bitwise := true } := by
    constructor <;> first | exact id | (intro _; rfl)
  have hdem5 : DemandLe { s4.demand with needU64Bitwise := true } lp.demand := by
    split at h0
    · exact (coerceE_spec h0).1.demand.trans hdem
    · exact (coerceE_spec h0).1.demand.trans hdem
  have hdem4 : DemandLe s4.demand lp.demand := hle45.trans hdem5
  have hdem3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdem4
  have hneed64 : lp.demand.needU64Bitwise = true := hdem5.needU64Bitwise rfl
  have htier64 : lp.tier = .u64 := lp_tier_eq_u64_of_needU64Bitwise fw.lowered hneed64
  have hu : U8U64FwdContracts world := fw.u8u64 htier64
  obtain ⟨hraCore, _, wa0, h1, ext01, evA0, htvrA0⟩ := eval_tArgRaw_complete (world := world) hvm henv hcovA hrawA heA
  have hnaLim : na < natLimit := by cases TVR_valWithinLimit hdatas hraCore htvrA0 with | nat hn => exact hn
  obtain ⟨da, wa', ha', _, ext1a, eva', htvra'⟩ :=
    eval_coerceE_complete fw hwfCert hdatas hcoA hdem3 hraCore rfl (.nat hnaLim) FwdTargetOk.natLimit evA0 htvrA0
  obtain ⟨na', _, _, hEqA, rfl⟩ := TVR_nat_inv htvra'
  cases hEqA
  obtain ⟨hrbCore, _, wb0, hb1, extab, evB0, htvrB0⟩ :=
    eval_tArgRaw_complete (world := world) hvm (henv.extend (ext01.trans ext1a)) hcovB hrawB heB
  have hnbLim : nb < natLimit := by cases TVR_valWithinLimit hdatas hrbCore htvrB0 with | nat hn => exact hn
  obtain ⟨db, wb', hb', _, extb', evb', htvrb'⟩ :=
    eval_coerceE_complete fw hwfCert hdatas hcoB hdem4 hrbCore rfl (.nat hnbLim) FwdTargetOk.natLimit evB0 htvrB0
  obtain ⟨nb', _, _, hEqB, rfl⟩ := TVR_nat_inv htvrb'
  cases hEqB
  have hres56 : natOp na nb < natLimit := hlt56 na nb hnaLim hnbLim
  by_cases h8 : (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256)) = true
  · simp only [h8, ↓reduceIte] at h0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h8
    have hna8 : na < 256 := lt_of_lt_of_le (TVR_fieldBound_fwd h8.1.1.1 htvrA0).1 h8.1.2
    have hnb8 : nb < 256 := lt_of_lt_of_le (TVR_fieldBound_fwd h8.1.1.2 htvrB0).1 h8.2
    have hres8 : natOp na nb < 256 := hlt8 na nb hna8 hnb8
    obtain ⟨du8, hdu8, evU8⟩ := hu8Spec hu na nb hb' hna8 hnb8
    have evRes : EvalExprN world (max (max da db) 4) [] locals
        (qualifyExprF F (callE "UInt8::to_field" [callE u8Op [xa, xb]])) h
        (.field ((natOp na nb : Nat) : F)) hb' := by
      simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
        List.map_cons, List.map_nil, qualifyName_u8_to_field, hq8]
      refine mkF_call (hu.u8_to_field_mk (natOp na nb) hb') (.cons ?_ .nil) (by omega)
      exact mkF_call evU8 (.cons (eva'.mono (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
        (.cons (evb'.mono (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) .nil)) (by omega)
    obtain ⟨dF, wF, hF, _, extF, evF, htvrF⟩ :=
      eval_coerceE_complete fw hwfCert hdatas h0 hdem rfl htarg (.nat hres56) htok evRes
        (.nat (Nat.lt_min.mpr ⟨hres8, hres56⟩))
    exact ⟨dF, wF, hF, ((ext01.trans ext1a).trans (extab.trans extb')).trans extF, evF, htvrF⟩
  · simp only [h8, Bool.false_eq_true, ↓reduceIte] at h0
    have evWa : EvalExprN world (max (max da db) 5) [] locals
        (qualifyExprF F (wordE xa)) h (u64WordOfNat F na) ha' := by
      simp only [wordE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
        List.map_cons, List.map_nil, qualifyName_u64_from_field]
      exact mkF_call (hu.u64_from_field_mk na ha' hnaLim)
        (.cons (eva'.mono (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) .nil) (by omega)
    have evWb : EvalExprN world (max (max da db) 5) [] locals
        (qualifyExprF F (wordE xb)) ha' (u64WordOfNat F nb) hb' := by
      simp only [wordE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
        List.map_cons, List.map_nil, qualifyName_u64_from_field]
      exact mkF_call (hu.u64_from_field_mk nb hb' hnbLim)
        (.cons (evb'.mono (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) .nil) (by omega)
    have hisA : isU64Val na (u64WordOfNat F na) :=
      isU64Val_u64WordOfNat (lt_trans hnaLim (by unfold natLimit U64.base; omega))
    have hisB : isU64Val nb (u64WordOfNat F nb) :=
      isU64Val_u64WordOfNat (lt_trans hnbLim (by unfold natLimit U64.base; omega))
    have hisRes : isU64Val (natOp na nb) (u64WordOfNat F (natOp na nb)) :=
      isU64Val_u64WordOfNat (lt_trans hres56 (by unfold natLimit U64.base; omega))
    have evRes : EvalExprN world (max (max da db) 5) [] locals
        (qualifyExprF F (callE "UInt64::to_field" [callE u64Op [wordE xa, wordE xb]])) h
        (.field ((natOp na nb : Nat) : F)) hb' := by
      have hqual : qualifyExprF F (callE "UInt64::to_field" [callE u64Op [wordE xa, wordE xb]]) =
          .call "UInt64::to_field" (some []) [.call u64Op (some []) [qualifyExprF F (wordE xa), qualifyExprF F (wordE xb)]] := by
        simp [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_u64_to_field, hq64]
      rw [hqual]
      refine mkF_call (hu.u64_to_field_mk (natOp na nb) _ hb' hisRes hres56) (.cons ?_ .nil) (by omega)
      exact mkF_call (hu64Spec hu na nb _ _ hb' hisA hisB) (.cons evWa (.cons evWb .nil)) (by omega)
    obtain ⟨dF, wF, hF, _, extF, evF, htvrF⟩ :=
      eval_coerceE_complete fw hwfCert hdatas h0 hdem rfl htarg (.nat hres56) htok evRes
        (.nat (Nat.lt_min.mpr ⟨hres56, hres56⟩))
    exact ⟨dF, wF, hF, ((ext01.trans ext1a).trans (extab.trans extb')).trans extF, evF, htvrF⟩

private theorem eval_tPrimE_pred {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F)
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {as : List Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (hvm : TVarMapNatCore vm)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hcov : ArgsCovered vm locals as)
    (htarg : isNatCoreRep target = true)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm .natPred as target st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (heval : evalRhs P ρ (.prim .natPred as) = .ok v)
    (htok : FwdTargetOk P cert (scanFeatures P) target v) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target v w := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  dsimp only [tPrimE] at hprim
  have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fF : TLowerM String),
      (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
      (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
      (do
        let [a] := as | fL (throw "natPred: arity mismatch")
        let (ea, ra) ← tArgRaw cx vm a
        let xf ← coerceE cx ra (.nat natLimit) ea
        let tmp ← fF
        let res := letE tmp xf (matchE (vE tmp) [(.literal 0, litE 0), (.wildcard, subE (vE tmp) (litE 1))])
        coerceE cx (.nat ra.fieldBound) target res) st = .ok (e, st') →
      ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        TVR P cert (scanFeatures P) h' target v w := by
    intro fL fF hfL hfF h0
    cases as with
    | nil => simp [hfL] at h0
    | cons a rest =>
      cases rest with
      | cons _ _ => simp [hfL] at h0
      | nil =>
        simp only [evalRhs, evalArgs] at heval
        cases ha : a.eval ρ with
        | none => simp [ha] at heval
        | some va =>
          simp only [ha] at heval
          obtain ⟨ns, hns, hsem⟩ := Fir.Proof.Shape.primResult_ok_inv (op := .natPred) rfl heval
          cases va with
          | lit la =>
            cases la with
            | nat na =>
              simp only [natArgs, Option.map_some, Option.some.injEq] at hns; subst hns
              have hvEq : v = .lit (.nat (na - 1)) := by
                rcases hsem with ⟨n, hs, rfl⟩ | ⟨b, hs⟩
                · simp only [Prim.sem, Src.PrimOp.eval2, Option.some.injEq, Src.PrimResult.nat.injEq] at hs; subst hs; rfl
                · simp [Prim.sem, Src.PrimOp.eval2] at hs
              subst hvEq
              obtain ⟨⟨ea, ra⟩, s1, hrawA, h0⟩ := tBind_ok_inv h0
              obtain ⟨xf, s2, hcoA, h0⟩ := tBind_ok_inv h0
              obtain ⟨tmp, s3, htmp, hcoEnd⟩ := tBind_ok_inv h0
              rw [hfF] at htmp; cases htmp
              have hdem2 : DemandLe s2.demand lp.demand := (coerceE_spec hcoEnd).1.demand.trans hdem
              obtain ⟨hraCore, _, wa0, h1, ext01, evA0, htvrA0⟩ :=
                eval_tArgRaw_complete (world := world) hvm henv (hcov a (by simp)) hrawA ha
              have hnaLim : na < natLimit := by cases TVR_valWithinLimit hdatas hraCore htvrA0 with | nat hn => exact hn
              have hnaCoreB : na < min ra.fieldBound natLimit := TVR_fieldBound_core_fwd hraCore htvrA0
              obtain ⟨da, wa', ha', _, ext1a, eva', htvra'⟩ :=
                eval_coerceE_complete fw hwfCert hdatas hcoA hdem2 hraCore rfl (.nat hnaLim) FwdTargetOk.natLimit evA0 htvrA0
              obtain ⟨na', _, _, hEq, rfl⟩ := TVR_nat_inv htvra'
              cases hEq
              have evBody : EvalExprN world da [] locals
                  (qualifyExprF F (letE (localName s2.nextLocal) xf
                    (matchE (vE (localName s2.nextLocal))
                      [(.literal 0, litE 0), (.wildcard, subE (vE (localName s2.nextLocal)) (litE 1))])))
                  h (.field ((na - 1 : Nat) : F)) ha' := by
                simp only [letE, matchE, vE, litE, subE, qualifyExprF, qualifyExpr, qualifyPat,
                  Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map_cons, List.map_nil,
                  Nat.cast_zero, Nat.cast_one]
                refine mkF_let_bind eva' ?_
                by_cases hna0 : na = 0
                · subst hna0
                  simpa using mkF_match_lit_hit (.var (by simp)) .literal
                · have hpos : 0 < na := Nat.pos_of_ne_zero hna0
                  have hneF : (na : F) ≠ (0 : F) := fc.ne_zero_of_pos56 hpos hnaLim
                  have hsub : (na : F) - (1 : F) = ((na - 1 : Nat) : F) := by
                    have hadd : (na - 1) + 1 = na := Nat.sub_add_cancel hpos
                    have hc := congrArg (Nat.cast : Nat → F) hadd
                    simp only [Nat.cast_add, Nat.cast_one] at hc
                    exact (eq_sub_of_add_eq hc).symm
                  refine mkF_match_lit_miss hneF (.var (by simp)) ?_
                  rw [← hsub]
                  exact mkF_sub (.var (by simp)) .literal
              obtain ⟨dF, wF, hF, _, extF, evF, htvrF⟩ :=
                eval_coerceE_complete fw hwfCert hdatas hcoEnd hdem rfl htarg (.nat (by omega)) htok evBody
                  (.nat (by omega))
              exact ⟨dF, wF, hF, (ext01.trans ext1a).trans extF, evF, htvrF⟩
            | str _ => simp [natArgs] at hns
          | ctor _ _ | erased => simp [natArgs] at hns
  exact hgo _ _ (fun r _ => by cases r <;> rfl) (fun _ => rfl) hprim

private theorem eval_tPrimE_add {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F)
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {as : List Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (hvm : TVarMapNatCore vm)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hcov : ArgsCovered vm locals as)
    (htarg : isNatCoreRep target = true)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm .natAdd as target st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (heval : evalRhs P ρ (.prim .natAdd as) = .ok v)
    (hlim : ValWithinLimit v)
    (htok : FwdTargetOk P cert (scanFeatures P) target v) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target v w := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  dsimp only [tPrimE] at hprim
  have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fF : TLowerM String)
      (fM : (Demand → Demand) → TLowerM Unit),
      (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
      (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (do
        let [a, b] := as | fL (throw "natAdd: arity mismatch")
        let (ea, ra) ← tArgRaw cx vm a
        let (eb, rb) ← tArgRaw cx vm b
        let xa ← coerceE cx ra (.nat natLimit) ea
        let xb ← coerceE cx rb (.nat natLimit) eb
        if ra.isFieldNat && rb.isFieldNat && ra.fieldBound + rb.fieldBound ≤ natLimit then
          coerceE cx (.nat (ra.fieldBound + rb.fieldBound)) target (addE xa xb)
        else if isLitNat 0 a || isLitNat 0 b then
          coerceE cx (.nat natLimit) target (addE xa xb)
        else if isLitNat 1 a || isLitNat 1 b then
          let tmp ← fF
          let res := letE tmp (addE xa xb)
            (seqE (.binary .div (litE 1) (subE (vE tmp) (litE natLimit))) (vE tmp))
          coerceE cx (.nat natLimit) target res
        else
          fM fun d => { d with needCheckU56 := true }
          let tmp ← fF
          let res := letE tmp (addE xa xb) (seqE (callE "check_u56" [vE tmp]) (vE tmp))
          coerceE cx (.nat natLimit) target res) st = .ok (e, st') →
      ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        TVR P cert (scanFeatures P) h' target v w := by
    intro fL fF fM hfL hfF hfM h0
    cases as with
    | nil => simp [hfL] at h0
    | cons a rest =>
      cases rest with
      | nil => simp [hfL] at h0
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp [hfL] at h0
        | nil =>
          obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
          obtain ⟨na, nb, rfl, rfl, hok⟩ := prim_natOp2_inv rfl hpr
          simp only [Prim.sem] at hok; subst hok
          have hsumLim : na + nb < natLimit := by cases hlim with | nat hn => exact hn
          obtain ⟨⟨ea, ra⟩, s1, hrawA, h0⟩ := tBind_ok_inv h0
          obtain ⟨⟨eb, rb⟩, s2, hrawB, h0⟩ := tBind_ok_inv h0
          obtain ⟨xa, s3, hcoA, h0⟩ := tBind_ok_inv h0
          obtain ⟨xb, s4, hcoB, h0⟩ := tBind_ok_inv h0
          have hEvalPair : ∀ (hdem4 : DemandLe s4.demand lp.demand),
              ∃ da db hB, Heap.Extends h hB ∧
                EvalExprN world (max da db) [] locals (qualifyExprF F (addE xa xb)) h
                  (.field ((na + nb : Nat) : F)) hB ∧
                (ra.isFieldNat = true → na < ra.fieldBound) ∧
                (rb.isFieldNat = true → nb < rb.fieldBound) := by
            intro hdem4
            have hdem3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdem4
            obtain ⟨hraCore, _, wa0, h1, ext01, evA0, htvrA0⟩ :=
              eval_tArgRaw_complete (world := world) hvm henv (hcov a (by simp)) hrawA heA
            have hnaLim : na < natLimit := by cases TVR_valWithinLimit hdatas hraCore htvrA0 with | nat hn => exact hn
            obtain ⟨da, wa', ha', _, ext1a, eva', htvra'⟩ :=
              eval_coerceE_complete fw hwfCert hdatas hcoA hdem3 hraCore rfl (.nat hnaLim) FwdTargetOk.natLimit evA0 htvrA0
            obtain ⟨na', _, _, hEqA, rfl⟩ := TVR_nat_inv htvra'
            cases hEqA
            obtain ⟨hrbCore, _, wb0, hb1, extab, evB0, htvrB0⟩ :=
              eval_tArgRaw_complete (world := world) hvm (henv.extend (ext01.trans ext1a)) (hcov b (by simp)) hrawB heB
            have hnbLim : nb < natLimit := by cases TVR_valWithinLimit hdatas hrbCore htvrB0 with | nat hn => exact hn
            obtain ⟨db, wb', hb', _, extb', evb', htvrb'⟩ :=
              eval_coerceE_complete fw hwfCert hdatas hcoB hdem4 hrbCore rfl (.nat hnbLim) FwdTargetOk.natLimit evB0 htvrB0
            obtain ⟨nb', _, _, hEqB, rfl⟩ := TVR_nat_inv htvrb'
            cases hEqB
            refine ⟨da, db, hb', (ext01.trans ext1a).trans (extab.trans extb'), ?_,
              fun hf => (TVR_fieldBound_fwd hf htvrA0).1,
              fun hf => (TVR_fieldBound_fwd hf htvrB0).1⟩
            simp only [addE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Nat.cast_add]
            exact mkF_add (eva'.mono (Nat.le_max_left _ _)) (evb'.mono (Nat.le_max_right _ _))
          by_cases hfast : (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound + rb.fieldBound ≤ natLimit)) = true
          · simp only [hfast, ↓reduceIte] at h0
            obtain ⟨da, db, hB, extB, evAdd, hnaB, hnbB⟩ := hEvalPair ((coerceE_spec h0).1.demand.trans hdem)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
            have hltSum : na + nb < min (ra.fieldBound + rb.fieldBound) natLimit :=
              Nat.lt_min.mpr ⟨Nat.add_lt_add (hnaB hfast.1.1) (hnbB hfast.1.2), hsumLim⟩
            obtain ⟨dF, wF, hF, _, extF, evF, htvrF⟩ :=
              eval_coerceE_complete fw hwfCert hdatas h0 hdem rfl htarg (.nat hsumLim) htok evAdd (.nat hltSum)
            exact ⟨dF, wF, hF, extB.trans extF, evF, htvrF⟩
          · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at h0
            by_cases hlit0 : (isLitNat 0 a || isLitNat 0 b) = true
            · simp only [hlit0, ↓reduceIte] at h0
              obtain ⟨da, db, hB, extB, evAdd, _, _⟩ := hEvalPair ((coerceE_spec h0).1.demand.trans hdem)
              obtain ⟨dF, wF, hF, _, extF, evF, htvrF⟩ :=
                eval_coerceE_complete fw hwfCert hdatas h0 hdem rfl htarg (.nat hsumLim) htok evAdd
                  (.nat (Nat.lt_min.mpr ⟨hsumLim, hsumLim⟩))
              exact ⟨dF, wF, hF, extB.trans extF, evF, htvrF⟩
            · simp only [hlit0, Bool.false_eq_true, ↓reduceIte] at h0
              by_cases hlit1 : (isLitNat 1 a || isLitNat 1 b) = true
              · simp only [hlit1, ↓reduceIte] at h0
                obtain ⟨tmp, s5, htmp, hcoEnd⟩ := tBind_ok_inv h0
                rw [hfF] at htmp; cases htmp
                obtain ⟨da, db, hB, extB, evAdd, _, _⟩ := hEvalPair ((coerceE_spec hcoEnd).1.demand.trans hdem)
                have hneLimF : ((na + nb : Nat) : F) - (natLimit : F) ≠ 0 := by
                  intro hzero
                  have hEqF : ((na + nb : Nat) : F) = (natLimit : F) := sub_eq_zero.mp hzero
                  have hEqN := fc.natCast_inj
                    (lt_trans hsumLim (by unfold natLimit fieldBound64; omega))
                    (by unfold natLimit fieldBound64; omega) hEqF
                  omega
                have evBody : EvalExprN world (max da db) [] locals
                    (qualifyExprF F (letE (localName s4.nextLocal) (addE xa xb)
                      (seqE (.binary .div (litE 1) (subE (vE (localName s4.nextLocal)) (litE natLimit)))
                            (vE (localName s4.nextLocal)))))
                    h (.field ((na + nb : Nat) : F)) hB := by
                  have hqual : qualifyExprF F (letE (localName s4.nextLocal) (addE xa xb)
                      (seqE (.binary .div (litE 1) (subE (vE (localName s4.nextLocal)) (litE natLimit)))
                            (vE (localName s4.nextLocal)))) =
                      .letValue (.bind (localName s4.nextLocal)) (qualifyExprF F (addE xa xb))
                        (.letValue .wildcard
                          (.binary .div (.literal (1 : F))
                            (.binary .sub (.var (localName s4.nextLocal)) (.literal (natLimit : F))))
                          (.var (localName s4.nextLocal))) := by
                    simp [letE, seqE, subE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat,
                      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Nat.cast_one]
                  rw [hqual]
                  refine mkF_let_bind evAdd ?_
                  refine mkF_let_wild (v := .field ((1 : F) / (((na + nb : Nat) : F) - (natLimit : F)))) ?_ (.var (by simp))
                  exact .binary .literal
                    (mkF_sub (a := ((na + nb : Nat) : F)) (b := (natLimit : F)) (.var (by simp)) .literal)
                    (by simp only [evalBinOp, hneLimF, ↓reduceIte])
                obtain ⟨dF, wF, hF, _, extF, evF, htvrF⟩ :=
                  eval_coerceE_complete fw hwfCert hdatas hcoEnd hdem rfl htarg (.nat hsumLim) htok evBody
                    (.nat (Nat.lt_min.mpr ⟨hsumLim, hsumLim⟩))
                exact ⟨dF, wF, hF, extB.trans extF, evF, htvrF⟩
              · simp only [hlit1, Bool.false_eq_true, ↓reduceIte] at h0
                obtain ⟨_, s5, hm5, h0⟩ := tBind_ok_inv h0
                rw [hfM] at hm5; cases hm5
                obtain ⟨tmp, s6, htmp, hcoEnd⟩ := tBind_ok_inv h0
                rw [hfF] at htmp; cases htmp
                have hle45 : DemandLe s4.demand { s4.demand with needCheckU56 := true } := by
                  constructor <;> first | exact id | (intro _; rfl)
                have hdem5 : DemandLe { s4.demand with needCheckU56 := true } lp.demand :=
                  (coerceE_spec hcoEnd).1.demand.trans hdem
                obtain ⟨da, db, hB, extB, evAdd, _, _⟩ := hEvalPair (hle45.trans hdem5)
                have hneedU56 : lp.demand.needCheckU56 = true := hdem5.needCheckU56 rfl
                have hne : lp.tier ≠ .none := lp_tier_ne_none_of_usesRangeCheck fw.lowered (by simp [hneedU56])
                have evChk := evalFnN_check_u56_mk fw.hints (fw.byteCheck hne)
                  (fw.providesCheckU56 (by simp [hneedU56])) hsumLim hB
                have evBody : EvalExprN world (max (max da db) 3) [] locals
                    (qualifyExprF F (letE (localName s4.nextLocal) (addE xa xb)
                      (seqE (callE "check_u56" [vE (localName s4.nextLocal)]) (vE (localName s4.nextLocal)))))
                    h (.field ((na + nb : Nat) : F)) hB := by
                  have hqual : qualifyExprF F (letE (localName s4.nextLocal) (addE xa xb)
                      (seqE (callE "check_u56" [vE (localName s4.nextLocal)]) (vE (localName s4.nextLocal)))) =
                      .letValue (.bind (localName s4.nextLocal)) (qualifyExprF F (addE xa xb))
                        (.letValue .wildcard
                          (.call (qualified "check_u56") (some []) [.var (localName s4.nextLocal)])
                          (.var (localName s4.nextLocal))) := by
                    simp [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
                      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, qualifyName_check_u56]
                  rw [hqual]
                  refine mkF_let_bind (evAdd.mono (Nat.le_max_left _ _)) ?_
                  refine mkF_let_wild (mkF_call evChk (.cons (.var (by simp)) .nil) (by omega))
                    (.var (by simp))
                obtain ⟨dF, wF, hF, _, extF, evF, htvrF⟩ :=
                  eval_coerceE_complete fw hwfCert hdatas hcoEnd hdem rfl htarg (.nat hsumLim) htok evBody
                    (.nat (Nat.lt_min.mpr ⟨hsumLim, hsumLim⟩))
                exact ⟨dF, wF, hF, extB.trans extF, evF, htvrF⟩
  exact hgo _ _ _ (fun r _ => by cases r <;> rfl) (fun _ => rfl) (fun _ _ => rfl) hprim

private theorem eval_tPrimE_sub {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F)
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {as : List Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (hvm : TVarMapNatCore vm)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hcov : ArgsCovered vm locals as)
    (htarg : isNatCoreRep target = true)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm .natSub as target st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (heval : evalRhs P ρ (.prim .natSub as) = .ok v)
    (htok : FwdTargetOk P cert (scanFeatures P) target v) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target v w := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  dsimp only [tPrimE] at hprim
  have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fF : TLowerM String)
      (fM : (Demand → Demand) → TLowerM Unit),
      (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
      (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (do
        let [a, b] := as | fL (throw "natSub: arity mismatch")
        let (ea, ra) ← tArgRaw cx vm a
        let xa ← coerceE cx ra (.nat natLimit) ea
        match b with
        | .lit (.nat 0) => coerceE cx (.nat ra.fieldBound) target xa
        | .lit (.nat k) =>
          if k ≤ 4 then
            let tmp ← fF
            let res := letE tmp xa (matchE (vE tmp)
              (((List.range k).map fun i => (Aiur.Generic.Pattern.literal i, litE 0)) ++
                [(Aiur.Generic.Pattern.wildcard, subE (vE tmp) (litE k))]))
            coerceE cx (.nat ra.fieldBound) target res
          else
            let (eb, rb) ← tArgRaw cx vm b
            let xb ← coerceE cx rb (.nat natLimit) eb
            fM fun d => { d with needSubBorrow56 := true }
            let sbName := subBorrowFnName ra rb
            let res : Lower.Expr := .project (callE sbName [xa, xb]) 0
            coerceE cx (.nat ra.fieldBound) target res
        | _ =>
          let (eb, rb) ← tArgRaw cx vm b
          let xb ← coerceE cx rb (.nat natLimit) eb
          fM fun d => { d with needSubBorrow56 := true }
          let sbName := subBorrowFnName ra rb
          let res : Lower.Expr := .project (callE sbName [xa, xb]) 0
          coerceE cx (.nat ra.fieldBound) target res) st = .ok (e, st') →
      ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        TVR P cert (scanFeatures P) h' target v w := by
    intro fL fF fM hfL hfF hfM h0
    cases as with
    | nil => simp [hfL] at h0
    | cons a rest =>
      cases rest with
      | nil => simp [hfL] at h0
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp [hfL] at h0
        | nil =>
          obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
          obtain ⟨na, nb, rfl, rfl, hok⟩ := prim_natOp2_inv rfl hpr
          simp only [Prim.sem] at hok; subst hok
          obtain ⟨⟨ea, ra⟩, s1, hrawA, h0⟩ := tBind_ok_inv h0
          obtain ⟨xa, s2, hcoA, h0⟩ := tBind_ok_inv h0
          obtain ⟨hraCore, _, wa0, h1, ext01, evA0, htvrA0⟩ :=
            eval_tArgRaw_complete (world := world) hvm henv (hcov a (by simp)) hrawA heA
          have hnaLim : na < natLimit := by cases TVR_valWithinLimit hdatas hraCore htvrA0 with | nat hn => exact hn
          have hnaCoreB : na < min ra.fieldBound natLimit := TVR_fieldBound_core_fwd hraCore htvrA0
          have hsubLim : na - nb < natLimit := by omega
          have hsubB : na - nb < min ra.fieldBound natLimit := by omega
          have hGenSub :
              ∀ (hgen : (do
                let (eb, rb) ← tArgRaw cx vm b
                let xb ← coerceE cx rb (.nat natLimit) eb
                fM fun d => { d with needSubBorrow56 := true }
                let sbName := subBorrowFnName ra rb
                let res : Lower.Expr := .project (callE sbName [xa, xb]) 0
                coerceE cx (.nat ra.fieldBound) target res) s2 = .ok (e, st')),
              ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
                TVR P cert (scanFeatures P) h' target (.lit (.nat (na - nb))) w := by
            intro hgen
            obtain ⟨⟨eb, rb⟩, s3, hrawB, hgen⟩ := tBind_ok_inv hgen
            obtain ⟨xb, s4, hcoB, hgen⟩ := tBind_ok_inv hgen
            obtain ⟨_, s5, hm5, hcoEnd⟩ := tBind_ok_inv hgen
            rw [hfM] at hm5; cases hm5
            have hle45 : DemandLe s4.demand { s4.demand with needSubBorrow56 := true } := by
              constructor <;> first | exact id | (intro _; rfl)
            have hdem5 : DemandLe { s4.demand with needSubBorrow56 := true } lp.demand :=
              (coerceE_spec hcoEnd).1.demand.trans hdem
            have hdem4 : DemandLe s4.demand lp.demand := hle45.trans hdem5
            have hdem2 : DemandLe s2.demand lp.demand := ((tArgRaw_spec hrawB).1.trans (coerceE_spec hcoB).1).demand.trans hdem4
            obtain ⟨da, wa', ha', _, ext1a, eva', htvra'⟩ :=
              eval_coerceE_complete fw hwfCert hdatas hcoA hdem2 hraCore rfl (.nat hnaLim) FwdTargetOk.natLimit evA0 htvrA0
            obtain ⟨na', _, _, hEqA, rfl⟩ := TVR_nat_inv htvra'
            cases hEqA
            obtain ⟨hrbCore, _, wb0, hb1, extab, evB0, htvrB0⟩ :=
              eval_tArgRaw_complete (world := world) hvm (henv.extend (ext01.trans ext1a)) (hcov b (by simp)) hrawB heB
            have hnbLim : nb < natLimit := by cases TVR_valWithinLimit hdatas hrbCore htvrB0 with | nat hn => exact hn
            obtain ⟨db, wb', hb', _, extb', evb', htvrb'⟩ :=
              eval_coerceE_complete fw hwfCert hdatas hcoB hdem4 hrbCore rfl (.nat hnbLim) FwdTargetOk.natLimit evB0 htvrB0
            obtain ⟨nb', _, _, hEqB, rfl⟩ := TVR_nat_inv htvrb'
            cases hEqB
            have hsb : lp.demand.needSubBorrow56 = true := hdem5.needSubBorrow56 rfl
            have evSb := eval_subBorrowFnName_fwd fw hsb hnaLim hnbLim
              (fun hf => (TVR_fieldBound_fwd hf htvrA0).1)
              (fun hf => (TVR_fieldBound_fwd hf htvrB0).1) hb'
            have evProj : EvalExprN world (max (max da db) 3) [] locals
                (qualifyExprF F (.project (callE (subBorrowFnName ra rb) [xa, xb]) 0))
                h (.field ((na - nb : Nat) : F)) hb' := by
              simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
                List.map_cons, List.map_nil]
              simpa [qualifyExprF] using mkF_proj2_call
                (eva'.mono (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
                (evb'.mono (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
                evSb (by omega) (Or.inl rfl)
            obtain ⟨dF, wF, hF, _, extF, evF, htvrF⟩ :=
              eval_coerceE_complete fw hwfCert hdatas hcoEnd hdem rfl htarg (.nat hsubLim) htok evProj (.nat hsubB)
            exact ⟨dF, wF, hF, ((ext01.trans ext1a).trans (extab.trans extb')).trans extF, evF, htvrF⟩
          cases hbCase : b with
          | lit l =>
            cases l with
            | nat k =>
              subst hbCase
              simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at heB
              subst heB
              cases k with
              | zero =>
                simp only [Nat.sub_zero] at h0 htok hsubLim hsubB ⊢
                obtain ⟨da, wa', ha', _, ext1a, eva', htvra'⟩ :=
                  eval_coerceE_complete fw hwfCert hdatas hcoA ((coerceE_spec h0).1.demand.trans hdem)
                    hraCore rfl (.nat hnaLim) FwdTargetOk.natLimit evA0 htvrA0
                obtain ⟨na', _, _, hEqA, rfl⟩ := TVR_nat_inv htvra'
                cases hEqA
                obtain ⟨dF, wF, hF, _, extF, evF, htvrF⟩ :=
                  eval_coerceE_complete fw hwfCert hdatas h0 hdem rfl htarg (.nat hnaLim) htok eva' (.nat hnaCoreB)
                exact ⟨dF, wF, hF, (ext01.trans ext1a).trans extF, evF, htvrF⟩
              | succ k' =>
                simp only at h0
                by_cases hk4 : k' + 1 ≤ 4
                · simp only [hk4, ↓reduceIte] at h0
                  obtain ⟨tmp, s3, htmp, hcoEnd⟩ := tBind_ok_inv h0
                  rw [hfF] at htmp; cases htmp
                  obtain ⟨da, wa', ha', _, ext1a, eva', htvra'⟩ :=
                    eval_coerceE_complete fw hwfCert hdatas hcoA ((coerceE_spec hcoEnd).1.demand.trans hdem)
                      hraCore rfl (.nat hnaLim) FwdTargetOk.natLimit evA0 htvrA0
                  obtain ⟨na', _, _, hEqA, rfl⟩ := TVR_nat_inv htvra'
                  cases hEqA
                  have evBody : EvalExprN world da [] locals
                      (qualifyExprF F (letE (localName s2.nextLocal) xa (matchE (vE (localName s2.nextLocal))
                        (((List.range (k' + 1)).map fun i => (.literal i, litE 0)) ++
                          [(.wildcard, subE (vE (localName s2.nextLocal)) (litE (k' + 1)))]))))
                      h (.field ((na - (k' + 1) : Nat) : F)) ha' := by
                    have hqual : qualifyExprF F (letE (localName s2.nextLocal) xa (matchE (vE (localName s2.nextLocal))
                        (((List.range (k' + 1)).map fun i => (.literal i, litE 0)) ++
                          [(.wildcard, subE (vE (localName s2.nextLocal)) (litE (k' + 1)))]))) =
                        .letValue (.bind (localName s2.nextLocal)) (qualifyExprF F xa)
                          (qualifyExprF F (matchE (vE (localName s2.nextLocal))
                            (((List.range (k' + 1)).map fun i => (.literal i, litE 0)) ++
                              [(.wildcard, subE (vE (localName s2.nextLocal)) (litE (k' + 1)))]))) := by
                      simp [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
                    rw [hqual]
                    refine mkF_let_bind eva' ?_
                    exact eval_constSubMatch_var_fwd fc (by simp) hnaLim (by unfold natLimit; omega)
                  obtain ⟨dF, wF, hF, _, extF, evF, htvrF⟩ :=
                    eval_coerceE_complete fw hwfCert hdatas hcoEnd hdem rfl htarg (.nat hsubLim) htok evBody (.nat hsubB)
                  exact ⟨dF, wF, hF, (ext01.trans ext1a).trans extF, evF, htvrF⟩
                · simp only [hk4, ↓reduceIte] at h0
                  exact hGenSub h0
            | str _ => subst hbCase; simp [Arg.eval] at heB
          | var _ => subst hbCase; exact hGenSub h0
          | erased => subst hbCase; simp [Arg.eval] at heB
  exact hgo _ _ _ (fun r _ => by cases r <;> rfl) (fun _ => rfl) (fun _ _ => rfl) hprim

private theorem eval_tPrimE_mul {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {as : List Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (hvm : TVarMapNatCore vm)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hcov : ArgsCovered vm locals as)
    (htarg : isNatCoreRep target = true)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm .natMul as target st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (heval : evalRhs P ρ (.prim .natMul as) = .ok v)
    (hlim : ValWithinLimit v)
    (htok : FwdTargetOk P cert (scanFeatures P) target v) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target v w := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  dsimp only [tPrimE] at hprim
  have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fM : (Demand → Demand) → TLowerM Unit),
      (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (do
        let [a, b] := as | fL (throw "natMul: arity mismatch")
        let (ea, ra) ← tArgRaw cx vm a
        let (eb, rb) ← tArgRaw cx vm b
        let xa ← coerceE cx ra (.nat natLimit) ea
        let xb ← coerceE cx rb (.nat natLimit) eb
        if ra.isFieldNat && rb.isFieldNat && ra.fieldBound * rb.fieldBound ≤ natLimit then
          coerceE cx (.nat (ra.fieldBound * rb.fieldBound)) target (mulE xa xb)
        else
          fM fun d => { d with needMul56 := true, needCheckU56 := true, needCheckU24 := true }
          coerceE cx (.nat natLimit) target (callE "mul_56" [xa, xb])) st = .ok (e, st') →
      ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        TVR P cert (scanFeatures P) h' target v w := by
    intro fL fM hfL hfM h0
    cases as with
    | nil => simp [hfL] at h0
    | cons a rest =>
      cases rest with
      | nil => simp [hfL] at h0
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp [hfL] at h0
        | nil =>
          obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
          obtain ⟨na, nb, rfl, rfl, hok⟩ := prim_natOp2_inv rfl hpr
          simp only [Prim.sem] at hok; subst hok
          have hprodLim : na * nb < natLimit := by cases hlim with | nat hn => exact hn
          obtain ⟨⟨ea, ra⟩, s1, hrawA, h0⟩ := tBind_ok_inv h0
          obtain ⟨⟨eb, rb⟩, s2, hrawB, h0⟩ := tBind_ok_inv h0
          obtain ⟨xa, s3, hcoA, h0⟩ := tBind_ok_inv h0
          obtain ⟨xb, s4, hcoB, h0⟩ := tBind_ok_inv h0
          have hdem4 : DemandLe s4.demand lp.demand := by
            split at h0
            · exact (coerceE_spec h0).1.demand.trans hdem
            · obtain ⟨_, s5, hm5, hcoEnd⟩ := tBind_ok_inv h0
              rw [hfM] at hm5; cases hm5
              have hle45 : DemandLe s4.demand { s4.demand with needMul56 := true, needCheckU56 := true, needCheckU24 := true } := by
                constructor <;> first | exact id | (intro _; rfl)
              exact hle45.trans ((coerceE_spec hcoEnd).1.demand.trans hdem)
          have hdem3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdem4
          obtain ⟨hraCore, _, wa0, h1, ext01, evA0, htvrA0⟩ :=
            eval_tArgRaw_complete (world := world) hvm henv (hcov a (by simp)) hrawA heA
          have hnaLim : na < natLimit := by cases TVR_valWithinLimit hdatas hraCore htvrA0 with | nat hn => exact hn
          obtain ⟨da, wa', ha', _, ext1a, eva', htvra'⟩ :=
            eval_coerceE_complete fw hwfCert hdatas hcoA hdem3 hraCore rfl (.nat hnaLim) FwdTargetOk.natLimit evA0 htvrA0
          obtain ⟨na', _, _, hEqA, rfl⟩ := TVR_nat_inv htvra'
          cases hEqA
          obtain ⟨hrbCore, _, wb0, hb1, extab, evB0, htvrB0⟩ :=
            eval_tArgRaw_complete (world := world) hvm (henv.extend (ext01.trans ext1a)) (hcov b (by simp)) hrawB heB
          have hnbLim : nb < natLimit := by cases TVR_valWithinLimit hdatas hrbCore htvrB0 with | nat hn => exact hn
          obtain ⟨db, wb', hb', _, extb', evb', htvrb'⟩ :=
            eval_coerceE_complete fw hwfCert hdatas hcoB hdem4 hrbCore rfl (.nat hnbLim) FwdTargetOk.natLimit evB0 htvrB0
          obtain ⟨nb', _, _, hEqB, rfl⟩ := TVR_nat_inv htvrb'
          cases hEqB
          by_cases hfast : (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound * rb.fieldBound ≤ natLimit)) = true
          · simp only [hfast, ↓reduceIte] at h0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
            have hnaB := (TVR_fieldBound_fwd hfast.1.1 htvrA0).1
            have hnbB := (TVR_fieldBound_fwd hfast.1.2 htvrB0).1
            have hltProd : na * nb < min (ra.fieldBound * rb.fieldBound) natLimit := by
              refine Nat.lt_min.mpr ⟨?_, hprodLim⟩
              exact lt_of_le_of_lt (Nat.mul_le_mul_left na (Nat.le_of_lt hnbB))
                (Nat.mul_lt_mul_of_pos_right hnaB (by omega))
            have evMul : EvalExprN world (max da db) [] locals (qualifyExprF F (mulE xa xb))
                h (.field ((na * nb : Nat) : F)) hb' := by
              simp only [mulE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Nat.cast_mul]
              exact mkF_mul (eva'.mono (Nat.le_max_left _ _)) (evb'.mono (Nat.le_max_right _ _))
            obtain ⟨dF, wF, hF, _, extF, evF, htvrF⟩ :=
              eval_coerceE_complete fw hwfCert hdatas h0 hdem rfl htarg (.nat hprodLim) htok evMul (.nat hltProd)
            exact ⟨dF, wF, hF, ((ext01.trans ext1a).trans (extab.trans extb')).trans extF, evF, htvrF⟩
          · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at h0
            obtain ⟨_, s5, hm5, hcoEnd⟩ := tBind_ok_inv h0
            rw [hfM] at hm5; cases hm5
            have hdem5 : DemandLe { s4.demand with needMul56 := true, needCheckU56 := true, needCheckU24 := true } lp.demand :=
              (coerceE_spec hcoEnd).1.demand.trans hdem
            have hneedM : lp.demand.needMul56 = true := hdem5.needMul56 rfl
            have hneedU56 : lp.demand.needCheckU56 = true := hdem5.needCheckU56 rfl
            have hneedU24 : lp.demand.needCheckU24 = true := hdem5.needCheckU24 rfl
            have hne : lp.tier ≠ .none := lp_tier_ne_none_of_usesRangeCheck fw.lowered (by simp [hneedM])
            have evFn := evalFnN_mul_56_mk fw.hints (fw.byteCheck hne)
              (fw.providesSplit32_24 hneedM) (fw.providesCheckU24 (by simp [hneedU24]))
              (fw.providesCheckU56 (by simp [hneedU56])) (fw.providesMul56 hneedM)
              hnaLim hnbLim hprodLim hb'
            have evCall : EvalExprN world (max (max da db) 4) [] locals
                (qualifyExprF F (callE "mul_56" [xa, xb])) h (.field ((na * nb : Nat) : F)) hb' := by
              simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
                List.map_cons, List.map_nil, qualifyName_mul_56]
              exact mkF_call evFn (.cons (eva'.mono (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
                (.cons (evb'.mono (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) .nil)) (by omega)
            obtain ⟨dF, wF, hF, _, extF, evF, htvrF⟩ :=
              eval_coerceE_complete fw hwfCert hdatas hcoEnd hdem rfl htarg (.nat hprodLim) htok evCall
                (.nat (Nat.lt_min.mpr ⟨hprodLim, hprodLim⟩))
            exact ⟨dF, wF, hF, ((ext01.trans ext1a).trans (extab.trans extb')).trans extF, evF, htvrF⟩
  exact hgo _ _ (fun r _ => by cases r <;> rfl) (fun _ _ => rfl) hprim

private theorem eval_tPrimE_pow {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F)
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {as : List Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (hvm : TVarMapNatCore vm)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hcov : ArgsCovered vm locals as)
    (htarg : isNatCoreRep target = true)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm .natPow as target st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (heval : evalRhs P ρ (.prim .natPow as) = .ok v)
    (hlim : ValWithinLimit v)
    (htok : FwdTargetOk P cert (scanFeatures P) target v) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target v w := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  dsimp only [tPrimE] at hprim
  have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fM : (Demand → Demand) → TLowerM Unit),
      (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (do
        let [a, b] := as | fL (throw "natPow: arity mismatch")
        let xa ← tArgE cx vm a (.nat natLimit)
        let xb ← tArgE cx vm b (.nat natLimit)
        fM fun d => { d with needPow56 := true, needDivMod56 := true, needMul56 := true,
                             needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true }
        coerceE cx (.nat natLimit) target (callE "pow_56" [xa, xb])) st = .ok (e, st') →
      ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        TVR P cert (scanFeatures P) h' target v w := by
    intro fL fM hfL hfM h0
    cases as with
    | nil => simp [hfL] at h0
    | cons a rest =>
      cases rest with
      | nil => simp [hfL] at h0
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp [hfL] at h0
        | nil =>
          obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
          obtain ⟨na, nb, rfl, rfl, hok⟩ := prim_natOp2_inv rfl hpr
          simp only [Prim.sem] at hok; subst hok
          have hpowLim : na ^ nb < natLimit := by cases hlim with | nat hn => exact hn
          obtain ⟨xa, s1, haE, h0⟩ := tBind_ok_inv h0
          obtain ⟨xb, s2, hbE, h0⟩ := tBind_ok_inv h0
          obtain ⟨_, s3, hm3, hcoEnd⟩ := tBind_ok_inv h0
          rw [hfM] at hm3; cases hm3
          have hle23 : DemandLe s2.demand { s2.demand with
              needPow56 := true, needDivMod56 := true, needMul56 := true,
              needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } := by
            constructor <;> first | exact id | (intro _; rfl)
          have hdem3 : DemandLe { s2.demand with
              needPow56 := true, needDivMod56 := true, needMul56 := true,
              needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } lp.demand :=
            (coerceE_spec hcoEnd).1.demand.trans hdem
          have hdem2 : DemandLe s2.demand lp.demand := hle23.trans hdem3
          have hdem1 : DemandLe s1.demand lp.demand := (tArgE_spec hbE).1.demand.trans hdem2
          obtain ⟨_, da, wa, h1, ext1, evA, htvrA⟩ :=
            eval_tArgE_complete fw hwfCert hdatas hvm henv (hcov a (by simp)) rfl haE hdem1 heA FwdTargetOk.natLimit
          obtain ⟨na', _, hnaLim, hEqA, rfl⟩ := TVR_nat_inv htvrA
          cases hEqA
          obtain ⟨_, db, wb, h2, ext2, evB, htvrB⟩ :=
            eval_tArgE_complete fw hwfCert hdatas hvm (henv.extend ext1) (hcov b (by simp)) rfl hbE hdem2 heB FwdTargetOk.natLimit
          obtain ⟨nb', _, hnbLim, hEqB, rfl⟩ := TVR_nat_inv htvrB
          cases hEqB
          have hneedP : lp.demand.needPow56 = true := hdem3.needPow56 rfl
          have hneedDM : lp.demand.needDivMod56 = true := hdem3.needDivMod56 rfl
          have hneedM : lp.demand.needMul56 = true := hdem3.needMul56 rfl
          have hneedU56 : lp.demand.needCheckU56 = true := hdem3.needCheckU56 rfl
          have hneedU24 : lp.demand.needCheckU24 = true := hdem3.needCheckU24 rfl
          have hneedSB : lp.demand.needSubBorrow56 = true := hdem3.needSubBorrow56 rfl
          have hne : lp.tier ≠ .none := lp_tier_ne_none_of_usesRangeCheck fw.lowered (by simp [hneedDM])
          have evFn := evalFnN_pow_56_mk fc fw.hints (fw.byteCheck hne)
            (fw.providesSplit32_24 hneedM) (fw.providesCheckU24 (by simp [hneedU24]))
            (fw.providesCheckU56 (by simp [hneedU56])) (fw.providesSubBorrow56 hneedSB)
            (fw.providesMul56 hneedM) (fw.providesDivMod56 hneedDM)
            (fw.providesPow56Loop hneedP) (fw.providesPow56 hneedP) hnaLim hnbLim hpowLim h2
          have evCall : EvalExprN world (max (max da db) 63) [] locals
              (qualifyExprF F (callE "pow_56" [xa, xb])) h (.field ((na ^ nb : Nat) : F)) h2 := by
            simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
              List.map_cons, List.map_nil, qualifyName_pow_56]
            exact mkF_call evFn (.cons (evA.mono (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
              (.cons (evB.mono (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) .nil)) (by omega)
          obtain ⟨dF, wF, hF, _, extF, evF, htvrF⟩ :=
            eval_coerceE_complete fw hwfCert hdatas hcoEnd hdem rfl htarg (.nat hpowLim) htok evCall
              (.nat (Nat.lt_min.mpr ⟨hpowLim, hpowLim⟩))
          exact ⟨dF, wF, hF, (ext1.trans ext2).trans extF, evF, htvrF⟩
  exact hgo _ _ (fun r _ => by cases r <;> rfl) (fun _ _ => rfl) hprim

private theorem eval_tPrimE_gcd {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F)
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {as : List Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (hvm : TVarMapNatCore vm)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hcov : ArgsCovered vm locals as)
    (htarg : isNatCoreRep target = true)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm .natGcd as target st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (heval : evalRhs P ρ (.prim .natGcd as) = .ok v)
    (hlim : ValWithinLimit v)
    (htok : FwdTargetOk P cert (scanFeatures P) target v) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target v w := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  dsimp only [tPrimE] at hprim
  have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fM : (Demand → Demand) → TLowerM Unit),
      (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (do
        let [a, b] := as | fL (throw "natGcd: arity mismatch")
        let xa ← tArgE cx vm a (.nat natLimit)
        let xb ← tArgE cx vm b (.nat natLimit)
        fM fun d => { d with needGcd56 := true, needDivMod56 := true, needMul56 := true,
                             needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true }
        coerceE cx (.nat natLimit) target (callE "gcd_56" [xa, xb])) st = .ok (e, st') →
      ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        TVR P cert (scanFeatures P) h' target v w := by
    intro fL fM hfL hfM h0
    cases as with
    | nil => simp [hfL] at h0
    | cons a rest =>
      cases rest with
      | nil => simp [hfL] at h0
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp [hfL] at h0
        | nil =>
          obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
          obtain ⟨na, nb, rfl, rfl, hok⟩ := prim_natOp2_inv rfl hpr
          simp only [Prim.sem] at hok; subst hok
          have hgcdLim : Nat.gcd na nb < natLimit := by cases hlim with | nat hn => exact hn
          obtain ⟨xa, s1, haE, h0⟩ := tBind_ok_inv h0
          obtain ⟨xb, s2, hbE, h0⟩ := tBind_ok_inv h0
          obtain ⟨_, s3, hm3, hcoEnd⟩ := tBind_ok_inv h0
          rw [hfM] at hm3; cases hm3
          have hle23 : DemandLe s2.demand { s2.demand with
              needGcd56 := true, needDivMod56 := true, needMul56 := true,
              needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } := by
            constructor <;> first | exact id | (intro _; rfl)
          have hdem3 : DemandLe { s2.demand with
              needGcd56 := true, needDivMod56 := true, needMul56 := true,
              needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } lp.demand :=
            (coerceE_spec hcoEnd).1.demand.trans hdem
          have hdem2 : DemandLe s2.demand lp.demand := hle23.trans hdem3
          have hdem1 : DemandLe s1.demand lp.demand := (tArgE_spec hbE).1.demand.trans hdem2
          obtain ⟨_, da, wa, h1, ext1, evA, htvrA⟩ :=
            eval_tArgE_complete fw hwfCert hdatas hvm henv (hcov a (by simp)) rfl haE hdem1 heA FwdTargetOk.natLimit
          obtain ⟨na', _, hnaLim, hEqA, rfl⟩ := TVR_nat_inv htvrA
          cases hEqA
          obtain ⟨_, db, wb, h2, ext2, evB, htvrB⟩ :=
            eval_tArgE_complete fw hwfCert hdatas hvm (henv.extend ext1) (hcov b (by simp)) rfl hbE hdem2 heB FwdTargetOk.natLimit
          obtain ⟨nb', _, hnbLim, hEqB, rfl⟩ := TVR_nat_inv htvrB
          cases hEqB
          have hneedG : lp.demand.needGcd56 = true := hdem3.needGcd56 rfl
          have hneedDM : lp.demand.needDivMod56 = true := hdem3.needDivMod56 rfl
          have hneedM : lp.demand.needMul56 = true := hdem3.needMul56 rfl
          have hneedU56 : lp.demand.needCheckU56 = true := hdem3.needCheckU56 rfl
          have hneedU24 : lp.demand.needCheckU24 = true := hdem3.needCheckU24 rfl
          have hneedSB : lp.demand.needSubBorrow56 = true := hdem3.needSubBorrow56 rfl
          have hne : lp.tier ≠ .none := lp_tier_ne_none_of_usesRangeCheck fw.lowered (by simp [hneedDM])
          have evFn := evalFnN_gcd_56_mk fc fw.hints (fw.byteCheck hne)
            (fw.providesSplit32_24 hneedM) (fw.providesCheckU24 (by simp [hneedU24]))
            (fw.providesCheckU56 (by simp [hneedU56])) (fw.providesSubBorrow56 hneedSB)
            (fw.providesMul56 hneedM) (fw.providesDivMod56 hneedDM) (fw.providesGcd56 hneedG)
            nb na h2 hnaLim hnbLim
          have evCall : EvalExprN world (max (max da db) (6 + nb)) [] locals
              (qualifyExprF F (callE "gcd_56" [xa, xb])) h (.field ((Nat.gcd na nb : Nat) : F)) h2 := by
            simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
              List.map_cons, List.map_nil, qualifyName_gcd_56]
            exact mkF_call evFn (.cons (evA.mono (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
              (.cons (evB.mono (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) .nil)) (by omega)
          obtain ⟨dF, wF, hF, _, extF, evF, htvrF⟩ :=
            eval_coerceE_complete fw hwfCert hdatas hcoEnd hdem rfl htarg (.nat hgcdLim) htok evCall
              (.nat (Nat.lt_min.mpr ⟨hgcdLim, hgcdLim⟩))
          exact ⟨dF, wF, hF, (ext1.trans ext2).trans extF, evF, htvrF⟩
  exact hgo _ _ (fun r _ => by cases r <;> rfl) (fun _ _ => rfl) hprim

private theorem eval_tPrimE_shl {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F)
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {as : List Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (hvm : TVarMapNatCore vm)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hcov : ArgsCovered vm locals as)
    (htarg : isNatCoreRep target = true)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm .natShl as target st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (heval : evalRhs P ρ (.prim .natShl as) = .ok v)
    (hlim : ValWithinLimit v)
    (htok : FwdTargetOk P cert (scanFeatures P) target v) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target v w := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  dsimp only [tPrimE] at hprim
  have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fM : (Demand → Demand) → TLowerM Unit),
      (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (do
        let [a, b] := as | fL (throw "natShl: arity mismatch")
        let xa ← tArgE cx vm a (.nat natLimit)
        let xb ← tArgE cx vm b (.nat natLimit)
        fM fun d => { d with needShl56 := true, needPow56 := true, needDivMod56 := true,
                             needMul56 := true, needCheckU56 := true, needCheckU24 := true,
                             needSubBorrow56 := true }
        coerceE cx (.nat natLimit) target (callE "shl_56" [xa, xb])) st = .ok (e, st') →
      ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        TVR P cert (scanFeatures P) h' target v w := by
    intro fL fM hfL hfM h0
    cases as with
    | nil => simp [hfL] at h0
    | cons a rest =>
      cases rest with
      | nil => simp [hfL] at h0
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp [hfL] at h0
        | nil =>
          obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
          obtain ⟨na, nb, rfl, rfl, hok⟩ := prim_natOp2_inv rfl hpr
          simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hok
          have hshlEq : na * 2 ^ nb = Nat.shiftLeft na nb := (Nat.shiftLeft_eq na nb).symm
          rw [hshlEq] at hok; subst hok
          have hshlLim : Nat.shiftLeft na nb < natLimit := by cases hlim with | nat hn => exact hn
          obtain ⟨xa, s1, haE, h0⟩ := tBind_ok_inv h0
          obtain ⟨xb, s2, hbE, h0⟩ := tBind_ok_inv h0
          obtain ⟨_, s3, hm3, hcoEnd⟩ := tBind_ok_inv h0
          rw [hfM] at hm3; cases hm3
          have hle23 : DemandLe s2.demand { s2.demand with
              needShl56 := true, needPow56 := true, needDivMod56 := true,
              needMul56 := true, needCheckU56 := true, needCheckU24 := true,
              needSubBorrow56 := true } := by
            constructor <;> first | exact id | (intro _; rfl)
          have hdem3 : DemandLe { s2.demand with
              needShl56 := true, needPow56 := true, needDivMod56 := true,
              needMul56 := true, needCheckU56 := true, needCheckU24 := true,
              needSubBorrow56 := true } lp.demand :=
            (coerceE_spec hcoEnd).1.demand.trans hdem
          have hdem2 : DemandLe s2.demand lp.demand := hle23.trans hdem3
          have hdem1 : DemandLe s1.demand lp.demand := (tArgE_spec hbE).1.demand.trans hdem2
          obtain ⟨_, da, wa, h1, ext1, evA, htvrA⟩ :=
            eval_tArgE_complete fw hwfCert hdatas hvm henv (hcov a (by simp)) rfl haE hdem1 heA FwdTargetOk.natLimit
          obtain ⟨na', _, hnaLim, hEqA, rfl⟩ := TVR_nat_inv htvrA
          cases hEqA
          obtain ⟨_, db, wb, h2, ext2, evB, htvrB⟩ :=
            eval_tArgE_complete fw hwfCert hdatas hvm (henv.extend ext1) (hcov b (by simp)) rfl hbE hdem2 heB FwdTargetOk.natLimit
          obtain ⟨nb', _, hnbLim, hEqB, rfl⟩ := TVR_nat_inv htvrB
          cases hEqB
          have hneedShl : lp.demand.needShl56 = true := hdem3.needShl56 rfl
          have hneedP : lp.demand.needPow56 = true := hdem3.needPow56 rfl
          have hneedDM : lp.demand.needDivMod56 = true := hdem3.needDivMod56 rfl
          have hneedM : lp.demand.needMul56 = true := hdem3.needMul56 rfl
          have hneedU56 : lp.demand.needCheckU56 = true := hdem3.needCheckU56 rfl
          have hneedU24 : lp.demand.needCheckU24 = true := hdem3.needCheckU24 rfl
          have hneedSB : lp.demand.needSubBorrow56 = true := hdem3.needSubBorrow56 rfl
          have hne : lp.tier ≠ .none := lp_tier_ne_none_of_usesRangeCheck fw.lowered (by simp [hneedDM])
          have evFn := evalFnN_shl_56_mk fc fw.hints (fw.byteCheck hne)
            (fw.providesSplit32_24 hneedM) (fw.providesCheckU24 (by simp [hneedU24]))
            (fw.providesCheckU56 (by simp [hneedU56])) (fw.providesSubBorrow56 hneedSB)
            (fw.providesMul56 hneedM) (fw.providesDivMod56 hneedDM)
            (fw.providesPow56Loop hneedP) (fw.providesPow56 hneedP) (fw.providesShl56 hneedShl)
            hnaLim hnbLim hshlLim h2
          have evCall : EvalExprN world (max (max da db) 64) [] locals
              (qualifyExprF F (callE "shl_56" [xa, xb])) h (.field ((Nat.shiftLeft na nb : Nat) : F)) h2 := by
            simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
              List.map_cons, List.map_nil, qualifyName_shl_56]
            exact mkF_call evFn (.cons (evA.mono (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
              (.cons (evB.mono (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) .nil)) (by omega)
          obtain ⟨dF, wF, hF, _, extF, evF, htvrF⟩ :=
            eval_coerceE_complete fw hwfCert hdatas hcoEnd hdem rfl htarg (.nat hshlLim) htok evCall
              (.nat (Nat.lt_min.mpr ⟨hshlLim, hshlLim⟩))
          exact ⟨dF, wF, hF, (ext1.trans ext2).trans extF, evF, htvrF⟩
  exact hgo _ _ (fun r _ => by cases r <;> rfl) (fun _ _ => rfl) hprim

private theorem eval_tPrimE_shr {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F)
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {as : List Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (hvm : TVarMapNatCore vm)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hcov : ArgsCovered vm locals as)
    (htarg : isNatCoreRep target = true)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm .natShr as target st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (heval : evalRhs P ρ (.prim .natShr as) = .ok v)
    (hlim : ValWithinLimit v)
    (htok : FwdTargetOk P cert (scanFeatures P) target v) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target v w := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  dsimp only [tPrimE] at hprim
  have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fM : (Demand → Demand) → TLowerM Unit),
      (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (do
        let [a, b] := as | fL (throw "natShr: arity mismatch")
        let xa ← tArgE cx vm a (.nat natLimit)
        let xb ← tArgE cx vm b (.nat natLimit)
        fM fun d => { d with needShr56 := true, needPow56 := true, needDivMod56 := true,
                             needMul56 := true, needCheckU56 := true, needCheckU24 := true,
                             needSubBorrow56 := true }
        coerceE cx (.nat natLimit) target (callE "shr_56" [xa, xb])) st = .ok (e, st') →
      ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        TVR P cert (scanFeatures P) h' target v w := by
    intro fL fM hfL hfM h0
    cases as with
    | nil => simp [hfL] at h0
    | cons a rest =>
      cases rest with
      | nil => simp [hfL] at h0
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp [hfL] at h0
        | nil =>
          obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
          obtain ⟨na, nb, rfl, rfl, hok⟩ := prim_natOp2_inv rfl hpr
          simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hok
          rw [natShr_sem_eq_shiftRight] at hok; subst hok
          have hshrLim : Nat.shiftRight na nb < natLimit := by cases hlim with | nat hn => exact hn
          obtain ⟨xa, s1, haE, h0⟩ := tBind_ok_inv h0
          obtain ⟨xb, s2, hbE, h0⟩ := tBind_ok_inv h0
          obtain ⟨_, s3, hm3, hcoEnd⟩ := tBind_ok_inv h0
          rw [hfM] at hm3; cases hm3
          have hle23 : DemandLe s2.demand { s2.demand with
              needShr56 := true, needPow56 := true, needDivMod56 := true,
              needMul56 := true, needCheckU56 := true, needCheckU24 := true,
              needSubBorrow56 := true } := by
            constructor <;> first | exact id | (intro _; rfl)
          have hdem3 : DemandLe { s2.demand with
              needShr56 := true, needPow56 := true, needDivMod56 := true,
              needMul56 := true, needCheckU56 := true, needCheckU24 := true,
              needSubBorrow56 := true } lp.demand :=
            (coerceE_spec hcoEnd).1.demand.trans hdem
          have hdem2 : DemandLe s2.demand lp.demand := hle23.trans hdem3
          have hdem1 : DemandLe s1.demand lp.demand := (tArgE_spec hbE).1.demand.trans hdem2
          obtain ⟨_, da, wa, h1, ext1, evA, htvrA⟩ :=
            eval_tArgE_complete fw hwfCert hdatas hvm henv (hcov a (by simp)) rfl haE hdem1 heA FwdTargetOk.natLimit
          obtain ⟨na', _, hnaLim, hEqA, rfl⟩ := TVR_nat_inv htvrA
          cases hEqA
          obtain ⟨_, db, wb, h2, ext2, evB, htvrB⟩ :=
            eval_tArgE_complete fw hwfCert hdatas hvm (henv.extend ext1) (hcov b (by simp)) rfl hbE hdem2 heB FwdTargetOk.natLimit
          obtain ⟨nb', _, hnbLim, hEqB, rfl⟩ := TVR_nat_inv htvrB
          cases hEqB
          have hneedShr : lp.demand.needShr56 = true := hdem3.needShr56 rfl
          have hneedP : lp.demand.needPow56 = true := hdem3.needPow56 rfl
          have hneedDM : lp.demand.needDivMod56 = true := hdem3.needDivMod56 rfl
          have hneedM : lp.demand.needMul56 = true := hdem3.needMul56 rfl
          have hneedU56 : lp.demand.needCheckU56 = true := hdem3.needCheckU56 rfl
          have hneedU24 : lp.demand.needCheckU24 = true := hdem3.needCheckU24 rfl
          have hneedSB : lp.demand.needSubBorrow56 = true := hdem3.needSubBorrow56 rfl
          have hne : lp.tier ≠ .none := lp_tier_ne_none_of_usesRangeCheck fw.lowered (by simp [hneedDM])
          have evFn := evalFnN_shr_56_mk fc fw.hints (fw.byteCheck hne)
            (fw.providesSplit32_24 hneedM) (fw.providesCheckU24 (by simp [hneedU24]))
            (fw.providesCheckU56 (by simp [hneedU56])) (fw.providesSubBorrow56 hneedSB)
            (fw.providesMul56 hneedM) (fw.providesDivMod56 hneedDM)
            (fw.providesPow56Loop hneedP) (fw.providesPow56 hneedP) (fw.providesShr56 hneedShr)
            hnaLim hnbLim h2
          have evCall : EvalExprN world (max (max da db) 65) [] locals
              (qualifyExprF F (callE "shr_56" [xa, xb])) h (.field ((Nat.shiftRight na nb : Nat) : F)) h2 := by
            simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
              List.map_cons, List.map_nil, qualifyName_shr_56]
            exact mkF_call evFn (.cons (evA.mono (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
              (.cons (evB.mono (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) .nil)) (by omega)
          obtain ⟨dF, wF, hF, _, extF, evF, htvrF⟩ :=
            eval_coerceE_complete fw hwfCert hdatas hcoEnd hdem rfl htarg (.nat hshrLim) htok evCall
              (.nat (Nat.lt_min.mpr ⟨hshrLim, hshrLim⟩))
          exact ⟨dF, wF, hF, (ext1.trans ext2).trans extF, evF, htvrF⟩
  exact hgo _ _ (fun r _ => by cases r <;> rfl) (fun _ _ => rfl) hprim

private theorem eval_tPrimE_beq {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F)
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {as : List Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (hvm : TVarMapNatCore vm)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hcov : ArgsCovered vm locals as)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm .natBeq as target st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (heval : evalRhs P ρ (.prim .natBeq as) = .ok v)
    (htok : FwdTargetOk P cert (scanFeatures P) target v) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target v w := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  dsimp only [tPrimE] at hprim
  have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fM : (Demand → Demand) → TLowerM Unit)
      (fW : TCx → Lower.Expr → Rep → TLowerM Lower.Expr),
      (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (∀ cx' ce tgt, fW cx' ce tgt =
        match tgt with
        | .enum ind =>
          match cx'.boolEnum? with
          | some (bind, tt, ff) =>
            if bind == ind then
              pure (matchE ce [(.literal 0, Aiur.Generic.Expr.construct (enumName ind) (some []) ff []),
                               (.wildcard, Aiur.Generic.Expr.construct (enumName ind) (some []) tt [])])
            else fL (throw "wrapBool: enum mismatch")
          | none => fL (throw "wrapBool: Bool enum missing")
        | .obj => do
          fM fun d0 => { d0 with needObj := true }
          let some (tt, ff) := (Lower.Cx.mk cx'.P).boolNames | fL (throw "wrapBool: Bool pins missing")
          pure (matchE ce [(.literal 0, mk ff []), (.wildcard, mk tt [])])
        | _ => fL (throw s!"wrapBool: unexpected target rep {reprStr tgt}")) →
      (do
        let [a, b] := as | fL (throw "natBeq: arity mismatch")
        if argIsW64Var vm a || argIsW64Var vm b then
          let xa ← tArgE cx vm a .w64
          let xb ← tArgE cx vm b .w64
          fM fun d => { d with needU64Bitwise := true }
          fW cx (callE "UInt64::eq" [xa, xb]) target
        else
          let xa ← tArgE cx vm a (.nat natLimit)
          let xb ← tArgE cx vm b (.nat natLimit)
          let isEq := matchE (subE xa xb) [(.literal 0, litE 1), (.wildcard, litE 0)]
          fW cx isEq target) st = .ok (e, st') →
      ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        TVR P cert (scanFeatures P) h' target v w := by
    intro fL fM fW hfL hfM hfW h0
    cases as with
    | nil => simp [hfL] at h0
    | cons a rest =>
      cases rest with
      | nil => simp [hfL] at h0
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp [hfL] at h0
        | nil =>
          obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
          obtain ⟨na, nb, rfl, rfl, hbv⟩ := prim_natOp2_inv rfl hpr
          simp only [Prim.sem] at hbv
          simp only [argIsW64Var_eq_false_of_natCore hvm, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h0
          obtain ⟨xa, s1, haE, h0⟩ := tBind_ok_inv h0
          obtain ⟨xb, s2, hbE, hwb⟩ := tBind_ok_inv h0
          rw [hfW] at hwb
          have hdem2 : DemandLe s2.demand lp.demand := by
            cases target with
            | «enum» ind =>
              cases hbe : cx.boolEnum? with
              | none => simp [hbe, hfL] at hwb
              | some triple =>
                simp only [hbe] at hwb
                split at hwb
                · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwb
                  obtain ⟨_, rfl⟩ := hwb; exact hdem
                · simp [hfL] at hwb
            | obj =>
              obtain ⟨_, s3, hm3, hwb2⟩ := tBind_ok_inv hwb
              rw [hfM] at hm3; cases hm3
              cases hbn : (Lower.Cx.mk P).boolNames with
              | none => simp [cx, hbn, hfL] at hwb2
              | some pr =>
                simp only [cx, hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwb2
                obtain ⟨_, rfl⟩ := hwb2
                exact (show DemandLe s2.demand { s2.demand with needObj := true } by
                  constructor <;> first | exact id | (intro _; rfl)).trans hdem
            | _ => simp [hfL] at hwb
          have hdem1 : DemandLe s1.demand lp.demand := (tArgE_spec hbE).1.demand.trans hdem2
          obtain ⟨_, da, wa, h1, ext1, evA, htvrA⟩ :=
            eval_tArgE_complete fw hwfCert hdatas hvm henv (hcov a (by simp)) rfl haE hdem1 heA FwdTargetOk.natLimit
          obtain ⟨na', _, hnaLim, hEqA, rfl⟩ := TVR_nat_inv htvrA
          cases hEqA
          obtain ⟨_, db, wb, h2, ext2, evB, htvrB⟩ :=
            eval_tArgE_complete fw hwfCert hdatas hvm (henv.extend ext1) (hcov b (by simp)) rfl hbE hdem2 heB FwdTargetOk.natLimit
          obtain ⟨nb', _, hnbLim, hEqB, rfl⟩ := TVR_nat_inv htvrB
          cases hEqB
          have evCond : EvalExprN world (max da db) [] locals
              (qualifyExprF F (matchE (subE xa xb) [(.literal 0, litE 1), (.wildcard, litE 0)]))
              h (.field ((if (na == nb) then 1 else 0 : Nat) : F)) h2 := by
            simp only [matchE, subE, litE, qualifyExprF, qualifyExpr, qualifyPat,
              Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map_cons, List.map_nil,
              Nat.cast_zero, Nat.cast_one]
            have evSub := mkF_sub (evA.mono (Nat.le_max_left _ _)) (evB.mono (Nat.le_max_right _ _))
            by_cases hEqN : na = nb
            · subst hEqN
              simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_one]
              have hzero : (na : F) - (na : F) = (0 : F) := sub_self _
              exact mkF_match_lit_hit (by rw [← hzero]; exact evSub) .literal
            · have hbf : (na == nb) = false := beq_false_of_ne hEqN
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
              have hneF : (na : F) - (nb : F) ≠ (0 : F) := fun hz =>
                hEqN (fc.natCast_inj56 hnaLim hnbLim (sub_eq_zero.mp hz))
              exact mkF_match_lit_miss hneF evSub .literal
          obtain ⟨_, wF, evF, htvrF⟩ := eval_wrapBool_poly fc fL fM hfL hfM hwb evCond hbv htok
          exact ⟨max da db, wF, h2, ext1.trans ext2, evF, htvrF⟩
  exact hgo _ _ _ (fun r _ => by cases r <;> rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) hprim

private theorem eval_tPrimE_ble {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F)
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {as : List Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (hvm : TVarMapNatCore vm)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hcov : ArgsCovered vm locals as)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm .natBle as target st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (heval : evalRhs P ρ (.prim .natBle as) = .ok v)
    (htok : FwdTargetOk P cert (scanFeatures P) target v) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target v w := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  dsimp only [tPrimE] at hprim
  have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fM : (Demand → Demand) → TLowerM Unit)
      (fW : TCx → Lower.Expr → Rep → TLowerM Lower.Expr),
      (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (∀ cx' ce tgt, fW cx' ce tgt =
        match tgt with
        | .enum ind =>
          match cx'.boolEnum? with
          | some (bind, tt, ff) =>
            if bind == ind then
              pure (matchE ce [(.literal 0, Aiur.Generic.Expr.construct (enumName ind) (some []) ff []),
                               (.wildcard, Aiur.Generic.Expr.construct (enumName ind) (some []) tt [])])
            else fL (throw "wrapBool: enum mismatch")
          | none => fL (throw "wrapBool: Bool enum missing")
        | .obj => do
          fM fun d0 => { d0 with needObj := true }
          let some (tt, ff) := (Lower.Cx.mk cx'.P).boolNames | fL (throw "wrapBool: Bool pins missing")
          pure (matchE ce [(.literal 0, mk ff []), (.wildcard, mk tt [])])
        | _ => fL (throw s!"wrapBool: unexpected target rep {reprStr tgt}")) →
      (do
        let [a, b] := as | fL (throw "natBle: arity mismatch")
        if argIsW64Var vm a || argIsW64Var vm b then
          let xa ← tArgE cx vm a .w64
          let xb ← tArgE cx vm b .w64
          fM fun d => { d with needU64Bitwise := true }
          let lt : Lower.Expr := .project (callE "UInt64::sub_with_borrow" [xb, xa]) 1
          fW cx (subE (litE 1) lt) target
        else
          match smallLitNat? 3 b with
          | some k =>
            let (ea, ra) ← tArgRaw cx vm a
            let xa ← coerceE cx ra (.nat natLimit) ea
            let (ttE, ffE) ← boolPairExpr cx target
            return constCmpExpr xa (k + 1) ttE ffE
          | none =>
            match smallLitNat? 3 a with
            | some k =>
              let (eb, rb) ← tArgRaw cx vm b
              let xb ← coerceE cx rb (.nat natLimit) eb
              let (ttE, ffE) ← boolPairExpr cx target
              return constCmpExpr xb k ffE ttE
            | none =>
              let (ea, ra) ← tArgRaw cx vm a
              let (eb, rb) ← tArgRaw cx vm b
              let xa ← coerceE cx ra (.nat natLimit) ea
              let xb ← coerceE cx rb (.nat natLimit) eb
              fM fun d => { d with needSubBorrow56 := true }
              let sbName := subBorrowFnName ra rb
              let ge : Lower.Expr := .project (callE sbName [xb, xa]) 1
              fW cx ge target) st = .ok (e, st') →
      ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        TVR P cert (scanFeatures P) h' target v w := by
    intro fL fM fW hfL hfM hfW h0
    cases as with
    | nil => simp [hfL] at h0
    | cons a rest =>
      cases rest with
      | nil => simp [hfL] at h0
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp [hfL] at h0
        | nil =>
          obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
          obtain ⟨na, nb, rfl, rfl, hbv⟩ := prim_natOp2_inv rfl hpr
          simp only [Prim.sem] at hbv
          simp only [argIsW64Var_eq_false_of_natCore hvm, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h0
          cases hsb : smallLitNat? 3 b with
          | some k =>
            simp only [hsb] at h0
            obtain ⟨rfl, hk3⟩ := smallLitNat?_eval_inv hsb heB
            obtain ⟨⟨ea, ra⟩, s1, hrawA, h0⟩ := tBind_ok_inv h0
            obtain ⟨xa, s2, hcoA, h0⟩ := tBind_ok_inv h0
            obtain ⟨⟨ttE, ffE⟩, s3, hbp, hret⟩ := tBind_ok_inv h0
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
            obtain ⟨rfl, rfl⟩ := hret
            obtain ⟨hleBp, _, _, _⟩ := eval_boolPairExpr_complete (world := world) (d := 0) (locals := locals) (h := h) hbp hbv htok
            have hdem2 : DemandLe s2.demand lp.demand := hleBp.trans hdem
            obtain ⟨hraCore, _, wa0, h1, ext01, evA0, htvrA0⟩ :=
              eval_tArgRaw_complete (world := world) hvm henv (hcov a (by simp)) hrawA heA
            have hnaLim : na < natLimit := by cases TVR_valWithinLimit hdatas hraCore htvrA0 with | nat hn => exact hn
            obtain ⟨da, wa', ha', _, ext1a, eva', htvra'⟩ :=
              eval_coerceE_complete fw hwfCert hdatas hcoA hdem2 hraCore rfl (.nat hnaLim) FwdTargetOk.natLimit evA0 htvrA0
            obtain ⟨na', _, _, hEqA, rfl⟩ := TVR_nat_inv htvra'
            cases hEqA
            obtain ⟨_, wF, evF, htvrF⟩ :=
              eval_boolPairExpr_complete (world := world) (d := da) (locals := locals) (h := ha') hbp hbv htok
            have evCmp := eval_constCmpExpr_fwd fc (bound := nb + 1) (wHit := wF) (wMiss := wF)
              hnaLim (by unfold natLimit; omega) eva'
              (fun hlt => by
                have hdec : decide (na ≤ nb) = true := decide_eq_true (by omega)
                simpa [hdec] using evF)
              (fun hnlt => by
                have hdec : decide (na ≤ nb) = false := decide_eq_false (by omega)
                simpa [hdec] using evF)
            refine ⟨da, wF, ha', ext01.trans ext1a, ?_, htvrF⟩
            by_cases hlt : na < nb + 1 <;> simpa [hlt] using evCmp
          | none =>
            simp only [hsb] at h0
            cases hsa : smallLitNat? 3 a with
            | some k =>
              simp only [hsa] at h0
              obtain ⟨rfl, hk3⟩ := smallLitNat?_eval_inv hsa heA
              obtain ⟨⟨eb, rb⟩, s1, hrawB, h0⟩ := tBind_ok_inv h0
              obtain ⟨xb, s2, hcoB, h0⟩ := tBind_ok_inv h0
              obtain ⟨⟨ttE, ffE⟩, s3, hbp, hret⟩ := tBind_ok_inv h0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
              obtain ⟨rfl, rfl⟩ := hret
              obtain ⟨hleBp, _, _, _⟩ := eval_boolPairExpr_complete (world := world) (d := 0) (locals := locals) (h := h) hbp hbv htok
              have hdem2 : DemandLe s2.demand lp.demand := hleBp.trans hdem
              obtain ⟨hrbCore, _, wb0, h1, ext01, evB0, htvrB0⟩ :=
                eval_tArgRaw_complete (world := world) hvm henv (hcov b (by simp)) hrawB heB
              have hnbLim : nb < natLimit := by cases TVR_valWithinLimit hdatas hrbCore htvrB0 with | nat hn => exact hn
              obtain ⟨db, wb', hb', _, ext1b, evb', htvrb'⟩ :=
                eval_coerceE_complete fw hwfCert hdatas hcoB hdem2 hrbCore rfl (.nat hnbLim) FwdTargetOk.natLimit evB0 htvrB0
              obtain ⟨nb', _, _, hEqB, rfl⟩ := TVR_nat_inv htvrb'
              cases hEqB
              obtain ⟨_, wF, evF, htvrF⟩ :=
                eval_boolPairExpr_complete (world := world) (d := db) (locals := locals) (h := hb') hbp hbv htok
              have evCmp := eval_constCmpExpr_fwd fc (bound := na) (wHit := wF) (wMiss := wF)
                hnbLim (by unfold natLimit; omega) evb'
                (fun hlt => by
                  have hdec : decide (na ≤ nb) = false := decide_eq_false (by omega)
                  simpa [hdec] using evF)
                (fun hnlt => by
                  have hdec : decide (na ≤ nb) = true := decide_eq_true (by omega)
                  simpa [hdec] using evF)
              refine ⟨db, wF, hb', ext01.trans ext1b, ?_, htvrF⟩
              by_cases hlt : nb < na <;> simpa [hlt] using evCmp
            | none =>
              simp only [hsa] at h0
              obtain ⟨⟨ea, ra⟩, s1, hrawA, h0⟩ := tBind_ok_inv h0
              obtain ⟨⟨eb, rb⟩, s2, hrawB, h0⟩ := tBind_ok_inv h0
              obtain ⟨xa, s3, hcoA, h0⟩ := tBind_ok_inv h0
              obtain ⟨xb, s4, hcoB, h0⟩ := tBind_ok_inv h0
              obtain ⟨_, s5, hm5, hwb⟩ := tBind_ok_inv h0
              rw [hfM] at hm5; cases hm5
              rw [hfW] at hwb
              have hdem5 : DemandLe { s4.demand with needSubBorrow56 := true } lp.demand := by
                cases target with
                | «enum» ind =>
                  cases hbe : cx.boolEnum? with
                  | none => simp [hbe, hfL] at hwb
                  | some triple =>
                    simp only [hbe] at hwb
                    split at hwb
                    · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwb
                      obtain ⟨_, rfl⟩ := hwb; exact hdem
                    · simp [hfL] at hwb
                | obj =>
                  obtain ⟨_, s6, hm6, hwb2⟩ := tBind_ok_inv hwb
                  rw [hfM] at hm6; cases hm6
                  cases hbn : (Lower.Cx.mk P).boolNames with
                  | none => simp [cx, hbn, hfL] at hwb2
                  | some pr =>
                    simp only [cx, hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwb2
                    obtain ⟨_, rfl⟩ := hwb2
                    exact (show DemandLe { s4.demand with needSubBorrow56 := true }
                      { s4.demand with needSubBorrow56 := true, needObj := true } by
                      constructor <;> first | exact id | (intro _; rfl)).trans hdem
                | _ => simp [hfL] at hwb
              have hle45 : DemandLe s4.demand { s4.demand with needSubBorrow56 := true } := by
                constructor <;> first | exact id | (intro _; rfl)
              have hdem4 : DemandLe s4.demand lp.demand := hle45.trans hdem5
              have hdem3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdem4
              -- Note: `callE sbName [xb, xa]` evaluates `xb` FIRST, then `xa`!
              obtain ⟨hrbCore, _, wb0, hb1, ext0b, evB0, htvrB0⟩ :=
                eval_tArgRaw_complete (world := world) hvm henv (hcov b (by simp)) hrawB heB
              have hnbLim : nb < natLimit := by cases TVR_valWithinLimit hdatas hrbCore htvrB0 with | nat hn => exact hn
              obtain ⟨db, wb', hb', _, extb', evb', htvrb'⟩ :=
                eval_coerceE_complete fw hwfCert hdatas hcoB hdem4 hrbCore rfl (.nat hnbLim) FwdTargetOk.natLimit evB0 htvrB0
              obtain ⟨nb', _, _, hEqB, rfl⟩ := TVR_nat_inv htvrb'
              cases hEqB
              obtain ⟨hraCore, _, wa0, ha1, extba, evA0, htvrA0⟩ :=
                eval_tArgRaw_complete (world := world) hvm (henv.extend (ext0b.trans extb')) (hcov a (by simp)) hrawA heA
              have hnaLim : na < natLimit := by cases TVR_valWithinLimit hdatas hraCore htvrA0 with | nat hn => exact hn
              obtain ⟨da, wa', ha', _, exta', eva', htvra'⟩ :=
                eval_coerceE_complete fw hwfCert hdatas hcoA hdem3 hraCore rfl (.nat hnaLim) FwdTargetOk.natLimit evA0 htvrA0
              obtain ⟨na', _, _, hEqA, rfl⟩ := TVR_nat_inv htvra'
              cases hEqA
              have hsbNeed : lp.demand.needSubBorrow56 = true := hdem5.needSubBorrow56 rfl
              have evSb : EvalFnN world 2 (qualifyName (subBorrowFnName ra rb)) [.field (nb : F), .field (na : F)] ha'
                  (.tuple [.field ((nb - na : Nat) : F), .field ((if na ≤ nb then 1 else 0 : Nat) : F)]) ha' := by
                rw [subBorrowFnName_comm ra rb]
                exact eval_subBorrowFnName_fwd fw hsbNeed hnbLim hnaLim
                  (fun hf => (TVR_fieldBound_fwd hf htvrB0).1)
                  (fun hf => (TVR_fieldBound_fwd hf htvrA0).1) ha'
              have evCond : EvalExprN world (max (max db da) 3) [] locals
                  (qualifyExprF F (.project (callE (subBorrowFnName ra rb) [xb, xa]) 1))
                  h (.field ((if decide (na ≤ nb) then 1 else 0 : Nat) : F)) ha' := by
                simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
                  List.map_cons, List.map_nil]
                have hp := mkF_proj2_call (d := max (max db da) 3)
                  (evb'.mono (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
                  (eva'.mono (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
                  evSb (by omega) (Or.inr rfl)
                by_cases hle : na ≤ nb <;> simpa [hle, qualifyExprF] using hp
              obtain ⟨_, wF, evF, htvrF⟩ := eval_wrapBool_poly fc fL fM hfL hfM hwb evCond hbv htok
              exact ⟨max (max db da) 3, wF, ha', (ext0b.trans extb').trans (extba.trans exta'), evF, htvrF⟩
  exact hgo _ _ _ (fun r _ => by cases r <;> rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) hprim

private theorem eval_tPrimE_blt {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F)
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {as : List Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (hvm : TVarMapNatCore vm)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hcov : ArgsCovered vm locals as)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm .natBlt as target st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (heval : evalRhs P ρ (.prim .natBlt as) = .ok v)
    (htok : FwdTargetOk P cert (scanFeatures P) target v) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target v w := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  dsimp only [tPrimE] at hprim
  have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fM : (Demand → Demand) → TLowerM Unit)
      (fW : TCx → Lower.Expr → Rep → TLowerM Lower.Expr),
      (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (∀ cx' ce tgt, fW cx' ce tgt =
        match tgt with
        | .enum ind =>
          match cx'.boolEnum? with
          | some (bind, tt, ff) =>
            if bind == ind then
              pure (matchE ce [(.literal 0, Aiur.Generic.Expr.construct (enumName ind) (some []) ff []),
                               (.wildcard, Aiur.Generic.Expr.construct (enumName ind) (some []) tt [])])
            else fL (throw "wrapBool: enum mismatch")
          | none => fL (throw "wrapBool: Bool enum missing")
        | .obj => do
          fM fun d0 => { d0 with needObj := true }
          let some (tt, ff) := (Lower.Cx.mk cx'.P).boolNames | fL (throw "wrapBool: Bool pins missing")
          pure (matchE ce [(.literal 0, mk ff []), (.wildcard, mk tt [])])
        | _ => fL (throw s!"wrapBool: unexpected target rep {reprStr tgt}")) →
      (do
        let [a, b] := as | fL (throw "natBlt: arity mismatch")
        if argIsW64Var vm a || argIsW64Var vm b then
          let xa ← tArgE cx vm a .w64
          let xb ← tArgE cx vm b .w64
          fM fun d => { d with needU64Bitwise := true }
          let lt : Lower.Expr := .project (callE "UInt64::sub_with_borrow" [xa, xb]) 1
          fW cx lt target
        else
          match smallLitNat? 4 b with
          | some k =>
            let (ea, ra) ← tArgRaw cx vm a
            let xa ← coerceE cx ra (.nat natLimit) ea
            let (ttE, ffE) ← boolPairExpr cx target
            return constCmpExpr xa k ttE ffE
          | none =>
            match smallLitNat? 3 a with
            | some k =>
              let (eb, rb) ← tArgRaw cx vm b
              let xb ← coerceE cx rb (.nat natLimit) eb
              let (ttE, ffE) ← boolPairExpr cx target
              return constCmpExpr xb (k + 1) ffE ttE
            | none =>
              let (ea, ra) ← tArgRaw cx vm a
              let (eb, rb) ← tArgRaw cx vm b
              let xa ← coerceE cx ra (.nat natLimit) ea
              let xb ← coerceE cx rb (.nat natLimit) eb
              fM fun d => { d with needSubBorrow56 := true }
              let sbName := subBorrowFnName ra rb
              let ge : Lower.Expr := .project (callE sbName [xa, xb]) 1
              fW cx (subE (litE 1) ge) target) st = .ok (e, st') →
      ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        TVR P cert (scanFeatures P) h' target v w := by
    intro fL fM fW hfL hfM hfW h0
    cases as with
    | nil => simp [hfL] at h0
    | cons a rest =>
      cases rest with
      | nil => simp [hfL] at h0
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp [hfL] at h0
        | nil =>
          obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
          obtain ⟨na, nb, rfl, rfl, hbv⟩ := prim_natOp2_inv rfl hpr
          simp only [Prim.sem] at hbv
          simp only [argIsW64Var_eq_false_of_natCore hvm, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h0
          cases hsb : smallLitNat? 4 b with
          | some k =>
            simp only [hsb] at h0
            obtain ⟨rfl, hk4⟩ := smallLitNat?_eval_inv hsb heB
            obtain ⟨⟨ea, ra⟩, s1, hrawA, h0⟩ := tBind_ok_inv h0
            obtain ⟨xa, s2, hcoA, h0⟩ := tBind_ok_inv h0
            obtain ⟨⟨ttE, ffE⟩, s3, hbp, hret⟩ := tBind_ok_inv h0
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
            obtain ⟨rfl, rfl⟩ := hret
            obtain ⟨hleBp, _, _, _⟩ := eval_boolPairExpr_complete (world := world) (d := 0) (locals := locals) (h := h) hbp hbv htok
            have hdem2 : DemandLe s2.demand lp.demand := hleBp.trans hdem
            obtain ⟨hraCore, _, wa0, h1, ext01, evA0, htvrA0⟩ :=
              eval_tArgRaw_complete (world := world) hvm henv (hcov a (by simp)) hrawA heA
            have hnaLim : na < natLimit := by cases TVR_valWithinLimit hdatas hraCore htvrA0 with | nat hn => exact hn
            obtain ⟨da, wa', ha', _, ext1a, eva', htvra'⟩ :=
              eval_coerceE_complete fw hwfCert hdatas hcoA hdem2 hraCore rfl (.nat hnaLim) FwdTargetOk.natLimit evA0 htvrA0
            obtain ⟨na', _, _, hEqA, rfl⟩ := TVR_nat_inv htvra'
            cases hEqA
            obtain ⟨_, wF, evF, htvrF⟩ :=
              eval_boolPairExpr_complete (world := world) (d := da) (locals := locals) (h := ha') hbp hbv htok
            have evCmp := eval_constCmpExpr_fwd fc (bound := nb) (wHit := wF) (wMiss := wF)
              hnaLim (by unfold natLimit; omega) eva'
              (fun hlt => by
                have hdec : decide (na < nb) = true := decide_eq_true hlt
                simpa [hdec] using evF)
              (fun hnlt => by
                have hdec : decide (na < nb) = false := decide_eq_false hnlt
                simpa [hdec] using evF)
            refine ⟨da, wF, ha', ext01.trans ext1a, ?_, htvrF⟩
            by_cases hlt : na < nb <;> simpa [hlt] using evCmp
          | none =>
            simp only [hsb] at h0
            cases hsa : smallLitNat? 3 a with
            | some k =>
              simp only [hsa] at h0
              obtain ⟨rfl, hk3⟩ := smallLitNat?_eval_inv hsa heA
              obtain ⟨⟨eb, rb⟩, s1, hrawB, h0⟩ := tBind_ok_inv h0
              obtain ⟨xb, s2, hcoB, h0⟩ := tBind_ok_inv h0
              obtain ⟨⟨ttE, ffE⟩, s3, hbp, hret⟩ := tBind_ok_inv h0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
              obtain ⟨rfl, rfl⟩ := hret
              obtain ⟨hleBp, _, _, _⟩ := eval_boolPairExpr_complete (world := world) (d := 0) (locals := locals) (h := h) hbp hbv htok
              have hdem2 : DemandLe s2.demand lp.demand := hleBp.trans hdem
              obtain ⟨hrbCore, _, wb0, h1, ext01, evB0, htvrB0⟩ :=
                eval_tArgRaw_complete (world := world) hvm henv (hcov b (by simp)) hrawB heB
              have hnbLim : nb < natLimit := by cases TVR_valWithinLimit hdatas hrbCore htvrB0 with | nat hn => exact hn
              obtain ⟨db, wb', hb', _, ext1b, evb', htvrb'⟩ :=
                eval_coerceE_complete fw hwfCert hdatas hcoB hdem2 hrbCore rfl (.nat hnbLim) FwdTargetOk.natLimit evB0 htvrB0
              obtain ⟨nb', _, _, hEqB, rfl⟩ := TVR_nat_inv htvrb'
              cases hEqB
              obtain ⟨_, wF, evF, htvrF⟩ :=
                eval_boolPairExpr_complete (world := world) (d := db) (locals := locals) (h := hb') hbp hbv htok
              have evCmp := eval_constCmpExpr_fwd fc (bound := na + 1) (wHit := wF) (wMiss := wF)
                hnbLim (by unfold natLimit; omega) evb'
                (fun hlt => by
                  have hdec : decide (na < nb) = false := decide_eq_false (by omega)
                  simpa [hdec] using evF)
                (fun hnlt => by
                  have hdec : decide (na < nb) = true := decide_eq_true (by omega)
                  simpa [hdec] using evF)
              refine ⟨db, wF, hb', ext01.trans ext1b, ?_, htvrF⟩
              by_cases hlt : nb < na + 1 <;> simpa [hlt] using evCmp
            | none =>
              simp only [hsa] at h0
              obtain ⟨⟨ea, ra⟩, s1, hrawA, h0⟩ := tBind_ok_inv h0
              obtain ⟨⟨eb, rb⟩, s2, hrawB, h0⟩ := tBind_ok_inv h0
              obtain ⟨xa, s3, hcoA, h0⟩ := tBind_ok_inv h0
              obtain ⟨xb, s4, hcoB, h0⟩ := tBind_ok_inv h0
              obtain ⟨_, s5, hm5, hwb⟩ := tBind_ok_inv h0
              rw [hfM] at hm5; cases hm5
              rw [hfW] at hwb
              have hdem5 : DemandLe { s4.demand with needSubBorrow56 := true } lp.demand := by
                cases target with
                | «enum» ind =>
                  cases hbe : cx.boolEnum? with
                  | none => simp [hbe, hfL] at hwb
                  | some triple =>
                    simp only [hbe] at hwb
                    split at hwb
                    · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwb
                      obtain ⟨_, rfl⟩ := hwb; exact hdem
                    · simp [hfL] at hwb
                | obj =>
                  obtain ⟨_, s6, hm6, hwb2⟩ := tBind_ok_inv hwb
                  rw [hfM] at hm6; cases hm6
                  cases hbn : (Lower.Cx.mk P).boolNames with
                  | none => simp [cx, hbn, hfL] at hwb2
                  | some pr =>
                    simp only [cx, hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwb2
                    obtain ⟨_, rfl⟩ := hwb2
                    exact (show DemandLe { s4.demand with needSubBorrow56 := true }
                      { s4.demand with needSubBorrow56 := true, needObj := true } by
                      constructor <;> first | exact id | (intro _; rfl)).trans hdem
                | _ => simp [hfL] at hwb
              have hle45 : DemandLe s4.demand { s4.demand with needSubBorrow56 := true } := by
                constructor <;> first | exact id | (intro _; rfl)
              have hdem4 : DemandLe s4.demand lp.demand := hle45.trans hdem5
              have hdem3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdem4
              obtain ⟨hraCore, _, wa0, h1, ext01, evA0, htvrA0⟩ :=
                eval_tArgRaw_complete (world := world) hvm henv (hcov a (by simp)) hrawA heA
              have hnaLim : na < natLimit := by cases TVR_valWithinLimit hdatas hraCore htvrA0 with | nat hn => exact hn
              obtain ⟨da, wa', ha', _, ext1a, eva', htvra'⟩ :=
                eval_coerceE_complete fw hwfCert hdatas hcoA hdem3 hraCore rfl (.nat hnaLim) FwdTargetOk.natLimit evA0 htvrA0
              obtain ⟨na', _, _, hEqA, rfl⟩ := TVR_nat_inv htvra'
              cases hEqA
              obtain ⟨hrbCore, _, wb0, hb1, extab, evB0, htvrB0⟩ :=
                eval_tArgRaw_complete (world := world) hvm (henv.extend (ext01.trans ext1a)) (hcov b (by simp)) hrawB heB
              have hnbLim : nb < natLimit := by cases TVR_valWithinLimit hdatas hrbCore htvrB0 with | nat hn => exact hn
              obtain ⟨db, wb', hb', _, extb', evb', htvrb'⟩ :=
                eval_coerceE_complete fw hwfCert hdatas hcoB hdem4 hrbCore rfl (.nat hnbLim) FwdTargetOk.natLimit evB0 htvrB0
              obtain ⟨nb', _, _, hEqB, rfl⟩ := TVR_nat_inv htvrb'
              cases hEqB
              have hsbNeed : lp.demand.needSubBorrow56 = true := hdem5.needSubBorrow56 rfl
              have evSb := eval_subBorrowFnName_fwd fw hsbNeed hnaLim hnbLim
                (fun hf => (TVR_fieldBound_fwd hf htvrA0).1)
                (fun hf => (TVR_fieldBound_fwd hf htvrB0).1) hb'
              have evCond : EvalExprN world (max (max da db) 3) [] locals
                  (qualifyExprF F (subE (litE 1) (.project (callE (subBorrowFnName ra rb) [xa, xb]) 1)))
                  h (.field ((if decide (na < nb) then 1 else 0 : Nat) : F)) hb' := by
                simp only [subE, litE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
                  List.map_cons, List.map_nil, Nat.cast_one]
                have hp := mkF_proj2_call (d := max (max da db) 3)
                  (eva'.mono (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
                  (evb'.mono (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
                  evSb (by omega) (Or.inr rfl)
                have hsub := mkF_sub (world := world) (d := max (max da db) 3) (loc := locals) (a := (1 : F)) .literal hp
                by_cases hlt : na < nb
                · have hnle : ¬ nb ≤ na := by omega
                  simpa [hlt, hnle, qualifyExprF] using hsub
                · have hle : nb ≤ na := by omega
                  simpa [hlt, hle, qualifyExprF] using hsub
              obtain ⟨_, wF, evF, htvrF⟩ := eval_wrapBool_poly fc fL fM hfL hfM hwb evCond hbv htok
              exact ⟨max (max da db) 3, wF, hb', (ext01.trans ext1a).trans (extab.trans extb'), evF, htvrF⟩
  exact hgo _ _ _ (fun r _ => by cases r <;> rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) hprim

/-- **Constructive Forward Simulation of `TypedLower.tPrimE`** (all 16 `Nat` primitives). -/
theorem eval_tPrimE_complete {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F)
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {op : Prim} {as : List Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (hnoWord : op.isWord = false)
    (hvm : TVarMapNatCore vm)
    (hfreshVm : NamesBelow (vm.map (fun p => p.2.1)) st.nextLocal)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hcov : ArgsCovered vm locals as)
    (htarg : isNatCoreRep target = true)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm op as target st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (heval : evalRhs P ρ (.prim op as) = .ok v)
    (hlim : ValWithinLimit v)
    (htok : FwdTargetOk P cert (scanFeatures P) target v) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target v w := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  cases op with
  | word _ _ => simp [Prim.isWord] at hnoWord
  | arr _ =>
    dsimp only [tPrimE] at hprim
    exact False.elim (tLift_throw_false_fwd _ (fun r _ => by cases r <;> rfl) hprim)
  | natDiv =>
    dsimp only [tPrimE] at hprim
    cases as with
    | nil =>
      dsimp only at hprim
      exact False.elim (tLift_throw_false_fwd _ (fun r _ => by cases r <;> rfl) hprim)
    | cons a rest =>
      cases rest with
      | nil =>
        dsimp only at hprim
        exact False.elim (tLift_throw_false_fwd _ (fun r _ => by cases r <;> rfl) hprim)
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ =>
          dsimp only at hprim
          exact False.elim (tLift_throw_false_fwd _ (fun r _ => by cases r <;> rfl) hprim)
        | nil =>
          dsimp only at hprim
          obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
          obtain ⟨na, nb, rfl, rfl, hok⟩ := prim_natOp2_inv rfl hpr
          simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hok
          have hdivEq : (if (nb == 0) = true then 0 else na / nb) = na / nb := by
            by_cases h0 : nb = 0 <;> simp [h0]
          rw [hdivEq] at hok; subst hok
          exact eval_tDivModE_complete (isMod := false) fc fw hwfCert hdatas hvm hfreshVm henv
            (hcov a (by simp)) (hcov b (by simp)) htarg hprim hdem heA heB htok
  | natMod =>
    dsimp only [tPrimE] at hprim
    cases as with
    | nil =>
      dsimp only at hprim
      exact False.elim (tLift_throw_false_fwd _ (fun r _ => by cases r <;> rfl) hprim)
    | cons a rest =>
      cases rest with
      | nil =>
        dsimp only at hprim
        exact False.elim (tLift_throw_false_fwd _ (fun r _ => by cases r <;> rfl) hprim)
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ =>
          dsimp only at hprim
          exact False.elim (tLift_throw_false_fwd _ (fun r _ => by cases r <;> rfl) hprim)
        | nil =>
          dsimp only at hprim
          obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
          obtain ⟨na, nb, rfl, rfl, hok⟩ := prim_natOp2_inv rfl hpr
          simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hok
          have hmodEq : (if (nb == 0) = true then na else na % nb) = na % nb := by
            by_cases h0 : nb = 0 <;> simp [h0]
          rw [hmodEq] at hok; subst hok
          exact eval_tDivModE_complete (isMod := true) fc fw hwfCert hdatas hvm hfreshVm henv
            (hcov a (by simp)) (hcov b (by simp)) htarg hprim hdem heA heB htok
  | natPred => exact eval_tPrimE_pred fc fw hwfCert hdatas hvm henv hcov htarg hprim hdem heval htok
  | natAdd => exact eval_tPrimE_add fc fw hwfCert hdatas hvm henv hcov htarg hprim hdem heval hlim htok
  | natSub => exact eval_tPrimE_sub fc fw hwfCert hdatas hvm henv hcov htarg hprim hdem heval htok
  | natMul => exact eval_tPrimE_mul fw hwfCert hdatas hvm henv hcov htarg hprim hdem heval hlim htok
  | natPow => exact eval_tPrimE_pow fc fw hwfCert hdatas hvm henv hcov htarg hprim hdem heval hlim htok
  | natGcd => exact eval_tPrimE_gcd fc fw hwfCert hdatas hvm henv hcov htarg hprim hdem heval hlim htok
  | natShl => exact eval_tPrimE_shl fc fw hwfCert hdatas hvm henv hcov htarg hprim hdem heval hlim htok
  | natShr => exact eval_tPrimE_shr fc fw hwfCert hdatas hvm henv hcov htarg hprim hdem heval hlim htok
  | natBeq => exact eval_tPrimE_beq fc fw hwfCert hdatas hvm henv hcov hprim hdem heval htok
  | natBle => exact eval_tPrimE_ble fc fw hwfCert hdatas hvm henv hcov hprim hdem heval htok
  | natBlt => exact eval_tPrimE_blt fc fw hwfCert hdatas hvm henv hcov hprim hdem heval htok
  | natLand =>
    dsimp only [tPrimE] at hprim
    have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fM : (Demand → Demand) → TLowerM Unit),
        (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        (do
          let [a, b] := as | fL (throw s!"{Prim.natLand.name}: arity mismatch")
          let (ea, ra) ← tArgRaw cx vm a
          let (eb, rb) ← tArgRaw cx vm b
          let xa ← coerceE cx ra (.nat natLimit) ea
          let xb ← coerceE cx rb (.nat natLimit) eb
          fM fun d => { d with needU64Bitwise := true }
          if ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then
            let res := callE "UInt8::to_field" [callE "UInt8::raw_and" [xa, xb]]
            coerceE cx (.nat 256) target res
          else
            let res := callE "UInt64::to_field" [callE "UInt64::and" [wordE xa, wordE xb]]
            coerceE cx (.nat natLimit) target res) st = .ok (e, st') →
        ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
          TVR P cert (scanFeatures P) h' target v w := by
      intro fL fM hfL hfM h0
      cases as with
      | nil => simp [hfL] at h0
      | cons a rest =>
        cases rest with
        | nil => simp [hfL] at h0
        | cons b rest2 =>
          cases rest2 with
          | cons _ _ => simp [hfL] at h0
          | nil =>
            obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
            obtain ⟨na, nb, rfl, rfl, hok⟩ := prim_natOp2_inv rfl hpr
            simp only [Prim.sem] at hok; subst hok
            exact eval_tPrimE_bitwise_aux fw hwfCert hdatas hvm henv htarg hdem htok
              "UInt8::raw_and" "UInt64::and" Nat.land a b na nb fM hfM
              (fun x y hx hy => nat_land_lt_two_pow 8 x y hx hy)
              (fun x y hx hy => nat_land_lt_two_pow 56 x y hx hy)
              (fun hu x y h0 hx hy => ⟨1, by omega, hu.u8_raw_and_mk x y h0 hx hy⟩)
              (fun hu x y wa wb h0 hwa hwb => hu.u64_and_mk x y wa wb h0 hwa hwb)
              qualifyName_u8_raw_and qualifyName_u64_and
              (hcov a (by simp)) (hcov b (by simp)) heA heB rfl h0
    exact hgo _ _ (fun r _ => by cases r <;> rfl) (fun _ _ => rfl) hprim
  | natLor =>
    dsimp only [tPrimE] at hprim
    have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fM : (Demand → Demand) → TLowerM Unit),
        (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        (do
          let [a, b] := as | fL (throw s!"{Prim.natLor.name}: arity mismatch")
          let (ea, ra) ← tArgRaw cx vm a
          let (eb, rb) ← tArgRaw cx vm b
          let xa ← coerceE cx ra (.nat natLimit) ea
          let xb ← coerceE cx rb (.nat natLimit) eb
          fM fun d => { d with needU64Bitwise := true }
          if ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then
            let res := callE "UInt8::to_field" [callE "UInt8::raw_or" [xa, xb]]
            coerceE cx (.nat 256) target res
          else
            let res := callE "UInt64::to_field" [callE "UInt64::or" [wordE xa, wordE xb]]
            coerceE cx (.nat natLimit) target res) st = .ok (e, st') →
        ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
          TVR P cert (scanFeatures P) h' target v w := by
      intro fL fM hfL hfM h0
      cases as with
      | nil => simp [hfL] at h0
      | cons a rest =>
        cases rest with
        | nil => simp [hfL] at h0
        | cons b rest2 =>
          cases rest2 with
          | cons _ _ => simp [hfL] at h0
          | nil =>
            obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
            obtain ⟨na, nb, rfl, rfl, hok⟩ := prim_natOp2_inv rfl hpr
            simp only [Prim.sem] at hok; subst hok
            exact eval_tPrimE_bitwise_aux fw hwfCert hdatas hvm henv htarg hdem htok
              "UInt8::raw_or" "UInt64::or" Nat.lor a b na nb fM hfM
              (fun x y hx hy => nat_lor_lt_two_pow 8 x y hx hy)
              (fun x y hx hy => nat_lor_lt_two_pow 56 x y hx hy)
              (fun hu x y h0 hx hy => ⟨1, by omega, hu.u8_raw_or_mk x y h0 hx hy⟩)
              (fun hu x y wa wb h0 hwa hwb => hu.u64_or_mk x y wa wb h0 hwa hwb)
              qualifyName_u8_raw_or qualifyName_u64_or
              (hcov a (by simp)) (hcov b (by simp)) heA heB rfl h0
    exact hgo _ _ (fun r _ => by cases r <;> rfl) (fun _ _ => rfl) hprim
  | natXor =>
    dsimp only [tPrimE] at hprim
    have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fM : (Demand → Demand) → TLowerM Unit),
        (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        (do
          let [a, b] := as | fL (throw s!"{Prim.natXor.name}: arity mismatch")
          let (ea, ra) ← tArgRaw cx vm a
          let (eb, rb) ← tArgRaw cx vm b
          let xa ← coerceE cx ra (.nat natLimit) ea
          let xb ← coerceE cx rb (.nat natLimit) eb
          fM fun d => { d with needU64Bitwise := true }
          if ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then
            let res := callE "UInt8::to_field" [callE "UInt8::raw_xor" [xa, xb]]
            coerceE cx (.nat 256) target res
          else
            let res := callE "UInt64::to_field" [callE "UInt64::xor" [wordE xa, wordE xb]]
            coerceE cx (.nat natLimit) target res) st = .ok (e, st') →
        ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
          TVR P cert (scanFeatures P) h' target v w := by
      intro fL fM hfL hfM h0
      cases as with
      | nil => simp [hfL] at h0
      | cons a rest =>
        cases rest with
        | nil => simp [hfL] at h0
        | cons b rest2 =>
          cases rest2 with
          | cons _ _ => simp [hfL] at h0
          | nil =>
            obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
            obtain ⟨na, nb, rfl, rfl, hok⟩ := prim_natOp2_inv rfl hpr
            simp only [Prim.sem] at hok; subst hok
            exact eval_tPrimE_bitwise_aux fw hwfCert hdatas hvm henv htarg hdem htok
              "UInt8::raw_xor" "UInt64::xor" Nat.xor a b na nb fM hfM
              (fun x y hx hy => nat_xor_lt_two_pow 8 x y hx hy)
              (fun x y hx hy => nat_xor_lt_two_pow 56 x y hx hy)
              (fun hu x y h0 hx hy => ⟨0, by omega, hu.u8_raw_xor_mk x y h0 hx hy⟩)
              (fun hu x y wa wb h0 hwa hwb => hu.u64_xor_mk x y wa wb h0 hwa hwb)
              qualifyName_u8_raw_xor qualifyName_u64_xor
              (hcov a (by simp)) (hcov b (by simp)) heA heB rfl h0
    exact hgo _ _ (fun r _ => by cases r <;> rfl) (fun _ _ => rfl) hprim

end ForwardCore2

end IxCC.AiurBackend.TypedForward
