import IxCCAiur.TypedForward.Prim

set_option linter.unusedTactic false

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
  (BytesRep VR VRs EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN EvalCapArgs
   firstPerKey_nil_find?)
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

/-! #### `Lower.projE`, `OffsFwdRel`, `tRhsE` (non-call), and `tCaseE` Forward Simulation -/

omit [Field F] [DecidableEq F] in
private theorem matchListWith_map {α β : Type}
    {matchOne : β → SourceValue F → Except EvalError (Option (Environment F Nat))}
    {f : α → β} :
    ∀ (xs : List α) (vals : List (SourceValue F)),
      matchListWith matchOne (xs.map f) vals =
      matchListWith (fun a v => matchOne (f a) v) xs vals
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, v :: vs => by
    simp only [List.map_cons, matchListWith, bind, Except.bind]
    cases matchOne (f x) v with
    | error e => rfl
    | ok res =>
      cases res with
      | none => rfl
      | some b => simp only [matchListWith_map xs vs]

omit [Field F] in
private theorem matchListWith_attach_eq {world : World F} {h : Heap F} :
    ∀ (pats : List (Aiur.Generic.Pattern F)) (vals : List (SourceValue F)),
      matchListWith (fun pat val => matchPatternWith world.constant world.constDepth [] h pat.val val)
        pats.attach vals =
      matchListWith (World.matchPattern world [] h) pats vals
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, v :: vs => by
    simp only [List.attach_cons, matchListWith, World.matchPattern, bind, Except.bind]
    cases matchPatternWith world.constant world.constDepth [] h p v with
    | error e => rfl
    | ok res =>
      cases res with
      | none => rfl
      | some b =>
        rw [matchListWith_map]
        simp only [matchListWith_attach_eq ps vs, World.matchPattern]

omit [Field F] in
private theorem matchListWith_projPats {world : World F} {h : Heap F} {nm : String} :
    ∀ (off n i : Nat) (ws : List (SourceValue F)) (w : SourceValue F),
      ws.length = n →
      i < n →
      ws[i]? = some w →
      matchListWith (fun p v => world.matchPattern [] h p v)
        ((List.range n).map fun j => if off + j = off + i then Aiur.Generic.Pattern.bind nm else .wildcard)
        ws = .ok (some [(nm, w)])
  | _, 0, _, _, _, _, hi, _ => by omega
  | off, n + 1, 0, [], _, hlen, _, _ => by simp at hlen
  | off, n + 1, 0, w0 :: wt, w, hlen, _, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, ↓reduceIte, Function.comp_def, matchListWith, bind, Except.bind]
    have hhead : world.matchPattern [] h (.bind nm) w0 = .ok (some [(nm, w0)]) := by
      simp [World.matchPattern, matchPatternWith, pure, Except.pure]
    simp only [hhead]
    have hwild : ∀ (k : Nat) (xs : List (SourceValue F)), xs.length = k →
        matchListWith (fun p v => world.matchPattern [] h p v) (List.replicate k Aiur.Generic.Pattern.wildcard) xs = .ok (some []) := by
      intro k
      induction k with
      | zero => intro xs hxs; cases xs with | nil => rfl | cons _ _ => simp at hxs
      | succ k ih =>
        intro xs hxs
        cases xs with
        | nil => simp at hxs
        | cons x xt =>
          have hw0 : world.matchPattern [] h .wildcard x = .ok (some []) := by
            simp [World.matchPattern, matchPatternWith, pure, Except.pure]
          simp only [List.replicate_succ, matchListWith, bind, Except.bind, hw0]
          rw [ih xt (by simpa using hxs)]
          rfl
    have hmap : List.map (fun x => if off + (x + 1) = off then (Aiur.Generic.Pattern.bind nm : Aiur.Generic.Pattern F) else .wildcard) (List.range n) =
        List.replicate n .wildcard := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        simp
    rw [hmap, hwild n wt (by simpa using hlen)]
    rfl
  | off, n + 1, i + 1, [], _, hlen, _, _ => by simp at hlen
  | off, n + 1, i + 1, w0 :: wt, w, hlen, hi, hget => by
    simp only [List.getElem?_cons_succ] at hget
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hne : off + 0 ≠ off + (i + 1) := by omega
    simp only [hne, ↓reduceIte, Function.comp_def, matchListWith, bind, Except.bind]
    have hhead : world.matchPattern [] h .wildcard w0 = .ok (some []) := by
      simp [World.matchPattern, matchPatternWith, pure, Except.pure]
    simp only [hhead]
    have hrew : (fun x => if off + (x + 1) = off + (i + 1) then (Aiur.Generic.Pattern.bind nm : Aiur.Generic.Pattern F) else .wildcard) =
        (fun x => if (off + 1) + x = (off + 1) + i then Aiur.Generic.Pattern.bind nm else .wildcard) := by
      funext x
      have : (off + (x + 1) = off + (i + 1)) ↔ ((off + 1) + x = (off + 1) + i) := by omega
      simp only [this]
    rw [hrew, matchListWith_projPats (off + 1) n i wt w (by simpa using hlen) (by omega) hget]
    rfl

omit [Field F] in
private theorem matchListWith_replicate_wild {world : World F} {h : Heap F} :
    ∀ {n : Nat} {ws : List (SourceValue F)}, ws.length = n →
      matchListWith (fun p v => world.matchPattern [] h p v) (List.replicate n Aiur.Generic.Pattern.wildcard) ws = .ok (some [])
  | 0, [], _ => rfl
  | 0, _ :: _, hlen => by simp at hlen
  | _ + 1, [], hlen => by simp at hlen
  | n + 1, w0 :: wt, hlen => by
    have hw0 : world.matchPattern [] h .wildcard w0 = .ok (some []) := by
      simp [World.matchPattern, matchPatternWith, pure, Except.pure]
    simp only [List.replicate_succ, matchListWith, bind, Except.bind, hw0]
    rw [matchListWith_replicate_wild (by simpa using hlen)]
    rfl

omit [DecidableEq F] in
private theorem VRs_getElem?_some {P : Program} {e be : String} {h : Heap F} :
    ∀ {i : Nat} {vs : List Fir.Val} {ps : List (SourceValue F)} {v : Fir.Val},
      VRs P e be h vs ps → vs[i]? = some v →
      ∃ p addr w, ps[i]? = some p ∧ p = .ptr (.enum e) addr ∧ h[addr]? = some w ∧ VR P e be h v w
  | _, [], [], _, .nil, hget => by simp at hget
  | 0, _ :: _, _ :: _, _, .cons atAddr hd _, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    exact ⟨_, _, _, rfl, rfl, atAddr, hd⟩
  | i + 1, _ :: _, _ :: _, _, .cons _ _ tl, hget =>
    VRs_getElem?_some (i := i) tl (by simpa using hget)

omit [DecidableEq F] in
private theorem VRs_length_eq {P : Program} {e be : String} {h : Heap F} :
    ∀ {vs : List Fir.Val} {ps : List (SourceValue F)},
      VRs P e be h vs ps → ps.length = vs.length
  | _, _, .nil => rfl
  | _, _, .cons _ _ tl => congrArg Nat.succ (VRs_length_eq tl)

/-- Constructive forward simulation of `Lower.projE` on `Obj` values. -/
theorem eval_projE_fwd (fc : FieldCompatible64 F) {P : Program} {world : World F} {d : Nat}
    {locals : Environment F Nat} {h : Heap F} {nx : String} {c : CtorKey} {i : Nat}
    {vx fv : Fir.Val} {fs : List Fir.Val} {wx : SourceValue F}
    (hkeys : (P.ctors.map (·.key)).Nodup)
    (hloc : locals.find? (·.1 == nx) = some (nx, wx))
    (hvr : VR P objQName bytesQName h vx wx)
    (has : vx.asCtor P.known = some (c, fs))
    (hfi : fs[i]? = some fv) :
    ∃ wf, EvalExprN world d [] locals (qualifyExprF F (Lower.projE ⟨P⟩ nx c i)) h wf h ∧
      VR P objQName bytesQName h fv wf := by
  unfold Lower.projE
  cases hvr with
  | @ctor cInfo idx entry fs0 ps atIdx keyEq arityEq hvs =>
    simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    have hce : Lower.ctorEntry? P cInfo.key = some (idx, entry) :=
      keyEq ▸ ctorEntry?_complete hkeys atIdx
    have hiLt : i < entry.arity := by
      have : i < fs0.length := by
        cases hlt : decide (i < fs0.length) with
        | true => exact decide_eq_true_eq.mp hlt
        | false =>
          rw [List.getElem?_eq_none (by have := decide_eq_false_iff_not.mp hlt; omega)] at hfi
          cases hfi
      omega
    obtain ⟨p, addr, wf, hpi, rfl, haddr, hvrF⟩ := VRs_getElem?_some hvs hfi
    have hpsLen : ps.length = entry.arity := (VRs_length_eq hvs).trans arityEq
    have hce' : (Lower.Cx.mk P).ctorEntry? cInfo.key = some (idx, entry) := hce
    simp only [hce', hiLt, ↓reduceIte, List.cons_append, List.isEmpty_cons, Bool.false_eq_true]
    refine ⟨wf, ?_, hvrF⟩
    simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    have hmp : world.matchPattern [] h
        (qualifyPatF F (pC (ctorNameOf idx entry.key)
          ((List.range entry.arity).map fun j => if j = i then Aiur.Generic.Pattern.bind "q" else .wildcard)))
        (.construct objQName (ctorNameOf idx cInfo.key) ps) =
        .ok (some [("q", .ptr (.enum objQName) addr)]) := by
      have hmapP :
          ((List.range entry.arity).map fun x =>
            (qualifyPat (if x = i then Aiur.Generic.Pattern.bind "q" else .wildcard)).map (Nat.cast : Nat → F)) =
          ((List.range entry.arity).map fun j => if 0 + j = 0 + i then Aiur.Generic.Pattern.bind "q" else .wildcard) := by
        simp only [Nat.zero_add]
        congr 1; funext j; split <;> simp [qualifyPat, Aiur.Generic.Pattern.map]
      simp only [qualifyPatF, pC, objTy, qualifyPat, qualifyTy, qualifyName_obj,
        Aiur.Generic.Pattern.map, List.map_map, Function.comp_def, List.map_nil]
      rw [hmapP, keyEq]
      simp only [World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.subst,
        Aiur.Generic.Ty.toCore, List.map_nil, Instance.symbol, List.isEmpty_nil,
        List.length_map, List.length_range, hpsLen, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      rw [matchListWith_attach_eq]
      exact matchListWith_projPats 0 entry.arity i ps (.ptr (.enum objQName) addr) hpsLen hiLt hpi
    have evLoad : EvalExprN world d [] ([("q", .ptr (.enum objQName) addr)] ++ locals)
        (qualifyExprF F (.load (vE "q"))) h wf h := by
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      exact .load (value := .ptr (.enum objQName) addr) (.var (by simp))
        (by simp [loadValue, haddr, VR.type_eq hvrF, bind, Except.bind, pure, Except.pure])
    refine EvalExprN.matchValue (.var hloc) ?_ evLoad
    rw [map_qualifyArmsF_fwd]
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind, hmp]
    rfl
  | @nat n hnLim =>
    cases n with
    | zero =>
      simp only [Fir.Val.asCtor] at has
      cases hk : P.known.natZero with
      | none => simp [hk] at has
      | some kz =>
        simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at has
        obtain ⟨_, rfl⟩ := has
        simp at hfi
    | succ m =>
      have hpos : 0 < m + 1 := Nat.succ_pos m
      simp only [Fir.Val.asCtor] at has
      cases hk : P.known.natSucc with
      | none => simp [hk] at has
      | some ks =>
        simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at has
        obtain ⟨rfl, rfl⟩ := has
        cases i with
        | succ _ => simp at hfi
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hfi
          subst hfi
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
          have hneN : ∀ (idx : Nat) (e : Lam.CtorInfo),
              world.matchPattern [] h
                (qualifyPatF F (pC (ctorNameOf idx e.key)
                  ((List.range e.arity).map fun j => if j = 0 then .bind "q" else .wildcard)))
                (.construct objQName "N" [.field ((m + 1 : Nat) : F)]) = .ok none := by
            intro idx e
            have hne := Lower.ctorNameOf_ne_N idx e.key
            simp [qualifyPatF, qualifyPat, pC, objTy, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
              World.matchPattern, matchPatternWith, constructorName,
              Aiur.Generic.Ty.toCore, bne_iff_ne.mpr hne.symm, pure, Except.pure]
          have hnatHit : world.matchPattern [] h (qualifyPatF F (pN (.bind "q")))
              (.construct objQName "N" [.field ((m + 1 : Nat) : F)]) = .ok (some [("q", .field ((m + 1 : Nat) : F))]) := by
            simp [qualifyPatF, qualifyPat, pN, objTy, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
              World.matchPattern, matchPatternWith, constructorName,
              Aiur.Generic.Ty.toCore, Instance.symbol, List.isEmpty_nil,
              matchListWith, bind, Except.bind, pure, Except.pure]
          have evNatBody : EvalExprN world d [] ([("q", .field ((m + 1 : Nat) : F))] ++ locals)
              (qualifyExprF F (matchE (vE "q")
                [(.literal 0, Lower.trapE "Nat.zero has no field"),
                 (.wildcard, natE (subE (vE "q") (litE 1)))]))
              h (.construct objQName "N" [.field (m : F)]) h := by
            simp only [matchE, vE, natE, mk, subE, litE, qualifyExprF, qualifyExpr, qualifyPat,
              qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
              List.map_cons, List.map_nil, Nat.cast_zero, Nat.cast_one]
            have hneF : ((m + 1 : Nat) : F) ≠ (0 : F) := fc.ne_zero_of_pos56 hpos hnLim
            have hsub : ((m + 1 : Nat) : F) - (1 : F) = (m : F) := by
              simp only [Nat.cast_add, Nat.cast_one]; ring
            refine mkF_match_lit_miss hneF (.var (by simp)) ?_
            have evSub : EvalExprN world d [] ([("q", .field ((m + 1 : Nat) : F))] ++ locals)
                (.binary .sub (.var "q") (.literal (1 : F))) h (.field (m : F)) h := by
              rw [← hsub]; exact mkF_sub (.var (by simp)) .literal
            have hinst : instanceName [] objQName (some []) = objQName := rfl
            rw [← hinst]
            exact EvalExprN.construct (world := world) (d := d) (types := [])
              (locals := [("q", .field ((m + 1 : Nat) : F))] ++ locals)
              (name := objQName) (typeArgs := some []) (ctor := "N") (.cons evSub .nil)
          refine ⟨.construct objQName "N" [.field (m : F)], ?_, .nat (by omega)⟩
          cases hce : (Lower.Cx.mk P).ctorEntry? ks with
          | none =>
            simp only [List.nil_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
            refine .matchValue (.var hloc) ?_ evNatBody
            rw [map_qualifyArmsF_fwd]
            simp only [List.map_cons, List.map_nil, SourceSemantics.selectArm, bind, Except.bind, hnatHit]
            rfl
          | some p =>
            rcases p with ⟨idx, entry⟩
            by_cases h0lt : 0 < entry.arity
            · simp only [h0lt, ↓reduceIte, List.cons_append, List.nil_append, List.isEmpty_cons,
                Bool.false_eq_true, matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
              refine .matchValue (.var hloc) ?_ evNatBody
              rw [map_qualifyArmsF_fwd]
              simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind,
                hneN idx entry, hnatHit]
              rfl
            · simp only [h0lt, ↓reduceIte, List.nil_append, List.isEmpty_cons,
                Bool.false_eq_true, matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
              refine .matchValue (.var hloc) ?_ evNatBody
              rw [map_qualifyArmsF_fwd]
              simp only [List.map_cons, List.map_nil, SourceSemantics.selectArm, bind, Except.bind, hnatHit]
              rfl
  | erased => simp [Fir.Val.asCtor] at has
  | str _ => simp [Fir.Val.asCtor] at has

/-- Forward-strong countdown offset invariant: every entry `(x, (baseNm, d))` in `offs`
guarantees that `x` holds `n` in `ρ`, `n + d < natLimit`, AND `baseNm` is bound in `locals`
to `.field ((n + d : Nat) : F)`. -/
def OffsFwdRel (ρ : Env) (locals : Environment F Nat) (offs : OffMap) : Prop :=
  ∀ x baseNm d, offs.lookup x = some (baseNm, d) →
    ∃ n, ρ.get? x = some (.lit (.nat n)) ∧ n + d < natLimit ∧
      locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + d : Nat) : F))

omit [DecidableEq F] in
theorem OffsFwdRel.nil {ρ : Env} {locals : Environment F Nat} :
    OffsFwdRel ρ locals [] := fun _ _ _ hl => by cases hl

omit [DecidableEq F] in
theorem OffsFwdRel.cons_unused {ρ : Env} {locals : Environment F Nat} {offs : OffMap}
    {nm : String} {w0 : SourceValue F}
    (h : OffsFwdRel ρ locals offs) (hfresh : nm ∉ offs.map (fun p => p.2.1)) :
    OffsFwdRel ρ ((nm, w0) :: locals) offs := by
  intro x baseNm d hl
  obtain ⟨n, hρ, hlt, hloc⟩ := h x baseNm d hl
  have hmem : baseNm ∈ offs.map (fun p => p.2.1) :=
    List.mem_map.mpr ⟨(x, (baseNm, d)), mem_of_lookup_eq_some_fwd hl, rfl⟩
  have hne : nm ≠ baseNm := fun heq => hfresh (heq ▸ hmem)
  exact ⟨n, hρ, hlt, by simp [beq_false_of_ne hne, hloc]⟩

private theorem lookup_filter_ne_inv_fwd {α : Type} {offs : List (Var × α)} {x y : Var} {v : α}
    (h : (offs.filter (·.1 != x)).lookup y = some v) :
    y ≠ x ∧ offs.lookup y = some v := by
  induction offs with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k, a⟩
    simp only [List.filter_cons] at h
    by_cases hkx : (k != x) = true
    · simp only [hkx, ↓reduceIte, List.lookup] at h ⊢
      by_cases hyk : (y == k) = true
      · simp only [hyk, Option.some.injEq] at h ⊢
        subst h
        exact ⟨(beq_iff_eq.mp hyk) ▸ (bne_iff_ne.mp hkx), rfl⟩
      · have hykf : (y == k) = false := Bool.eq_false_iff.mpr hyk
        simp only [hykf] at h ⊢
        exact ih h
    · have hkxf : (k != x) = false := Bool.eq_false_iff.mpr hkx
      simp only [hkxf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hne, hl⟩ := ih h
      have hkx' : k = x := by simpa using hkxf
      exact ⟨hne, by simp [List.lookup, beq_false_of_ne (hkx' ▸ hne), hl]⟩

omit [DecidableEq F] in
theorem OffsFwdRel.update {ρ : Env} {locals : Environment F Nat} {offs : OffMap}
    {x : Var} {nx : String} {v : Fir.Val} {w1 : SourceValue F} {xOff? : Option (String × Nat)}
    (h : OffsFwdRel ρ locals offs)
    (hfreshOld : nx ∉ offs.map (fun p => p.2.1))
    (hnew : ∀ baseNm d, xOff? = some (baseNm, d) →
      nx ≠ baseNm ∧
      ∃ n, v = .lit (.nat n) ∧ n + d < natLimit ∧
        locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + d : Nat) : F))) :
    OffsFwdRel (ρ.insert x v) ((nx, w1) :: locals)
      (match xOff? with
       | some off => (x, off) :: offs.filter (·.1 != x)
       | none => offs.filter (·.1 != x)) := by
  have hfilt : ∀ y baseNm d, (offs.filter (·.1 != x)).lookup y = some (baseNm, d) →
      ∃ n, (ρ.insert x v).get? y = some (.lit (.nat n)) ∧ n + d < natLimit ∧
        ((nx, w1) :: locals).find? (·.1 == baseNm) = some (baseNm, .field ((n + d : Nat) : F)) := by
    intro y baseNm d hl
    obtain ⟨hne, hlOld⟩ := lookup_filter_ne_inv_fwd hl
    obtain ⟨n, hρ, hlt, hloc⟩ := h y baseNm d hlOld
    have hmem : baseNm ∈ offs.map (fun p => p.2.1) :=
      List.mem_map.mpr ⟨(y, (baseNm, d)), mem_of_lookup_eq_some_fwd hlOld, rfl⟩
    have hneNx : nx ≠ baseNm := fun heq => hfreshOld (heq ▸ hmem)
    exact ⟨n, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hne)]; exact hρ, hlt,
      by simp [beq_false_of_ne hneNx, hloc]⟩
  cases xOff? with
  | none => exact hfilt
  | some off =>
    rcases off with ⟨b0, d0⟩
    intro y baseNm d hl
    by_cases hyx : y = x
    · subst hyx
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      obtain ⟨hneNx, n, rfl, hlt, hloc⟩ := hnew b0 d0 rfl
      exact ⟨n, Src.NatMap.get?_insert_self ρ y _, hlt,
        by simp [beq_false_of_ne hneNx, hloc]⟩
    · simp only [List.lookup, beq_false_of_ne hyx] at hl
      exact hfilt y baseNm d hl

private theorem get?_bindAll_not_mem_fwd {ρ : Env} {y : Var} :
    ∀ {ps : List Var} {vs : List Fir.Val},
      y ∉ ps → (Fir.bindAll ρ ps vs).get? y = ρ.get? y
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: pt, v :: vt, hni => by
    simp only [List.mem_cons, not_or] at hni
    simp only [Fir.bindAll]
    rw [get?_bindAll_not_mem_fwd hni.2, FirFacts.get?_insert_ne ρ v (Ne.symm hni.1)]

omit [DecidableEq F] in
theorem OffsFwdRel.of_initOffs {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {fsh : FunShapes} :
    ∀ {ps : List Var} {pns : List String} {vs : List Fir.Val} {ws : List (SourceValue F)}
      {ρ : Env} {base : Environment F Nat},
      ps.Nodup →
      ps.length = pns.length →
      pns.Nodup →
      (∀ p ∈ pns, p ∉ base.map Prod.fst) →
      TVRs P cert feat h (ps.map fun p => repOf P cert feat (fsh.var p)) vs ws →
      OffsFwdRel (Fir.bindAll ρ ps vs) (base ++ pns.zip ws)
        ((ps.zip (pns.zip (ps.map fun p => repOf P cert feat (fsh.var p)))).filterMap
          fun (p, nm, r) => match r with | .nat _ => some (p, (nm, 0)) | _ => none) := by
  intro ps
  induction ps with
  | nil =>
    intro pns vs ws ρ base _ _ _ _ _ x baseNm d hl
    cases hl
  | cons x xs ih =>
    intro pns vs ws ρ base hpsNd hlen hpnsNd hdisjB htvrs
    cases pns with
    | nil => simp at hlen
    | cons pn pnt =>
      cases htvrs with
      | @cons _ _ v vs' w ws' hvr htl =>
        rw [List.nodup_cons] at hpsNd hpnsNd
        have hlen' : xs.length = pnt.length := by simpa using hlen
        have hpnDisjB : pn ∉ base.map Prod.fst := hdisjB pn List.mem_cons_self
        have hnoneBase : base.find? (·.1 == pn) = none := by
          rw [List.find?_eq_none]
          intro p hp; simp only [beq_iff_eq]; intro heq
          exact hpnDisjB (List.mem_map.mpr ⟨p, hp, heq⟩)
        have hdisjB' : ∀ p ∈ pnt, p ∉ (base ++ [(pn, w)]).map Prod.fst := by
          intro p hp hmem
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hmem
          rcases hmem with hb | rfl
          · exact hdisjB p (List.mem_cons_of_mem _ hp) hb
          · exact hpnsNd.1 hp
        have htail := ih (ρ := ρ.insert x v) (base := base ++ [(pn, w)])
          hpsNd.2 hlen' hpnsNd.2 hdisjB' htl
        have htail' : OffsFwdRel (Fir.bindAll (ρ.insert x v) xs vs') (base ++ (pn, w) :: pnt.zip ws')
            ((xs.zip (pnt.zip (xs.map fun p => repOf P cert feat (fsh.var p)))).filterMap
              fun (p, nm, r) => match r with | .nat _ => some (p, (nm, 0)) | _ => none) := by
          simpa [List.append_assoc] using htail
        simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, Fir.bindAll]
        cases hr : repOf P cert feat (fsh.var x) with
        | nat b =>
          simp only []
          intro y baseNm d hl
          by_cases hyx : y = x
          · subst hyx
            simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
            obtain ⟨rfl, rfl⟩ := hl
            dsimp only at hvr
            rw [hr] at hvr
            obtain ⟨n, _, hn, rfl, rfl⟩ := TVR_nat_inv hvr
            refine ⟨n, ?_, by omega, ?_⟩
            · rw [get?_bindAll_not_mem_fwd hpsNd.1, Src.NatMap.get?_insert_self]
            · rw [List.find?_append, hnoneBase]
              simp
          · simp only [List.lookup, beq_false_of_ne hyx] at hl
            exact htail' y baseNm d hl
        | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
          exact htail'

/-- Forward builder for private `TypedLower.stepDownNat` (inlined polymorphically). -/
private theorem eval_stepDownNat_poly {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {offs : OffMap} {ρ : Env} {locals : Environment F Nat} {h : Heap F}
    {x : Var} {nx : String} {rx target : Rep} {n : Nat}
    {e : Lower.Expr} {xOff? : Option (String × Nat)} {st st' : TState}
    (hoffs : OffsFwdRel ρ locals offs)
    (hρ : ρ.get? x = some (.lit (.nat n)))
    (hpos : 0 < n)
    (_hfn : rx.isFieldNat = true)
    (hnB : n < rx.fieldBound)
    (hnLim : n < natLimit)
    (hloc : locals.find? (·.1 == nx) = some (nx, .field (n : F)))
    (htarg : isNatCoreRep target = true)
    (hdem : DemandLe st'.demand lp.demand)
    (htok : FwdTargetOk P cert (scanFeatures P) target (.lit (.nat (n - 1))))
    (hstep :
      (let cx : TCx := { P, cert, feat := scanFeatures P, sched }
       match offs.lookup x with
       | some (baseNm, d) =>
         if d < 256 then do
           let e ← coerceE cx (.nat rx.fieldBound) target (subE (vE baseNm) (litE (d + 1)))
           let off? := match target with | .nat _ => some (baseNm, d + 1) | _ => none
           return (e, off?)
         else do
           let e ← coerceE cx (.nat rx.fieldBound) target (subE (vE nx) (litE 1))
           let off? := match target with | .nat _ => some (nx, 1) | _ => none
           return (e, off?)
       | none => do
         let e ← coerceE cx (.nat rx.fieldBound) target (subE (vE nx) (litE 1))
         let off? := match target with | .nat _ => some (nx, 1) | _ => none
         return (e, off?)) st = .ok ((e, xOff?), st')) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target (.lit (.nat (n - 1))) w ∧
      (∀ baseNm offD, xOff? = some (baseNm, offD) →
        (n - 1) + offD < natLimit ∧
        locals.find? (·.1 == baseNm) = some (baseNm, .field ((((n - 1) + offD : Nat) : F))) ∧
        (baseNm = nx ∨ baseNm ∈ offs.map (fun p => p.2.1))) := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  have hRunSub : ∀ (baseNm : String) (offD : Nat),
      (n - 1) + offD < natLimit →
      locals.find? (·.1 == baseNm) = some (baseNm, .field ((((n - 1) + offD : Nat) : F))) →
      (baseNm = nx ∨ baseNm ∈ offs.map (fun p => p.2.1)) →
      (do
        let e0 ← coerceE cx (.nat rx.fieldBound) target (subE (vE baseNm) (litE offD))
        let off? := match target with | .nat _ => some (baseNm, offD) | _ => none
        return (e0, off?)) st = .ok ((e, xOff?), st') →
      ∃ d w h', Heap.Extends h h' ∧
        EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        TVR P cert (scanFeatures P) h' target (.lit (.nat (n - 1))) w ∧
        (∀ b0 d0, xOff? = some (b0, d0) →
          (n - 1) + d0 < natLimit ∧
          locals.find? (·.1 == b0) = some (b0, .field ((((n - 1) + d0 : Nat) : F))) ∧
          (b0 = nx ∨ b0 ∈ offs.map (fun p => p.2.1))) := by
    intro baseNm offD hsumLt hlocB hsrc h0
    obtain ⟨e0, s1, hco, hret⟩ := tBind_ok_inv h0
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
    have hsubF : ((((n - 1) + offD : Nat) : F)) - (offD : F) = ((n - 1 : Nat) : F) := by
      simp only [Nat.cast_add]; ring
    have evSub : EvalExprN world 0 [] locals (qualifyExprF F (subE (vE baseNm) (litE offD)))
        h (.field ((n - 1 : Nat) : F)) h := by
      simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      rw [← hsubF]
      exact mkF_sub (.var hlocB) .literal
    obtain ⟨d1, w1, h1, _, ext1, ev1, htvr1⟩ :=
      eval_coerceE_complete fw hwfCert hdatas hco hdem rfl htarg (.nat (by omega)) htok evSub
        (.nat (Nat.lt_min.mpr ⟨by omega, by omega⟩))
    refine ⟨d1, w1, h1, ext1, ev1, htvr1, fun b0 d0 heq => ?_⟩
    cases target with
    | nat _ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨hsumLt, hlocB, hsrc⟩
    | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => cases heq
  cases hlo : offs.lookup x with
  | none =>
    simp only [hlo] at hstep
    exact hRunSub nx 1 (by omega) (by simpa [Nat.sub_add_cancel hpos] using hloc) (Or.inl rfl) hstep
  | some p =>
    rcases p with ⟨baseNm, d⟩
    simp only [hlo] at hstep
    by_cases hd : d < 256
    · simp only [hd, ↓reduceIte] at hstep
      obtain ⟨n', hρ', hsumLt, hlocB⟩ := hoffs x baseNm d hlo
      rw [hρ, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at hρ'
      subst hρ'
      have hmem : baseNm ∈ offs.map (fun q => q.2.1) :=
        List.mem_map.mpr ⟨(x, (baseNm, d)), mem_of_lookup_eq_some_fwd hlo, rfl⟩
      have hEqSum : (n - 1) + (d + 1) = n + d := by omega
      exact hRunSub baseNm (d + 1) (by omega) (by rw [hEqSum]; exact hlocB) (Or.inr hmem) hstep
    · simp only [hd, ↓reduceIte] at hstep
      exact hRunSub nx 1 (by omega) (by simpa [Nat.sub_add_cancel hpos] using hloc) (Or.inl rfl) hstep

/-- Helper: evaluate constructor field expressions for a dedicated `.data d` constructor. -/
private theorem eval_dataCtorFields_complete {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat} {d : Nat} :
    ∀ {as : List Arg} {fl : List Shape} {vs : List Fir.Val} {es : List Lower.Expr}
      {h : Heap F} {st st' : TState},
      TVarMapNatCore vm →
      TEnvRel P cert (scanFeatures P) h fsh vm ρ locals →
      ArgsCovered vm locals as →
      (∀ sh ∈ fl, isNatCoreRep (repOf P cert (scanFeatures P) sh) = true) →
      ((as.zip fl).mapM (m := TLowerM) (fun (a, sh) => do
        let fr := repOf P cert (scanFeatures P) sh
        let ae ← tArgE { P, cert, feat := scanFeatures P, sched } vm a fr
        pure (if dataFieldNeedsPtr P cert (scanFeatures P) d fr then Aiur.Generic.Expr.store ae else ae))) st = .ok (es, st') →
      DemandLe st'.demand lp.demand →
      Fir.evalArgs ρ as = some vs →
      ValsOk cert dummyEnc fl vs →
      ∃ depth ws h', Heap.Extends h h' ∧
        EvalArgsN world depth [] locals (es.map (qualifyExprF F)) h ws h' ∧
        TVRDataFields P cert (scanFeatures P) h' d fl vs ws := by
  intro as
  induction as with
  | nil =>
    intro fl vs es h st st' _ _ _ _ hm _ hev hok
    cases hok with
    | nil =>
      simp only [List.zip_nil_left, List.mapM_nil, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨0, [], h, Heap.Extends.refl _, .nil, .nil⟩
    | cons _ _ =>
      simp [Fir.evalArgs] at hev
  | cons a atail ih =>
    intro fl vs es h st st' hvm henv hcov hflCore hm hdem hev hok
    cases hok with
    | nil =>
      simp only [Fir.evalArgs] at hev
      cases ha : a.eval ρ with
      | none => simp [ha] at hev
      | some va =>
        cases htl : Fir.evalArgs ρ atail with
        | none => simp [ha, htl] at hev
        | some vtl => simp [ha, htl] at hev
    | @cons sh ftl v vtl hvOk htlOk =>
      simp only [Fir.evalArgs] at hev
      cases ha : a.eval ρ with
      | none => simp [ha] at hev
      | some va =>
        cases htl : Fir.evalArgs ρ atail with
        | none => simp [ha, htl] at hev
        | some vtl' =>
          simp only [ha, htl, Option.some.injEq, List.cons.injEq] at hev
          obtain ⟨rfl, rfl⟩ := hev
          simp only [List.zip_cons_cons, List.mapM_cons] at hm
          obtain ⟨eHead, s1, hstep1, hrest⟩ := tBind_ok_inv hm
          obtain ⟨eTail, s2, hstep2, hret⟩ := tBind_ok_inv hrest
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
          obtain ⟨rfl, rfl⟩ := hret
          obtain ⟨ae, s1', hargE, hret1⟩ := tBind_ok_inv hstep1
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret1
          obtain ⟨rfl, rfl⟩ := hret1
          have hdemRest : ∀ {xs : List (Arg × Shape)} {sA sB : TState} {ys : List Lower.Expr},
              (xs.mapM (m := TLowerM) (fun (a, sh) => do
                let fr := repOf P cert (scanFeatures P) sh
                let ae ← tArgE { P, cert, feat := scanFeatures P, sched } vm a fr
                pure (if dataFieldNeedsPtr P cert (scanFeatures P) d fr then Aiur.Generic.Expr.store ae else ae))) sA = .ok (ys, sB) →
              DemandLe sA.demand sB.demand := by
            intro xs
            induction xs with
            | nil =>
              intro sA sB ys h0
              simp only [List.mapM_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
              obtain ⟨_, rfl⟩ := h0; exact DemandLe.refl _
            | cons p ptl ihx =>
              intro sA sB ys h0
              simp only [List.mapM_cons] at h0
              obtain ⟨_, sX, hx1, h0⟩ := tBind_ok_inv h0
              obtain ⟨_, sY, hx2, h0⟩ := tBind_ok_inv h0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
              obtain ⟨_, rfl⟩ := h0
              obtain ⟨_, sX', hxA, hxR⟩ := tBind_ok_inv hx1
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hxR
              obtain ⟨_, rfl⟩ := hxR
              exact (tArgE_spec hxA).1.demand.trans (ihx hx2)
          have hdem1 : DemandLe s1'.demand lp.demand := (hdemRest hstep2).trans hdem
          have hshCore : isNatCoreRep (repOf P cert (scanFeatures P) sh) = true :=
            hflCore sh List.mem_cons_self
          obtain ⟨_, d1, w1, h1, ext1, ev1, htvr1⟩ :=
            eval_tArgE_complete fw hwfCert hdatas hvm henv (hcov a (by simp)) hshCore hargE hdem1 ha
              (FwdTargetOk.of_valOk hvOk)
          by_cases hptr : dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh) = true
          · simp only [hptr, ↓reduceIte, List.map_cons]
            let h1s := h1 ++ [w1]
            have ext1s : Heap.Extends h1 h1s := Heap.Extends.snoc h1 w1
            have haddr : h1s[h1.length]? = some w1 := by simp [h1s]
            obtain ⟨d2, ws2, h2, ext2, ev2, htvr2⟩ :=
              ih hvm (henv.extend (ext1.trans ext1s)) (fun a' ha' => hcov a' (List.mem_cons_of_mem _ ha'))
                (fun s hs => hflCore s (List.mem_cons_of_mem _ hs)) hstep2 hdem htl htlOk
            refine ⟨max d1 d2, .ptr w1.type h1.length :: ws2, h2, (ext1.trans ext1s).trans ext2, ?_, ?_⟩
            · have evStore : EvalExprN world (max d1 d2) [] locals (qualifyExprF F (.store ae)) h
                  (.ptr w1.type h1.length) h1s := by
                simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                exact .store (ev1.mono (Nat.le_max_left _ _))
              exact .cons evStore (ev2.mono (Nat.le_max_right _ _))
            · exact .consPtr hptr (ext2.getElem?_eq haddr) (htvr1.extend (ext1s.trans ext2)) htvr2
          · have hptrF : dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh) = false :=
              Bool.eq_false_iff.mpr hptr
            simp only [hptrF, Bool.false_eq_true, ↓reduceIte, List.map_cons]
            obtain ⟨d2, ws2, h2, ext2, ev2, htvr2⟩ :=
              ih hvm (henv.extend ext1) (fun a' ha' => hcov a' (List.mem_cons_of_mem _ ha'))
                (fun s hs => hflCore s (List.mem_cons_of_mem _ hs)) hstep2 hdem htl htlOk
            refine ⟨max d1 d2, w1 :: ws2, h2, ext1.trans ext2,
              .cons (ev1.mono (Nat.le_max_left _ _)) (ev2.mono (Nat.le_max_right _ _)),
              .consInline hptrF (htvr1.extend ext2) htvr2⟩

/-- Helper: evaluate constructor field expressions for `.obj` (`as.mapM (fun a => .store <$> tArgE a .obj)`). -/
private theorem eval_objCtorFields_complete {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat} :
    ∀ {as : List Arg} {vs : List Fir.Val} {es : List Lower.Expr}
      {h : Heap F} {st st' : TState},
      TVarMapNatCore vm →
      TEnvRel P cert (scanFeatures P) h fsh vm ρ locals →
      ArgsCovered vm locals as →
      (as.mapM (m := TLowerM) (fun a => do pure (Aiur.Generic.Expr.store (← tArgE { P, cert, feat := scanFeatures P, sched } vm a .obj)))) st = .ok (es, st') →
      DemandLe st'.demand lp.demand →
      Fir.evalArgs ρ as = some vs →
      ∃ depth ps h', Heap.Extends h h' ∧
        EvalArgsN world depth [] locals (es.map (qualifyExprF F)) h ps h' ∧
        VRs P objQName bytesQName h' vs ps := by
  intro as
  induction as with
  | nil =>
    intro vs es h st st' _ _ _ hm _ hev
    simp only [Fir.evalArgs, Option.some.injEq] at hev; subst hev
    simp only [List.mapM_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨0, [], h, Heap.Extends.refl _, .nil, .nil⟩
  | cons a atail ih =>
    intro vs es h st st' hvm henv hcov hm hdem hev
    simp only [Fir.evalArgs] at hev
    cases ha : a.eval ρ with
    | none => simp [ha] at hev
    | some va =>
      cases htl : Fir.evalArgs ρ atail with
      | none => simp [ha, htl] at hev
      | some vtl =>
        simp only [ha, htl, Option.some.injEq] at hev; subst hev
        simp only [List.mapM_cons] at hm
        obtain ⟨eHead, s1, hstep1, hrest⟩ := tBind_ok_inv hm
        obtain ⟨eTail, s2, hstep2, hret⟩ := tBind_ok_inv hrest
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
        obtain ⟨rfl, rfl⟩ := hret
        obtain ⟨ae, s1', hargE, hret1⟩ := tBind_ok_inv hstep1
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret1
        obtain ⟨rfl, rfl⟩ := hret1
        have hdemRest : ∀ {xs : List Arg} {sA sB : TState} {ys : List Lower.Expr},
            (xs.mapM (m := TLowerM) (fun a => do pure (Aiur.Generic.Expr.store (← tArgE { P, cert, feat := scanFeatures P, sched } vm a .obj)))) sA = .ok (ys, sB) →
            DemandLe sA.demand sB.demand := by
          intro xs
          induction xs with
          | nil =>
            intro sA sB ys h0
            simp only [List.mapM_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨_, rfl⟩ := h0; exact DemandLe.refl _
          | cons x xtl ihx =>
            intro sA sB ys h0
            simp only [List.mapM_cons] at h0
            obtain ⟨_, sX, hx1, h0⟩ := tBind_ok_inv h0
            obtain ⟨_, sY, hx2, h0⟩ := tBind_ok_inv h0
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨_, rfl⟩ := h0
            obtain ⟨_, sX', hxA, hxR⟩ := tBind_ok_inv hx1
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hxR
            obtain ⟨_, rfl⟩ := hxR
            exact (tArgE_spec hxA).1.demand.trans (ihx hx2)
        have hdem1 : DemandLe s1'.demand lp.demand := (hdemRest hstep2).trans hdem
        obtain ⟨_, d1, w1, h1, ext1, ev1, htvr1⟩ :=
          eval_tArgE_complete fw hwfCert hdatas hvm henv (hcov a (by simp)) rfl hargE hdem1 ha FwdTargetOk.obj
        have hvr1 : VR P objQName bytesQName h1 va w1 := TVR_obj_inv htvr1
        have hty1 : w1.type = .enum objQName := TVR_type_eq htvr1
        let h1s := h1 ++ [w1]
        have ext1s : Heap.Extends h1 h1s := Heap.Extends.snoc h1 w1
        have haddr : h1s[h1.length]? = some w1 := by simp [h1s]
        obtain ⟨d2, ps2, h2, ext2, ev2, hvrs2⟩ :=
          ih hvm (henv.extend (ext1.trans ext1s)) (fun a' ha' => hcov a' (List.mem_cons_of_mem _ ha')) hstep2 hdem htl
        refine ⟨max d1 d2, .ptr (.enum objQName) h1.length :: ps2, h2, (ext1.trans ext1s).trans ext2, ?_, ?_⟩
        · simp only [List.map_cons]
          have evStore : EvalExprN world (max d1 d2) [] locals (qualifyExprF F (.store ae)) h
              (.ptr (.enum objQName) h1.length) h1s := by
            simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
            rw [← hty1]
            exact .store (ev1.mono (Nat.le_max_left _ _))
          exact .cons evStore (ev2.mono (Nat.le_max_right _ _))
        · exact .cons (ext2.getElem?_eq haddr) (hvr1.extend (ext1s.trans ext2)) hvrs2

/-- Coverage of all FIR variables referenced by a right-hand side `r`. -/
def RhsCovered (vm : TVarMap) (locals : Environment F Nat) : Rhs → Prop
  | .arg a => ArgCovered vm locals a
  | .ctor _ as | .prim _ as | .call _ as => ArgsCovered vm locals as
  | .proj x _ _ => ArgCovered vm locals (.var x)

/-- **Constructive Forward Simulation of `TypedLower.tRhsE`** (all non-`.call` right-hand sides),
simultaneously proving `OffsFwdRel` preservation for the returned `xOff?`. -/
theorem eval_tRhsE_noncall_complete {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F)
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hkeys : (P.ctors.map (·.key)).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {h : Heap F} {r : Rhs} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {xOff? : Option (String × Nat)} {st st' : TState}
    (hnoWord : (match r with | .prim op _ => !op.isWord | _ => true) = true)
    (hvm : TVarMapNatCore vm)
    (hfreshVm : NamesBelow (vm.map (fun p => p.2.1)) st.nextLocal)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hnz : NzRel ρ nz)
    (hoffs : OffsFwdRel ρ locals offs)
    (hloaded : LoadedRel P cert (scanFeatures P) h ρ vm locals loaded)
    (hcov : RhsCovered vm locals r)
    (htarg : isNatCoreRep target = true)
    (hrhs : tRhsE { P, cert, feat := scanFeatures P, sched } vm nz offs loaded r target st = .ok ((e, xOff?), st'))
    (hdem : DemandLe st'.demand lp.demand)
    (heval : evalRhs P ρ r = .ok v)
    (hlim : ValWithinLimit v)
    (htok : FwdTargetOk P cert (scanFeatures P) target v) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      TVR P cert (scanFeatures P) h' target v w ∧
      (∀ baseNm offD, xOff? = some (baseNm, offD) →
        ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
          locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  have hThrow : ∀ {α : Type} (msg : String), (throw msg : Except String α) = .error msg := fun _ => rfl
  cases r with
  | call _ _ => simp [evalRhs] at heval
  | arg a =>
    unfold tRhsE at hrhs
    obtain ⟨ea, s1, hargE, hret⟩ := tBind_ok_inv hrhs
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
    have hevA : a.eval ρ = some v := by
      unfold evalRhs at heval
      exact Fir.Proof.Shape.ofOption_ok heval
    obtain ⟨_, d, w, h', ext, ev, htvr⟩ :=
      eval_tArgE_complete fw hwfCert hdatas hvm henv hcov htarg hargE hdem hevA htok
    refine ⟨d, w, h', ext, ev, htvr, fun baseNm offD hEq => ?_⟩
    cases a with
    | var x =>
      cases target with
      | nat b =>
        obtain ⟨n, hρ, hsum, hloc⟩ := hoffs x baseNm offD hEq
        simp only [Arg.eval, hρ, Option.some.injEq] at hevA
        exact ⟨n, hevA.symm, hsum, hloc⟩
      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => cases hEq
    | lit _ | erased => cases hEq
  | ctor c as =>
    unfold tRhsE at hrhs
    have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fM : (Demand → Demand) → TLowerM Unit),
        (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        (do
          let some (idx, entry) := cx.ctorEntry? c.key
            | fL (throw "constructor is not in the constructor table")
          unless as.length == entry.arity && c.arity == entry.arity do
            fL (throw s!"constructor {ctorNameOf idx entry.key}: arity mismatch")
          let nm := ctorNameOf idx entry.key
          let e0 : Lower.Expr ← match target with
            | .enum ind => pure (.construct (enumName ind) (some []) nm [])
            | .data d => do
              let some D := cx.cert.data? d | fL (throw s!"ctor: unknown data {d}")
              let some (_, fl) := D.ctors.find? (fun (p : CtorKey × List Shape) => p.1 == c.key) | fL (throw s!"ctor {nm}: not in data {d}")
              let fieldExprs ← (as.zip fl).mapM fun (a, sh) => do
                let fr := cx.rep sh
                let ae ← tArgE cx vm a fr
                pure (if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store ae else ae)
              let node : Lower.Expr := .construct (dataName d) (some []) nm fieldExprs
              pure (if dataIsPtr cx.P cx.cert cx.feat d then Aiur.Generic.Expr.store node else node)
            | _ => do
              fM fun d => { d with needObj := true }
              let argEs ← as.mapM fun a => do pure (Aiur.Generic.Expr.store (← tArgE cx vm a .obj))
              coerceE cx .obj target (mk nm argEs)
          return (e0, none)) st = .ok ((e, xOff?), st') →
        ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
          TVR P cert (scanFeatures P) h' target v w ∧
          (∀ baseNm offD, xOff? = some (baseNm, offD) →
            ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
              locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) := by
      intro fL fM hfL hfM h0
      simp only [evalRhs] at heval
      cases hevAs : Fir.evalArgs ρ as with
      | none => simp [hevAs] at heval
      | some vs =>
        simp only [hevAs] at heval
        split at heval
        · rename_i hvsLen
          simp only [Sem.Result.ok.injEq] at heval; subst heval
          cases hce : cx.ctorEntry? c.key with
          | none => simp [hce, hfL] at h0
          | some p =>
            rcases p with ⟨idx, entry⟩
            simp only [hce] at h0
            obtain ⟨atIdx, keyEq⟩ := ctorEntry?_sound hce
            by_cases har : (as.length == entry.arity && c.arity == entry.arity) = true
            · simp only [har, ↓reduceIte, bind, pure] at h0
              simp only [Bool.and_eq_true, beq_iff_eq] at har
              have hvsArity : vs.length = entry.arity := by omega
              -- Split on `target`
              have hObjBranch :
                  (StateT.bind (fM fun d => { d with needObj := true }) fun _ =>
                    StateT.bind (as.mapM (m := TLowerM) fun a =>
                      StateT.bind (tArgE cx vm a .obj) fun ae => StateT.pure (Aiur.Generic.Expr.store ae)) fun argEs =>
                      StateT.bind (coerceE cx .obj target (mk (ctorNameOf idx entry.key) argEs)) fun e0 =>
                        StateT.pure (e0, none)) st = .ok ((e, xOff?), st') →
                  ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
                    TVR P cert (scanFeatures P) h' target (.ctor c vs) w ∧
                    (∀ baseNm offD, xOff? = some (baseNm, offD) →
                      ∃ n, Fir.Val.ctor c vs = .lit (.nat n) ∧ n + offD < natLimit ∧
                        locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) := by
                intro hM0
                obtain ⟨_, s1, hm1, hM1⟩ := tBind_ok_inv hM0
                rw [hfM] at hm1; cases hm1
                obtain ⟨argEs, s2, hmap, hM2⟩ := tBind_ok_inv hM1
                obtain ⟨e0, s3, hco, hret⟩ := tBind_ok_inv hM2
                simp only [StateT.pure] at hret
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
                have hdem2 : DemandLe s2.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
                obtain ⟨d1, ps, h1, ext1, evArgs, hvrs⟩ :=
                  eval_objCtorFields_complete fw hwfCert hdatas hvm henv hcov hmap hdem2 hevAs
                have evCtor : EvalExprN world d1 [] locals
                    (qualifyExprF F (mk (ctorNameOf idx entry.key) argEs)) h
                    (.construct objQName (ctorNameOf idx entry.key) ps) h1 := by
                  simp only [mk, qualifyExprF, qualifyExpr, qualifyName_obj, Aiur.Generic.Expr.map,
                    Option.map_some]
                  rw [map_qualifyExprF_fwd]
                  have hinst : instanceName [] objQName (some []) = objQName := rfl
                  rw [← hinst]
                  exact EvalExprN.construct (world := world) (d := d1) (types := []) (locals := locals)
                    (name := objQName) (typeArgs := some []) (ctor := ctorNameOf idx entry.key) evArgs
                have htvrObj : TVR P cert (scanFeatures P) h1 .obj (.ctor c vs)
                    (.construct objQName (ctorNameOf idx entry.key) ps) := by
                  rw [keyEq]
                  exact .obj (.ctor atIdx keyEq hvsArity hvrs)
                obtain ⟨d2, w2, h2, _, ext2, ev2, htvr2⟩ :=
                  eval_coerceE_complete fw hwfCert hdatas hco hdem rfl htarg hlim htok evCtor htvrObj
                exact ⟨d2, w2, h2, ext1.trans ext2, ev2, htvr2, fun _ _ hbad => by cases hbad⟩
              cases target with
              | «enum» ind =>
                dsimp only at h0
                simp only [StateT.bind, StateT.pure] at h0
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
                obtain ⟨ks, c', henum, hmem, hEqC⟩ := htok.toCoerceTargetOk.enum_inv
                cases hEqC
                have har0 : entry.arity = 0 := by simpa using hvsArity.symm
                refine ⟨0, .construct (enumQName ind) (ctorNameOf idx entry.key) [], h, Heap.Extends.refl _, ?_, ?_, fun _ _ hc => by cases hc⟩
                · simpa [qualifyExprF, qualifyExpr, qualifyName_enumName, Aiur.Generic.Expr.map,
                    instanceName, Instance.symbol] using
                    EvalExprN.construct (world := world) (d := 0) (types := []) (locals := locals)
                      (name := enumQName ind) (typeArgs := some []) (ctor := ctorNameOf idx entry.key) (before := h) .nil
                · rw [keyEq]; exact .enumVal henum hmem atIdx keyEq har0
              | data d =>
                -- Unpack the `do` block for `.data d`
                dsimp only at h0
                cases hD : cx.cert.data? d with
                | none =>
                  simp only [hD] at h0
                  obtain ⟨_, _, herr, _⟩ := tBind_ok_inv h0
                  rw [hfL] at herr; cases herr
                | some D =>
                  cases hfind : D.ctors.find? (fun (p : CtorKey × List Shape) => p.1 == c.key) with
                  | none =>
                    simp only [hD, hfind] at h0
                    obtain ⟨_, _, herr, _⟩ := tBind_ok_inv h0
                    rw [hfL] at herr; cases herr
                  | some cf =>
                    rcases cf with ⟨k', fl⟩
                    have hmemFl : (k', fl) ∈ D.ctors := List.mem_of_find?_eq_some hfind
                    have hpredFl := List.find?_some hfind
                    have hkEq : k' = c.key := beq_iff_eq.mp hpredFl
                    subst hkEq
                    -- Extract `ValsOk cert dummyEnc fl vs` from `htok` + `hwfCert`
                    have hvsOk : ValsOk cert dummyEnc fl vs := by
                      rcases htok with h1 | ⟨h2, _⟩ | ⟨s, hsRep, hsOk⟩
                      · cases h1
                      · cases h2
                      · cases hsOk with
                        | @data d' D' c0 fl' vs0 hD' hc' hvals =>
                          have hdEq : d' = d := by
                            simp only [repOf] at hsRep
                            split at hsRep <;> cases hsRep; rfl
                          cases hdEq
                          rw [hD, Option.some.injEq] at hD'; subst hD'
                          have hflEq := hwfCert d D hD c.key fl fl' hmemFl hc'
                          subst hflEq; exact hvals
                        | «enum» _ _ =>
                          simp only [repOf] at hsRep
                          split at hsRep <;> cases hsRep
                        | «fn» _ | inter _ _ | arr _ _ _ | any _ =>
                          simp [repOf] at hsRep
                    have hflCore : ∀ sh ∈ fl, isNatCoreRep (repOf P cert (scanFeatures P) sh) = true :=
                      fun sh hsh => datasNatCoreReps_field hdatas hD hmemFl hsh
                    have hflLen : fl.length = entry.arity := by
                      have := valsOk_length_eq hvsOk; omega
                    -- Unpack `fieldExprs ← (as.zip fl).mapM ...`
                    simp only [hD, hfind] at h0
                    obtain ⟨fieldExprs, sMap, hmap, hretD⟩ := tBind_ok_inv h0
                    simp only [StateT.bind, StateT.pure] at hretD
                    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hretD
                    obtain ⟨depth, ws, h1, ext1, evArgs, hfields⟩ :=
                      eval_dataCtorFields_complete fw hwfCert hdatas hvm henv hcov hflCore hmap hdem hevAs hvsOk
                    have evNode : EvalExprN world depth [] locals
                        (qualifyExprF F (.construct (dataName d) (some []) (ctorNameOf idx entry.key) fieldExprs)) h
                        (.construct (dataQName d) (ctorNameOf idx entry.key) ws) h1 := by
                      simp only [qualifyExprF, qualifyExpr, qualifyName_dataName, Aiur.Generic.Expr.map,
                        Option.map_some]
                      rw [map_qualifyExprF_fwd]
                      have hinst : instanceName [] (dataQName d) (some []) = dataQName d := rfl
                      rw [← hinst]
                      exact EvalExprN.construct (world := world) (d := depth) (types := []) (locals := locals)
                        (name := dataQName d) (typeArgs := some []) (ctor := ctorNameOf idx entry.key) evArgs
                    by_cases hptr : dataIsPtr P cert (scanFeatures P) d = true
                    · simp only [cx, hptr, ↓reduceIte]
                      let h1s := h1 ++ [.construct (dataQName d) (ctorNameOf idx entry.key) ws]
                      have ext1s : Heap.Extends h1 h1s := Heap.Extends.snoc h1 _
                      have haddr : h1s[h1.length]? = some (.construct (dataQName d) (ctorNameOf idx entry.key) ws) := by
                        simp [h1s]
                      refine ⟨depth, .ptr (.enum (dataQName d)) h1.length, h1s, ext1.trans ext1s, ?_, ?_, fun _ _ hc => by cases hc⟩
                      · simpa [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Value.type] using
                          EvalExprN.store evNode
                      · rw [keyEq] at haddr
                        exact .dataPtrVal hptr haddr hD hmemFl atIdx keyEq hvsArity hflLen (hfields.extend ext1s)
                    · have hptrF : dataIsPtr P cert (scanFeatures P) d = false := Bool.eq_false_iff.mpr hptr
                      simp only [cx, hptrF, Bool.false_eq_true, ↓reduceIte]
                      refine ⟨depth, .construct (dataQName d) (ctorNameOf idx entry.key) ws, h1, ext1, evNode, ?_, fun _ _ hc => by cases hc⟩
                      rw [keyEq]
                      exact .dataVal hptrF hD hmemFl atIdx keyEq hvsArity hflLen hfields
              | obj | irr | nat _ | w8 | w16 => dsimp only at h0; exact hObjBranch h0
              | w32 | w64 => simp [isNatCoreRep] at htarg
            · simp only [har, Bool.false_eq_true, ↓reduceIte] at h0
              obtain ⟨_, _, herr, _⟩ := tBind_ok_inv h0
              simp [hfL] at herr
        · cases heval
    exact hgo _ _ (fun r _ => by cases r <;> rfl) (fun _ _ => rfl) hrhs
  | proj x c i =>
    unfold tRhsE at hrhs
    simp only [evalRhs] at heval
    cases hρ : ρ.get? x with
    | none => simp [hρ] at heval
    | some vx =>
      simp only [hρ] at heval
      cases has : vx.asCtor P.known with
      | none => simp [has] at heval
      | some p =>
        rcases p with ⟨c', fs⟩
        simp only [has] at heval
        split at heval
        · rename_i hcEq; subst c'
          have hfi : fs[i]? = some v := Fir.Proof.Shape.ofOption_ok heval
          have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fF : TLowerM String)
              (fM : (Demand → Demand) → TLowerM Unit)
              (fTrap : TCx → Rep → String → TLowerM Lower.Expr)
              (fStep : TCx → OffMap → Var → String → Rep → Rep → TLowerM (Lower.Expr × Option (String × Nat))),
              (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
              (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
              (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
              (∀ cx' offs' x' nx' rx' tgt', fStep cx' offs' x' nx' rx' tgt' =
                match offs'.lookup x' with
                | some (baseNm, d) =>
                  if d < 256 then do
                    let e ← coerceE cx' (.nat rx'.fieldBound) tgt' (subE (vE baseNm) (litE (d + 1)))
                    let off? := match tgt' with | .nat _ => some (baseNm, d + 1) | _ => none
                    return (e, off?)
                  else do
                    let e ← coerceE cx' (.nat rx'.fieldBound) tgt' (subE (vE nx') (litE 1))
                    let off? := match tgt' with | .nat _ => some (nx', 1) | _ => none
                    return (e, off?)
                | none => do
                  let e ← coerceE cx' (.nat rx'.fieldBound) tgt' (subE (vE nx') (litE 1))
                  let off? := match tgt' with | .nat _ => some (nx', 1) | _ => none
                  return (e, off?)) →
              (do
                let some (nx, rx) := vm.lookup x | fL (throw s!"unbound variable {x}")
                match rx with
                | .nat _ | .w8 | .w16 =>
                  if cx.P.known.natSucc == some c && i == 0 then
                    if nz.contains x then
                      fStep cx offs x nx rx target
                    else
                      let tr ← fTrap cx (.nat rx.fieldBound) "Nat.zero has no field"
                      let res := matchE (vE nx) [(.literal 0, tr), (.wildcard, subE (vE nx) (litE 1))]
                      return (← coerceE cx (.nat rx.fieldBound) target res, none)
                  else return (← fTrap cx target "projection of non-Nat.succ on Nat", none)
                | .data d =>
                  let some D := cx.cert.data? d | fL (throw s!"proj: unknown data {d}")
                  match D.ctors.find? (fun (p : CtorKey × List Shape) => p.1 == c) with
                  | some (_, fl) =>
                    match cx.ctorEntry? c, fl[i]? with
                    | some (idx, entry), some sh =>
                      let nm := ctorNameOf idx entry.key
                      let fr := cx.rep sh
                      let q ← fF
                      let body0 : Lower.Expr := if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then .load (vE q) else vE q
                      let body ← coerceE cx fr target body0
                      let scrut : Lower.Expr :=
                        if dataIsPtr cx.P cx.cert cx.feat d then
                          match lookupLoaded loaded x d with
                          | some vx => vE vx
                          | none => .load (vE nx)
                        else vE nx
                      let pats : List Lower.Pat := (List.range entry.arity).map fun j => if j = i then .bind q else .wildcard
                      return (matchE scrut [(.construct (.named (dataName d) []) nm pats, body)], none)
                    | _, _ => return (← fTrap cx target "projection of missing data field", none)
                  | none => return (← fTrap cx target "projection of missing data ctor", none)
                | .obj =>
                  fM fun d => { d with needObj := true }
                  let raw := Lower.projE ⟨cx.P⟩ nx c i
                  return (← coerceE cx .obj target raw, none)
                | _ => return (← fTrap cx target "projection on non-constructor value", none)) st = .ok ((e, xOff?), st') →
              ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
                TVR P cert (scanFeatures P) h' target v w ∧
                (∀ baseNm offD, xOff? = some (baseNm, offD) →
                  ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
                    locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) := by
            intro fL fF fM fTrap fStep hfL hfF hfM hfStep h0
            cases hlook : vm.lookup x with
            | none => simp [hlook, hfL] at h0
            | some nr =>
              rcases nr with ⟨nx, rx⟩
              simp only [hlook] at h0
              obtain ⟨wx, hloc⟩ := hcov nx rx hlook
              obtain ⟨vx', hρ', htvrX⟩ := henv.rel x nx rx wx hlook hloc
              rw [hρ, Option.some.injEq] at hρ'; subst hρ'
              have hrxCore : isNatCoreRep rx = true := hvm x nx rx hlook
              -- Common handler for field-nat `.nat _ | .w8 | .w16`
              have hFieldNat : ∀ (hfn : rx.isFieldNat = true)
                  (hBranch : (if cx.P.known.natSucc == some c && i == 0 then
                    if nz.contains x then
                      fStep cx offs x nx rx target
                    else do
                      let tr ← fTrap cx (.nat rx.fieldBound) "Nat.zero has no field"
                      let res := matchE (vE nx) [(.literal 0, tr), (.wildcard, subE (vE nx) (litE 1))]
                      return (← coerceE cx (.nat rx.fieldBound) target res, none)
                  else return (← fTrap cx target "projection of non-Nat.succ on Nat", none)) st = .ok ((e, xOff?), st')),
                  ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
                    TVR P cert (scanFeatures P) h' target v w ∧
                    (∀ baseNm offD, xOff? = some (baseNm, offD) →
                      ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
                        locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) := by
                intro hfn hBranch
                obtain ⟨n, hnB, hnLim, rfl, rfl⟩ := htvrX.fieldNat_inv hfn
                cases n with
                | zero =>
                  simp only [Fir.Val.asCtor] at has
                  cases hk : P.known.natZero with
                  | none => simp [hk] at has
                  | some kz =>
                    simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at has
                    obtain ⟨_, rfl⟩ := has; simp at hfi
                | succ m =>
                  have hpos : 0 < m + 1 := Nat.succ_pos m
                  simp only [Fir.Val.asCtor] at has
                  cases hk : P.known.natSucc with
                  | none => simp [hk] at has
                  | some ks =>
                    simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at has
                    obtain ⟨rfl, rfl⟩ := has
                    cases i with
                    | succ _ => simp at hfi
                    | zero =>
                      simp only [List.getElem?_cons_zero, Option.some.injEq] at hfi; subst hfi
                      have hcond : (cx.P.known.natSucc == some ks && (0 : Nat) == 0) = true := by simp [cx, hk]
                      simp only [hcond, ↓reduceIte] at hBranch
                      by_cases hnzX : nz.contains x = true
                      · simp only [hnzX, ↓reduceIte] at hBranch
                        rw [hfStep] at hBranch
                        obtain ⟨d, w, h', ext, ev, htvr, hoff⟩ :=
                          eval_stepDownNat_poly fw hwfCert hdatas hoffs hρ hpos hfn hnB hnLim hloc htarg hdem
                            (by simpa using htok) hBranch
                        exact ⟨d, w, h', ext, ev, htvr, fun b0 d0 heq =>
                          let ⟨hs, hl, _⟩ := hoff b0 d0 heq; ⟨m, rfl, by simpa using hs, by simpa using hl⟩⟩
                      · simp only [hnzX, Bool.false_eq_true, ↓reduceIte] at hBranch
                        obtain ⟨tr, s1, _, hBranch⟩ := tBind_ok_inv hBranch
                        obtain ⟨e0, s2, hco, hret⟩ := tBind_ok_inv hBranch
                        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
                        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
                        have hneF : ((m + 1 : Nat) : F) ≠ (0 : F) := fc.ne_zero_of_pos56 hpos hnLim
                        have hsub : ((m + 1 : Nat) : F) - (1 : F) = (m : F) := by
                          simp only [Nat.cast_add, Nat.cast_one]; ring
                        have evRes : EvalExprN world 0 [] locals
                            (qualifyExprF F (matchE (vE nx) [(.literal 0, tr), (.wildcard, subE (vE nx) (litE 1))]))
                            h (.field (m : F)) h := by
                          simp only [matchE, vE, subE, litE, qualifyExprF, qualifyExpr, qualifyPat,
                            Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map_cons, List.map_nil,
                            Nat.cast_zero, Nat.cast_one]
                          refine mkF_match_lit_miss hneF (.var hloc) ?_
                          rw [← hsub]; exact mkF_sub (.var hloc) .literal
                        obtain ⟨d1, w1, h1, _, ext1, ev1, htvr1⟩ :=
                          eval_coerceE_complete fw hwfCert hdatas hco hdem rfl htarg (.nat (by omega)) htok evRes
                            (.nat (Nat.lt_min.mpr ⟨by omega, by omega⟩))
                        exact ⟨d1, w1, h1, ext1, ev1, htvr1, fun _ _ hc => by cases hc⟩
              cases rx with
              | nat _ => exact hFieldNat rfl h0
              | w8 => exact hFieldNat rfl h0
              | w16 => exact hFieldNat rfl h0
              | w32 | w64 => simp [isNatCoreRep] at hrxCore
              | irr =>
                obtain ⟨rfl, _⟩ := TVR_irr_inv htvrX
                simp [Fir.Val.asCtor] at has
              | «enum» ind =>
                obtain ⟨_, c0, _, _, _, _, _, _, _, rfl, _⟩ := TVR_enum_inv htvrX
                simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at has
                obtain ⟨_, rfl⟩ := has; simp at hfi
              | data d =>
                -- Unbox `TVR (.data d)` to `TVRDataNode` and build `evScrut`
                have hScrut : ∃ node,
                    TVRDataNode P cert (scanFeatures P) h d vx node ∧
                    EvalExprN world 0 [] locals
                      (qualifyExprF F (if dataIsPtr P cert (scanFeatures P) d then
                        match lookupLoaded loaded x d with
                        | some vxNm => vE vxNm
                        | none => .load (vE nx)
                      else vE nx)) h node h := by
                  rcases TVR_data_unbox htvrX with ⟨hnp, hnd⟩ | ⟨hp, addr, node, rfl, haddr, hnd⟩
                  · simp only [hnp, Bool.false_eq_true, ↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                    exact ⟨wx, hnd, .var hloc⟩
                  · simp only [hp, ↓reduceIte]
                    cases hld : lookupLoaded loaded x d with
                    | none =>
                      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                      have hndTy : node.type = .enum (dataQName d) := by
                        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hnd
                        simp [Value.type]
                      exact ⟨node, hnd, .load (value := .ptr (.enum (dataQName d)) addr) (.var hloc)
                        (by simp [loadValue, haddr, hndTy, bind, Except.bind, pure, Except.pure])⟩
                    | some vxNm =>
                      have hlSome := lookupLoaded_eq_some hld
                      obtain ⟨nx', v', node', _, _, hρLd, hlocLd, hndLd⟩ := hloaded x vxNm d hlSome
                      rw [hρ, Option.some.injEq] at hρLd; subst hρLd
                      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                      exact ⟨node', hndLd, .var hlocLd⟩
                obtain ⟨node, hnd, evScrut⟩ := hScrut
                obtain ⟨D, cInfo, fl0, idx, entry, fs0, ws, hD, hcMem, atIdx, keyEq, harFs, hflLen, hfields, rfl, rfl⟩ := hnd
                simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at has
                obtain ⟨rfl, rfl⟩ := has
                have hfindSome : ∃ k' fl, D.ctors.find? (·.1 == cInfo.key) = some (k', fl) := by
                  cases hf : D.ctors.find? (·.1 == cInfo.key) with
                  | some p => exact ⟨p.1, p.2, rfl⟩
                  | none =>
                    exfalso
                    have := (List.find?_eq_none.mp hf) (cInfo.key, fl0) hcMem
                    simp at this
                obtain ⟨k', fl, hfind⟩ := hfindSome
                have hmemFl : (k', fl) ∈ D.ctors := List.mem_of_find?_eq_some hfind
                have hpredFl := List.find?_some hfind
                have hkEq : k' = cInfo.key := beq_iff_eq.mp hpredFl
                subst hkEq
                have hflEq : fl = fl0 := hwfCert d D hD cInfo.key fl fl0 hmemFl hcMem
                subst hflEq
                have hce : cx.ctorEntry? cInfo.key = some (idx, entry) :=
                  keyEq ▸ ctorEntry?_complete hkeys atIdx
                have hiLt : i < entry.arity := by
                  have : i < fs0.length := by
                    cases hlt : decide (i < fs0.length) with
                    | true => exact decide_eq_true_eq.mp hlt
                    | false =>
                      rw [List.getElem?_eq_none (by have := decide_eq_false_iff_not.mp hlt; omega)] at hfi
                      cases hfi
                  omega
                have hflGet : ∃ sh, fl[i]? = some sh := by
                  cases hg : fl[i]? with
                  | some sh => exact ⟨sh, rfl⟩
                  | none => exfalso; have := List.getElem?_eq_none_iff.mp hg; omega
                obtain ⟨sh, hsh⟩ := hflGet
                have hshMem : sh ∈ fl := List.mem_of_getElem? hsh
                have hfrCore : isNatCoreRep (repOf P cert (scanFeatures P) sh) = true :=
                  datasNatCoreReps_field hdatas hD hcMem hshMem
                obtain ⟨v', wRaw, hvsI, hwsI, hfieldCase⟩ := hfields.getElem?_some hsh
                rw [hfi, Option.some.injEq] at hvsI; subst hvsI
                have hwsLen : ws.length = entry.arity := by
                  have := hfields.length_eq.2; omega
                simp only [cx, hD, hfind, hce, hsh] at h0
                obtain ⟨q, s1, hq, h0⟩ := tBind_ok_inv h0
                rw [hfF] at hq; cases hq
                obtain ⟨body, s2, hco, hret⟩ := tBind_ok_inv h0
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
                let qNm := localName st.nextLocal
                let localsQ : Environment F Nat := (qNm, wRaw) :: locals
                have evBody0 : ∃ w0,
                    EvalExprN world 0 [] localsQ
                      (qualifyExprF F (if dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh)
                        then .load (vE qNm) else vE qNm)) h w0 h ∧
                    TVR P cert (scanFeatures P) h (repOf P cert (scanFeatures P) sh) v w0 := by
                  rcases hfieldCase with ⟨hnp, htvrF⟩ | ⟨hp, addr, w0, rfl, haddr, htvrF⟩
                  · simp only [hnp, Bool.false_eq_true, ↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                    exact ⟨wRaw, .var (by simp [localsQ]), htvrF⟩
                  · simp only [hp, ↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                    exact ⟨w0, .load (value := .ptr w0.type addr) (.var (by simp [localsQ]))
                      (by simp [loadValue, haddr, bind, Except.bind, pure, Except.pure]), htvrF⟩
                obtain ⟨w0, evB0, htvrB0⟩ := evBody0
                obtain ⟨d1, w1, h1, _, ext1, ev1, htvr1⟩ :=
                  eval_coerceE_complete fw hwfCert hdatas hco hdem hfrCore htarg hlim htok evB0 htvrB0
                refine ⟨d1, w1, h1, ext1, ?_, htvr1, fun _ _ hc => by cases hc⟩
                have hmp : world.matchPattern [] h
                    (qualifyPatF F (.construct (.named (dataName d) []) (ctorNameOf idx entry.key)
                      ((List.range entry.arity).map fun j => if j = i then .bind qNm else .wildcard)))
                    (.construct (dataQName d) (ctorNameOf idx cInfo.key) ws) =
                    .ok (some [(qNm, wRaw)]) := by
                  have hmapP :
                      ((List.range entry.arity).map fun x =>
                        (qualifyPat (if x = i then Aiur.Generic.Pattern.bind qNm else .wildcard)).map (Nat.cast : Nat → F)) =
                      ((List.range entry.arity).map fun j => if 0 + j = 0 + i then Aiur.Generic.Pattern.bind qNm else .wildcard) := by
                    simp only [Nat.zero_add]
                    congr 1; funext j; split <;> simp [qualifyPat, Aiur.Generic.Pattern.map]
                  simp only [qualifyPatF, qualifyPat, qualifyTy, qualifyName_dataName,
                    Aiur.Generic.Pattern.map, List.map_map, Function.comp_def, List.map_nil]
                  rw [hmapP, keyEq]
                  simp only [World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.subst,
                    Aiur.Generic.Ty.toCore, List.map_nil, Instance.symbol, List.isEmpty_nil,
                    List.length_map, List.length_range, hwsLen, bne_self_eq_false, Bool.or_self,
                    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
                  rw [matchListWith_attach_eq]
                  exact matchListWith_projPats 0 entry.arity i ws wRaw hwsLen hiLt hwsI
                have hqualMatch : qualifyExprF F (matchE
                    (if dataIsPtr P cert (scanFeatures P) d then
                      match lookupLoaded loaded x d with | some vx => vE vx | none => .load (vE nx)
                    else vE nx)
                    [(.construct (.named (dataName d) []) (ctorNameOf idx entry.key)
                      ((List.range entry.arity).map fun j => if j = i then .bind qNm else .wildcard), body)]) =
                    .matchValue
                      (qualifyExprF F (if dataIsPtr P cert (scanFeatures P) d then
                        match lookupLoaded loaded x d with | some vx => vE vx | none => .load (vE nx)
                      else vE nx))
                      [(qualifyPatF F (.construct (.named (dataName d) []) (ctorNameOf idx entry.key)
                        ((List.range entry.arity).map fun j => if j = i then .bind qNm else .wildcard)),
                        qualifyExprF F body)] := by
                  simp [matchE, qualifyExprF, qualifyExpr, qualifyPatF, Aiur.Generic.Expr.map]
                rw [hqualMatch]
                refine .matchValue (evScrut.mono (Nat.zero_le _))
                  (by simp only [SourceSemantics.selectArm, bind, Except.bind, hmp]; rfl)
                  (by simpa [localsQ] using ev1)
              | obj =>
                obtain ⟨_, s1, hm1, h0⟩ := tBind_ok_inv h0
                rw [hfM] at hm1; cases hm1
                obtain ⟨e0, s2, hco, hret⟩ := tBind_ok_inv h0
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
                obtain ⟨wf, evProj, hvrF⟩ := eval_projE_fwd fc (world := world) (d := 0) hkeys hloc (TVR_obj_inv htvrX) has hfi
                obtain ⟨d1, w1, h1, _, ext1, ev1, htvr1⟩ :=
                  eval_coerceE_complete fw hwfCert hdatas hco hdem rfl htarg hlim htok evProj (.obj hvrF)
                exact ⟨d1, w1, h1, ext1, ev1, htvr1, fun _ _ hc => by cases hc⟩
          exact hgo _ _ _ _ _ (fun r _ => by cases r <;> rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) hrhs
        · cases heval
  | prim op as =>
    have hnoW : op.isWord = false := by simpa using hnoWord
    dsimp only [tRhsE] at hrhs
    have hDefault :
        (do return (← tPrimE cx vm op as target, none)) st = .ok ((e, xOff?), st') →
        ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
          TVR P cert (scanFeatures P) h' target v w ∧
          (∀ baseNm offD, xOff? = some (baseNm, offD) →
            ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
              locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) := by
      intro h0
      obtain ⟨e0, s1, hp, hret⟩ := tBind_ok_inv h0
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
      obtain ⟨d, w, h', ext, ev, htvr⟩ :=
        eval_tPrimE_complete fc fw hwfCert hdatas hnoW hvm hfreshVm henv hcov htarg hp hdem heval hlim htok
      exact ⟨d, w, h', ext, ev, htvr, fun _ _ hc => by cases hc⟩
    -- Helper for the `natAdd` countdown fast path `n + k` when `offs.lookup x = some (baseNm, d)` and `k ≤ d`
    have hFastAdd : ∀ (x : Var) (k b : Nat),
        target = .nat b →
        (∃ n, ρ.get? x = some (.lit (.nat n)) ∧ v = .lit (.nat (n + k))) →
        (match offs.lookup x with
        | some (baseNm, d) =>
          if k ≤ d then
            if k == d then pure (vE baseNm, some (baseNm, 0))
            else pure (subE (vE baseNm) (litE (d - k)), some (baseNm, d - k))
          else do return (← tPrimE cx vm op as target, none)
        | none => do return (← tPrimE cx vm op as target, none)) st = .ok ((e, xOff?), st') →
        ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
          TVR P cert (scanFeatures P) h' target v w ∧
          (∀ baseNm offD, xOff? = some (baseNm, offD) →
            ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
              locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) := by
      intro x k b htEq hsum h0
      subst htEq
      cases hlo : offs.lookup x with
      | none => simp only [hlo] at h0; exact hDefault h0
      | some p =>
        rcases p with ⟨baseNm, d⟩
        simp only [hlo] at h0
        by_cases hkd : k ≤ d
        · simp only [hkd, ↓reduceIte] at h0
          obtain ⟨n, hρ, rfl⟩ := hsum
          obtain ⟨n', hρ', hsumLt, hlocB⟩ := hoffs x baseNm d hlo
          rw [hρ, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at hρ'
          subst hρ'
          have hnkLt : n + k < min b natLimit := by
            rcases htok with h1 | ⟨h2, _⟩ | ⟨s, hsRep, hsOk⟩
            · cases h1
            · cases h2; exact Nat.lt_min.mpr ⟨by omega, by omega⟩
            · cases hsOk with
              | nat =>
                simp only [repOf] at hsRep; cases hsRep
                exact Nat.lt_min.mpr ⟨by omega, by omega⟩
              | @natLt bound _ hlt =>
                simp only [repOf] at hsRep
                split at hsRep
                · cases hsRep
                · split at hsRep
                  · cases hsRep
                  · split at hsRep
                    · cases hsRep; exact Nat.lt_min.mpr ⟨hlt, by omega⟩
                    · cases hsRep; exact Nat.lt_min.mpr ⟨by omega, by omega⟩
              | @word w _ _ => cases w <;> simp [repOf] at hsRep
              | any _ | inter _ _ | arr _ _ _ => simp [repOf] at hsRep
          by_cases hkeq : (k == d) = true
          · simp only [hkeq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
            have hkdEq : k = d := beq_iff_eq.mp hkeq
            subst hkdEq
            refine ⟨0, .field ((n + k : Nat) : F), h, Heap.Extends.refl _, ?_, .nat hnkLt, ?_⟩
            · simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
              exact .var hlocB
            · intro b0 d0 heq
              simp only [Option.some.injEq, Prod.mk.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
              exact ⟨n + k, rfl, by omega, by simpa using hlocB⟩
          · simp only [hkeq, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
            have hsubF : ((n + d : Nat) : F) - ((d - k : Nat) : F) = ((n + k : Nat) : F) := by
              have hadd : (n + k) + (d - k) = n + d := by omega
              have hc := congrArg (Nat.cast : Nat → F) hadd
              rw [Nat.cast_add] at hc
              exact (eq_sub_of_add_eq hc).symm
            refine ⟨0, .field ((n + k : Nat) : F), h, Heap.Extends.refl _, ?_, .nat hnkLt, ?_⟩
            · simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
              rw [← hsubF]; exact mkF_sub (.var hlocB) .literal
            · intro b0 d0 heq
              simp only [Option.some.injEq, Prod.mk.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
              have hEqSum : (n + k) + (d - k) = n + d := by omega
              exact ⟨n + k, rfl, by omega, by rw [hEqSum]; exact hlocB⟩
        · simp only [hkd, ↓reduceIte] at h0
          exact hDefault h0
    -- Helper for `natPred`/`natSub x 1` countdown fast path
    have hFastDec : ∀ (x : Var) (b : Nat)
        (fStep : TCx → OffMap → Var → String → Rep → Rep → TLowerM (Lower.Expr × Option (String × Nat))),
        (∀ cx' offs' x' nx' rx' tgt', fStep cx' offs' x' nx' rx' tgt' =
          match offs'.lookup x' with
          | some (baseNm, d) =>
            if d < 256 then do
              let e ← coerceE cx' (.nat rx'.fieldBound) tgt' (subE (vE baseNm) (litE (d + 1)))
              let off? := match tgt' with | .nat _ => some (baseNm, d + 1) | _ => none
              return (e, off?)
            else do
              let e ← coerceE cx' (.nat rx'.fieldBound) tgt' (subE (vE nx') (litE 1))
              let off? := match tgt' with | .nat _ => some (nx', 1) | _ => none
              return (e, off?)
          | none => do
            let e ← coerceE cx' (.nat rx'.fieldBound) tgt' (subE (vE nx') (litE 1))
            let off? := match tgt' with | .nat _ => some (nx', 1) | _ => none
            return (e, off?)) →
        target = .nat b →
        ArgCovered vm locals (.var x) →
        (∀ n, ρ.get? x = some (.lit (.nat n)) → v = .lit (.nat (n - 1))) →
        (if nz.contains x then
          match vm.lookup x with
          | some (nx, rx) =>
            if rx.isFieldNat then fStep cx offs x nx rx target
            else do return (← tPrimE cx vm op as target, none)
          | none => do return (← tPrimE cx vm op as target, none)
        else do return (← tPrimE cx vm op as target, none)) st = .ok ((e, xOff?), st') →
        ∃ d w h', Heap.Extends h h' ∧ EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
          TVR P cert (scanFeatures P) h' target v w ∧
          (∀ baseNm offD, xOff? = some (baseNm, offD) →
            ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
              locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) := by
      intro x b fStep hfStep htEq hcovX hdec h0
      by_cases hnzX : nz.contains x = true
      · simp only [hnzX, ↓reduceIte] at h0
        cases hlook : vm.lookup x with
        | none => simp only [hlook] at h0; exact hDefault h0
        | some nr =>
          rcases nr with ⟨nx, rx⟩
          simp only [hlook] at h0
          by_cases hfn : rx.isFieldNat = true
          · simp only [hfn, ↓reduceIte] at h0
            rw [hfStep] at h0
            obtain ⟨wx, hloc⟩ := hcovX nx rx hlook
            obtain ⟨vx, hρ, htvrX⟩ := henv.rel x nx rx wx hlook hloc
            obtain ⟨n, hnB, hnLim, rfl, rfl⟩ := htvrX.fieldNat_inv hfn
            obtain ⟨n', hρ', hpos⟩ := hnz x (List.contains_iff_mem.mp hnzX)
            rw [hρ, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at hρ'; subst hρ'
            have hvEq : v = .lit (.nat (n - 1)) := hdec n hρ
            subst hvEq
            obtain ⟨d, w, h', ext, ev, htvr, hoff⟩ :=
              eval_stepDownNat_poly fw hwfCert hdatas hoffs hρ hpos hfn hnB hnLim hloc htarg hdem htok h0
            exact ⟨d, w, h', ext, ev, htvr, fun b0 d0 heq =>
              let ⟨hs, hl, _⟩ := hoff b0 d0 heq; ⟨n - 1, rfl, hs, hl⟩⟩
          · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at h0; exact hDefault h0
      · simp only [hnzX, Bool.false_eq_true, ↓reduceIte] at h0; exact hDefault h0
    -- Match the `tRhsE` `.prim` dispatch
    cases op with
    | natPred =>
      cases as with
      | cons a rest =>
        cases a with
        | var x =>
          cases rest with
          | nil =>
            cases target with
            | nat b =>
              refine hFastDec x b _ (fun _ _ _ _ _ _ => rfl) rfl (hcov (.var x) (by simp)) (fun n hρ => ?_) hrhs
              simp only [evalRhs, evalArgs, Arg.eval, hρ] at heval
              obtain ⟨ns, hns, hsem⟩ := Fir.Proof.Shape.primResult_ok_inv (op := .natPred) rfl heval
              simp only [natArgs, Option.map_some, Option.some.injEq] at hns; subst hns
              rcases hsem with ⟨m, hs, rfl⟩ | ⟨b', hs⟩
              · simp only [Prim.sem, Src.PrimOp.eval2, Option.some.injEq, Src.PrimResult.nat.injEq] at hs; subst hs; rfl
              · simp [Prim.sem, Src.PrimOp.eval2] at hs
            | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => exact hDefault hrhs
          | cons _ _ => exact hDefault hrhs
        | lit _ | erased => exact hDefault hrhs
      | nil => exact hDefault hrhs
    | natSub =>
      cases as with
      | cons a rest =>
        cases a with
        | var x =>
          cases rest with
          | cons bArg rest2 =>
            cases bArg with
            | lit l =>
              cases l with
              | nat k =>
                cases k with
                | succ k' =>
                  cases k' with
                  | zero =>
                    cases rest2 with
                    | nil =>
                      cases target with
                      | nat b =>
                        refine hFastDec x b _ (fun _ _ _ _ _ _ => rfl) rfl (hcov (.var x) (by simp)) (fun n hρ => ?_) hrhs
                        simp only [evalRhs, evalArgs, Arg.eval, hρ] at heval
                        obtain ⟨ns, hns, hsem⟩ := Fir.Proof.Shape.primResult_ok_inv (op := .natSub) rfl heval
                        simp only [natArgs, Option.map_some, Option.some.injEq] at hns; subst hns
                        rcases hsem with ⟨m, hs, rfl⟩ | ⟨b', hs⟩
                        · simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, Option.some.injEq, Src.PrimResult.nat.injEq] at hs; subst hs; rfl
                        · simp [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hs
                      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => exact hDefault hrhs
                    | cons _ _ => exact hDefault hrhs
                  | succ _ => exact hDefault hrhs
                | zero => exact hDefault hrhs
              | str _ => exact hDefault hrhs
            | var _ | erased => exact hDefault hrhs
          | nil => exact hDefault hrhs
        | lit _ | erased => exact hDefault hrhs
      | nil => exact hDefault hrhs
    | natAdd =>
      cases as with
      | nil => exact hDefault hrhs
      | cons a rest =>
        cases a with
        | var x =>
          cases rest with
          | nil => exact hDefault hrhs
          | cons bArg rest2 =>
            cases bArg with
            | lit l =>
              cases l with
              | nat k =>
                cases rest2 with
                | nil =>
                  cases target with
                  | nat b =>
                    refine hFastAdd x k b rfl ?_ hrhs
                    simp only [evalRhs, evalArgs, Arg.eval] at heval
                    cases hρ : ρ.get? x with
                    | none => simp [hρ] at heval
                    | some vx =>
                      simp only [hρ] at heval
                      obtain ⟨ns, hns, hsem⟩ := Fir.Proof.Shape.primResult_ok_inv (op := .natAdd) rfl heval
                      cases vx with
                      | lit lx =>
                        cases lx with
                        | nat n =>
                          simp only [natArgs, Option.map_some, Option.some.injEq] at hns; subst hns
                          rcases hsem with ⟨m, hs, rfl⟩ | ⟨b', hs⟩
                          · simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, Option.some.injEq, Src.PrimResult.nat.injEq] at hs; subst hs
                            exact ⟨n, rfl, rfl⟩
                          · simp [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hs
                        | str _ => simp [natArgs] at hns
                      | ctor _ _ | erased => simp [natArgs] at hns
                  | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => exact hDefault hrhs
                | cons _ _ => exact hDefault hrhs
              | str _ => exact hDefault hrhs
            | var _ | erased => exact hDefault hrhs
        | lit l =>
          cases l with
          | nat k =>
            cases rest with
            | nil => exact hDefault hrhs
            | cons bArg rest2 =>
              cases bArg with
              | var x =>
                cases rest2 with
                | nil =>
                  cases target with
                  | nat b =>
                    refine hFastAdd x k b rfl ?_ hrhs
                    simp only [evalRhs, evalArgs, Arg.eval] at heval
                    cases hρ : ρ.get? x with
                    | none => simp [hρ] at heval
                    | some vx =>
                      simp only [hρ] at heval
                      obtain ⟨ns, hns, hsem⟩ := Fir.Proof.Shape.primResult_ok_inv (op := .natAdd) rfl heval
                      cases vx with
                      | lit lx =>
                        cases lx with
                        | nat n =>
                          simp only [natArgs, Option.map_some, Option.some.injEq] at hns; subst hns
                          rcases hsem with ⟨m, hs, rfl⟩ | ⟨b', hs⟩
                          · simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, Option.some.injEq, Src.PrimResult.nat.injEq] at hs; subst hs
                            exact ⟨n, rfl, by rw [Nat.add_comm]⟩
                          · simp [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hs
                        | str _ => simp [natArgs] at hns
                      | ctor _ _ | erased => simp [natArgs] at hns
                  | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => exact hDefault hrhs
                | cons _ _ => exact hDefault hrhs
              | lit _ | erased => exact hDefault hrhs
          | str _ => exact hDefault hrhs
        | erased => exact hDefault hrhs
    | natMul | natDiv | natMod | natPow | natGcd | natShl | natShr
    | natBeq | natBle | natBlt | natLand | natLor | natXor | word _ _ | arr _ =>
      exact hDefault hrhs

/-! #### `tCaseE` Forward Simulation -/

private theorem firstPerKey_acc_nodup :
    ∀ (acc xs : List (CtorKey × Lower.Expr)),
      (acc.map Prod.fst).Nodup →
      ((Lower.firstPerKey acc xs).map Prod.fst).Nodup
  | acc, [], hnd => by
    simp only [Lower.firstPerKey, List.map_reverse]
    exact List.nodup_reverse.mpr hnd
  | acc, (k, e) :: rest, hnd => by
    unfold Lower.firstPerKey
    by_cases hany : acc.any (·.1 == k) = true
    · simp only [hany, ↓reduceIte]
      exact firstPerKey_acc_nodup acc rest hnd
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]
      apply firstPerKey_acc_nodup
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hany ?_, hnd⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
      exact List.any_eq_true.mpr ⟨p, hp, beq_self_eq_true _⟩

private theorem firstPerKey_nil_nodup (xs : List (CtorKey × Lower.Expr)) :
    ((Lower.firstPerKey [] xs).map Prod.fst).Nodup :=
  firstPerKey_acc_nodup [] xs List.nodup_nil

private theorem ctorNameOf_idx_inj {i1 i2 : Nat} {k1 k2 : CtorKey}
    (h : ctorNameOf i1 k1 = ctorNameOf i2 k2) : i1 = i2 := by
  have hL : (ctorNameOf i1 k1).toList = (ctorNameOf i2 k2).toList := congrArg String.toList h
  cases k1 <;> cases k2 <;> simp [ctorNameOf] at hL
  all_goals exact localName_inj (by unfold localName; rw [hL])

private theorem filterMapM_loop_pure_ok {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (acc : List β) (st : TState),
      List.filterMapM.loop (m := TLowerM) (fun x => pure (f x)) xs acc st =
        .ok (acc.reverse ++ xs.filterMap f, st)
  | [], acc, st => by simp [List.filterMapM.loop, pure, StateT.pure, Except.pure]
  | x :: xt, acc, st => by
    simp only [List.filterMapM.loop, List.filterMap_cons, bind, StateT.bind, Except.bind]
    cases f x with
    | none =>
      simp only [pure, StateT.pure, Except.pure]
      exact filterMapM_loop_pure_ok f xt acc st
    | some b =>
      simp only [pure, StateT.pure, Except.pure]
      simpa [pure, StateT.pure, List.reverse_cons, List.append_assoc] using
        filterMapM_loop_pure_ok f xt (b :: acc) st

/-- Helper: `filterMapM` over a pure `TLowerM` step (producing no state change). -/
private theorem filterMapM_pure_ok {α β : Type} (f : α → Option β) (xs : List α) (st : TState) :
    (xs.filterMapM (m := TLowerM) (fun x => pure (f x))) st = .ok (xs.filterMap f, st) := by
  simpa [List.filterMapM] using filterMapM_loop_pure_ok f xs [] st

/-- Helper: `selectArm` over `filterMap` constructor arms with distinct keys (`enum` / `data`). -/
private theorem selectArm_ctorFilterMap_fwd {P : Program} {world : World F} {h : Heap F}
    {typeName : String} {cKey : CtorKey} {idx : Nat} {entry : Lam.CtorInfo}
    {ws : List (SourceValue F)} {pFilter : CtorKey → Bool} {mkPats : Nat → List Lower.Pat}
    (hkeys : (P.ctors.map (·.key)).Nodup)
    (atIdx : P.ctors[idx]? = some entry)
    (keyEq : entry.key = cKey)
    (hwsLen : ws.length = entry.arity)
    (hmkPats : mkPats entry.arity = List.replicate entry.arity .wildcard)
    (hkeep : pFilter cKey = true) :
    ∀ (firsts : List (CtorKey × Lower.Expr)) (dflt : List (Lower.Pat × Lower.Expr)),
      (firsts.map Prod.fst).Nodup →
      let arms : List (Lower.Pat × Lower.Expr) := firsts.filterMap fun (k, body) =>
        if pFilter k then
          match Lower.ctorEntry? P k with
          | some (i, e) => some (.construct (.named typeName []) (ctorNameOf i e.key) (mkPats e.arity), body)
          | none => none
        else none
      match firsts.find? (·.1 == cKey) with
      | some (_, body) =>
        SourceSemantics.selectArm world [] h
          (.construct (qualifyName typeName) (ctorNameOf idx cKey) ws)
          ((arms ++ dflt).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
          .ok (some ([], qualifyExprF F body))
      | none =>
        SourceSemantics.selectArm world [] h
          (.construct (qualifyName typeName) (ctorNameOf idx cKey) ws)
          ((arms ++ dflt).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
        SourceSemantics.selectArm world [] h
          (.construct (qualifyName typeName) (ctorNameOf idx cKey) ws)
          (dflt.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
  intro firsts
  induction firsts with
  | nil => intro dflt _; rfl
  | cons hd tl ih =>
    intro dflt hnd
    rcases hd with ⟨k, body⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hk : k = cKey
    · subst hk
      have hce : Lower.ctorEntry? P k = some (idx, entry) :=
        keyEq ▸ ctorEntry?_complete hkeys atIdx
      simp only [List.find?_cons, beq_self_eq_true, List.filterMap_cons, hkeep, ↓reduceIte,
        hce, List.cons_append, List.map_cons, SourceSemantics.selectArm, bind, Except.bind]
      have hmp : world.matchPattern [] h
          (qualifyPatF F (.construct (.named typeName []) (ctorNameOf idx entry.key) (mkPats entry.arity)))
          (.construct (qualifyName typeName) (ctorNameOf idx k) ws) = .ok (some []) := by
        rw [hmkPats, keyEq]
        simp only [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, List.map_replicate,
          List.map_nil, World.matchPattern, matchPatternWith, constructorName,
          Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore, Instance.symbol,
          List.isEmpty_nil, List.length_replicate, hwsLen, bne_self_eq_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        rw [matchListWith_attach_eq]
        exact matchListWith_replicate_wild hwsLen
      rw [hmp]
      rfl
    · have hkf : (k == cKey) = false := beq_false_of_ne hk
      simp only [List.find?_cons, hkf, List.filterMap_cons]
      have hih := ih dflt hnd.2
      by_cases hpk : pFilter k = true
      · simp only [hpk, ↓reduceIte]
        cases hce : Lower.ctorEntry? P k with
        | none => exact hih
        | some p =>
          rcases p with ⟨i', e'⟩
          obtain ⟨atIdx', keyEq'⟩ := ctorEntry?_sound hce
          have hneCtor : ctorNameOf i' e'.key ≠ ctorNameOf idx cKey := by
            intro heq
            have hiEq : i' = idx := ctorNameOf_idx_inj heq
            subst hiEq
            rw [atIdx, Option.some.injEq] at atIdx'
            subst atIdx'
            exact hk (keyEq'.symm.trans keyEq)
          have hmiss : world.matchPattern [] h
              (qualifyPatF F (.construct (.named typeName []) (ctorNameOf i' e'.key) (mkPats e'.arity)))
              (.construct (qualifyName typeName) (ctorNameOf idx cKey) ws) = .ok none := by
            simp [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, World.matchPattern,
              matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
              bne_iff_ne.mpr hneCtor.symm, pure, Except.pure]
          simp only [List.cons_append, List.map_cons, SourceSemantics.selectArm, bind, Except.bind, hmiss]
          exact hih
      · simp only [hpk, Bool.false_eq_true, ↓reduceIte]
        exact hih

/-- Helper: `selectArm` over `Lower.ctorArms ⟨P⟩ firsts ++ tail` on `.obj` constructor or `Nat` values. -/
private theorem selectArm_objCtorArms_ctor_fwd {P : Program} {world : World F} {h : Heap F}
    {cKey : CtorKey} {idx : Nat} {entry : Lam.CtorInfo} {ps : List (SourceValue F)}
    (hkeys : (P.ctors.map (·.key)).Nodup)
    (atIdx : P.ctors[idx]? = some entry)
    (keyEq : entry.key = cKey)
    (hpsLen : ps.length = entry.arity) :
    ∀ (firsts : List (CtorKey × Lower.Expr)) (tail : List (Lower.Pat × Lower.Expr)),
      (firsts.map Prod.fst).Nodup →
      match firsts.find? (·.1 == cKey) with
      | some (_, body) =>
        SourceSemantics.selectArm world [] h
          (.construct objQName (ctorNameOf idx cKey) ps)
          ((Lower.ctorArms ⟨P⟩ firsts ++ tail).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
          .ok (some ([], qualifyExprF F body))
      | none =>
        SourceSemantics.selectArm world [] h
          (.construct objQName (ctorNameOf idx cKey) ps)
          ((Lower.ctorArms ⟨P⟩ firsts ++ tail).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
        SourceSemantics.selectArm world [] h
          (.construct objQName (ctorNameOf idx cKey) ps)
          (tail.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
  intro firsts
  induction firsts with
  | nil => intro tail _; rfl
  | cons hd tl ih =>
    intro tail hnd
    rcases hd with ⟨k, body⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hk : k = cKey
    · subst hk
      have hce : (Lower.Cx.mk P).ctorEntry? k = some (idx, entry) :=
        keyEq ▸ ctorEntry?_complete hkeys atIdx
      simp only [List.find?_cons, beq_self_eq_true, Lower.ctorArms, hce, List.cons_append,
        List.map_cons, SourceSemantics.selectArm, bind, Except.bind]
      have hmp : world.matchPattern [] h
          (qualifyPatF F (pC (ctorNameOf idx entry.key) (List.replicate entry.arity .wildcard)))
          (.construct objQName (ctorNameOf idx k) ps) = .ok (some []) := by
        rw [keyEq]
        simp only [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
          List.map_replicate, List.map_nil, World.matchPattern, matchPatternWith, constructorName,
          Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore, Instance.symbol,
          List.isEmpty_nil, List.length_replicate, hpsLen, bne_self_eq_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        rw [matchListWith_attach_eq]
        exact matchListWith_replicate_wild hpsLen
      rw [hmp]; rfl
    · have hkf : (k == cKey) = false := beq_false_of_ne hk
      simp only [List.find?_cons, hkf, Lower.ctorArms]
      have hih := ih tail hnd.2
      cases hce : (Lower.Cx.mk P).ctorEntry? k with
      | none => exact hih
      | some p =>
        rcases p with ⟨i', e'⟩
        obtain ⟨atIdx', keyEq'⟩ := ctorEntry?_sound hce
        have hneCtor : ctorNameOf i' e'.key ≠ ctorNameOf idx cKey := by
          intro heq
          have hiEq : i' = idx := ctorNameOf_idx_inj heq
          subst hiEq
          rw [atIdx, Option.some.injEq] at atIdx'
          subst atIdx'
          exact hk (keyEq'.symm.trans keyEq)
        have hmiss : world.matchPattern [] h
            (qualifyPatF F (pC (ctorNameOf i' e'.key) (List.replicate e'.arity .wildcard)))
            (.construct objQName (ctorNameOf idx cKey) ps) = .ok none := by
          simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
            World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
            bne_iff_ne.mpr hneCtor.symm, pure, Except.pure]
        simp only [List.cons_append, List.map_cons, SourceSemantics.selectArm, bind, Except.bind, hmiss]
        exact hih

private theorem selectArm_objCtorArms_nat_fwd {P : Program} {world : World F} {h : Heap F}
    {n : Nat} :
    ∀ (firsts : List (CtorKey × Lower.Expr)) (tail : List (Lower.Pat × Lower.Expr)),
      SourceSemantics.selectArm world [] h
        (.construct objQName "N" [.field (n : F)])
        ((Lower.ctorArms ⟨P⟩ firsts ++ tail).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
      SourceSemantics.selectArm world [] h
        (.construct objQName "N" [.field (n : F)])
        (tail.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
  intro firsts
  induction firsts with
  | nil => intro tail; rfl
  | cons hd tl ih =>
    intro tail
    rcases hd with ⟨k, body⟩
    simp only [Lower.ctorArms]
    cases hce : (Lower.Cx.mk P).ctorEntry? k with
    | none => exact ih tail
    | some p =>
      rcases p with ⟨i', e'⟩
      have hne := Lower.ctorNameOf_ne_N i' e'.key
      have hmiss : world.matchPattern [] h
          (qualifyPatF F (pC (ctorNameOf i' e'.key) (List.replicate e'.arity .wildcard)))
          (.construct objQName "N" [.field (n : F)]) = .ok none := by
        simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
          World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
          bne_iff_ne.mpr hne.symm, pure, Except.pure]
      simp only [List.cons_append, List.map_cons, SourceSemantics.selectArm, bind, Except.bind, hmiss]
      exact ih tail

/-- **Constructive Forward Simulation of `TypedLower.tCaseE`** across all core scrutinee
representations (`.nat _`, `.w8`, `.w16`, `.enum ind`, `.data did`, `.obj`). -/
theorem eval_tCaseE_complete {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F}
    (fc : FieldCompatible64 F)
    (hkeys : (P.ctors.map (·.key)).Nodup)
    {locals : Environment F Nat} {h h' : Heap F} {dBody : Nat}
    {nx : String} {rx retR : Rep}
    {altExprs : List (CtorKey × Lower.Expr)} {dExpr : Option Lower.Expr}
    {e selectedE : Lower.Expr} {st st' : TState}
    {vScrut : Fir.Val} {wScrut wOut : SourceValue F} {scrutKey : CtorKey} {scrutFs : List Fir.Val}
    (hrxCore : isNatCoreRep rx = true)
    (hloc : locals.find? (·.1 == nx) = some (nx, wScrut))
    (hscrut : TVRScrut P cert (scanFeatures P) h rx vScrut wScrut)
    (hasCtor : vScrut.asCtor P.known = some (scrutKey, scrutFs))
    (hcase : tCaseE { P, cert, feat := scanFeatures P, sched } nx rx retR altExprs dExpr st = .ok (e, st'))
    (hSel : (altExprs.find? (·.1 == scrutKey) = some (scrutKey, selectedE)) ∨
            (altExprs.find? (·.1 == scrutKey) = none ∧ dExpr = some selectedE))
    (hBranch : ∀ extra : Environment F Nat,
      (∀ p ∈ extra, ∃ k, st.nextLocal ≤ k ∧ p.1 = localName k) →
      EvalExprN world dBody [] (extra ++ locals) (qualifyExprF F selectedE) h wOut h') :
    EvalExprN world dBody [] locals (qualifyExprF F e) h wOut h' := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  let firsts : List (CtorKey × Lower.Expr) := Lower.firstPerKey [] altExprs
  have hfirstFind : firsts.find? (·.1 == scrutKey) = altExprs.find? (·.1 == scrutKey) :=
    firstPerKey_nil_find? altExprs scrutKey
  have hfirstNd : (firsts.map Prod.fst).Nodup := firstPerKey_nil_nodup altExprs
  have hPickEq : ∀ (fb : Lower.Expr),
      (dExpr = some selectedE → fb = selectedE) →
      ((firsts.find? (·.1 == scrutKey)).map (·.2)).getD fb = selectedE := by
    intro fb hfb
    rw [hfirstFind]
    rcases hSel with hfound | ⟨hnone, hdSome⟩
    · rw [hfound]; rfl
    · rw [hnone, hfb hdSome]; rfl
  unfold tCaseE at hcase
  let mkCaseBody
      (fL : ∀ {α : Type}, Except String α → TLowerM α)
      (fF : TLowerM String)
      (fM : (Demand → Demand) → TLowerM Unit)
      (fTrap : TCx → Rep → String → TLowerM Lower.Expr)
      (fb : Lower.Expr) : TLowerM Lower.Expr := do
    let pick (ok : Option CtorKey) : TLowerM Lower.Expr := do
      match ok with
      | some k => return ((firsts.find? (fun (p : CtorKey × Lower.Expr) => p.1 == k)).map (fun (p : CtorKey × Lower.Expr) => p.2)).getD fb
      | none => fTrap cx retR "unpinned Nat literal under case"
    match rx with
    | .nat _ | .w8 | .w16 =>
      let zBody ← pick cx.P.known.natZero
      let sBody ← pick cx.P.known.natSucc
      return matchE (vE nx) [(.literal 0, zBody), (.wildcard, sBody)]
    | .enum ind =>
      let some ks := cx.cert.enum? ind | fL (throw s!"case: unknown enum {ind}")
      let arms ← firsts.filterMapM (m := TLowerM) fun ((k, body) : CtorKey × Lower.Expr) => do
        if ks.contains k then
          match cx.ctorEntry? k with
          | some (idx, entry) =>
            return some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body)
          | none => return none
        else return none
      let dfltArm : List (Lower.Pat × Lower.Expr) := match dExpr with | some e => [(.wildcard, e)] | none => []
      let allArms := arms ++ dfltArm
      if allArms.isEmpty then fTrap cx retR "empty enum case"
      else return matchE (vE nx) allArms
    | .data did =>
      let some D := cx.cert.data? did | fL (throw s!"case: unknown data {did}")
      let arms ← firsts.filterMapM (m := TLowerM) fun ((k, body) : CtorKey × Lower.Expr) => do
        if D.ctors.any (·.1 == k) then
          match cx.ctorEntry? k with
          | some (idx, entry) =>
            return some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
              (List.replicate entry.arity .wildcard), body)
          | none => return none
        else return none
      let dfltArm : List (Lower.Pat × Lower.Expr) := match dExpr with | some e => [(.wildcard, e)] | none => []
      let allArms := arms ++ dfltArm
      if allArms.isEmpty then fTrap cx retR "empty data case"
      else return matchE (vE nx) allArms
    | .obj =>
      fM fun dm => { dm with needObj := true }
      let arms := Lower.ctorArms ⟨cx.P⟩ firsts
      let erasedArm : Lower.Pat × Lower.Expr := (pC "E" [], ← fTrap cx retR "case on an erased value")
      let strArm : Lower.Pat × Lower.Expr := (pC "S" [.wildcard], ← fTrap cx retR "case on a string literal")
      let dfltArm : List (Lower.Pat × Lower.Expr) := match dExpr with | some e => [(.wildcard, e)] | none => []
      if skipObjNatArm cx.P firsts then
        return matchE (vE nx) (arms ++ [erasedArm, strArm] ++ dfltArm)
      else do
        let q ← fF
        let zBody ← pick cx.P.known.natZero
        let sBody ← pick cx.P.known.natSucc
        let natArm : Lower.Pat × Lower.Expr := (pN (.bind q), matchE (vE q) [(.literal 0, zBody), (.wildcard, sBody)])
        return matchE (vE nx) (arms ++ [natArm, erasedArm, strArm] ++ dfltArm)
    | .irr => fTrap cx retR "case on erased value"
    | .w32 =>
      let zBody ← pick cx.P.known.natZero
      let sBody ← pick cx.P.known.natSucc
      return matchE (callE "UInt32::compact_field" [callE "UInt32::compact" [vE nx]]) [(.literal 0, zBody), (.wildcard, sBody)]
    | .w64 =>
      fM fun d => { d with needU64Bitwise := true }
      let zBody ← pick cx.P.known.natZero
      let sBody ← pick cx.P.known.natSucc
      return matchE (callE "UInt64::is_zero" [vE nx]) [(.literal 1, zBody), (.wildcard, sBody)]
  have hgo : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (fF : TLowerM String)
      (fM : (Demand → Demand) → TLowerM Unit)
      (fTrap : TCx → Rep → String → TLowerM Lower.Expr),
      (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
      (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (∀ cx' r' msg' s0 res s1, fTrap cx' r' msg' s0 = .ok (res, s1) → s0.nextLocal ≤ s1.nextLocal) →
      (do
        let fb ← match dExpr with | some e => pure e | none => fTrap cx retR "no alternative"
        mkCaseBody fL fF fM fTrap fb) st = .ok (e, st') →
      EvalExprN world dBody [] locals (qualifyExprF F e) h wOut h' := by
    intro fL fF fM fTrap hfL hfF hfM hfTrap h0
    have hFbStep : ∃ fb sFb,
        (match dExpr with | some e => (pure e : TLowerM Lower.Expr) | none => fTrap cx retR "no alternative") st = .ok (fb, sFb) ∧
        mkCaseBody fL fF fM fTrap fb sFb = .ok (e, st') := by
      cases dExpr with
      | some eD =>
        simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind] at h0
        exact ⟨eD, st, rfl, h0⟩
      | none =>
        change (fTrap cx retR "no alternative" >>= mkCaseBody fL fF fM fTrap) st = .ok (e, st') at h0
        exact tBind_ok_inv h0
    obtain ⟨fb, sFb, hFb, hBody0⟩ := hFbStep
    clear h0
    dsimp only [mkCaseBody] at hBody0
    have hfbEq : dExpr = some selectedE → fb = selectedE := by
      intro hdSome
      rw [hdSome] at hFb
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hFb
      exact hFb.1.symm
    have hsFbLe : st.nextLocal ≤ sFb.nextLocal := by
      cases dExpr with
      | some _ =>
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hFb
        rw [hFb.2]
      | none => exact hfTrap _ _ _ _ _ _ hFb
    have hFieldNatCase : ∀ (hfn : rx.isFieldNat = true)
        (hBody : ((match cx.P.known.natZero with
            | some k => (pure (((firsts.find? (fun (p : CtorKey × Lower.Expr) => p.1 == k)).map (fun (p : CtorKey × Lower.Expr) => p.2)).getD fb) : TLowerM Lower.Expr)
            | none => fTrap cx retR "unpinned Nat literal under case") >>= fun zBody =>
          (match cx.P.known.natSucc with
            | some k => (pure (((firsts.find? (fun (p : CtorKey × Lower.Expr) => p.1 == k)).map (fun (p : CtorKey × Lower.Expr) => p.2)).getD fb) : TLowerM Lower.Expr)
            | none => fTrap cx retR "unpinned Nat literal under case") >>= fun sBody =>
          (pure (matchE (vE nx) [(.literal 0, zBody), (.wildcard, sBody)]) : TLowerM Lower.Expr)) sFb = .ok (e, st')),
        EvalExprN world dBody [] locals (qualifyExprF F e) h wOut h' := by
      intro hfn hBody
      have htvr : TVR P cert (scanFeatures P) h rx vScrut wScrut := by
        cases rx <;> first | exact hscrut | simp [Rep.isFieldNat] at hfn
      obtain ⟨n, _, hnLim, rfl, rfl⟩ := htvr.fieldNat_inv hfn
      obtain ⟨zBody, s1, hz, hBody1⟩ := tBind_ok_inv hBody
      obtain ⟨sBody, s2, hs, hret⟩ := tBind_ok_inv hBody1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
      obtain ⟨rfl, rfl⟩ := hret
      have hqual : qualifyExprF F (matchE (vE nx) [(.literal 0, zBody), (.wildcard, sBody)]) =
          .matchValue (.var nx) [(.literal (0 : F), qualifyExprF F zBody), (.wildcard, qualifyExprF F sBody)] := by
        simp [matchE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Nat.cast_zero]
      rw [hqual]
      cases n with
      | zero =>
        simp only [Fir.Val.asCtor] at hasCtor
        cases hkz : P.known.natZero with
        | none => simp [hkz] at hasCtor
        | some kz =>
          simp only [hkz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
          obtain ⟨rfl, rfl⟩ := hasCtor
          simp only [cx, hkz, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hz
          obtain ⟨rfl, _⟩ := hz
          rw [hPickEq fb hfbEq]
          exact mkF_match_lit_hit (by simpa using EvalExprN.var (world := world) (d := dBody) (types := []) hloc)
            (hBranch [] (fun _ h => by cases h))
      | succ m =>
        have hpos : 0 < m + 1 := Nat.succ_pos m
        have hneF : ((m + 1 : Nat) : F) ≠ (0 : F) := fc.ne_zero_of_pos56 hpos hnLim
        simp only [Fir.Val.asCtor] at hasCtor
        cases hks : P.known.natSucc with
        | none => simp [hks] at hasCtor
        | some ks =>
          simp only [hks, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
          obtain ⟨rfl, rfl⟩ := hasCtor
          simp only [cx, hks, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, _⟩ := hs
          rw [hPickEq fb hfbEq]
          exact mkF_match_lit_miss hneF (.var hloc)
            (hBranch [] (fun _ h => by cases h))
    cases rx with
    | nat _ => dsimp only at hBody0; exact hFieldNatCase rfl hBody0
    | w8 => dsimp only at hBody0; exact hFieldNatCase rfl hBody0
    | w16 => dsimp only at hBody0; exact hFieldNatCase rfl hBody0
    | w32 | w64 => simp [isNatCoreRep] at hrxCore
    | irr =>
      obtain ⟨rfl, _⟩ := TVR_irr_inv hscrut
      simp [Fir.Val.asCtor] at hasCtor
    | «enum» ind =>
      dsimp only at hBody0
      obtain ⟨ks, cInfo, idx, entry, henum, hmem, atIdx, keyEq, harity, rfl, rfl⟩ := TVR_enum_inv hscrut
      simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hasCtor
      obtain ⟨rfl, rfl⟩ := hasCtor
      simp only [cx, henum] at hBody0
      let fArm : CtorKey × Lower.Expr → Option (Lower.Pat × Lower.Expr) := fun (k, body) =>
        if ks.contains k then
          match Lower.ctorEntry? P k with
          | some (i, en) => some (.construct (.named (enumName ind) []) (ctorNameOf i en.key) [], body)
          | none => none
        else none
      have hfm : firsts.filterMapM (m := TLowerM) (fun (k, body) =>
          (pure (fArm (k, body)) : TLowerM (Option (Lower.Pat × Lower.Expr)))) sFb =
          .ok (firsts.filterMap fArm, sFb) := filterMapM_pure_ok fArm firsts sFb
      obtain ⟨arms, s1, harms, hBody1⟩ := tBind_ok_inv hBody0
      have harmsEq : arms = firsts.filterMap fArm ∧ s1 = sFb := by
        have hstepEq : (fun (p : CtorKey × Lower.Expr) =>
            if ks.contains p.1 then
              match cx.ctorEntry? p.1 with
              | some (i, en) => (pure (some (.construct (.named (enumName ind) []) (ctorNameOf i en.key) [], p.2)) : TLowerM _)
              | none => pure none
            else pure none) = (fun p => (pure (fArm p) : TLowerM _)) := by
          funext ⟨k, body⟩
          dsimp only [fArm]
          simp only [TCx.ctorEntry?, cx]
          split <;> first | rfl | (split <;> rfl)
        rw [hstepEq, hfm, Except.ok.injEq, Prod.mk.injEq] at harms
        exact ⟨harms.1.symm, harms.2.symm⟩
      obtain ⟨rfl, rfl⟩ := harmsEq
      let dfltArm : List (Lower.Pat × Lower.Expr) := match dExpr with | some e => [(.wildcard, e)] | none => []
      have hNonEmpty : (firsts.filterMap fArm ++ dfltArm).isEmpty = false := by
        rcases hSel with hfound | ⟨_, hdSome⟩
        · rw [← hfirstFind] at hfound
          have hmemF : (cInfo.key, selectedE) ∈ firsts := List.mem_of_find?_eq_some hfound
          have hce : Lower.ctorEntry? P cInfo.key = some (idx, entry) := keyEq ▸ ctorEntry?_complete hkeys atIdx
          have hmemArm : (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], selectedE) ∈
              firsts.filterMap fArm :=
            List.mem_filterMap.mpr ⟨(cInfo.key, selectedE), hmemF, by simp [fArm, hmem, hce]⟩
          cases hlist : firsts.filterMap fArm ++ dfltArm with
          | nil =>
            have : (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], selectedE) ∈ ([] : List _) :=
              hlist ▸ List.mem_append_left _ hmemArm
            cases this
          | cons _ _ => rfl
        · simp [dfltArm, hdSome]
      simp only [dfltArm] at hNonEmpty
      simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hBody1
      obtain ⟨rfl, rfl⟩ := hBody1
      have hsel := selectArm_ctorFilterMap_fwd (world := world) (h := h) (typeName := enumName ind)
        (ws := []) (pFilter := fun k => ks.contains k) (mkPats := fun _ => [])
        hkeys atIdx keyEq harity.symm (by simp [harity]) (List.contains_iff_mem.mpr hmem) firsts dfltArm hfirstNd
      have hsel' : SourceSemantics.selectArm world [] h
          (.construct (enumQName ind) (ctorNameOf idx cInfo.key) [])
          ((firsts.filterMap fArm ++ dfltArm).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
          .ok (some ([], qualifyExprF F selectedE)) := by
        rw [qualifyName_enumName] at hsel
        rw [hfirstFind] at hsel
        rcases hSel with hfound | ⟨hnone, hdSome⟩
        · rw [hfound] at hsel; exact hsel
        · rw [hnone] at hsel
          rw [hsel]
          simp [dfltArm, hdSome, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, bind, Except.bind, pure, Except.pure]
      simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine .matchValue (.var hloc) ?_ (hBranch [] (fun _ h => by cases h))
      rw [map_qualifyArmsF_fwd]; exact hsel'
    | data did =>
      dsimp only at hBody0
      obtain ⟨D, cInfo, fl, idx, entry, fs, ws, hD, hcMem, atIdx, keyEq, harFs, hflLen, hfields, rfl, rfl⟩ := hscrut
      simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hasCtor
      obtain ⟨rfl, rfl⟩ := hasCtor
      have hwsLen : ws.length = entry.arity := by have := hfields.length_eq.2; omega
      have hkeep : D.ctors.any (·.1 == cInfo.key) = true :=
        List.any_eq_true.mpr ⟨(cInfo.key, fl), hcMem, beq_self_eq_true _⟩
      simp only [cx, hD] at hBody0
      let fArm : CtorKey × Lower.Expr → Option (Lower.Pat × Lower.Expr) := fun (k, body) =>
        if D.ctors.any (·.1 == k) then
          match Lower.ctorEntry? P k with
          | some (i, en) => some (.construct (.named (dataName did) []) (ctorNameOf i en.key)
              (List.replicate en.arity .wildcard), body)
          | none => none
        else none
      have hfm : firsts.filterMapM (m := TLowerM) (fun (k, body) =>
          (pure (fArm (k, body)) : TLowerM (Option (Lower.Pat × Lower.Expr)))) sFb =
          .ok (firsts.filterMap fArm, sFb) := filterMapM_pure_ok fArm firsts sFb
      obtain ⟨arms, s1, harms, hBody1⟩ := tBind_ok_inv hBody0
      have harmsEq : arms = firsts.filterMap fArm ∧ s1 = sFb := by
        have hstepEq : (fun (p : CtorKey × Lower.Expr) =>
            if D.ctors.any (·.1 == p.1) then
              match cx.ctorEntry? p.1 with
              | some (i, en) => (pure (some (.construct (.named (dataName did) []) (ctorNameOf i en.key)
                  (List.replicate en.arity .wildcard), p.2)) : TLowerM _)
              | none => pure none
            else pure none) = (fun p => (pure (fArm p) : TLowerM _)) := by
          funext ⟨k, body⟩
          dsimp only [fArm]
          simp only [TCx.ctorEntry?, cx]
          split <;> first | rfl | (split <;> rfl)
        rw [hstepEq, hfm, Except.ok.injEq, Prod.mk.injEq] at harms
        exact ⟨harms.1.symm, harms.2.symm⟩
      obtain ⟨rfl, rfl⟩ := harmsEq
      let dfltArm : List (Lower.Pat × Lower.Expr) := match dExpr with | some e => [(.wildcard, e)] | none => []
      have hNonEmpty : (firsts.filterMap fArm ++ dfltArm).isEmpty = false := by
        rcases hSel with hfound | ⟨_, hdSome⟩
        · rw [← hfirstFind] at hfound
          have hmemF : (cInfo.key, selectedE) ∈ firsts := List.mem_of_find?_eq_some hfound
          have hce : Lower.ctorEntry? P cInfo.key = some (idx, entry) := keyEq ▸ ctorEntry?_complete hkeys atIdx
          have hmemArm : (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
              (List.replicate entry.arity .wildcard), selectedE) ∈ firsts.filterMap fArm :=
            List.mem_filterMap.mpr ⟨(cInfo.key, selectedE), hmemF, by simp [fArm, hkeep, hce]⟩
          cases hlist : firsts.filterMap fArm ++ dfltArm with
          | nil =>
            have : (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
                (List.replicate entry.arity .wildcard), selectedE) ∈ ([] : List _) :=
              hlist ▸ List.mem_append_left _ hmemArm
            cases this
          | cons _ _ => rfl
        · simp [dfltArm, hdSome]
      simp only [dfltArm] at hNonEmpty
      simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hBody1
      obtain ⟨rfl, rfl⟩ := hBody1
      have hsel := selectArm_ctorFilterMap_fwd (world := world) (h := h) (typeName := dataName did)
        (ws := ws) (pFilter := fun k => D.ctors.any (·.1 == k))
        (mkPats := fun a => List.replicate a .wildcard)
        hkeys atIdx keyEq hwsLen rfl hkeep firsts dfltArm hfirstNd
      have hsel' : SourceSemantics.selectArm world [] h
          (.construct (dataQName did) (ctorNameOf idx cInfo.key) ws)
          ((firsts.filterMap fArm ++ dfltArm).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
          .ok (some ([], qualifyExprF F selectedE)) := by
        rw [qualifyName_dataName] at hsel
        rw [hfirstFind] at hsel
        rcases hSel with hfound | ⟨hnone, hdSome⟩
        · rw [hfound] at hsel; exact hsel
        · rw [hnone] at hsel
          rw [hsel]
          simp [dfltArm, hdSome, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, bind, Except.bind, pure, Except.pure]
      simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine .matchValue (.var hloc) ?_ (hBranch [] (fun _ h => by cases h))
      rw [map_qualifyArmsF_fwd]; exact hsel'
    | obj =>
      dsimp only at hBody0
      have hvr : VR P objQName bytesQName h vScrut wScrut := TVR_obj_inv hscrut
      obtain ⟨_, s1, hm1, hBody1⟩ := tBind_ok_inv hBody0
      rw [hfM] at hm1; cases hm1
      obtain ⟨eErased, s2, hEr, hBody2⟩ := tBind_ok_inv hBody1
      obtain ⟨eStr, s3, hSt, h0⟩ := tBind_ok_inv hBody2
      have hs2Le : sFb.nextLocal ≤ s2.nextLocal := by simpa using hfTrap _ _ _ _ _ _ hEr
      have hs3Le : st.nextLocal ≤ s3.nextLocal :=
        le_trans hsFbLe (le_trans hs2Le (hfTrap _ _ _ _ _ _ hSt))
      let erasedArm : Lower.Pat × Lower.Expr := (pC "E" [], eErased)
      let strArm : Lower.Pat × Lower.Expr := (pC "S" [.wildcard], eStr)
      let dfltArm : List (Lower.Pat × Lower.Expr) := match dExpr with | some e => [(.wildcard, e)] | none => []
      cases hvr with
      | erased => simp [Fir.Val.asCtor] at hasCtor
      | str _ => simp [Fir.Val.asCtor] at hasCtor
      | @ctor cInfo idx entry fs0 ps atIdx keyEq arityEq hvs =>
        simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hasCtor
        obtain ⟨rfl, rfl⟩ := hasCtor
        have hpsLen : ps.length = entry.arity := (VRs_length_eq hvs).trans arityEq
        have hmissN : ∀ p, world.matchPattern [] h (qualifyPatF F (pN p))
            (.construct objQName (ctorNameOf idx cInfo.key) ps) = .ok none := by
          intro p
          have hne := Lower.ctorNameOf_ne_N idx cInfo.key
          simp [pN, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
            World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
            bne_iff_ne.mpr hne, pure, Except.pure]
        have hmissE : world.matchPattern [] h (qualifyPatF F (pC "E" []))
            (.construct objQName (ctorNameOf idx cInfo.key) ps) = .ok none := by
          have hne := Lower.ctorNameOf_ne_E idx cInfo.key
          simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
            World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
            bne_iff_ne.mpr hne, pure, Except.pure]
        have hmissS : world.matchPattern [] h (qualifyPatF F (pC "S" [.wildcard]))
            (.construct objQName (ctorNameOf idx cInfo.key) ps) = .ok none := by
          have hne := Lower.ctorNameOf_ne_S idx cInfo.key
          simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
            World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
            bne_iff_ne.mpr hne, pure, Except.pure]
        by_cases hskip : skipObjNatArm P firsts = true
        · simp only [cx, hskip, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          have hsel := selectArm_objCtorArms_ctor_fwd (world := world) (h := h) hkeys atIdx keyEq hpsLen
            firsts ([erasedArm, strArm] ++ dfltArm) hfirstNd
          rw [hfirstFind] at hsel
          have hsel' : SourceSemantics.selectArm world [] h
              (.construct objQName (ctorNameOf idx cInfo.key) ps)
              ((Lower.ctorArms ⟨P⟩ firsts ++ [erasedArm, strArm] ++ dfltArm).map
                fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
              .ok (some ([], qualifyExprF F selectedE)) := by
            rw [List.append_assoc]
            rcases hSel with hfound | ⟨hnone, hdSome⟩
            · rw [hfound] at hsel; exact hsel
            · rw [hnone] at hsel; rw [hsel]
              simp only [erasedArm, strArm, dfltArm, hdSome, List.cons_append, List.nil_append,
                List.map_cons, List.map_nil, SourceSemantics.selectArm, bind, Except.bind,
                hmissE, hmissS]
              simp [World.matchPattern, matchPatternWith, qualifyPatF, qualifyPat,
                Aiur.Generic.Pattern.map, pure, Except.pure]
          simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          refine .matchValue (.var hloc) ?_ (hBranch [] (fun _ h => by cases h))
          rw [map_qualifyArmsF_fwd]; exact hsel'
        · simp only [cx, hskip, Bool.false_eq_true, ↓reduceIte] at h0
          obtain ⟨q, s4, hq, h0⟩ := tBind_ok_inv h0
          rw [hfF] at hq; cases hq
          obtain ⟨zBody, s5, _, h0⟩ := tBind_ok_inv h0
          obtain ⟨sBody, s6, _, hret⟩ := tBind_ok_inv h0
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
          obtain ⟨rfl, rfl⟩ := hret
          let natArm : Lower.Pat × Lower.Expr := (pN (.bind (localName s3.nextLocal)),
            matchE (vE (localName s3.nextLocal)) [(.literal 0, zBody), (.wildcard, sBody)])
          have hsel := selectArm_objCtorArms_ctor_fwd (world := world) (h := h) hkeys atIdx keyEq hpsLen
            firsts ([natArm, erasedArm, strArm] ++ dfltArm) hfirstNd
          rw [hfirstFind] at hsel
          have hsel' : SourceSemantics.selectArm world [] h
              (.construct objQName (ctorNameOf idx cInfo.key) ps)
              ((Lower.ctorArms ⟨P⟩ firsts ++ [natArm, erasedArm, strArm] ++ dfltArm).map
                fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
              .ok (some ([], qualifyExprF F selectedE)) := by
            rw [List.append_assoc]
            rcases hSel with hfound | ⟨hnone, hdSome⟩
            · rw [hfound] at hsel; exact hsel
            · rw [hnone] at hsel; rw [hsel]
              simp only [natArm, erasedArm, strArm, dfltArm, hdSome, List.cons_append, List.nil_append,
                List.map_cons, List.map_nil, SourceSemantics.selectArm, bind, Except.bind,
                hmissN, hmissE, hmissS]
              simp [World.matchPattern, matchPatternWith, qualifyPatF, qualifyPat,
                Aiur.Generic.Pattern.map, pure, Except.pure]
          simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          refine .matchValue (.var hloc) ?_ (hBranch [] (fun _ h => by cases h))
          rw [map_qualifyArmsF_fwd]; exact hsel'
      | @nat n hnLim =>
        have hmissE : world.matchPattern [] h (qualifyPatF F (pC "E" []))
            (.construct objQName "N" [.field (n : F)]) = .ok none := by
          simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
            World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore, pure, Except.pure]
        have hmissS : world.matchPattern [] h (qualifyPatF F (pC "S" [.wildcard]))
            (.construct objQName "N" [.field (n : F)]) = .ok none := by
          simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
            World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore, pure, Except.pure]
        by_cases hskip : skipObjNatArm P firsts = true
        · simp only [cx, hskip, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          -- Since `skipObjNatArm = true`, neither `natZero` nor `natSucc` is in `firsts`, so `dExpr = some selectedE`!
          unfold skipObjNatArm at hskip
          cases hkz : P.known.natZero with
          | none => simp [hkz] at hskip
          | some kz =>
            cases hks : P.known.natSucc with
            | none => simp [hkz, hks] at hskip
            | some ks =>
              simp only [hkz, hks, Bool.and_eq_true, Option.isNone_iff_eq_none] at hskip
              have hscNone : firsts.find? (·.1 == scrutKey) = none := by
                cases n with
                | zero =>
                  simp only [Fir.Val.asCtor, hkz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
                  obtain ⟨rfl, _⟩ := hasCtor; exact hskip.1
                | succ m =>
                  simp only [Fir.Val.asCtor, hks, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
                  obtain ⟨rfl, _⟩ := hasCtor; exact hskip.2
              have hdSome : dExpr = some selectedE := by
                rw [hfirstFind] at hscNone
                rcases hSel with hfound | ⟨_, hdSome⟩
                · rw [hscNone] at hfound; cases hfound
                · exact hdSome
              have hsel := selectArm_objCtorArms_nat_fwd (P := P) (world := world) (h := h) (n := n)
                firsts ([erasedArm, strArm] ++ dfltArm)
              simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
              refine .matchValue (.var hloc) ?_ (hBranch [] (fun _ h => by cases h))
              rw [map_qualifyArmsF_fwd, List.append_assoc, hsel]
              simp only [erasedArm, strArm, dfltArm, hdSome, List.cons_append, List.nil_append,
                List.map_cons, List.map_nil, SourceSemantics.selectArm, bind, Except.bind,
                hmissE, hmissS]
              simp [World.matchPattern, matchPatternWith, qualifyPatF, qualifyPat,
                Aiur.Generic.Pattern.map, pure, Except.pure]
        · simp only [cx, hskip, Bool.false_eq_true, ↓reduceIte] at h0
          obtain ⟨q, s4, hq, h0⟩ := tBind_ok_inv h0
          rw [hfF] at hq; cases hq
          obtain ⟨zBody, s5, hz, h0⟩ := tBind_ok_inv h0
          obtain ⟨sBody, s6, hs, hret⟩ := tBind_ok_inv h0
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
          obtain ⟨rfl, rfl⟩ := hret
          let qNm := localName s3.nextLocal
          let natArm : Lower.Pat × Lower.Expr := (pN (.bind qNm),
            matchE (vE qNm) [(.literal 0, zBody), (.wildcard, sBody)])
          have hsel := selectArm_objCtorArms_nat_fwd (P := P) (world := world) (h := h) (n := n)
            firsts ([natArm, erasedArm, strArm] ++ dfltArm)
          have hhitN : world.matchPattern [] h (qualifyPatF F (pN (.bind qNm)))
              (.construct objQName "N" [.field (n : F)]) = .ok (some [(qNm, .field (n : F))]) := by
            simp [pN, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
              World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
              Instance.symbol, List.isEmpty_nil, matchListWith, bind, Except.bind, pure, Except.pure]
          have evInner : EvalExprN world dBody [] ([(qNm, .field (n : F))] ++ locals)
              (qualifyExprF F (matchE (vE qNm) [(.literal 0, zBody), (.wildcard, sBody)])) h wOut h' := by
            have hqual : qualifyExprF F (matchE (vE qNm) [(.literal 0, zBody), (.wildcard, sBody)]) =
                .matchValue (.var qNm) [(.literal (0 : F), qualifyExprF F zBody), (.wildcard, qualifyExprF F sBody)] := by
              simp [matchE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                Aiur.Generic.Pattern.map, Nat.cast_zero]
            rw [hqual]
            have hExtra : ∀ p ∈ ([(qNm, .field (n : F))] : Environment F Nat),
                ∃ k, st.nextLocal ≤ k ∧ p.1 = localName k := by
              intro p hp
              simp only [List.mem_singleton] at hp; subst hp
              exact ⟨s3.nextLocal, hs3Le, rfl⟩
            cases n with
            | zero =>
              simp only [Fir.Val.asCtor] at hasCtor
              cases hkz : P.known.natZero with
              | none => simp [hkz] at hasCtor
              | some kz =>
                simp only [hkz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
                obtain ⟨rfl, rfl⟩ := hasCtor
                simp only [hkz, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hz
                obtain ⟨rfl, _⟩ := hz
                rw [hPickEq fb hfbEq]
                have evQ : EvalExprN world dBody [] ([(qNm, .field ((0 : Nat) : F))] ++ locals)
                    (.var qNm) h (.field (0 : F)) h := by
                  rw [Nat.cast_zero]
                  exact .var (by simp)
                exact mkF_match_lit_hit evQ (hBranch _ hExtra)
            | succ m =>
              have hpos : 0 < m + 1 := Nat.succ_pos m
              have hneF : ((m + 1 : Nat) : F) ≠ (0 : F) := fc.ne_zero_of_pos56 hpos hnLim
              simp only [Fir.Val.asCtor] at hasCtor
              cases hks : P.known.natSucc with
              | none => simp [hks] at hasCtor
              | some ks =>
                simp only [hks, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
                obtain ⟨rfl, rfl⟩ := hasCtor
                simp only [hks, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
                obtain ⟨rfl, _⟩ := hs
                rw [hPickEq fb hfbEq]
                exact mkF_match_lit_miss hneF (.var (by simp))
                  (hBranch _ hExtra)
          simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          refine .matchValue (.var hloc) ?_ evInner
          rw [map_qualifyArmsF_fwd, List.append_assoc]
          dsimp only [natArm, erasedArm, strArm, dfltArm, qNm, matchE, vE] at hsel
          rw [hsel]
          simp only [List.cons_append, List.map_cons, SourceSemantics.selectArm,
            bind, Except.bind]
          dsimp only [qNm] at hhitN
          rw [hhitN]
          rfl
  refine hgo _ _ _ _ (fun r _ => by cases r <;> rfl) (fun _ => rfl) (fun _ _ => rfl) ?_ hcase
  -- `tTrapE` delegates to `dummyOfRepAux`, which never changes `nextLocal`!
  intro cx' r' msg' s0 res s1 htr
  have hDummyNl :
      ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α)
        (fM : (Demand → Demand) → TLowerM Unit)
        (fDummy : Nat → TCx → Rep → TLowerM Lower.Expr),
        (∀ fuel cx0 r0, fDummy fuel cx0 r0 =
          match r0 with
          | .irr => pure (.tuple [])
          | .nat _ | .w8 | .w16 => pure (litE 0)
          | .w32 => pure (callE "UInt32::from_field" [litE 0])
          | .w64 => do
            fM fun d => { d with needU64Bitwise := true }
            pure (callE "UInt64::from_field" [litE 0])
          | .enum ind => do
            let some (k :: _) := cx0.cert.enum? ind | fL (throw s!"dummy: empty enum {ind}")
            let some (idx, e) := cx0.ctorEntry? k | fL (throw "dummy: missing enum ctor")
            return .construct (enumName ind) (some []) (ctorNameOf idx e.key) []
          | .data d =>
            match fuel with
            | 0 => fL (throw s!"dummy: data {d} exceeded depth")
            | fuel' + 1 => do
              let some D := cx0.cert.data? d | fL (throw s!"dummy: missing data {d}")
              let some (k, fl) := D.ctors.find? (fun (_, fl) => fl.all fun s => cx0.rep s != .data d)
                | fL (throw s!"dummy: data {d} has no base constructor")
              let some (idx, e) := cx0.ctorEntry? k | fL (throw "dummy: missing data ctor")
              let args ← fl.mapM (m := TLowerM) fun s => do
                let fr := cx0.rep s
                let dv ← fDummy fuel' cx0 fr
                return if dataFieldNeedsPtr cx0.P cx0.cert cx0.feat d fr then .store dv else dv
              let node : Lower.Expr := .construct (dataName d) (some []) (ctorNameOf idx e.key) args
              return if dataIsPtr cx0.P cx0.cert cx0.feat d then .store node else node
          | .obj => do
            fM fun d => { d with needObj := true }
            pure erasedE) →
        (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        ∀ fuel cx0 r0 sA eA sB, fDummy fuel cx0 r0 sA = .ok (eA, sB) → sA.nextLocal ≤ sB.nextLocal := by
    intro fL fM fDummy hDef hfL hfM fuel
    induction fuel with
    | zero =>
      intro cx0 r0 sA eA sB h0
      rw [hDef] at h0
      cases r0 with
      | irr | nat _ | w8 | w16 | w32 =>
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
        rw [h0.2]
      | w64 | obj =>
        obtain ⟨_, s1, hm, hret⟩ := tBind_ok_inv h0
        rw [hfM] at hm; cases hm
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
        rw [← hret.2]
      | «enum» ind =>
        cases h1 : cx0.cert.enum? ind with
        | none => simp [h1, hfL] at h0
        | some ks =>
          cases ks with
          | nil => simp [h1, hfL] at h0
          | cons k _ =>
            cases h2 : cx0.ctorEntry? k with
            | none => simp [h1, h2, hfL] at h0
            | some ie =>
              rcases ie with ⟨idx, e⟩
              simp only [h1, h2, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
              rw [h0.2]
      | data d => simp [hfL] at h0
    | succ fuel' ih =>
      intro cx0 r0 sA eA sB h0
      rw [hDef] at h0
      cases r0 with
      | irr | nat _ | w8 | w16 | w32 =>
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
        rw [h0.2]
      | w64 | obj =>
        obtain ⟨_, s1, hm, hret⟩ := tBind_ok_inv h0
        rw [hfM] at hm; cases hm
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
        rw [← hret.2]
      | «enum» ind =>
        cases h1 : cx0.cert.enum? ind with
        | none => simp [h1, hfL] at h0
        | some ks =>
          cases ks with
          | nil => simp [h1, hfL] at h0
          | cons k _ =>
            cases h2 : cx0.ctorEntry? k with
            | none => simp [h1, h2, hfL] at h0
            | some ie =>
              rcases ie with ⟨idx, e⟩
              simp only [h1, h2, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
              rw [h0.2]
      | data d =>
        cases h1 : cx0.cert.data? d with
        | none => simp [h1, hfL] at h0
        | some D =>
          cases h2 : D.ctors.find? (fun (_, fl) => fl.all fun s => cx0.rep s != .data d) with
          | none => simp [h1, h2, hfL] at h0
          | some kf =>
            rcases kf with ⟨k, fl⟩
            cases h3 : cx0.ctorEntry? k with
            | none => simp [h1, h2, h3, hfL] at h0
            | some ie =>
              rcases ie with ⟨idx, e⟩
              simp only [h1, h2, h3] at h0
              obtain ⟨args, sM, h4, hret⟩ := tBind_ok_inv h0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
              rw [← hret.2]
              have hmapLe : ∀ (xs : List Shape) sX ys sY,
                  (xs.mapM (m := TLowerM) fun s => do
                    let fr := cx0.rep s
                    let dv ← fDummy fuel' cx0 fr
                    return if dataFieldNeedsPtr cx0.P cx0.cert cx0.feat d fr then .store dv else dv) sX = .ok (ys, sY) →
                  sX.nextLocal ≤ sY.nextLocal := by
                intro xs
                induction xs with
                | nil =>
                  intro sX ys sY hm
                  simp only [List.mapM_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
                  rw [hm.2]
                | cons x xt ihx =>
                  intro sX ys sY hm
                  simp only [List.mapM_cons] at hm
                  obtain ⟨_, s1', hhd, hm⟩ := tBind_ok_inv hm
                  obtain ⟨_, s2', htl, hm⟩ := tBind_ok_inv hm
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
                  rw [← hm.2]
                  obtain ⟨dv, sD, hdv, hret⟩ := tBind_ok_inv hhd
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
                  rw [← hret.2] at htl
                  exact le_trans (ih cx0 (cx0.rep x) sX dv sD hdv) (ihx sD _ s2' htl)
              exact hmapLe fl sA args sM h4
  have hTrapUnpack :
      ∀ (fT : TCx → Rep → String → TLowerM Lower.Expr) (fD : Nat → TCx → Rep → TLowerM Lower.Expr),
        (∀ cx0 r0 m0, fT cx0 r0 m0 = do
          let dv ← fD (cx0.cert.datas.length + 2) cx0 r0
          return seqE (.builtin (.assertEq (assertion m0)) [litE 0, litE 1]) dv) →
        (∀ fuel cx0 r0 sA eA sB, fD fuel cx0 r0 sA = .ok (eA, sB) → sA.nextLocal ≤ sB.nextLocal) →
        fT cx' r' msg' s0 = .ok (res, s1) → s0.nextLocal ≤ s1.nextLocal := by
    intro fT fD hft hfd h0
    rw [hft] at h0
    obtain ⟨dv, sD, hdv, hret⟩ := tBind_ok_inv h0
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
    rw [← hret.2]
    exact hfd _ _ _ _ _ _ hdv
  refine hTrapUnpack _ _ (fun _ _ _ => rfl) ?_ htr
  exact hDummyNl _ _ _ (fun fuel cx0 r0 => by cases r0 <;> (try cases fuel) <;> rfl)
    (fun r _ => by cases r <;> rfl) (fun _ _ => rfl)

end ForwardCore2

end IxCC.AiurBackend.TypedForward
