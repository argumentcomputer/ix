import IxCCAiur.CertifiedEntryLimbs
import IxCCAiur.FieldLowerProof
import IxCCAiur.InlineFuseDriverBridge

/-! # Post-BigNat passes of fused entry builds

`CertifiedPassChain.PostBigNatChain wFinal wBig` relates the final linked world to the world
the BigNat-lowered code is checked against. This module provides the pieces of such a chain
that follow from decidable checks, together with the structural facts that bound what any
chain can be.

* **Native field bindings.** `checkNativeFieldBinding fns b` holds when the `Prog` function
  bound by `b` already has the native body `FieldLower.fieldOpBody b.op` over distinct
  parameters (every `FieldOp` except `div`). In any world that prepares `fns` untyped
  (`InlineFuseProof.WorldProvidesFn`) and satisfies `FieldsIsZeroSpec`, such a binding
  satisfies `FieldLowerProof.FieldBindingSpec` (`fieldBindingSpec_of_native`).
* **`FieldsIsZeroSpec` on reference worlds.** `fieldsIsZeroSpec_unfusedWorld` transfers the
  `Fields::is_zero` contract of a checked source `s` to `unfusedWorld s.world fns`.
* **Field lowering between reference worlds.** `fieldLowerStep_unfused` builds
  `FieldLowerStep (unfusedWorld w (lowerFieldOps cfg fns)) (unfusedWorld w fns)` from the
  name/parameter/plainness side conditions and a `FieldLowerSpec`; `checkFieldLowerUnfused`
  decides all of them except the constant-helper contract `ConstHelperSpec`, which
  `fieldLowerStep_of_checkFieldLowerUnfused` takes as a hypothesis when
  `cfg.foldConstHelpers = true`.
* **Real source worlds admit no untyped provision.** `Generic.Source.world` type-checks
  arguments in `prepare`, so `WorldProvidesFn s.world name pNames body` is false for every
  non-empty `pNames` (`not_worldProvidesFn_sourceWorld`). Every non-identity step of
  `PostBigNatChain` (`FieldLowerStep.lower`, `InlineFuseStep.fuse`, `PartialEvalStep.eval`
  and the five linker bridges of `LinkPassesStep`) requires this provision of its *before*
  world. With `wBig = sBig.world` for a `Generic.Source sBig`, as `entryChecks_implies_linked`
  fixes it, the bottom non-identity step therefore only exists when all of its functions are
  nullary (`FieldLowerStep.sourceWorld_nullary`, `InlineFuseStep.sourceWorld_refl`). A fused
  build has to take `wBig` to be a reference world such as `unfusedWorld`, for which
  `BigNatChainBridge.bigLoweredWorld_unfusedWorld` supplies `BigLoweredWorld`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedEntryPost

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Driver (F)
open Lower (Fn qualified hasDoubleColon qualifyExprF)
open FieldLower (FieldBinding FieldOp fieldOpBody)
open InlineFuseProof (SameAuxWorld WorldHasFns WorldProvidesFn WorldProvidesFns
  overlayWorld overlayWorld_hasFns overlayWorld_providesFns overlayWorld_prepare_other
  isProgQName isProgQName_qualified)
open InlineFuseDriverBridge (unfusedWorld stripProgWorld stripBogusProgDollar
  sameAuxWorld_unfusedWorld sameAuxWorld_stripBogusProgDollar stripBogusProgDollar_prepare_nonProg
  checkLibNoProgCalls checkNoDollarCalls checkProgNonGeneric checkNoDollarMaps
  evalFn_unfusedWorld_to_source evalFn_to_stripBogusProgDollar libSelfContained_unfusedWorld)
open FieldLowerProof (FieldsIsZeroSpec FieldBindingSpec FieldLowerSpec ConstHelperSpec)
open CertifiedPassChain (FieldLowerStep InlineFuseStep)

/-! ## Real source worlds -/

section SourceWorld

variable {K : Type} [Field K] [DecidableEq K]

/-- `s.world` prepares a call only on arguments of the declared parameter types, so no
real source world prepares a function with parameters on every argument list of the right
length. -/
theorem not_worldProvidesFn_sourceWorld (s : Generic.Source K) {name : String}
    {pNames : List String} {body : Aiur.Generic.Expr K} (hne : pNames ≠ []) :
    ¬ WorldProvidesFn s.world name pNames body := by
  intro hp
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h1 := hp ((a :: rest).map fun _ => (.field 0 : SourceValue K)) (by simp)
  have h2 := hp ((a :: rest).map fun _ => (.tuple [] : SourceValue K)) (by simp)
  simp only [Generic.Source.world, sourceWorld] at h1 h2
  cases hsf : s.program.sourceFunction? name with
  | some sf =>
    rw [hsf] at h1 h2
    simp only [SourceFunction.prepare] at h1 h2
    split at h1
    · next c1 =>
      split at h2
      · next c2 =>
        have h := c1.1.symm.trans c2.1
        simp [Value.type] at h
      · cases h2
    · cases h1
  | none =>
    rw [hsf] at h1
    simp only [bind, Except.bind] at h1
    split at h1
    · cases h1
    · injection h1 with h
      simp at h

/-- Untyped provision of `fns` by a real source world forces every function of `fns` to be
nullary. -/
theorem worldProvidesFns_sourceWorld_nullary (s : Generic.Source K) {fns : List Fn}
    (h : WorldProvidesFns s.world fns) : ∀ f ∈ fns, f.params = [] := by
  intro f hf
  by_contra hne
  have hne' : f.params.map Prod.fst ≠ [] := by simpa using hne
  exact not_worldProvidesFn_sourceWorld s hne' (h f hf)

end SourceWorld

/-- A field-lowering step out of a real source world is the identity or lowers only nullary
functions. -/
theorem FieldLowerStep.sourceWorld_nullary {w : World F} {s : Generic.Source F}
    (step : FieldLowerStep w s.world) :
    w = s.world ∨ ∃ (cfg : FieldLower.Config) (fns : List Fn),
      (∀ f ∈ fns, f.params = []) ∧ WorldHasFns w (FieldLower.lowerFieldOps cfg fns) := by
  cases step with
  | refl h => exact Or.inl h
  | lower _ cfg fns _ _ _ _ _ _ hPrunedHas _ _ _ hOrigProv _ _ _ =>
    exact Or.inr ⟨cfg, fns, worldProvidesFns_sourceWorld_nullary s hOrigProv, hPrunedHas⟩

/-- An inline-fuse step out of a real source world on a non-library call with arguments is
the identity. -/
theorem InlineFuseStep.sourceWorld_refl {w : World F} {s : Generic.Source F} {qnm : String}
    {args : List (SourceValue F)} {h : Heap F}
    (step : InlineFuseStep w s.world qnm args h) (hlibSig : InlineFuseProof.libFnSig qnm = none)
    (hargs : args ≠ []) : w = s.world := by
  cases step with
  | refl hEq => exact hEq
  | fuse enums fns _ ptys _ _ _ _ _ _ hOrigProv _ _ _ _ hSig hArgs =>
    exfalso
    obtain ⟨f, hf, hnm, hp⟩ : ∃ f ∈ fns, qualified f.name = qnm ∧
        f.params.map Prod.snd = ptys := by
      unfold InlineFuseProof.fnSigsOf at hSig
      cases hfind : fns.find? (fun f => qualified f.name == qnm) with
      | none => simp [hfind, hlibSig] at hSig
      | some f =>
        simp only [hfind, Option.some.injEq, Prod.mk.injEq] at hSig
        exact ⟨f, List.mem_of_find?_eq_some hfind,
          by simpa using List.find?_some hfind, hSig.1⟩
    have hnull := worldProvidesFns_sourceWorld_nullary s hOrigProv f hf
    rw [hnull, List.map_nil] at hp
    subst hp
    exact hargs (List.forall₂_nil_left_iff.mp hArgs)

/-! ## Native field bindings -/

section NativeBinding

variable {p : Nat} [Fact (Nat.Prime p)]

private theorem find?_zip_of_mem {V : Type} :
    ∀ {ns : List String} {vs : List V} {n : String} {v : V}, ns.Nodup →
      (n, v) ∈ ns.zip vs → (ns.zip vs).find? (·.1 == n) = some (n, v)
  | [], _, _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, _, hm => by simp at hm
  | a :: ns, w :: vs, n, v, hnd, hm => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · simp
    · have hn : n ∈ ns := (List.of_mem_zip hm).1
      have hne : a ≠ n := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hn)
      have hb : (a == n) = false := by simp [hne]
      simp only [List.zip_cons_cons, List.find?_cons, hb]
      exact find?_zip_of_mem (List.nodup_cons.mp hnd).2 hm

private theorem fieldOpBody_length {op : FieldOp} {ns : List String} {body : Lower.Expr}
    {xs : List (ZMod p)} {res : ZMod p}
    (hb : fieldOpBody op ns = some body) (he : op.eval xs = some res) :
    ns.length = xs.length := by
  cases op <;>
    rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩ <;>
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;>
    simp_all [fieldOpBody, FieldLower.FieldOp.eval]

/-- Forward evaluation of a native `FieldOp` body (all ops except `div`) whose operand names
are bound to the field operands. -/
theorem evalExpr_fieldOpBody_mk {W : World (ZMod p)} (hiz : FieldsIsZeroSpec W)
    {L : Environment (ZMod p) Nat} {op : FieldOp} {ns : List String} {body : Lower.Expr}
    {xs : List (ZMod p)} {res : ZMod p}
    (hb : fieldOpBody op ns = some body) (hdiv : op ≠ .div) (he : op.eval xs = some res)
    (hlook : List.Forall₂ (fun a x => L.find? (·.1 == a) = some (a, .field x)) ns xs)
    (h : Heap (ZMod p)) :
    EvalExpr W [] L (qualifyExprF (ZMod p) body) h (.field res) h := by
  cases op with
  | div => exact absurd rfl hdiv
  | add | sub | mul =>
    rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨c, ns⟩⟩⟩ <;> simp [fieldOpBody] at hb
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, xs⟩⟩⟩ <;> simp [FieldLower.FieldOp.eval] at he
    subst hb he
    obtain ⟨ha, hrest⟩ := List.forall₂_cons.mp hlook
    obtain ⟨hb', -⟩ := List.forall₂_cons.mp hrest
    simp only [FieldLower.fieldAddE, FieldLower.fieldSubE, FieldLower.fieldMulE,
      Lower.vE, qualifyExprF, Lower.qualifyExpr, Aiur.Generic.Expr.map]
    exact .binary (.var ha) (.var hb') rfl
  | eq =>
    rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨c, ns⟩⟩⟩ <;> simp [fieldOpBody] at hb
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, xs⟩⟩⟩ <;> simp [FieldLower.FieldOp.eval] at he
    subst hb he
    obtain ⟨ha, hrest⟩ := List.forall₂_cons.mp hlook
    obtain ⟨hb', -⟩ := List.forall₂_cons.mp hrest
    simp only [FieldLower.fieldEqE, Lower.callE, Lower.vE, qualifyExprF,
      Lower.qualifyExpr, Aiur.Generic.Expr.map, List.map,
      FieldLowerProof.qualifyName_fields_is_zero]
    have key : (if x - y = 0 then (1 : ZMod p) else 0) = if x = y then 1 else 0 := by
      simp [sub_eq_zero]
    rw [← key]
    exact .call (.cons (.binary (.var ha) (.var hb') rfl) .nil) (hiz.2 (x - y) h)
  | neg =>
    rcases ns with _ | ⟨a, _ | ⟨b, ns⟩⟩ <;> simp [fieldOpBody] at hb
    rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp [FieldLower.FieldOp.eval] at he
    subst hb he
    obtain ⟨ha, -⟩ := List.forall₂_cons.mp hlook
    simp only [FieldLower.fieldNegE, Lower.litE, Lower.vE, qualifyExprF,
      Lower.qualifyExpr, Aiur.Generic.Expr.map, Nat.cast_zero]
    exact .binary .literal (.var ha) (by simp [evalBinOp])
  | inv =>
    rcases ns with _ | ⟨a, _ | ⟨b, ns⟩⟩ <;> simp [fieldOpBody] at hb
    rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp [FieldLower.FieldOp.eval] at he
    subst hb he
    obtain ⟨ha, -⟩ := List.forall₂_cons.mp hlook
    exact FieldLowerProof.evalExpr_fieldInvVar_mk hiz ha
  | isZero =>
    rcases ns with _ | ⟨a, _ | ⟨b, ns⟩⟩ <;> simp [fieldOpBody] at hb
    rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp [FieldLower.FieldOp.eval] at he
    subst hb he
    obtain ⟨ha, -⟩ := List.forall₂_cons.mp hlook
    simp only [FieldLower.fieldIsZeroE, Lower.callE, Lower.vE, qualifyExprF,
      Lower.qualifyExpr, Aiur.Generic.Expr.map, List.map,
      FieldLowerProof.qualifyName_fields_is_zero]
    exact .call (.cons (.var ha) .nil) (hiz.2 x h)

/-- `f` is a native implementation of `b.op`: distinct parameters, `b.paramCount` of them,
and body `fieldOpBody b.op` over the operand parameters. -/
def nativeFieldFn (b : FieldBinding) (f : Fn) : Bool :=
  let names := f.params.map Prod.fst
  decide names.Nodup && decide (b.op ≠ .div) &&
    fieldOpBody b.op (if b.dropFirstParam then names.drop 1 else names) == some f.body

/-- The function of `fns` named by `b` is a native implementation of `b.op`. -/
def checkNativeFieldBinding (fns : List Fn) (b : FieldBinding) : Bool :=
  !hasDoubleColon b.fnName.toList &&
    match fns.find? (·.name == b.fnName) with
    | some f => nativeFieldFn b f
    | none => false

/-- A native binding satisfies `FieldBindingSpec` in any world that prepares `fns` untyped
and satisfies `FieldsIsZeroSpec`. -/
theorem fieldBindingSpec_of_native {W : World (ZMod p)} (hiz : FieldsIsZeroSpec W)
    {fns : List Fn} (hprov : WorldProvidesFns W fns) {b : FieldBinding}
    (hchk : checkNativeFieldBinding fns b = true) : FieldBindingSpec W b := by
  unfold checkNativeFieldBinding at hchk
  obtain ⟨hdc, hfn⟩ := (Bool.and_eq_true _ _).mp hchk
  have hdc : hasDoubleColon b.fnName.toList = false := by simpa using hdc
  cases hfind : fns.find? (·.name == b.fnName) with
  | none => rw [hfind] at hfn; cases hfn
  | some f =>
  rw [hfind] at hfn
  have hf : f ∈ fns := List.mem_of_find?_eq_some hfind
  have hname : f.name = b.fnName := by simpa using List.find?_some hfind
  unfold nativeFieldFn at hfn
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfn
  obtain ⟨⟨hnd, hdiv⟩, hbody⟩ := hfn
  have hP := hprov f hf
  rw [hname] at hP
  refine ⟨hdc, ?_⟩
  cases hdrop : b.dropFirstParam with
  | false =>
    simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
    intro xs res h he
    have hlen := fieldOpBody_length hbody he
    refine .intro (hP (xs.map .field) (by simp [hlen])) ?_
    refine evalExpr_fieldOpBody_mk hiz hbody hdiv he ?_ h
    refine List.forall₂_iff_zip.mpr ⟨hlen, fun {a x} hm => ?_⟩
    apply find?_zip_of_mem hnd
    rw [List.zip_map_right]
    exact List.mem_map.mpr ⟨(a, x), hm, rfl⟩
  | true =>
    simp only [hdrop, ↓reduceIte] at hbody ⊢
    intro xs res h he
    obtain ⟨m, ns, hns⟩ : ∃ m ns, f.params.map Prod.fst = m :: ns := by
      cases hp : f.params.map Prod.fst with
      | nil =>
        rw [hp] at hbody
        cases hop : b.op <;> rw [hop] at hbody <;> simp [fieldOpBody] at hbody
      | cons m ns => exact ⟨m, ns, rfl⟩
    rw [hns] at hbody hnd hP
    simp only [List.drop_succ_cons, List.drop_zero] at hbody
    have hlen := fieldOpBody_length hbody he
    refine .intro (hP (.field (p : ZMod p) :: xs.map .field) (by simp [hlen])) ?_
    refine evalExpr_fieldOpBody_mk hiz hbody hdiv he ?_ h
    refine List.forall₂_iff_zip.mpr ⟨hlen, fun {a x} hm => ?_⟩
    apply find?_zip_of_mem hnd
    rw [List.zip_cons_cons, List.zip_map_right]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, x), hm, rfl⟩)

/-- `FieldLowerSpec` without constant-helper folding for bindings that are all native. -/
theorem fieldLowerSpec_of_native {W : World (ZMod p)} (hiz : FieldsIsZeroSpec W)
    {fns : List Fn} (hprov : WorldProvidesFns W fns) {bs : List FieldBinding}
    (hchk : bs.all (checkNativeFieldBinding fns) = true) : FieldLowerSpec W bs false where
  fieldsIsZero := hiz
  bindings_ok b hb := fieldBindingSpec_of_native hiz hprov (List.all_eq_true.mp hchk b hb)
  constHelpers_ok h := by cases h

end NativeBinding

/-! ## Reference worlds -/

section ReferenceWorld

variable {K : Type} [Field K] [DecidableEq K]

/-- The `Fields::is_zero` contract of a checked source carries over to its reference worlds. -/
theorem fieldsIsZeroSpec_unfusedWorld {s : Generic.Source K}
    (hiz : FieldLower.checkFieldsIsZero s = true) (hlib : checkLibNoProgCalls s = true)
    (hndCalls : checkNoDollarCalls s = true) (hng : checkProgNonGeneric s = true)
    (hmaps : checkNoDollarMaps s = true) (fns : List Fn) :
    FieldsIsZeroSpec (unfusedWorld s.world fns) := by
  have hspec := FieldLowerProof.fieldsIsZeroSpec_of_check hiz
  have hnp : isProgQName "Fields::is_zero" = false := by decide
  refine ⟨fun v h r h' ev => hspec.1 v h r h' (evalFn_unfusedWorld_to_source hlib fns hnp ev),
    fun x h => ?_⟩
  have ev := evalFn_to_stripBogusProgDollar hndCalls hng hmaps (by decide)
    (hspec.2 x h)
  exact libSelfContained_unfusedWorld hlib fns (stripBogusProgDollar s.world)
    (unfusedWorld s.world fns) _ _ _ _ _
    ((sameAuxWorld_stripBogusProgDollar s.world).trans (sameAuxWorld_unfusedWorld s.world fns).symm)
    (SameAuxWorld.refl _)
    (fun m a hm => stripBogusProgDollar_prepare_nonProg s.world fns hm a)
    (fun _ _ _ => rfl) hnp ev

omit [Field K] [DecidableEq K] in
theorem stripProgWorld_prepare_qualified (w : World K) (nm : String)
    (args : List (SourceValue K)) :
    (stripProgWorld w).prepare (qualified nm) args = .error (.unboundVariable (qualified nm)) := by
  have hof : (Instance.ofSymbol (qualified nm)).toOption = some ⟨qualified nm, []⟩ := by
    have hnd := InlineFuseDriverBridge.head?_ne_dollar_of_qualified nm
    cases hlist : (qualified nm).toList with
    | nil => simp [Instance.ofSymbol, hlist, Except.toOption]
    | cons c _ =>
      rw [hlist] at hnd
      have hc : c ≠ '$' := by simpa using hnd
      simp [Instance.ofSymbol, hlist, hc, Except.toOption]
  simp [stripProgWorld, hof, isProgQName_qualified]

omit [DecidableEq K] in
/-- Outside the names of `fns`, `unfusedWorld w fns` prepares only non-`Prog` names, as
`stripProgWorld w` does. -/
theorem unfusedWorld_prepare_other (w : World K) {fns : List Fn} {nm : String}
    (hnot : ∀ f ∈ fns, qualified f.name ≠ nm) (args : List (SourceValue K)) :
    (unfusedWorld w fns).prepare nm args = (stripProgWorld w).prepare nm args :=
  overlayWorld_prepare_other (stripProgWorld w) fns hnot args

end ReferenceWorld

/-! ## Field lowering between reference worlds -/

section FieldLowerUnfused

theorem lowerFieldFn_name (ambientModulus : Nat) (bindings : List FieldBinding)
    (inlineFieldOps stripCheckU56 foldConst : Bool) (f : Fn) :
    (FieldLower.lowerFieldFn ambientModulus bindings inlineFieldOps stripCheckU56 foldConst
      f).name = f.name := by
  unfold FieldLower.lowerFieldFn
  split
  · rfl
  · cases bindings.find? (·.fnName == f.name) with
    | none => rfl
    | some b =>
      dsimp only
      split
      · split <;> rfl
      · rfl

theorem lowerFieldOpsCore_names (cfg : FieldLower.Config) (fns : List Fn) :
    (FieldLower.lowerFieldOpsCore cfg fns).map (·.name) = fns.map (·.name) := by
  unfold FieldLower.lowerFieldOpsCore
  simp only [List.map_map]
  exact List.map_congr_left fun f _ => lowerFieldFn_name _ _ _ _ _ f

theorem pruneUnreachable_sublist (roots : List String) (fns : List Fn) :
    (InlineFuse.pruneUnreachable roots fns).Sublist fns := by
  unfold InlineFuse.pruneUnreachable
  exact List.filter_sublist

theorem lowerFieldOps_sublist (cfg : FieldLower.Config) (fns : List Fn) :
    (FieldLower.lowerFieldOps cfg fns).Sublist (FieldLower.lowerFieldOpsCore cfg fns) := by
  unfold FieldLower.lowerFieldOps
  cases cfg.pruneRoots with
  | none => exact List.Sublist.refl _
  | some roots => exact pruneUnreachable_sublist roots _

/-- **Field lowering between reference worlds**: over a common base `w`, the reference world
of the lowered functions steps back to the reference world of the original functions. -/
theorem fieldLowerStep_unfused (w : World F) (cfg : FieldLower.Config) (fns : List Fn)
    (hpEq : cfg.ambientModulus = FieldLower.goldilocksModulus)
    (hnd : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, Lower.isPlainExpr f.body = true)
    (hspec : FieldLowerSpec (unfusedWorld w fns) (FieldLower.effectiveBindings cfg fns)
      cfg.foldConstHelpers) :
    FieldLowerStep (unfusedWorld w (FieldLower.lowerFieldOps cfg fns)) (unfusedWorld w fns) := by
  have hndCore : ((FieldLower.lowerFieldOpsCore cfg fns).map (·.name)).Nodup := by
    rw [lowerFieldOpsCore_names]; exact hnd
  have hndPruned : ((FieldLower.lowerFieldOps cfg fns).map (·.name)).Nodup :=
    hndCore.sublist ((lowerFieldOps_sublist cfg fns).map _)
  refine .lower (unfusedWorld w (FieldLower.lowerFieldOpsCore cfg fns)) cfg fns hpEq
    ((sameAuxWorld_unfusedWorld w _).trans (sameAuxWorld_unfusedWorld w _).symm)
    ((sameAuxWorld_unfusedWorld w _).trans (sameAuxWorld_unfusedWorld w _).symm)
    hnd hndParams hPlain
    (overlayWorld_hasFns _ hndPruned) (overlayWorld_hasFns _ hndCore)
    (overlayWorld_providesFns _ hndCore) (overlayWorld_hasFns _ hnd)
    (overlayWorld_providesFns _ hnd) ?_ ?_ hspec
  · intro nm args res hnot hprep
    rw [unfusedWorld_prepare_other w hnot] at hprep
    by_cases hex : ∃ f ∈ FieldLower.lowerFieldOpsCore cfg fns, qualified f.name = nm
    · obtain ⟨f, _, rfl⟩ := hex
      rw [stripProgWorld_prepare_qualified] at hprep
      cases hprep
    · rw [unfusedWorld_prepare_other w (fun f hf heq => hex ⟨f, hf, heq⟩)]
      exact hprep
  · intro nm args res hnot hprep
    rw [unfusedWorld_prepare_other w hnot] at hprep
    have hnot' : ∀ f ∈ fns, qualified f.name ≠ nm := by
      intro f hf
      have hmem : FieldLower.lowerFieldFn cfg.ambientModulus
          (FieldLower.effectiveBindings cfg fns) cfg.inlineFieldOps cfg.stripCheckU56
          cfg.foldConstHelpers f ∈ FieldLower.lowerFieldOpsCore cfg fns :=
        List.mem_map.mpr ⟨f, hf, rfl⟩
      have := hnot _ hmem
      rwa [lowerFieldFn_name] at this
    rw [unfusedWorld_prepare_other w hnot']
    exact hprep

/-- Decidable side conditions of `fieldLowerStep_unfused` over the reference worlds of a
checked source `s`, with all effective bindings native. -/
def checkFieldLowerUnfused (s : Generic.Source F) (cfg : FieldLower.Config) (fns : List Fn) :
    Bool :=
  cfg.ambientModulus == FieldLower.goldilocksModulus &&
  decide ((fns.map (·.name)).Nodup) &&
  fns.all (fun f => decide ((f.params.map Prod.fst).Nodup) && Lower.isPlainExpr f.body) &&
  FieldLower.checkFieldsIsZero s && checkLibNoProgCalls s && checkNoDollarCalls s &&
  checkProgNonGeneric s && checkNoDollarMaps s &&
  (FieldLower.effectiveBindings cfg fns).all (checkNativeFieldBinding fns)

/-- **Checked field lowering between reference worlds.** The constant-helper contract is
needed only when the configuration folds constant helper calls. -/
theorem fieldLowerStep_of_checkFieldLowerUnfused {s : Generic.Source F}
    {cfg : FieldLower.Config} {fns : List Fn}
    (hchk : checkFieldLowerUnfused s cfg fns = true)
    (hconst : cfg.foldConstHelpers = true →
      ConstHelperSpec (p := FieldLower.goldilocksModulus) (unfusedWorld s.world fns)) :
    FieldLowerStep (unfusedWorld s.world (FieldLower.lowerFieldOps cfg fns))
      (unfusedWorld s.world fns) := by
  simp only [checkFieldLowerUnfused, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpEq, hnd⟩, hfns⟩, hiz⟩, hlib⟩, hndCalls⟩, hng⟩, hmaps⟩, hbs⟩ := hchk
  have hizU := fieldsIsZeroSpec_unfusedWorld hiz hlib hndCalls hng hmaps fns
  have hprov : WorldProvidesFns (unfusedWorld s.world fns) fns :=
    overlayWorld_providesFns _ hnd
  have hbase : FieldLowerSpec (unfusedWorld s.world fns) (FieldLower.effectiveBindings cfg fns)
      false :=
    fieldLowerSpec_of_native (p := FieldLower.goldilocksModulus) hizU hprov
      hbs
  have hspec : FieldLowerSpec (unfusedWorld s.world fns) (FieldLower.effectiveBindings cfg fns)
      cfg.foldConstHelpers := by
    cases hfold : cfg.foldConstHelpers with
    | false => exact hbase
    | true => exact hbase.withConstHelpers (hconst hfold)
  exact fieldLowerStep_unfused s.world cfg fns hpEq hnd
    (fun f hf => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hfns f hf)).1)
    (fun f hf => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hfns f hf)).2) hspec

end FieldLowerUnfused

/-! ## Field lowering out of the final source

`s.world` also prepares `$`-symbols whose instance key is a `Prog` function with no type
arguments (`Instance.ofSymbol` parses them), which no reference world prepares. The step out
of the final source therefore starts at `stripBogusProgDollar s.world`, into which
`evalFn_to_stripBogusProgDollar` lifts every call of a plain name. -/

section FieldLowerTop

/-- Every `Prog` function and every `Prog`-named map of `s` is named in `names`. -/
def checkOnlyProgNames (s : Generic.Source F) (names : List String) : Bool :=
  s.program.functions.all (fun sf => !isProgQName sf.name || names.contains sf.name) &&
  s.tables.maps.all (fun m => !isProgQName m.name)

private theorem head_ne_dollar_of_isProgQName {nm : String} (hp : isProgQName nm = true) :
    nm.toList.head? ≠ some '$' := by
  unfold isProgQName at hp
  have h1 : (nm.toList.take 6).head? = some 'P' := by
    rw [beq_iff_eq.mp hp]; rfl
  rw [List.head?_take] at h1
  simp at h1
  rw [h1]
  decide

theorem prepare_absent_of_checkOnlyProgNames {s : Generic.Source F} {names : List String}
    (h : checkOnlyProgNames s names = true) {nm : String} (hp : isProgQName nm = true)
    (hnot : nm ∉ names) (args : List (SourceValue F))
    (res : Types × Environment F Nat × Aiur.Generic.Expr F) :
    s.world.prepare nm args ≠ .ok res := by
  intro hprep
  simp only [checkOnlyProgNames, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hfns, hmaps⟩ := h
  have hnoFn : s.program.findFunction? nm = none := by
    unfold Aiur.Generic.Program.findFunction?
    rw [List.find?_eq_none]
    intro sf hsf hbeq
    have hname : sf.name = nm := by simpa using hbeq
    have hc := hfns sf hsf
    rw [hname, hp] at hc
    simp at hc
    exact hnot hc
  have hsym : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
    have hnd := head_ne_dollar_of_isProgQName hp
    unfold Instance.ofSymbol
    cases hl : nm.toList with
    | nil => rfl
    | cons c rest =>
      rw [hl] at hnd
      have hc : c ≠ '$' := by simpa using hnd
      simp [hc]
  have hsf : s.program.sourceFunction? nm = none := by
    simp [Aiur.Generic.Program.sourceFunction?, hsym, Except.toOption, hnoFn, bind,
      Option.bind]
  have hnoMap : s.tables.findMap? nm = none := by
    unfold Aiur.Program.findMap?
    rw [List.find?_eq_none]
    intro m hm hbeq
    have hname : m.name = nm := by simpa using hbeq
    have hc := hmaps m hm
    rw [hname, hp] at hc
    simp at hc
  simp [Generic.Source.world, sourceWorld, hsf, lookupMap, hnoMap,
    throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hprep

theorem worldHasFns_of_checkFunctions {s : Generic.Source F} {fns : List Fn}
    (h : fns.all (World.checkFunction s) = true) : WorldHasFns s.world fns := by
  intro f hf
  obtain ⟨sf, hfind, htp, hparams, hbody⟩ :=
    World.checkFunction_sound (List.all_eq_true.mp h f hf)
  have hw := Gadgets.worldHasFn_of_findFunction? s
    (InlineFuseDriverBridge.head?_ne_dollar_of_qualified f.name) hfind htp
  rwa [hparams, hbody] at hw

/-- **Field lowering out of the final source**: when the `Prog` functions of `s` are exactly
`lowerFieldOps cfg fns`, `stripBogusProgDollar s.world` steps back to the reference world of
`fns`. -/
theorem fieldLowerStep_top {s : Generic.Source F} {cfg : FieldLower.Config} {fns : List Fn}
    (hpEq : cfg.ambientModulus = FieldLower.goldilocksModulus)
    (hnd : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, Lower.isPlainExpr f.body = true)
    (hHas : WorldHasFns s.world (FieldLower.lowerFieldOps cfg fns))
    (hOnly : checkOnlyProgNames s
      ((FieldLower.lowerFieldOps cfg fns).map (qualified ·.name)) = true)
    (hspec : FieldLowerSpec (unfusedWorld s.world fns) (FieldLower.effectiveBindings cfg fns)
      cfg.foldConstHelpers) :
    FieldLowerStep (stripBogusProgDollar s.world) (unfusedWorld s.world fns) := by
  have hndCore : ((FieldLower.lowerFieldOpsCore cfg fns).map (·.name)).Nodup := by
    rw [lowerFieldOpsCore_names]; exact hnd
  refine .lower (unfusedWorld s.world (FieldLower.lowerFieldOpsCore cfg fns)) cfg fns hpEq
    ((sameAuxWorld_stripBogusProgDollar _).trans (sameAuxWorld_unfusedWorld _ _).symm)
    ((sameAuxWorld_unfusedWorld _ _).trans (sameAuxWorld_unfusedWorld _ _).symm)
    hnd hndParams hPlain
    (InlineFuseDriverBridge.stripBogusProgDollar_worldHasFns _ hHas)
    (overlayWorld_hasFns _ hndCore) (overlayWorld_providesFns _ hndCore)
    (overlayWorld_hasFns _ hnd) (overlayWorld_providesFns _ hnd) ?_ ?_ hspec
  · intro nm args res hnot hprep
    cases hnp : isProgQName nm with
    | false =>
      rw [← stripBogusProgDollar_prepare_nonProg s.world
        (FieldLower.lowerFieldOpsCore cfg fns) hnp args]
      exact hprep
    | true =>
      exfalso
      rw [InlineFuseDriverBridge.stripBogusProgDollar_prepare_of_noDollar s.world
        (head_ne_dollar_of_isProgQName hnp)] at hprep
      refine prepare_absent_of_checkOnlyProgNames hOnly hnp ?_ args res hprep
      intro hmem
      obtain ⟨f, hf, hfn⟩ := List.mem_map.mp hmem
      exact hnot f hf hfn
  · intro nm args res hnot hprep
    rw [unfusedWorld_prepare_other s.world hnot] at hprep
    have hnot' : ∀ f ∈ fns, qualified f.name ≠ nm := by
      intro f hf
      have hmem : FieldLower.lowerFieldFn cfg.ambientModulus
          (FieldLower.effectiveBindings cfg fns) cfg.inlineFieldOps cfg.stripCheckU56
          cfg.foldConstHelpers f ∈ FieldLower.lowerFieldOpsCore cfg fns :=
        List.mem_map.mpr ⟨f, hf, rfl⟩
      have := hnot _ hmem
      rwa [lowerFieldFn_name] at this
    rw [unfusedWorld_prepare_other s.world hnot']
    exact hprep

/-- Decidable side conditions of `fieldLowerStep_top`: those of `checkFieldLowerUnfused`, the
lowered functions present in `s`, and no other `Prog` function or map in `s`. -/
def checkFieldLowerTop (s : Generic.Source F) (cfg : FieldLower.Config) (fns : List Fn) : Bool :=
  checkFieldLowerUnfused s cfg fns &&
  (FieldLower.lowerFieldOps cfg fns).all (World.checkFunction s) &&
  checkOnlyProgNames s ((FieldLower.lowerFieldOps cfg fns).map (qualified ·.name))

/-- **Checked backward lift of a field-lowered build**: a call of a plain name accepted by the
final source `s` whose `Prog` functions are `lowerFieldOps cfg fns` is accepted by the
reference world of the unlowered functions `fns`. -/
theorem fieldLower_top_backward {s : Generic.Source F} {cfg : FieldLower.Config}
    {fns : List Fn} (hchk : checkFieldLowerTop s cfg fns = true)
    (hconst : cfg.foldConstHelpers = true →
      ConstHelperSpec (p := FieldLower.goldilocksModulus) (unfusedWorld s.world fns))
    {nm : String} (hndNm : nm.toList.head? ≠ some '$')
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world nm args h r h') :
    EvalFn (unfusedWorld s.world fns) nm args h r h' := by
  simp only [checkFieldLowerTop, Bool.and_eq_true] at hchk
  obtain ⟨⟨hU, hFns⟩, hOnly⟩ := hchk
  have hU' := hU
  simp only [checkFieldLowerUnfused, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hU'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpEq, hnd⟩, hfns⟩, hiz⟩, hlib⟩, hndCalls⟩, hng⟩, hmaps⟩, hbs⟩ := hU'
  have hizU := fieldsIsZeroSpec_unfusedWorld hiz hlib hndCalls hng hmaps fns
  have hbase : FieldLowerSpec (unfusedWorld s.world fns) (FieldLower.effectiveBindings cfg fns)
      false :=
    fieldLowerSpec_of_native (p := FieldLower.goldilocksModulus) hizU
      (overlayWorld_providesFns _ hnd) hbs
  have hspec : FieldLowerSpec (unfusedWorld s.world fns) (FieldLower.effectiveBindings cfg fns)
      cfg.foldConstHelpers := by
    cases hfold : cfg.foldConstHelpers with
    | false => exact hbase
    | true => exact hbase.withConstHelpers (hconst hfold)
  have step := fieldLowerStep_top hpEq hnd
    (fun f hf => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hfns f hf)).1)
    (fun f hf => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hfns f hf)).2)
    (worldHasFns_of_checkFunctions hFns) hOnly hspec
  exact step.backward (evalFn_to_stripBogusProgDollar hndCalls hng hmaps hndNm ev)

end FieldLowerTop

/-! ## Field lowering with masked outer wrappers

A build with a public alias wrapper (a library function such as `FixedHop::verify_root` whose
body calls `Prog::main0`) fails `checkLibNoProgCalls`. The variants below take the wrapper
names `skip` out of the reference world, which becomes `unfusedWorldExcept skip s.world fns`,
so library self-containment is only required of the other library functions
(`checkLibNoProgCallsExcept`). `checkNoCallsTo skip s` keeps every function of `s` from calling
a masked name, so any call of a non-masked name, the `Prog` root in particular, still lifts;
the masked wrapper itself has no binding in the reference world. -/

section FieldLowerExcept

open InlineFuseDriverBridge (unfusedWorldExcept stripProgAndSkipWorld stripBogusProgDollarAndSkip
  sameAuxWorld_unfusedWorldExcept sameAuxWorld_stripBogusProgDollarAndSkip
  stripBogusProgDollarAndSkip_prepare_nonProg stripBogusProgDollarAndSkip_prepare_of_noDollar_notSkipped
  stripBogusProgDollarAndSkip_worldHasFns checkLibNoProgCallsExcept checkNoCallsTo
  evalFn_to_stripBogusProgDollarAndSkip evalFn_unfusedWorldExcept_to_source
  libSelfContained_unfusedWorldExcept)

/-- Library names whose contracts the reference world must still provide. -/
def skipReservedNames : List String := ["Fields::is_zero", "UInt8::from_fields", "U8Byte::check"]

/-- Every masked name is a non-`Prog` name outside `skipReservedNames`. -/
def checkSkipNames (skip : List String) : Bool :=
  skip.all fun nm => !isProgQName nm && !skipReservedNames.contains nm

theorem skip_contains_false_of_checkSkipNames {skip : List String}
    (h : checkSkipNames skip = true) {nm : String}
    (hnm : isProgQName nm = true ∨ nm ∈ skipReservedNames) : skip.contains nm = false := by
  cases hc : skip.contains nm with
  | false => rfl
  | true =>
    exfalso
    have h1 := List.all_eq_true.mp h nm (List.contains_iff_mem.mp hc)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    rcases hnm with hp | hr
    · rw [hp] at h1; cases h1.1
    · rw [List.contains_iff_mem.mpr hr] at h1; cases h1.2

theorem skipNonProg_of_checkSkipNames {skip : List String} (h : checkSkipNames skip = true) :
    skip.all (fun nm => !isProgQName nm) = true := by
  refine List.all_eq_true.mpr fun nm hm => ?_
  have h1 := List.all_eq_true.mp h nm hm
  simp only [Bool.and_eq_true] at h1
  exact h1.1

section ReferenceWorldExcept

variable {K : Type} [Field K] [DecidableEq K]

/-- A call of a non-`Prog`, non-masked name accepted by a checked source is accepted by the
masked reference world. -/
theorem evalFn_source_to_unfusedWorldExcept {skip : List String} {s : Generic.Source K}
    (hlib : checkLibNoProgCallsExcept skip s = true) (hndCalls : checkNoDollarCalls s = true)
    (hnoSkip : checkNoCallsTo skip s = true) (hng : checkProgNonGeneric s = true)
    (hmaps : checkNoDollarMaps s = true) (fns : List Fn) {nm : String}
    (hnp : isProgQName nm = false) (hnd : nm.toList.head? ≠ some '$')
    (hns : skip.contains nm = false) {args : List (SourceValue K)} {h h' : Heap K}
    {r : SourceValue K} (ev : EvalFn s.world nm args h r h') :
    EvalFn (unfusedWorldExcept skip s.world fns) nm args h r h' :=
  libSelfContained_unfusedWorldExcept hlib fns (stripBogusProgDollarAndSkip skip s.world)
    (unfusedWorldExcept skip s.world fns) nm args h h' r
    ((sameAuxWorld_stripBogusProgDollarAndSkip skip s.world).trans
      (sameAuxWorld_unfusedWorldExcept skip s.world fns).symm)
    (SameAuxWorld.refl _)
    (fun _ a hm => stripBogusProgDollarAndSkip_prepare_nonProg skip s.world fns hm a)
    (fun _ _ _ => rfl) hnp
    (evalFn_to_stripBogusProgDollarAndSkip hndCalls hnoSkip hng hmaps hnd hns ev)

/-- The `Fields::is_zero` contract of a checked source carries over to its masked reference
worlds. -/
theorem fieldsIsZeroSpec_unfusedWorldExcept {skip : List String} {s : Generic.Source K}
    (hiz : FieldLower.checkFieldsIsZero s = true) (hskip : checkSkipNames skip = true)
    (hlib : checkLibNoProgCallsExcept skip s = true) (hnoSkip : checkNoCallsTo skip s = true)
    (hndCalls : checkNoDollarCalls s = true) (hng : checkProgNonGeneric s = true)
    (hmaps : checkNoDollarMaps s = true) (fns : List Fn) :
    FieldsIsZeroSpec (unfusedWorldExcept skip s.world fns) := by
  have hspec := FieldLowerProof.fieldsIsZeroSpec_of_check hiz
  have hnp : isProgQName "Fields::is_zero" = false := by decide
  exact ⟨fun v h r h' ev => hspec.1 v h r h' (evalFn_unfusedWorldExcept_to_source hlib fns hnp ev),
    fun x h => evalFn_source_to_unfusedWorldExcept hlib hndCalls hnoSkip hng hmaps fns hnp
      (by decide)
      (skip_contains_false_of_checkSkipNames hskip (.inr (by simp [skipReservedNames])))
      (hspec.2 x h)⟩

omit [DecidableEq K] in
theorem unfusedWorldExcept_prepare_other (skip : List String) (w : World K) {fns : List Fn}
    {nm : String} (hnot : ∀ f ∈ fns, qualified f.name ≠ nm) (args : List (SourceValue K)) :
    (unfusedWorldExcept skip w fns).prepare nm args =
      (stripProgAndSkipWorld skip w).prepare nm args :=
  overlayWorld_prepare_other (stripProgAndSkipWorld skip w) fns hnot args

end ReferenceWorldExcept

/-- **Field lowering out of the final source, wrappers masked**: when the `Prog` functions of
`s` are exactly `lowerFieldOps cfg fns`, `stripBogusProgDollarAndSkip skip s.world` steps back
to the masked reference world of `fns`. -/
theorem fieldLowerStep_topExcept {skip : List String} {s : Generic.Source F}
    {cfg : FieldLower.Config} {fns : List Fn}
    (hskip : checkSkipNames skip = true)
    (hpEq : cfg.ambientModulus = FieldLower.goldilocksModulus)
    (hnd : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, Lower.isPlainExpr f.body = true)
    (hHas : WorldHasFns s.world (FieldLower.lowerFieldOps cfg fns))
    (hOnly : checkOnlyProgNames s
      ((FieldLower.lowerFieldOps cfg fns).map (qualified ·.name)) = true)
    (hspec : FieldLowerSpec (unfusedWorldExcept skip s.world fns)
      (FieldLower.effectiveBindings cfg fns) cfg.foldConstHelpers) :
    FieldLowerStep (stripBogusProgDollarAndSkip skip s.world)
      (unfusedWorldExcept skip s.world fns) := by
  have hndCore : ((FieldLower.lowerFieldOpsCore cfg fns).map (·.name)).Nodup := by
    rw [lowerFieldOpsCore_names]; exact hnd
  refine .lower (unfusedWorldExcept skip s.world (FieldLower.lowerFieldOpsCore cfg fns)) cfg fns
    hpEq
    ((sameAuxWorld_stripBogusProgDollarAndSkip _ _).trans
      (sameAuxWorld_unfusedWorldExcept _ _ _).symm)
    ((sameAuxWorld_unfusedWorldExcept _ _ _).trans (sameAuxWorld_unfusedWorldExcept _ _ _).symm)
    hnd hndParams hPlain
    (stripBogusProgDollarAndSkip_worldHasFns _ (skipNonProg_of_checkSkipNames hskip) hHas)
    (overlayWorld_hasFns _ hndCore) (overlayWorld_providesFns _ hndCore)
    (overlayWorld_hasFns _ hnd) (overlayWorld_providesFns _ hnd) ?_ ?_ hspec
  · intro nm args res hnot hprep
    cases hnp : isProgQName nm with
    | false =>
      rw [stripBogusProgDollarAndSkip_prepare_nonProg skip s.world
        (FieldLower.lowerFieldOpsCore cfg fns) hnp args] at hprep
      exact hprep
    | true =>
      exfalso
      rw [stripBogusProgDollarAndSkip_prepare_of_noDollar_notSkipped skip s.world
        (head_ne_dollar_of_isProgQName hnp)
        (skip_contains_false_of_checkSkipNames hskip (.inl hnp))] at hprep
      refine prepare_absent_of_checkOnlyProgNames hOnly hnp ?_ args res hprep
      intro hmem
      obtain ⟨f, hf, hfn⟩ := List.mem_map.mp hmem
      exact hnot f hf hfn
  · intro nm args res hnot hprep
    rw [unfusedWorldExcept_prepare_other skip s.world hnot] at hprep
    have hnot' : ∀ f ∈ fns, qualified f.name ≠ nm := by
      intro f hf
      have hmem : FieldLower.lowerFieldFn cfg.ambientModulus
          (FieldLower.effectiveBindings cfg fns) cfg.inlineFieldOps cfg.stripCheckU56
          cfg.foldConstHelpers f ∈ FieldLower.lowerFieldOpsCore cfg fns :=
        List.mem_map.mpr ⟨f, hf, rfl⟩
      have := hnot _ hmem
      rwa [lowerFieldFn_name] at this
    rw [unfusedWorldExcept_prepare_other skip s.world hnot']
    exact hprep

/-- Decidable side conditions of `fieldLowerStep_topExcept`: those of `checkFieldLowerUnfused`
with `checkLibNoProgCallsExcept skip` in place of `checkLibNoProgCalls`, the masked names
neither called in `s` nor reserved, and the lowered functions present in `s` as its only `Prog`
functions. -/
def checkFieldLowerTopExcept (skip : List String) (s : Generic.Source F)
    (cfg : FieldLower.Config) (fns : List Fn) : Bool :=
  cfg.ambientModulus == FieldLower.goldilocksModulus &&
  decide ((fns.map (·.name)).Nodup) &&
  fns.all (fun f => decide ((f.params.map Prod.fst).Nodup) && Lower.isPlainExpr f.body) &&
  FieldLower.checkFieldsIsZero s && checkSkipNames skip && checkLibNoProgCallsExcept skip s &&
  checkNoCallsTo skip s && checkNoDollarCalls s && checkProgNonGeneric s && checkNoDollarMaps s &&
  (FieldLower.effectiveBindings cfg fns).all (checkNativeFieldBinding fns) &&
  (FieldLower.lowerFieldOps cfg fns).all (World.checkFunction s) &&
  checkOnlyProgNames s ((FieldLower.lowerFieldOps cfg fns).map (qualified ·.name))

/-- The source-level conditions of `checkFieldLowerTopExcept` that the masked reference world's
library contracts rest on. -/
theorem checkFieldLowerTopExcept_lib {skip : List String} {s : Generic.Source F}
    {cfg : FieldLower.Config} {fns : List Fn} (hchk : checkFieldLowerTopExcept skip s cfg fns = true) :
    (fns.map (·.name)).Nodup ∧ checkSkipNames skip = true ∧
      checkLibNoProgCallsExcept skip s = true ∧ checkNoCallsTo skip s = true ∧
      checkNoDollarCalls s = true ∧ checkProgNonGeneric s = true ∧ checkNoDollarMaps s = true := by
  simp only [checkFieldLowerTopExcept, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hnd⟩, _⟩, _⟩, hskip⟩, hlib⟩, hnoSkip⟩, hndCalls⟩, hng⟩, hmaps⟩, _⟩, _⟩,
    _⟩ := hchk
  exact ⟨hnd, hskip, hlib, hnoSkip, hndCalls, hng, hmaps⟩

/-- **Checked backward lift of a field-lowered build with masked wrappers**: a call of a plain,
non-masked name accepted by the final source `s` whose `Prog` functions are
`lowerFieldOps cfg fns` is accepted by the masked reference world of the unlowered functions
`fns`. -/
theorem fieldLower_top_backwardExcept {skip : List String} {s : Generic.Source F}
    {cfg : FieldLower.Config} {fns : List Fn}
    (hchk : checkFieldLowerTopExcept skip s cfg fns = true)
    (hconst : cfg.foldConstHelpers = true →
      ConstHelperSpec (p := FieldLower.goldilocksModulus) (unfusedWorldExcept skip s.world fns))
    {nm : String} (hndNm : nm.toList.head? ≠ some '$') (hns : skip.contains nm = false)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world nm args h r h') :
    EvalFn (unfusedWorldExcept skip s.world fns) nm args h r h' := by
  simp only [checkFieldLowerTopExcept, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpEq, hnd⟩, hfns⟩, hiz⟩, hskip⟩, hlib⟩, hnoSkip⟩, hndCalls⟩, hng⟩, hmaps⟩,
    hbs⟩, hFns⟩, hOnly⟩ := hchk
  have hizU := fieldsIsZeroSpec_unfusedWorldExcept hiz hskip hlib hnoSkip hndCalls hng hmaps fns
  have hbase : FieldLowerSpec (unfusedWorldExcept skip s.world fns)
      (FieldLower.effectiveBindings cfg fns) false :=
    fieldLowerSpec_of_native (p := FieldLower.goldilocksModulus) hizU
      (overlayWorld_providesFns _ hnd) hbs
  have hspec : FieldLowerSpec (unfusedWorldExcept skip s.world fns)
      (FieldLower.effectiveBindings cfg fns) cfg.foldConstHelpers := by
    cases hfold : cfg.foldConstHelpers with
    | false => exact hbase
    | true => exact hbase.withConstHelpers (hconst hfold)
  have step := fieldLowerStep_topExcept hskip hpEq hnd
    (fun f hf => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hfns f hf)).1)
    (fun f hf => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hfns f hf)).2)
    (worldHasFns_of_checkFunctions hFns) hOnly hspec
  exact step.backward
    (evalFn_to_stripBogusProgDollarAndSkip hndCalls hnoSkip hng hmaps hndNm hns ev)

/-- `fieldLower_top_backwardExcept` for a call of a `Prog` function, which is never masked. -/
theorem fieldLower_top_backwardExcept_qualified {skip : List String} {s : Generic.Source F}
    {cfg : FieldLower.Config} {fns : List Fn}
    (hchk : checkFieldLowerTopExcept skip s cfg fns = true)
    (hconst : cfg.foldConstHelpers = true →
      ConstHelperSpec (p := FieldLower.goldilocksModulus) (unfusedWorldExcept skip s.world fns))
    (fnName : String) {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world (qualified fnName) args h r h') :
    EvalFn (unfusedWorldExcept skip s.world fns) (qualified fnName) args h r h' :=
  fieldLower_top_backwardExcept hchk hconst
    (InlineFuseDriverBridge.head?_ne_dollar_of_qualified fnName)
    (skip_contains_false_of_checkSkipNames (checkFieldLowerTopExcept_lib hchk).2.1
      (.inl (isProgQName_qualified fnName)))
    ev

end FieldLowerExcept

/-- info: 'IxCC.AiurBackend.CertifiedEntryPost.fieldLower_top_backwardExcept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fieldLower_top_backwardExcept

/-- info: 'IxCC.AiurBackend.CertifiedEntryPost.not_worldProvidesFn_sourceWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_worldProvidesFn_sourceWorld

/-- info: 'IxCC.AiurBackend.CertifiedEntryPost.fieldLowerStep_of_checkFieldLowerUnfused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fieldLowerStep_of_checkFieldLowerUnfused

/-- info: 'IxCC.AiurBackend.CertifiedEntryPost.fieldLower_top_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fieldLower_top_backward

end IxCC.AiurBackend.CertifiedEntryPost
