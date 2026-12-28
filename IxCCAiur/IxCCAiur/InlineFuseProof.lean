import IxCCAiur.InlineFusePeephole
import IxCCAiur.InlineFuseInline
import IxCCAiur.InlineFuseSimp
import IxCCAiur.InlineFuseHoist
import Batteries.Tactic.OpenPrivate

set_option linter.unusedTactic false

/-! # Top-Level Composition for `IxCCAiur.InlineFuse` (`IxCCAiur.InlineFuseProof`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.InlineFuseProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat
   qualifyExpr qualifyPatF qualifyExprF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn no_evalExit_of_plain evalFn_plain_inv
   evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv evalExpr_index_inv
   evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv evalExpr_tuple2_inv
   evalExpr_let_wildcard_inv evalExpr_let_bind_inv evalExpr_let_tuple2_inv
   evalExpr_let_tuple2_wild_inv)
open IxCC.AiurBackend.TypedRep (u8Ty u32Ty u64Ty)
open IxCC.AiurBackend.TypedLower (u32OfFieldFn)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 evalExpr_call3_inv evalExpr_array4_inv)
open IxCC.AiurBackend.Backward (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.Peephole (isU32Val isU32Val_lt isU32Val_unique isU32Val_val_unique)
open IxCC.AiurBackend.InlineFuse

open private find?_eq_of_nodup from IxCCAiur.WorldTransform
open private inlineMapValid_closed from IxCCAiur.InlineFuseInline

/-! ## Section 9: Top-Level Composition (`inlineAndFoldOnce`, `optimizeFns`, `inlineFuse`) -/

section TopLevelComposition

variable {extra : ExtraSigs}

/-! ### Part 9A: Program Invariant `ProgInlineFuseOk`, `overlayPreserving`, & `inlineAndFoldOnce_backward` -/

/-- Complete program invariant preserved across every round of `InlineFuse.inlineAndFoldOnce`:
distinct function names, well-typedness under `fnSigsOfExt enums extra fns`, standard `UInt32`
helper signatures, no shadowing (`NoLetShadow`), fresh inline-prefix counter `c` (`NoPrefixGe c`),
bounded literal arguments (`literalsBounded`), and no inlinable calls inside bounded-literal
arguments (`noInlinableInBoundedCalls`). Defaults to `extra := []`, where
`fnSigsOfExt enums [] fns` is definitionally `fnSigsOfExt enums extra fns`. -/
structure ProgInlineFuseOk (enums : List Aiur.Generic.EnumDecl) (fns : List Fn) (c : Nat)
    (extra : ExtraSigs := []) : Prop where
  nodup : (fns.map (·.name)).Nodup
  wellTyped : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns
  u32Sigs : HasU32HelperSigs fns
  noShadow : ∀ f ∈ fns, NoLetShadow (f.params.map Prod.fst) f.body
  noPrefix : ∀ f ∈ fns,
    (∀ p ∈ f.params.map Prod.fst, NoPrefixGe c p) ∧ ExprNoPrefixGe c f.body
  litBounded : ∀ f ∈ fns, literalsBounded f.body = true
  noInlBounded : ∀ f ∈ fns, noInlinableInBoundedCalls f.body = true

private theorem fnSigsOf_eq_of_rel {enums : List Aiur.Generic.EnumDecl} {extra : ExtraSigs}
    {fns fns' : List Fn}
    (hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result) fns fns') :
    fnSigsOfExt enums extra fns' = fnSigsOfExt enums extra fns := by
  funext qnm
  unfold fnSigsOfExt
  induction hrel with
  | nil => rfl
  | @cons f f' tl tl' h1 _ ih =>
    simp only [List.find?_cons, h1.1]
    cases (qualified f.name == qnm)
    · exact ih
    · simp only [h1.2.1, h1.2.2]

private theorem map_name_eq_of_rel {fns fns' : List Fn}
    (hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result) fns fns') :
    fns'.map (·.name) = fns.map (·.name) := by
  induction hrel with
  | nil => rfl
  | cons h1 _ ih => simp only [List.map_cons, h1.1, ih]

private theorem hasU32HelperSigs_of_rel {fns fns' : List Fn}
    (hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result) fns fns')
    (h : HasU32HelperSigs fns) :
    HasU32HelperSigs fns' := by
  unfold HasU32HelperSigs at h ⊢
  refine ⟨fun {e x} ptys rty hsig => ?_, fun {e x} ptys rty hsig => ?_,
          fun {e x} ptys rty hsig => ?_, fun {e x} ptys rty hsig => ?_⟩
  · rw [fnSigsOf_eq_of_rel hrel] at hsig; exact h.1 ptys rty hsig
  · rw [fnSigsOf_eq_of_rel hrel] at hsig; exact h.2.1 ptys rty hsig
  · rw [fnSigsOf_eq_of_rel hrel] at hsig; exact h.2.2.1 ptys rty hsig
  · rw [fnSigsOf_eq_of_rel hrel] at hsig; exact h.2.2.2 ptys rty hsig

private theorem fixedHelpers_mem_of_rel {fns fns' : List Fn}
    (hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result ∧
      (IsFixedHelper f → f' = f)) fns fns') :
    ∀ f ∈ fns, IsFixedHelper f → f ∈ fns' := by
  induction hrel with
  | nil => intro _ hf; cases hf
  | cons h1 _ ih =>
    intro f hf hfix
    rcases List.mem_cons.mp hf with rfl | htl
    · rw [← h1.2.2.2 hfix]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih f htl hfix)

section OverlayPreserving

variable {F : Type} [Field F] [DecidableEq F]

/-- Proof-level intermediate world overlaying `fns` onto `base`, delegating verbatim to
`base.prepare` for every function still equal to one in `orig` (in particular every unchanged
`IsFixedHelper`), so `prepare` agrees on all arguments (even wrong-arity ones). -/
noncomputable def overlayPreserving (base : World F) (orig fns : List Fn) : World F where
  prepare nm args :=
    match fns.find? (fun f => qualified f.name == nm) with
    | some f =>
      letI := Classical.propDecidable (f ∈ orig)
      if _ : f ∈ orig then base.prepare nm args
      else if args.length == f.params.length then
        .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF F f.body)
      else .error (.malformedValue (.tuple (args.map Value.type)))
    | none => base.prepare nm args
  typed := base.typed
  constant := base.constant
  constDepth := base.constDepth

omit [DecidableEq F] in
theorem sameAuxWorld_overlayPreserving (base : World F) (orig fns : List Fn) :
    SameAuxWorld (overlayPreserving base orig fns) base :=
  ⟨rfl, rfl, rfl⟩

omit [DecidableEq F] in
theorem overlayPreserving_prepare_nonProg (base : World F) (orig fns : List Fn)
    {nm : String} (hnp : isProgQName nm = false) (args : List (SourceValue F)) :
    (overlayPreserving base orig fns).prepare nm args = base.prepare nm args := by
  have hnone : fns.find? (fun f => qualified f.name == nm) = none := by
    rw [List.find?_eq_none]
    intro f _
    cases hq : (qualified f.name == nm)
    · simp
    · simp only [beq_iff_eq] at hq; subst hq; rw [isProgQName_qualified] at hnp; cases hnp
  simp [overlayPreserving, hnone]

omit [DecidableEq F] in
theorem overlayPreserving_prepare_orig (base : World F) {orig fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup) {f : Fn} (hf : f ∈ fns) (hOrig : f ∈ orig)
    (args : List (SourceValue F)) :
    (overlayPreserving base orig fns).prepare (qualified f.name) args =
      base.prepare (qualified f.name) args := by
  simp [overlayPreserving, find?_eq_of_nodup hnd hf, hOrig]

omit [DecidableEq F] in
theorem overlayPreserving_hasFns {base : World F} {orig fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup) (hOrigHas : WorldHasFns base orig) :
    WorldHasFns (overlayPreserving base orig fns) fns := by
  intro f hf args types locals expr hprep
  simp only [overlayPreserving, find?_eq_of_nodup hnd hf] at hprep
  split at hprep
  · next hOrig => exact hOrigHas f hOrig args types locals expr hprep
  · split at hprep
    · next hlen =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      simp only [beq_iff_eq] at hlen
      exact ⟨rfl, by simp [hlen], rfl, rfl⟩
    · cases hprep

omit [DecidableEq F] in
theorem overlayPreserving_providesFns {base : World F} {orig fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup) (hOrigProv : WorldProvidesFns base orig) :
    WorldProvidesFns (overlayPreserving base orig fns) fns := by
  intro f hf args hlen
  simp only [overlayPreserving, find?_eq_of_nodup hnd hf]
  split
  · next hOrig => exact hOrigProv f hOrig args hlen
  · have hlen' : args.length = f.params.length := by simpa using hlen
    simp [hlen']

theorem overlayPreserving_libSelfContained {base : World F} {orig fns : List Fn}
    (hLib : LibSelfContained base) :
    LibSelfContained (overlayPreserving base orig fns) := by
  intro w1 w2 nm args h h' r ha1 ha2 hn1 hn2 hnp ev
  exact hLib w1 w2 nm args h h' r
    (ha1.trans (sameAuxWorld_overlayPreserving base orig fns))
    (ha2.trans (sameAuxWorld_overlayPreserving base orig fns))
    (fun m a hm => (hn1 m a hm).trans (overlayPreserving_prepare_nonProg base orig fns hm a))
    (fun m a hm => (hn2 m a hm).trans (overlayPreserving_prepare_nonProg base orig fns hm a))
    hnp ev

theorem overlayPreserving_u32Spec {base : World F} {orig fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (spec : U32WorldSpec base)
    (hLib : LibSelfContained base)
    (hHelp : HelpersSelfContained base orig)
    (hFixed : ∀ f ∈ orig, IsFixedHelper f → f ∈ fns) :
    U32WorldSpec (overlayPreserving base orig fns) :=
  spec.transfer hLib hHelp
    (sameAuxWorld_overlayPreserving base orig fns)
    (fun _ a hm => overlayPreserving_prepare_nonProg base orig fns hm a)
    (fun f hf hfix a => overlayPreserving_prepare_orig base hnd (hFixed f hf hfix) hf a)

end OverlayPreserving

section RoundAndOptimize

variable {F : Type} [Field F] [DecidableEq F]

/-- `buildInlineMap fns (profileRows := profileRows)` satisfies `InlineMapValid` under
`ProgInlineFuseOk` + `WorldProvidesFns` for any `profileRows`. -/
theorem buildInlineMap_valid {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {c : Nat} {profileRows : Std.HashMap String Nat}
    (hok : ProgInlineFuseOk enums fns c extra)
    (hProv : WorldProvidesFns world fns) :
    InlineMapValid world (fnSigsOfExt enums extra fns) enums
      (buildInlineMap fns (profileRows := profileRows)) where
  mem nm callee hlook := by
    have hmem := mem_of_lookup_eq_some hlook
    unfold buildInlineMap at hmem
    dsimp only at hmem
    obtain ⟨f, hf, hfm⟩ := List.mem_filterMap.mp hmem
    split at hfm
    · next hcond =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hfm
      obtain ⟨rfl, rfl⟩ := hfm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      obtain ⟨⟨⟨⟨⟨⟨_, htp⟩, hst⟩, hnoCol⟩, hdist⟩, _⟩, _⟩ := hcond
      have htpNil : f.typeParams = [] := by
        cases h : f.typeParams with
        | nil => rfl
        | cons _ _ => simp [h] at htp
      have hsig : fnSigsOfExt enums extra fns (qualified f.name) = some (f.params.map Prod.snd, f.result) := by
        unfold fnSigsOfExt; rw [find?_eq_of_nodup hok.nodup hf]
      exact ⟨rfl, htpNil, hst, hnoCol, hdist, hsig, hProv f hf,
        hok.wellTyped f hf, hok.noShadow f hf, hok.litBounded f hf, hok.noInlBounded f hf⟩
    · cases hfm

private theorem inlineMapValid_filter {world : World F} {sigs : FnSigs}
    {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)} (p : String × Fn → Bool)
    (h : InlineMapValid world sigs enums imap) (hnd : (imap.map Prod.fst).Nodup) :
    InlineMapValid world sigs enums (imap.filter p) where
  mem nm callee hlook := by
    have hmem := (List.mem_filter.mp (mem_of_lookup_eq_some hlook)).1
    have hlkOrig : imap.lookup nm = some callee := by
      clear h hlook
      induction imap with
      | nil => cases hmem
      | cons hd tl ih =>
        rcases hd with ⟨k, v⟩
        simp only [List.map_cons, List.nodup_cons] at hnd
        simp only [List.lookup]
        rcases List.mem_cons.mp hmem with heq | htl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; simp
        · have hne : nm ≠ k := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨(nm, callee), htl, rfl⟩)
          simp only [beq_false_of_ne hne]
          exact ih hnd.2 htl
    exact h.mem nm callee hlkOrig

private theorem filterMap_name_nodup {p : Fn → Bool} {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup) :
    ((fns.filterMap fun f => if p f then some (f.name, f) else none).map Prod.fst).Nodup := by
  induction fns with
  | nil => exact .nil
  | cons f tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    split
    · exact ih hnd.2
    · next b hb =>
      split at hb
      · simp only [Option.some.injEq] at hb; subst hb
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hnd.2⟩
        obtain ⟨q, hq, hq1⟩ := List.mem_map.mp hmem
        obtain ⟨g, hg, hfm⟩ := List.mem_filterMap.mp hq
        split at hfm
        · simp only [Option.some.injEq] at hfm; subst hfm; dsimp only at hq1
          exact hnd.1 (hq1 ▸ List.mem_map.mpr ⟨g, hg, rfl⟩)
        · cases hfm
      · cases hb

private theorem buildInlineMap_nodup {fns : List Fn} {profileRows : Std.HashMap String Nat}
    (hnd : (fns.map (·.name)).Nodup) :
    ((buildInlineMap fns (profileRows := profileRows)).map Prod.fst).Nodup := by
  unfold buildInlineMap
  dsimp only
  exact filterMap_name_nodup hnd

private def inlineFoldStep (imap : List (String × Fn)) (st : List Fn × Nat) (f : Fn) : List Fn × Nat :=
  let imapHere := imap.filter fun p => p.1 != f.name
  let (inlined, c') := (inlineCallsM imapHere f.body).run st.2
  let folded := simpExpr 32 [] [] [] inlined
  (st.1 ++ [{ f with body := folded }], c')

private theorem foldl_inlineFoldStep_spec {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {imap : List (String × Fn)} {c0 : Nat}
    (hok : ProgInlineFuseOk enums fns c0 extra)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hvalid : InlineMapValid world (fnSigsOfExt enums extra fns) enums imap)
    (hndImap : (imap.map Prod.fst).Nodup) :
    ∀ (gs acc : List Fn) (c : Nat),
      c0 ≤ c →
      (∀ f ∈ gs, f ∈ fns) →
      let (res, c') := gs.foldl (inlineFoldStep imap) (acc, c)
      c ≤ c' ∧
      ∃ gs', res = acc ++ gs' ∧
        List.Forall₂ (fun f f' =>
          f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result ∧
          (IsFixedHelper f → f' = f) ∧
          HasTy (fnSigsOfExt enums extra fns) enums f'.params f'.body f'.result ∧
          NoLetShadow (f'.params.map Prod.fst) f'.body ∧
          ExprNoPrefixGe c' f'.body ∧
          literalsBounded f'.body = true ∧
          noInlinableInBoundedCalls f'.body = true ∧
          (∀ args h r h',
            List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args →
            EvalExpr world [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
            EvalExpr world [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h')) gs gs'
  | [], acc, c, _, _ => ⟨Nat.le_refl c, [], by simp, .nil⟩
  | g :: rest, acc, c, hc0, hgs => by
    have hg : g ∈ fns := hgs g List.mem_cons_self
    let imapHere := imap.filter fun p => p.1 != g.name
    have hvHere : InlineMapValid world (fnSigsOfExt enums extra fns) enums imapHere :=
      inlineMapValid_filter _ hvalid hndImap
    have hclHere := inlineMapValid_closed hvHere
    have hnpG : (∀ p ∈ g.params.map Prod.fst, NoPrefixGe c p) ∧ ExprNoPrefixGe c g.body :=
      ⟨fun p hp => ((hok.noPrefix g hg).1 p hp).mono hc0, (hok.noPrefix g hg).2.mono hc0⟩
    have hinlVars := inlineCallsM_vars hclHere g.body c
    let inlined := ((inlineCallsM imapHere g.body).run c).1
    let c1 := ((inlineCallsM imapHere g.body).run c).2
    let folded := simpExpr 32 [] [] [] inlined
    let g' : Fn := { g with body := folded }
    have hcLe1 : c ≤ c1 := hinlVars.1
    have htyInl : HasTy (fnSigsOfExt enums extra fns) enums g.params inlined g.result :=
      hasTy_inlineCallsM hvHere c hnpG.2 (hok.wellTyped g hg)
    have hnsInl : NoLetShadow (g.params.map Prod.fst) inlined :=
      noLetShadow_inlineCallsM hvHere c hnpG.1 hnpG.2 (hok.noShadow g hg)
    have hnpInl : ExprNoPrefixGe c1 inlined :=
      exprNoPrefixGe_inlineCallsM hclHere hnpG.2
    have hlbInl := literalsBounded_inlineCallsM hvHere c (hok.litBounded g hg) (hok.noInlBounded g hg)
    have htyFold : HasTy (fnSigsOfExt enums extra fns) enums g.params folded g.result :=
      hasTy_simpExpr hok.u32Sigs 32 [] [] []
        ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
        (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) htyInl
    have hnsFold : NoLetShadow (g.params.map Prod.fst) folded :=
      noLetShadow_simpExpr 32 [] [] [] hnsInl
    have hnpFold : ExprNoPrefixGe c1 folded :=
      exprNoPrefixGe_simpExpr 32 [] [] [] (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) hnpInl
    have hlbFold : literalsBounded folded = true := literalsBounded_simpExpr 32 [] [] [] hlbInl.1
    have hniFold : noInlinableInBoundedCalls folded = true := noInlinableInBoundedCalls_simpExpr 32 [] [] [] hlbInl.2
    have hfixG : IsFixedHelper g → g' = g := by
      intro hfix
      have hnames : ∀ nm cal, imapHere.lookup nm = some cal → (nm.startsWith "f" || nm.startsWith "j") = true :=
        fun nm cal hl => (hvHere.mem nm cal hl).2.2.1
      have hinlEq : inlined = g.body := by
        have h1 := inlineCallsM_of_noInlinableCalls hnames c hfix.1
        exact congrArg Prod.fst h1
      have hfoldEq : folded = g.body := by
        show simpExpr 32 [] [] [] inlined = g.body
        rw [hinlEq, hfix.2.2]
      cases g; simp only [g', hfoldEq]
    have hsimG : ∀ args h r h',
        List.Forall₂ (ValOk enums h h.length) (g.params.map Prod.snd) args →
        EvalExpr world [] ((g.params.map Prod.fst).zip args) (qualifyExprF F folded) h r h' →
        EvalExpr world [] ((g.params.map Prod.fst).zip args) (qualifyExprF F g.body) h r h' := by
      intro args h r h' hargs ev
      have evInl := evalExpr_simpExpr_empty_backward hok.nodup hHas hProv hLib spec
        hok.wellTyped hok.u32Sigs 32 htyInl (envOk_zip hargs) ev
      exact evalExpr_inlineCallsM_backward hvHere c hnpG.2 (hok.wellTyped g hg) evInl
    have hstep : inlineFoldStep imap (acc, c) g = (acc ++ [g'], c1) := rfl
    simp only [List.foldl_cons, hstep]
    have ih := foldl_inlineFoldStep_spec hok hHas hProv hLib spec hvalid hndImap
      rest (acc ++ [g']) c1 (Nat.le_trans hc0 hcLe1) (fun f hf => hgs f (List.mem_cons_of_mem _ hf))
    dsimp only at ih ⊢
    obtain ⟨hc12, rest', hresEq, hrelRest⟩ := ih
    refine ⟨Nat.le_trans hcLe1 hc12, g' :: rest', by rw [hresEq, List.append_assoc]; rfl, ?_⟩
    exact .cons ⟨rfl, rfl, rfl, hfixG, htyFold, hnsFold, hnpFold.mono hc12, hlbFold, hniFold, hsimG⟩
      hrelRest

/-- One full round of `inlineAndFoldOnce` preserves `ProgInlineFuseOk`, leaves every
`IsFixedHelper` verbatim unchanged, and simulates every function body backward in `world`. -/
theorem inlineAndFoldOnce_props {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {c : Nat} {profileRows : Std.HashMap String Nat}
    (hok : ProgInlineFuseOk enums fns c extra)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world) :
    let (fns', c') := inlineAndFoldOnce fns c profileRows
    c ≤ c' ∧
    List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result ∧
      (IsFixedHelper f → f' = f)) fns fns' ∧
    fnSigsOfExt enums extra fns' = fnSigsOfExt enums extra fns ∧
    ProgInlineFuseOk enums fns' c' extra ∧
    (∀ f f', f ∈ fns → f' ∈ fns' →
      f'.name = f.name → f'.params = f.params → f'.result = f.result →
      ∀ args h r h',
        List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args →
        EvalExpr world [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
        EvalExpr world [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h') := by
  by_cases hemp : (buildInlineMap fns (profileRows := profileRows)).isEmpty = true
  · have heq : inlineAndFoldOnce fns c profileRows =
        (fns.map fun f => { f with body := simpExpr 16 [] [] [] f.body }, c) := by
      unfold inlineAndFoldOnce; simp only [hemp, ↓reduceIte]
    rw [heq]; dsimp only
    have hrelMap : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result)
        fns (fns.map fun f => { f with body := simpExpr 16 [] [] [] f.body }) :=
      List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl, rfl⟩)
    refine ⟨Nat.le_refl c, ?_, ?_, ?_, ?_⟩
    · refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun f _ => ⟨rfl, rfl, rfl, fun hfix => ?_⟩)
      have h16 := hfix.2.1
      cases f; simp only [h16]
    · exact fnSigsOf_eq_of_rel hrelMap
    · have hsigsEq : fnSigsOfExt enums extra (fns.map fun f => { f with body := simpExpr 16 [] [] [] f.body }) =
          fnSigsOfExt enums extra fns := fnSigsOf_eq_of_rel hrelMap
      refine
        { nodup := by rw [List.map_map]; exact hok.nodup
          wellTyped := fun f' hf' => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
            rw [hsigsEq]
            exact hasTy_simpExpr hok.u32Sigs 16 [] [] []
              ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
              (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (hok.wellTyped f hf)
          u32Sigs := hasU32HelperSigs_of_rel hrelMap hok.u32Sigs
          noShadow := fun f' hf' => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
            exact noLetShadow_simpExpr 16 [] [] [] (hok.noShadow f hf)
          noPrefix := fun f' hf' => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
            exact ⟨(hok.noPrefix f hf).1,
              exprNoPrefixGe_simpExpr 16 [] [] [] (fun _ h => by cases h) (fun _ h => by cases h)
                (fun _ h => by cases h) (hok.noPrefix f hf).2⟩
          litBounded := fun f' hf' => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
            exact literalsBounded_simpExpr 16 [] [] [] (hok.litBounded f hf)
          noInlBounded := fun f' hf' => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
            exact noInlinableInBoundedCalls_simpExpr 16 [] [] [] (hok.noInlBounded f hf) }
    · intro f f' hf hf' hnm _ _ args h r h' hargs ev
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
      have hfg : g = f := by
        have h1 := find?_eq_of_nodup hok.nodup hf
        have h2 := find?_eq_of_nodup hok.nodup hg
        rw [hnm] at h2; rw [h1, Option.some.injEq] at h2; exact h2.symm
      subst hfg
      exact evalExpr_simpExpr_empty_backward hok.nodup hHas hProv hLib spec
        hok.wellTyped hok.u32Sigs 16 (hok.wellTyped g hg) (envOk_zip hargs) ev
  · have heq : inlineAndFoldOnce fns c profileRows =
        fns.foldl (inlineFoldStep (buildInlineMap fns (profileRows := profileRows))) ([], c) := by
      unfold inlineAndFoldOnce; simp only [hemp]; rfl
    rw [heq]
    have hvalid := buildInlineMap_valid (profileRows := profileRows) hok hProv
    have hndImap := buildInlineMap_nodup (profileRows := profileRows) hok.nodup
    have hfold := foldl_inlineFoldStep_spec hok hHas hProv hLib spec hvalid hndImap
      fns [] c (Nat.le_refl c) (fun _ h => h)
    dsimp only at hfold ⊢
    obtain ⟨hcLe, fns', hresEq, hrel⟩ := hfold
    simp only [List.nil_append] at hresEq
    rw [hresEq]
    have hrel3 : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result) fns fns' :=
      hrel.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩
    have hsigsEq := fnSigsOf_eq_of_rel (enums := enums) (extra := extra) hrel3
    have hnd' : (fns'.map (·.name)).Nodup := by rw [map_name_eq_of_rel hrel3]; exact hok.nodup
    have hmemProp : ∀ f' ∈ fns', ∃ f ∈ fns,
        f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result ∧
        HasTy (fnSigsOfExt enums extra fns) enums f'.params f'.body f'.result ∧
        NoLetShadow (f'.params.map Prod.fst) f'.body ∧
        ExprNoPrefixGe (fns.foldl (inlineFoldStep (buildInlineMap fns (profileRows := profileRows))) ([], c)).2 f'.body ∧
        literalsBounded f'.body = true ∧
        noInlinableInBoundedCalls f'.body = true ∧
        (∀ args h r h',
          List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args →
          EvalExpr world [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
          EvalExpr world [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h') := by
      intro f' hf'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf'
      have hi' : i < fns.length := hrel.length_eq ▸ hi
      have h1 := (List.forall₂_iff_get.mp hrel).2 i hi' hi
      exact ⟨fns[i], List.getElem_mem hi', h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2⟩
    refine ⟨hcLe, hrel.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, hsigsEq, ?_, ?_⟩
    · refine
        { nodup := hnd'
          wellTyped := fun f' hf' => by
            obtain ⟨_, _, _, _, _, hty', _, _, _, _, _⟩ := hmemProp f' hf'
            rw [hsigsEq]; exact hty'
          u32Sigs := hasU32HelperSigs_of_rel hrel3 hok.u32Sigs
          noShadow := fun f' hf' => (hmemProp f' hf').choose_spec.2.2.2.2.2.1
          noPrefix := fun f' hf' => by
            obtain ⟨f, hf, _, hpar, _, _, _, hnp', _, _, _⟩ := hmemProp f' hf'
            exact ⟨fun p hp => ((hok.noPrefix f hf).1 p (hpar ▸ hp)).mono hcLe, hnp'⟩
          litBounded := fun f' hf' => (hmemProp f' hf').choose_spec.2.2.2.2.2.2.2.1
          noInlBounded := fun f' hf' => (hmemProp f' hf').choose_spec.2.2.2.2.2.2.2.2.1 }
    · intro f f' hf hf' hnm _ _ args h r h' hargs ev
      obtain ⟨g, hg, hgnm, _, _, _, _, _, _, _, hsim⟩ := hmemProp f' hf'
      have hfg : g = f := by
        have h1 := find?_eq_of_nodup hok.nodup hf
        have h2 := find?_eq_of_nodup hok.nodup hg
        rw [← hgnm, hnm] at h2; rw [h1, Option.some.injEq] at h2; exact h2.symm
      subst hfg
      exact hsim args h r h' hargs ev

/-- **One-Round `inlineAndFoldOnce` Backward Simulation:**
Any `EvalFn` derivation in a world for `(inlineAndFoldOnce fns c).1` lifts backward to `wOrig`! -/
theorem inlineAndFoldOnce_backward {wOpt wOrig : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {c : Nat} {profileRows : Std.HashMap String Nat}
    (hok : ProgInlineFuseOk enums fns c extra)
    (haux : SameAuxWorld wOpt wOrig)
    (hOptHas : WorldHasFns wOpt (inlineAndFoldOnce fns c profileRows).1)
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wOpt.prepare m a = wOrig.prepare m a)
    (hLib : LibSelfContained wOrig) (spec : U32WorldSpec wOrig)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOfExt enums extra fns qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (ev : EvalFn wOpt qnm args h r h') :
    EvalFn wOrig qnm args h r h' ∧ ValOk enums h' h'.length rty r := by
  have hprops := inlineAndFoldOnce_props (profileRows := profileRows) hok hOrigHas hOrigProv hLib spec
  dsimp only at hprops
  obtain ⟨_, hrel, hsigsEq, hok', hsim⟩ := hprops
  exact world_transformBodies_typed_backward haux hok.nodup
    (hrel.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    hOptHas hOrigProv hNonProg hLib spec
    (hsigsEq ▸ hok'.wellTyped) hsim hsig hargs ev

private def postInlineBody (body : Expr) : Expr :=
  let flat := flattenLets 4096 (simpExpr 32 [] [] [] body)
  foldConstU32OfField (Peephole.rewriteExpr (simpExpr 32 [] [] [] flat))

private def hoistStep (st : List Fn × Nat) (f : Fn) : List Fn × Nat :=
  let (body', c') := (hoistMatchTailCallM f.body).run st.2
  (st.1 ++ [{ f with body := body' }], c')

private theorem foldl_hoistStep_spec {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {c0 : Nat}
    (hok : ProgInlineFuseOk enums fns c0 extra) :
    ∀ (gs acc : List Fn) (c : Nat),
      c0 ≤ c →
      (∀ f ∈ gs, f ∈ fns) →
      let (res, c') := gs.foldl hoistStep (acc, c)
      c ≤ c' ∧
      ∃ gs', res = acc ++ gs' ∧
        List.Forall₂ (fun f f' =>
          f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result ∧
          (IsFixedHelper f → f' = f) ∧
          HasTy (fnSigsOfExt enums extra fns) enums f'.params f'.body f'.result ∧
          NoLetShadow (f'.params.map Prod.fst) f'.body ∧
          ExprNoPrefixGe c' f'.body ∧
          literalsBounded f'.body = true ∧
          noInlinableInBoundedCalls f'.body = true ∧
          (∀ args h r h',
            List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args →
            EvalExpr world [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
            EvalExpr world [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h')) gs gs'
  | [], acc, c, _, _ => ⟨Nat.le_refl c, [], by simp, .nil⟩
  | g :: rest, acc, c, hc0, hgs => by
    have hg : g ∈ fns := hgs g List.mem_cons_self
    have hnpG : (∀ p ∈ g.params.map Prod.fst, NoPrefixGe c p) ∧ ExprNoPrefixGe c g.body :=
      ⟨fun p hp => ((hok.noPrefix g hg).1 p hp).mono hc0, (hok.noPrefix g hg).2.mono hc0⟩
    have hvG := hoistMatchTailCallM_vars g.body c
    let body' := ((hoistMatchTailCallM g.body).run c).1
    let c1 := ((hoistMatchTailCallM g.body).run c).2
    let g' : Fn := { g with body := body' }
    have hcLe1 : c ≤ c1 := hvG.1
    have hty' : HasTy (fnSigsOfExt enums extra fns) enums g.params body' g.result :=
      hasTy_hoistMatchTailCallM c hnpG.2 (hok.wellTyped g hg)
    have hns' : NoLetShadow (g.params.map Prod.fst) body' :=
      noLetShadow_hoistMatchTailCallM c hnpG.1 hnpG.2 (hok.noShadow g hg)
    have hnp' : ExprNoPrefixGe c1 body' := exprNoPrefixGe_hoistMatchTailCallM hnpG.2
    have hlb' := literalsBounded_hoistMatchTailCallM c (hok.litBounded g hg) (hok.noInlBounded g hg)
    have hfixG : IsFixedHelper g → g' = g := by
      intro hfix
      have heq : body' = g.body := congrArg Prod.fst (hoistMatchTailCallM_of_noInlinableCalls c hfix.1)
      cases g; simp only [g', heq]
    have hsimG : ∀ args h r h',
        List.Forall₂ (ValOk enums h h.length) (g.params.map Prod.snd) args →
        EvalExpr world [] ((g.params.map Prod.fst).zip args) (qualifyExprF F body') h r h' →
        EvalExpr world [] ((g.params.map Prod.fst).zip args) (qualifyExprF F g.body) h r h' := by
      intro args h r h' _ ev
      exact evalExpr_hoistMatchTailCallM_backward c (hok.wellTyped g hg).isClean hnpG.2 ev
    have hstep : hoistStep (acc, c) g = (acc ++ [g'], c1) := rfl
    simp only [List.foldl_cons, hstep]
    have ih := foldl_hoistStep_spec (world := world) hok rest (acc ++ [g']) c1
      (Nat.le_trans hc0 hcLe1) (fun f hf => hgs f (List.mem_cons_of_mem _ hf))
    dsimp only at ih ⊢
    obtain ⟨hc12, rest', hresEq, hrelRest⟩ := ih
    refine ⟨Nat.le_trans hcLe1 hc12, g' :: rest', by rw [hresEq, List.append_assoc]; rfl, ?_⟩
    exact .cons ⟨rfl, rfl, rfl, hfixG, hty', hns', hnp'.mono hc12, hlb'.1, hlb'.2, hsimG⟩ hrelRest

/-- `hoistMatchTailCallsFns` preserves `ProgInlineFuseOk`, leaves every `IsFixedHelper`
verbatim unchanged, and simulates every function body backward in `world`. -/
theorem hoistMatchTailCallsFns_props {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {c : Nat}
    (hok : ProgInlineFuseOk enums fns c extra) :
    let (fns', c') := hoistMatchTailCallsFns fns c
    c ≤ c' ∧
    List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result ∧
      (IsFixedHelper f → f' = f)) fns fns' ∧
    fnSigsOfExt enums extra fns' = fnSigsOfExt enums extra fns ∧
    ProgInlineFuseOk enums fns' c' extra ∧
    (∀ f f', f ∈ fns → f' ∈ fns' →
      f'.name = f.name → f'.params = f.params → f'.result = f.result →
      ∀ args h r h',
        List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args →
        EvalExpr world [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
        EvalExpr world [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h') := by
  have heq : hoistMatchTailCallsFns fns c = fns.foldl hoistStep ([], c) := rfl
  rw [heq]
  have hfold := foldl_hoistStep_spec (world := world) hok fns [] c (Nat.le_refl c) (fun _ h => h)
  dsimp only at hfold ⊢
  obtain ⟨hcLe, fns', hresEq, hrel⟩ := hfold
  simp only [List.nil_append] at hresEq
  rw [hresEq]
  have hrel3 : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result) fns fns' :=
    hrel.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩
  have hsigsEq := fnSigsOf_eq_of_rel (enums := enums) (extra := extra) hrel3
  have hnd' : (fns'.map (·.name)).Nodup := by rw [map_name_eq_of_rel hrel3]; exact hok.nodup
  have hmemProp : ∀ f' ∈ fns', ∃ f ∈ fns,
      f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result ∧
      HasTy (fnSigsOfExt enums extra fns) enums f'.params f'.body f'.result ∧
      NoLetShadow (f'.params.map Prod.fst) f'.body ∧
      ExprNoPrefixGe (fns.foldl hoistStep ([], c)).2 f'.body ∧
      literalsBounded f'.body = true ∧
      noInlinableInBoundedCalls f'.body = true ∧
      (∀ args h r h',
        List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args →
        EvalExpr world [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
        EvalExpr world [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h') := by
    intro f' hf'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf'
    have hi' : i < fns.length := hrel.length_eq ▸ hi
    have h1 := (List.forall₂_iff_get.mp hrel).2 i hi' hi
    exact ⟨fns[i], List.getElem_mem hi', h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2⟩
  refine ⟨hcLe, hrel.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, hsigsEq, ?_, ?_⟩
  · refine
      { nodup := hnd'
        wellTyped := fun f' hf' => by
          obtain ⟨_, _, _, _, _, hty', _, _, _, _, _⟩ := hmemProp f' hf'
          rw [hsigsEq]; exact hty'
        u32Sigs := hasU32HelperSigs_of_rel hrel3 hok.u32Sigs
        noShadow := fun f' hf' => (hmemProp f' hf').choose_spec.2.2.2.2.2.1
        noPrefix := fun f' hf' => by
          obtain ⟨f, hf, _, hpar, _, _, _, hnp', _, _, _⟩ := hmemProp f' hf'
          exact ⟨fun p hp => ((hok.noPrefix f hf).1 p (hpar ▸ hp)).mono hcLe, hnp'⟩
        litBounded := fun f' hf' => (hmemProp f' hf').choose_spec.2.2.2.2.2.2.2.1
        noInlBounded := fun f' hf' => (hmemProp f' hf').choose_spec.2.2.2.2.2.2.2.2.1 }
  · intro f f' hf hf' hnm _ _ args h r h' hargs ev
    obtain ⟨g, hg, hgnm, _, _, _, _, _, _, _, hsim⟩ := hmemProp f' hf'
    have hfg : g = f := by
      have h1 := find?_eq_of_nodup hok.nodup hf
      have h2 := find?_eq_of_nodup hok.nodup hg
      rw [← hgnm, hnm] at h2; rw [h1, Option.some.injEq] at h2; exact h2.symm
    subst hfg
    exact hsim args h r h' hargs ev

/-- **Un-CPS Hoisting (`hoistMatchTailCallsFns`) Backward Simulation:**
Any `EvalFn` derivation in a world for `(hoistMatchTailCallsFns fns c).1` lifts backward to `wOrig`! -/
theorem hoistMatchTailCallsFns_backward {wOpt wOrig : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {c : Nat}
    (hok : ProgInlineFuseOk enums fns c extra)
    (haux : SameAuxWorld wOpt wOrig)
    (hOptHas : WorldHasFns wOpt (hoistMatchTailCallsFns fns c).1)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wOpt.prepare m a = wOrig.prepare m a)
    (hLib : LibSelfContained wOrig) (spec : U32WorldSpec wOrig)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOfExt enums extra fns qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (ev : EvalFn wOpt qnm args h r h') :
    EvalFn wOrig qnm args h r h' ∧ ValOk enums h' h'.length rty r := by
  have hprops := hoistMatchTailCallsFns_props (world := wOrig) hok
  dsimp only at hprops
  obtain ⟨_, hrel, hsigsEq, hok', hsim⟩ := hprops
  exact world_transformBodies_typed_backward haux hok.nodup
    (hrel.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    hOptHas hOrigProv hNonProg hLib spec
    (hsigsEq ▸ hok'.wellTyped) hsim hsig hargs ev

/-- **Top-Level `optimizeFns` Backward Simulation:**
Composes `hoistMatchTailCallsFns` plus all 3 rounds of `inlineAndFoldOnce` (`inlineCallsM` +
`simpExpr`) and the final 5-stage pipeline (`simpExpr 32` → `flattenLets 4096` → `simpExpr 32`
→ `Peephole.rewriteExpr` → `foldConstU32OfField`) into one end-to-end backward simulation theorem! -/
theorem optimizeFns_backward {wOpt wOrig : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {profileRows : Std.HashMap String Nat}
    (hok0 : ProgInlineFuseOk enums fns 0 extra)
    (haux : SameAuxWorld wOpt wOrig)
    (hOptHas : WorldHasFns wOpt (optimizeFns fns profileRows))
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wOpt.prepare m a = wOrig.prepare m a)
    (hLib : LibSelfContained wOrig) (hHelp : HelpersSelfContained wOrig fns)
    (spec0 : U32WorldSpec wOrig)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOfExt enums extra fns qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (ev : EvalFn wOpt qnm args h r h') :
    EvalFn wOrig qnm args h r h' ∧ ValOk enums h' h'.length rty r := by
  let p0 := hoistMatchTailCallsFns fns 0
  let p1 := inlineAndFoldOnce p0.1 p0.2 profileRows
  let p1h := hoistMatchTailCallsFns p1.1 p1.2
  let p2 := inlineAndFoldOnce p1h.1 p1h.2 profileRows
  let p2h := hoistMatchTailCallsFns p2.1 p2.2
  let p3 := inlineAndFoldOnce p2h.1 p2h.2 profileRows
  have hoptEq : optimizeFns fns profileRows = p3.1.map (fun f => { f with body := postInlineBody f.body }) := rfl
  rw [hoptEq] at hOptHas
  -- Round 0 (un-CPS tail-call hoisting) properties in wOrig
  have hp0 := hoistMatchTailCallsFns_props (world := wOrig) hok0
  dsimp only at hp0
  obtain ⟨_, hrel0, hsigs0, hok0', _⟩ := hp0
  have hfix0 : ∀ f ∈ fns, IsFixedHelper f → f ∈ p0.1 := fixedHelpers_mem_of_rel hrel0
  -- Intermediate world w0
  let w0 := overlayPreserving wOrig fns p0.1
  have hHas0 : WorldHasFns w0 p0.1 := overlayPreserving_hasFns hok0'.nodup hOrigHas
  have hProv0 : WorldProvidesFns w0 p0.1 := overlayPreserving_providesFns hok0'.nodup hOrigProv
  have hLib0 : LibSelfContained w0 := overlayPreserving_libSelfContained hLib
  have spec0' : U32WorldSpec w0 := overlayPreserving_u32Spec hok0'.nodup spec0 hLib hHelp hfix0
  -- Round 1 properties in w0
  have hp1 := inlineAndFoldOnce_props (profileRows := profileRows) hok0' hHas0 hProv0 hLib0 spec0'
  dsimp only at hp1
  obtain ⟨_, hrel1, hsigs1, hok1, _⟩ := hp1
  have hfix1 : ∀ f ∈ fns, IsFixedHelper f → f ∈ p1.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel hrel1 f (hfix0 f hf hfix) hfix
  -- Intermediate world w1
  let w1 := overlayPreserving wOrig fns p1.1
  have hHas1 : WorldHasFns w1 p1.1 := overlayPreserving_hasFns hok1.nodup hOrigHas
  have hProv1 : WorldProvidesFns w1 p1.1 := overlayPreserving_providesFns hok1.nodup hOrigProv
  have hLib1 : LibSelfContained w1 := overlayPreserving_libSelfContained hLib
  have spec1 : U32WorldSpec w1 := overlayPreserving_u32Spec hok1.nodup spec0 hLib hHelp hfix1
  -- Round 1h (un-CPS hoisting) properties in w1
  have hp1h := hoistMatchTailCallsFns_props (world := w1) hok1
  dsimp only at hp1h
  obtain ⟨_, hrel1h, hsigs1h, hok1h, _⟩ := hp1h
  have hfix1h : ∀ f ∈ fns, IsFixedHelper f → f ∈ p1h.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel hrel1h f (hfix1 f hf hfix) hfix
  -- Intermediate world w1h
  let w1h := overlayPreserving wOrig fns p1h.1
  have hHas1h : WorldHasFns w1h p1h.1 := overlayPreserving_hasFns hok1h.nodup hOrigHas
  have hProv1h : WorldProvidesFns w1h p1h.1 := overlayPreserving_providesFns hok1h.nodup hOrigProv
  have hLib1h : LibSelfContained w1h := overlayPreserving_libSelfContained hLib
  have spec1h : U32WorldSpec w1h := overlayPreserving_u32Spec hok1h.nodup spec0 hLib hHelp hfix1h
  -- Round 2 properties in w1h
  have hp2 := inlineAndFoldOnce_props (profileRows := profileRows) hok1h hHas1h hProv1h hLib1h spec1h
  dsimp only at hp2
  obtain ⟨_, hrel2, hsigs2, hok2, _⟩ := hp2
  have hfix2 : ∀ f ∈ fns, IsFixedHelper f → f ∈ p2.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel hrel2 f (hfix1h f hf hfix) hfix
  -- Intermediate world w2
  let w2 := overlayPreserving wOrig fns p2.1
  have hHas2 : WorldHasFns w2 p2.1 := overlayPreserving_hasFns hok2.nodup hOrigHas
  have hProv2 : WorldProvidesFns w2 p2.1 := overlayPreserving_providesFns hok2.nodup hOrigProv
  have hLib2 : LibSelfContained w2 := overlayPreserving_libSelfContained hLib
  have spec2 : U32WorldSpec w2 := overlayPreserving_u32Spec hok2.nodup spec0 hLib hHelp hfix2
  -- Round 2h (un-CPS hoisting) properties in w2
  have hp2h := hoistMatchTailCallsFns_props (world := w2) hok2
  dsimp only at hp2h
  obtain ⟨_, hrel2h, hsigs2h, hok2h, _⟩ := hp2h
  have hfix2h : ∀ f ∈ fns, IsFixedHelper f → f ∈ p2h.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel hrel2h f (hfix2 f hf hfix) hfix
  -- Intermediate world w2h
  let w2h := overlayPreserving wOrig fns p2h.1
  have hHas2h : WorldHasFns w2h p2h.1 := overlayPreserving_hasFns hok2h.nodup hOrigHas
  have hProv2h : WorldProvidesFns w2h p2h.1 := overlayPreserving_providesFns hok2h.nodup hOrigProv
  have hLib2h : LibSelfContained w2h := overlayPreserving_libSelfContained hLib
  have spec2h : U32WorldSpec w2h := overlayPreserving_u32Spec hok2h.nodup spec0 hLib hHelp hfix2h
  -- Round 3 properties in w2h
  have hp3 := inlineAndFoldOnce_props (profileRows := profileRows) hok2h hHas2h hProv2h hLib2h spec2h
  dsimp only at hp3
  obtain ⟨_, hrel3, hsigs3, hok3, _⟩ := hp3
  have hfix3 : ∀ f ∈ fns, IsFixedHelper f → f ∈ p3.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel hrel3 f (hfix2h f hf hfix) hfix
  -- Intermediate world w3
  let w3 := overlayPreserving wOrig fns p3.1
  have hHas3 : WorldHasFns w3 p3.1 := overlayPreserving_hasFns hok3.nodup hOrigHas
  have hProv3 : WorldProvidesFns w3 p3.1 := overlayPreserving_providesFns hok3.nodup hOrigProv
  have hLib3 : LibSelfContained w3 := overlayPreserving_libSelfContained hLib
  have spec3 : U32WorldSpec w3 := overlayPreserving_u32Spec hok3.nodup spec0 hLib hHelp hfix3
  -- Step 1 (post-inlining 5-stage map): wOpt → w3
  have hsig0 : fnSigsOfExt enums extra p0.1 qnm = some (ptys, rty) := by rw [hsigs0]; exact hsig
  have hsig1 : fnSigsOfExt enums extra p1.1 qnm = some (ptys, rty) := by rw [hsigs1]; exact hsig0
  have hsig1h : fnSigsOfExt enums extra p1h.1 qnm = some (ptys, rty) := by rw [hsigs1h]; exact hsig1
  have hsig2 : fnSigsOfExt enums extra p2.1 qnm = some (ptys, rty) := by rw [hsigs2]; exact hsig1h
  have hsig2h : fnSigsOfExt enums extra p2h.1 qnm = some (ptys, rty) := by rw [hsigs2h]; exact hsig2
  have hsig3 : fnSigsOfExt enums extra p3.1 qnm = some (ptys, rty) := by rw [hsigs3]; exact hsig2h
  have hWTopt : ProgWellTyped (fnSigsOfExt enums extra p3.1) enums (p3.1.map fun f => { f with body := postInlineBody f.body }) := by
    intro f' hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    have ht0 := hok3.wellTyped f hf
    have ht1 : HasTy (fnSigsOfExt enums extra p3.1) enums f.params (simpExpr 32 [] [] [] f.body) f.result :=
      hasTy_simpExpr hok3.u32Sigs 32 [] [] []
        ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
        (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) ht0
    have ht2 : HasTy (fnSigsOfExt enums extra p3.1) enums f.params (flattenLets 4096 (simpExpr 32 [] [] [] f.body)) f.result :=
      hasTy_flattenLets 4096 ht1
    have ht3 : HasTy (fnSigsOfExt enums extra p3.1) enums f.params
        (simpExpr 32 [] [] [] (flattenLets 4096 (simpExpr 32 [] [] [] f.body))) f.result :=
      hasTy_simpExpr hok3.u32Sigs 32 [] [] []
        ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
        (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) ht2
    exact hasTy_foldConst_rewriteExpr hok3.u32Sigs ht3
  have hBodySim3 : ∀ f f', f ∈ p3.1 → f' ∈ (p3.1.map fun g => { g with body := postInlineBody g.body }) →
      f'.name = f.name → f'.params = f.params → f'.result = f.result →
      ∀ args1 h1 r1 h2,
        List.Forall₂ (ValOk enums h1 h1.length) (f.params.map Prod.snd) args1 →
        EvalExpr w3 [] ((f.params.map Prod.fst).zip args1) (qualifyExprF F f'.body) h1 r1 h2 →
        EvalExpr w3 [] ((f.params.map Prod.fst).zip args1) (qualifyExprF F f.body) h1 r1 h2 := by
    intro f f' hf hf' hnm _ _ args1 h1 r1 h2 hargs1 evF
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
    have hfg : g = f := by
      have h1' := find?_eq_of_nodup hok3.nodup hf
      have h2' := find?_eq_of_nodup hok3.nodup hg
      rw [hnm] at h2'; rw [h1', Option.some.injEq] at h2'; exact h2'.symm
    subst hfg
    let e1 := simpExpr 32 [] [] [] g.body
    let e2 := flattenLets 4096 e1
    let e3 := simpExpr 32 [] [] [] e2
    have henv1 := envOk_zip hargs1
    have ht0 := hok3.wellTyped g hg
    have ht1 : HasTy (fnSigsOfExt enums extra p3.1) enums g.params e1 g.result :=
      hasTy_simpExpr hok3.u32Sigs 32 [] [] []
        ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
        (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) ht0
    have ht2 : HasTy (fnSigsOfExt enums extra p3.1) enums g.params e2 g.result := hasTy_flattenLets 4096 ht1
    have ht3 : HasTy (fnSigsOfExt enums extra p3.1) enums g.params e3 g.result :=
      hasTy_simpExpr hok3.u32Sigs 32 [] [] []
        ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
        (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) ht2
    have hlb3 : literalsBounded e3 = true :=
      literalsBounded_simpExpr 32 [] [] [] (literalsBounded_flattenLets 4096
        (literalsBounded_simpExpr 32 [] [] [] (hok3.litBounded g hg)))
    have hns3 : NoLetShadow (g.params.map Prod.fst) e3 :=
      noLetShadow_simpExpr 32 [] [] [] (noLetShadow_flattenLets 4096
        (noLetShadow_simpExpr 32 [] [] [] (hok3.noShadow g hg)))
    -- 5. foldConstU32OfField backward
    have evRw : EvalExpr w3 [] ((g.params.map Prod.fst).zip args1) (qualifyExprF F (Peephole.rewriteExpr e3)) h1 r1 h2 :=
      evalExpr_foldConstU32OfField_backward spec3 evF
    -- 4. Peephole.rewriteExpr backward
    have ev3 : EvalExpr w3 [] ((g.params.map Prod.fst).zip args1) (qualifyExprF F e3) h1 r1 h2 :=
      evalExpr_peephole_backward hok3.nodup hHas3 hProv3 hLib3 spec3 hok3.wellTyped hok3.u32Sigs
        hlb3 hns3 ht3 henv1 evRw
    -- 3. simpExpr 32 backward
    have ev2 : EvalExpr w3 [] ((g.params.map Prod.fst).zip args1) (qualifyExprF F e2) h1 r1 h2 :=
      evalExpr_simpExpr_empty_backward hok3.nodup hHas3 hProv3 hLib3 spec3 hok3.wellTyped hok3.u32Sigs
        32 ht2 henv1 ev3
    -- 2. flattenLets 4096 backward
    have ev1 : EvalExpr w3 [] ((g.params.map Prod.fst).zip args1) (qualifyExprF F e1) h1 r1 h2 :=
      evalExpr_flattenLets_backward 4096 ht1.isClean ev2
    -- 1. simpExpr 32 backward
    exact evalExpr_simpExpr_empty_backward hok3.nodup hHas3 hProv3 hLib3 spec3 hok3.wellTyped hok3.u32Sigs
      32 ht0 henv1 ev1
  have hrelOpt : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result)
      p3.1 (p3.1.map fun f => { f with body := postInlineBody f.body }) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl, rfl⟩)
  have ⟨evW3, _⟩ := world_transformBodies_typed_backward
    (haux.trans (sameAuxWorld_overlayPreserving wOrig fns p3.1).symm)
    hok3.nodup hrelOpt
    hOptHas hProv3
    (fun m a hm => (hNonProg m a hm).trans (overlayPreserving_prepare_nonProg wOrig fns p3.1 hm a).symm)
    hLib3 spec3 hWTopt hBodySim3 hsig3 hargs ev
  -- Step 2 (Round 3): w3 → w2h → w2
  have ⟨evW2h, _⟩ := inlineAndFoldOnce_backward hok2h
    ((sameAuxWorld_overlayPreserving wOrig fns p3.1).trans (sameAuxWorld_overlayPreserving wOrig fns p2h.1).symm)
    hHas3 hHas2h hProv2h
    (fun m a hm => (overlayPreserving_prepare_nonProg wOrig fns p3.1 hm a).trans
      (overlayPreserving_prepare_nonProg wOrig fns p2h.1 hm a).symm)
    hLib2h spec2h hsig2h hargs evW3
  have ⟨evW2, _⟩ := hoistMatchTailCallsFns_backward hok2
    ((sameAuxWorld_overlayPreserving wOrig fns p2h.1).trans (sameAuxWorld_overlayPreserving wOrig fns p2.1).symm)
    hHas2h hProv2
    (fun m a hm => (overlayPreserving_prepare_nonProg wOrig fns p2h.1 hm a).trans
      (overlayPreserving_prepare_nonProg wOrig fns p2.1 hm a).symm)
    hLib2 spec2 hsig2 hargs evW2h
  -- Step 3 (Round 2): w2 → w1h → w1
  have ⟨evW1h, _⟩ := inlineAndFoldOnce_backward hok1h
    ((sameAuxWorld_overlayPreserving wOrig fns p2.1).trans (sameAuxWorld_overlayPreserving wOrig fns p1h.1).symm)
    hHas2 hHas1h hProv1h
    (fun m a hm => (overlayPreserving_prepare_nonProg wOrig fns p2.1 hm a).trans
      (overlayPreserving_prepare_nonProg wOrig fns p1h.1 hm a).symm)
    hLib1h spec1h hsig1h hargs evW2
  have ⟨evW1, _⟩ := hoistMatchTailCallsFns_backward hok1
    ((sameAuxWorld_overlayPreserving wOrig fns p1h.1).trans (sameAuxWorld_overlayPreserving wOrig fns p1.1).symm)
    hHas1h hProv1
    (fun m a hm => (overlayPreserving_prepare_nonProg wOrig fns p1h.1 hm a).trans
      (overlayPreserving_prepare_nonProg wOrig fns p1.1 hm a).symm)
    hLib1 spec1 hsig1 hargs evW1h
  -- Step 4 (Round 1): w1 → w0
  have ⟨evW0, _⟩ := inlineAndFoldOnce_backward hok0'
    ((sameAuxWorld_overlayPreserving wOrig fns p1.1).trans (sameAuxWorld_overlayPreserving wOrig fns p0.1).symm)
    hHas1 hHas0 hProv0
    (fun m a hm => (overlayPreserving_prepare_nonProg wOrig fns p1.1 hm a).trans
      (overlayPreserving_prepare_nonProg wOrig fns p0.1 hm a).symm)
    hLib0 spec0' hsig0 hargs evW1
  -- Step 5 (Round 0 un-CPS hoisting): w0 → wOrig
  exact hoistMatchTailCallsFns_backward hok0
    (sameAuxWorld_overlayPreserving wOrig fns p0.1)
    hHas0 hOrigProv
    (fun m a hm => overlayPreserving_prepare_nonProg wOrig fns p0.1 hm a)
    hLib spec0 hsig hargs evW0

private theorem optimizeFns_nodup {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {wOrig : World F} {profileRows : Std.HashMap String Nat}
    (hok0 : ProgInlineFuseOk enums fns 0 extra)
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hLib : LibSelfContained wOrig) (hHelp : HelpersSelfContained wOrig fns)
    (spec0 : U32WorldSpec wOrig) :
    ((optimizeFns fns profileRows).map (·.name)).Nodup := by
  let p0 := hoistMatchTailCallsFns fns 0
  let p1 := inlineAndFoldOnce p0.1 p0.2 profileRows
  let p1h := hoistMatchTailCallsFns p1.1 p1.2
  let p2 := inlineAndFoldOnce p1h.1 p1h.2 profileRows
  let p2h := hoistMatchTailCallsFns p2.1 p2.2
  let p3 := inlineAndFoldOnce p2h.1 p2h.2 profileRows
  have hp0 := hoistMatchTailCallsFns_props (world := wOrig) hok0
  dsimp only at hp0
  obtain ⟨_, hrel0, _, hok0', _⟩ := hp0
  have hfix0 := fixedHelpers_mem_of_rel hrel0
  have hp1 := inlineAndFoldOnce_props (profileRows := profileRows) hok0'
    (overlayPreserving_hasFns hok0'.nodup hOrigHas)
    (overlayPreserving_providesFns hok0'.nodup hOrigProv)
    (overlayPreserving_libSelfContained hLib)
    (overlayPreserving_u32Spec hok0'.nodup spec0 hLib hHelp hfix0)
  dsimp only at hp1
  obtain ⟨_, hrel1, _, hok1, _⟩ := hp1
  have hfix1 : ∀ f ∈ fns, IsFixedHelper f → f ∈ p1.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel hrel1 f (hfix0 f hf hfix) hfix
  have hp1h := hoistMatchTailCallsFns_props (world := wOrig) hok1
  dsimp only at hp1h
  obtain ⟨_, hrel1h, _, hok1h, _⟩ := hp1h
  have hfix1h : ∀ f ∈ fns, IsFixedHelper f → f ∈ p1h.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel hrel1h f (hfix1 f hf hfix) hfix
  have hp2 := inlineAndFoldOnce_props (profileRows := profileRows) hok1h
    (overlayPreserving_hasFns hok1h.nodup hOrigHas)
    (overlayPreserving_providesFns hok1h.nodup hOrigProv)
    (overlayPreserving_libSelfContained hLib)
    (overlayPreserving_u32Spec hok1h.nodup spec0 hLib hHelp hfix1h)
  dsimp only at hp2
  obtain ⟨_, hrel2, _, hok2, _⟩ := hp2
  have hfix2 : ∀ f ∈ fns, IsFixedHelper f → f ∈ p2.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel hrel2 f (hfix1h f hf hfix) hfix
  have hp2h := hoistMatchTailCallsFns_props (world := wOrig) hok2
  dsimp only at hp2h
  obtain ⟨_, hrel2h, _, hok2h, _⟩ := hp2h
  have hp3 := inlineAndFoldOnce_props (profileRows := profileRows) hok2h
    (overlayPreserving_hasFns hok2h.nodup hOrigHas)
    (overlayPreserving_providesFns hok2h.nodup hOrigProv)
    (overlayPreserving_libSelfContained hLib)
    (overlayPreserving_u32Spec hok2h.nodup spec0 hLib hHelp
      (fun f hf hfix => fixedHelpers_mem_of_rel hrel2h f (hfix2 f hf hfix) hfix))
  dsimp only at hp3
  obtain ⟨_, _, _, hok3, _⟩ := hp3
  unfold optimizeFns
  dsimp only
  rw [List.map_map]
  exact hok3.nodup

/-- **Full `InlineFuse` (`pruneUnreachable roots (optimizeFns fns profileRows)`) Backward Simulation:**
Any `EvalFn` derivation in the final optimized & pruned world `wPruned` yields an `EvalFn`
derivation in the original `TypedLower` world `wOrig` with identical arguments, return value,
and heap — with zero intermediate world construction required by the caller! -/
theorem inlineFuse_backward {wPruned wOrig : World F} {enums : List Aiur.Generic.EnumDecl}
    {roots : List String} {fns : List Fn} {profileRows : Std.HashMap String Nat}
    (hok0 : ProgInlineFuseOk enums fns 0 extra)
    (haux : SameAuxWorld wPruned wOrig)
    (hPrunedHas : WorldHasFns wPruned (pruneUnreachable roots (optimizeFns fns profileRows)))
    (hOnlyPruned : ∀ f ∈ optimizeFns fns profileRows, f ∉ pruneUnreachable roots (optimizeFns fns profileRows) →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wPruned.prepare m a = wOrig.prepare m a)
    (hLib : LibSelfContained wOrig) (hHelp : HelpersSelfContained wOrig fns)
    (spec0 : U32WorldSpec wOrig)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOfExt enums extra fns qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (ev : EvalFn wPruned qnm args h r h') :
    EvalFn wOrig qnm args h r h' ∧ ValOk enums h' h'.length rty r := by
  have hndOpt := optimizeFns_nodup (profileRows := profileRows) hok0 hOrigHas hOrigProv hLib hHelp spec0
  have evOpt : EvalFn (overlayWorld wPruned (optimizeFns fns profileRows)) qnm args h r h' :=
    pruneUnreachable_overlay_backward hndOpt hPrunedHas hOnlyPruned ev
  exact optimizeFns_backward hok0
    ((sameAuxWorld_overlayWorld wPruned (optimizeFns fns profileRows)).trans haux)
    (overlayWorld_hasFns wPruned hndOpt)
    hOrigHas hOrigProv
    (fun m a hm => (overlayWorld_prepare_nonProg wPruned (optimizeFns fns profileRows) hm a).trans (hNonProg m a hm))
    hLib hHelp spec0 hsig hargs evOpt

/-- **Entrypoint Specialization (`inlineFuse_entry_backward`):**
For any `Field`-only entrypoint `f ∈ fns` (e.g. `main0` taking `Field` / `[Field; N]` /
tuples of `Field`s), `ValOk` on arguments is discharged automatically — giving a clean,
assumption-free `EvalFn wPruned (qualified f.name) args h r h' → EvalFn wOrig (qualified f.name) args h r h'`! -/
theorem inlineFuse_entry_backward {wPruned wOrig : World F} {enums : List Aiur.Generic.EnumDecl}
    {roots : List String} {fns : List Fn} {profileRows : Std.HashMap String Nat}
    (hok0 : ProgInlineFuseOk enums fns 0 extra)
    (haux : SameAuxWorld wPruned wOrig)
    (hPrunedHas : WorldHasFns wPruned (pruneUnreachable roots (optimizeFns fns profileRows)))
    (hOnlyPruned : ∀ f ∈ optimizeFns fns profileRows, f ∉ pruneUnreachable roots (optimizeFns fns profileRows) →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wPruned.prepare m a = wOrig.prepare m a)
    (hLib : LibSelfContained wOrig) (hHelp : HelpersSelfContained wOrig fns)
    (spec0 : U32WorldSpec wOrig)
    {f : Fn} (hf : f ∈ fns) (hfo : ∀ p ∈ f.params, isFieldOnlyTy p.2 = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = f.params.length)
    (ev : EvalFn wPruned (qualified f.name) args h r h') :
    EvalFn wOrig (qualified f.name) args h r h' := by
  have hsig : fnSigsOfExt enums extra fns (qualified f.name) = some (f.params.map Prod.snd, f.result) := by
    unfold fnSigsOfExt; rw [find?_eq_of_nodup hok0.nodup hf]
  have hargs : List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args := by
    refine List.forall₂_iff_get.mpr ⟨by simp [hlen], fun i hi1 hi2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact ValOk_of_isFieldOnlyTy args[i] (hfo f.params[i] (List.getElem_mem _))
  exact (inlineFuse_backward hok0 haux hPrunedHas hOnlyPruned hOrigHas hOrigProv
    hNonProg hLib hHelp spec0 hsig hargs ev).1

end RoundAndOptimize

end TopLevelComposition

end IxCC.AiurBackend.InlineFuseProof

/-- info: 'IxCC.AiurBackend.InlineFuseProof.pruneUnreachable_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.InlineFuseProof.pruneUnreachable_backward

/-- info: 'IxCC.AiurBackend.InlineFuseProof.evalExpr_foldConstU32OfField_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.InlineFuseProof.evalExpr_foldConstU32OfField_backward

/-- info: 'IxCC.AiurBackend.InlineFuseProof.evalExpr_flattenLets_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.InlineFuseProof.evalExpr_flattenLets_backward

/-- info: 'IxCC.AiurBackend.InlineFuseProof.evalExpr_peephole_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.InlineFuseProof.evalExpr_peephole_backward

/-- info: 'IxCC.AiurBackend.InlineFuseProof.evalExpr_inlineCallsM_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.InlineFuseProof.evalExpr_inlineCallsM_backward

/-- info: 'IxCC.AiurBackend.InlineFuseProof.evalExpr_simpExpr_empty_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.InlineFuseProof.evalExpr_simpExpr_empty_backward

/-- info: 'IxCC.AiurBackend.InlineFuseProof.hoistMatchTailCallsFns_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.InlineFuseProof.hoistMatchTailCallsFns_backward

/-- info: 'IxCC.AiurBackend.InlineFuseProof.inlineAndFoldOnce_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.InlineFuseProof.inlineAndFoldOnce_backward

/-- info: 'IxCC.AiurBackend.InlineFuseProof.optimizeFns_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.InlineFuseProof.optimizeFns_backward

/-- info: 'IxCC.AiurBackend.InlineFuseProof.inlineFuse_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.InlineFuseProof.inlineFuse_backward

/-- info: 'IxCC.AiurBackend.InlineFuseProof.inlineFuse_entry_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.InlineFuseProof.inlineFuse_entry_backward

/-- info: 'IxCC.AiurBackend.InlineFuseProof.worldProvidesFnTyped_of_findFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.InlineFuseProof.worldProvidesFnTyped_of_findFunction
