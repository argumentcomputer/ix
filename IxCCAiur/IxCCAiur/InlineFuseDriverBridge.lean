import IxCCAiur.InlineFuseDriverPass1234
import IxCCAiur.InlineFuseDriverPass56
import Batteries.Tactic.OpenPrivate

set_option linter.unusedTactic false
set_option autoImplicit false

namespace IxCC.AiurBackend.InlineFuseDriverBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN
   evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv evalExprN_call_inv)
open IxCC.AiurBackend.World
open IxCC.AiurBackend.InlineFuse
open IxCC.AiurBackend.InlineFuseProof

open private unpack_checkInlineFuseDriver find?_eq_of_nodup' from IxCCAiur.InlineFuseDriverCore
open private evalExprN_foldConstU32OfField_backward evalExprN_flattenLets_backward
  evalExprN_peephole_backward from IxCCAiur.InlineFuseDriverPass1234
open private evalExprN_inlineCallsM_backward evalExprN_simpExpr_empty_backward
  inlineMapValid_closed' from IxCCAiur.InlineFuseDriverPass56

section BoundedInlineFuse

variable {F : Type} [Field F] [DecidableEq F]

section ExtraSigsBridge

variable {extra : ExtraSigs}

/-! ### Part 5H: Depth-Bounded Top-Level `InlineFuse` Composition & Driver Bridges -/

/-- Exact call-depth bound for backward simulation through `pruneUnreachable`, the 5-stage
`postInlineBody` pipeline (`d ↦ d + u32D + 1`), and all 3 rounds of `inlineAndFoldOnce`
(`d ↦ 2 * d + u32D + 2` each): `inlineFuseDepthBound u32D d = 8 * d + 15 * u32D + 22`. -/
def inlineFuseDepthBound (u32D d : Nat) : Nat :=
  8 * d + 15 * u32D + 22

private theorem fixedHelpers_mem_of_rel' {fns fns' : List Fn}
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

private theorem inlineMapValid_filter' {world : World F} {sigs : FnSigs}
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

private theorem filterMap_name_nodup {xs : List Fn} (g : Fn → Option (String × Fn))
    (hg : ∀ f k v, g f = some (k, v) → k = f.name)
    (hnd : (xs.map (·.name)).Nodup) :
    ((xs.filterMap g).map Prod.fst).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons f tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    cases hgf : g f with
    | none => exact ih hnd.2
    | some kv =>
      rcases kv with ⟨k, v⟩
      have hk := hg f k v hgf
      subst hk
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hnd.2⟩
      obtain ⟨q, hq, hq1⟩ := List.mem_map.mp hmem
      obtain ⟨f', hf', hgf'⟩ := List.mem_filterMap.mp hq
      rcases q with ⟨qk, qv⟩
      dsimp only at hq1
      have hqk := hg f' qk qv hgf'
      have hnm : f'.name = f.name := hqk.symm.trans hq1
      exact hnd.1 (hnm ▸ List.mem_map.mpr ⟨f', hf', rfl⟩)

private theorem buildInlineMap_nodup' {fns : List Fn} {profileRows : Std.HashMap String Nat}
    (hnd : (fns.map (·.name)).Nodup) :
    ((buildInlineMap fns (profileRows := profileRows)).map Prod.fst).Nodup := by
  unfold buildInlineMap
  exact filterMap_name_nodup _ (fun f k v h => by
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    · cases h) hnd

private def inlineFoldStep' (imap : List (String × Fn)) (st : List Fn × Nat) (f : Fn) : List Fn × Nat :=
  let imapHere := imap.filter fun p => p.1 != f.name
  let (inlined, c') := (inlineCallsM imapHere f.body).run st.2
  let folded := simpExpr 32 [] [] [] inlined
  (st.1 ++ [{ f with body := folded }], c')

private theorem foldl_inlineFoldStep_simN {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {imap : List (String × Fn)} {c0 u32D : Nat}
    (hok : ProgInlineFuseOk enums fns c0 extra)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D)
    (hvalid : InlineMapValid world (fnSigsOfExt enums extra fns) enums imap)
    (hndImap : (imap.map Prod.fst).Nodup) :
    ∀ (gs acc : List Fn) (c : Nat),
      c0 ≤ c →
      (∀ f ∈ gs, f ∈ fns) →
      let (res, _) := gs.foldl (inlineFoldStep' imap) (acc, c)
      ∃ gs', res = acc ++ gs' ∧
        List.Forall₂ (fun f f' =>
          f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result ∧
          (∀ D args h r h', u32D + 1 ≤ D →
            List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args →
            EvalExprN world D [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
            EvalExprN world (D + 1) [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h')) gs gs'
  | [], acc, c, _, _ => ⟨[], by simp, .nil⟩
  | g :: rest, acc, c, hc0, hgs => by
    have hg : g ∈ fns := hgs g List.mem_cons_self
    let imapHere := imap.filter fun p => p.1 != g.name
    have hvHere : InlineMapValid world (fnSigsOfExt enums extra fns) enums imapHere :=
      inlineMapValid_filter' _ hvalid hndImap
    have hclHere := inlineMapValid_closed' hvHere
    have hnpG : ExprNoPrefixGe c g.body := (hok.noPrefix g hg).2.mono hc0
    have hinlVars := inlineCallsM_vars hclHere g.body c
    let inlined := ((inlineCallsM imapHere g.body).run c).1
    let c1 := ((inlineCallsM imapHere g.body).run c).2
    let folded := simpExpr 32 [] [] [] inlined
    let g' : Fn := { g with body := folded }
    have htyInl : HasTy (fnSigsOfExt enums extra fns) enums g.params inlined g.result :=
      hasTy_inlineCallsM hvHere c hnpG (hok.wellTyped g hg)
    have hsimG : ∀ D args h r h', u32D + 1 ≤ D →
        List.Forall₂ (ValOk enums h h.length) (g.params.map Prod.snd) args →
        EvalExprN world D [] ((g.params.map Prod.fst).zip args) (qualifyExprF F folded) h r h' →
        EvalExprN world (D + 1) [] ((g.params.map Prod.fst).zip args) (qualifyExprF F g.body) h r h' := by
      intro D args h r h' hD hargs ev
      have evInl := evalExprN_simpExpr_empty_backward hok.nodup hHas hProv hLib spec
        (by omega) hok.wellTyped hok.u32Sigs 32 htyInl (envOk_zip hargs) ev
      exact evalExprN_inlineCallsM_backward hvHere c hnpG (hok.wellTyped g hg) evInl
    have hstep : inlineFoldStep' imap (acc, c) g = (acc ++ [g'], c1) := rfl
    simp only [List.foldl_cons, hstep]
    have ih := foldl_inlineFoldStep_simN hok hHas hProv hLib spec hvalid hndImap
      rest (acc ++ [g']) c1 (Nat.le_trans hc0 hinlVars.1) (fun f hf => hgs f (List.mem_cons_of_mem _ hf))
    dsimp only at ih ⊢
    obtain ⟨rest', hresEq, hrelRest⟩ := ih
    refine ⟨g' :: rest', by rw [hresEq, List.append_assoc]; rfl, ?_⟩
    exact .cons ⟨rfl, rfl, rfl, hsimG⟩ hrelRest

private theorem inlineAndFoldOnce_backward_N {wOpt wOrig : World F}
    {enums : List Aiur.Generic.EnumDecl} {fns : List Fn} {c u32D d : Nat}
    {profileRows : Std.HashMap String Nat}
    (hok : ProgInlineFuseOk enums fns c extra)
    (haux : SameAuxWorld wOpt wOrig)
    (hOptHas : WorldHasFns wOpt (inlineAndFoldOnce fns c profileRows).1)
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wOpt.prepare m a = wOrig.prepare m a)
    (hLibN : LibSelfContainedN wOrig) (spec : U32WorldSpecBounded wOrig u32D)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOfExt enums extra fns qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (ev : EvalFnN wOpt d qnm args h r h') :
    EvalFnN wOrig (2 * d + u32D + 2) qnm args h r h' ∧ ValOk enums h' h'.length rty r := by
  have hLib := hLibN.toLibSelfContained
  have hprops := inlineAndFoldOnce_props (profileRows := profileRows) hok hOrigHas hOrigProv hLib spec.toU32WorldSpec
  dsimp only at hprops
  obtain ⟨_, hrel, hsigsEq, hok', _⟩ := hprops
  have hBodySim : ∀ f f', f ∈ fns → f' ∈ (inlineAndFoldOnce fns c profileRows).1 →
      f'.name = f.name → f'.params = f.params → f'.result = f.result →
      ∀ D args h r h', u32D + 1 ≤ D →
        List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args →
        EvalExprN wOrig D [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
        EvalExprN wOrig (D + 1) [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h' := by
    by_cases hemp : (buildInlineMap fns (profileRows := profileRows)).isEmpty = true
    · have heq : (inlineAndFoldOnce fns c profileRows).1 =
          fns.map fun f => { f with body := simpExpr 16 [] [] [] f.body } := by
        unfold inlineAndFoldOnce; simp only [hemp, ↓reduceIte]
      rw [heq]
      intro f f' hf hf' hnm _ _ D args1 h1 r1 h2 hD hargs1 evF
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
      have hfg : g = f := by
        have h1' := find?_eq_of_nodup' hok.nodup hf
        have h2' := find?_eq_of_nodup' hok.nodup hg
        rw [hnm] at h2'; rw [h1', Option.some.injEq] at h2'; exact h2'.symm
      subst hfg
      exact (evalExprN_simpExpr_empty_backward hok.nodup hOrigHas hOrigProv hLib spec
        (by omega) hok.wellTyped hok.u32Sigs 16 (hok.wellTyped g hg) (envOk_zip hargs1) evF).mono
        (Nat.le_succ D)
    · have heq : inlineAndFoldOnce fns c profileRows =
          fns.foldl (inlineFoldStep' (buildInlineMap fns (profileRows := profileRows))) ([], c) := by
        unfold inlineAndFoldOnce; simp only [hemp]; rfl
      rw [heq]
      have hvalid := buildInlineMap_valid (profileRows := profileRows) hok hOrigProv
      have hndImap := buildInlineMap_nodup' (profileRows := profileRows) hok.nodup
      have hfold := foldl_inlineFoldStep_simN hok hOrigHas hOrigProv hLib spec hvalid hndImap
        fns [] c (Nat.le_refl c) (fun _ h => h)
      dsimp only at hfold
      obtain ⟨fns', hresEq, hrelSim⟩ := hfold
      simp only [List.nil_append] at hresEq
      rw [hresEq]
      intro f f' hf hf' hnm _ _ D args1 h1 r1 h2 hD hargs1 evF
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf'
      have hi' : i < fns.length := hrelSim.length_eq ▸ hi
      have h1' := (List.forall₂_iff_get.mp hrelSim).2 i hi' hi
      simp only [List.get_eq_getElem] at h1'
      have hfg : fns[i] = f := by
        have ha := find?_eq_of_nodup' hok.nodup hf
        have hb := find?_eq_of_nodup' hok.nodup (List.getElem_mem hi')
        rw [← h1'.1, hnm] at hb; rw [ha, Option.some.injEq] at hb; exact hb.symm
      have hsim := h1'.2.2.2
      rw [hfg] at hsim
      exact hsim D args1 h1 r1 h2 hD hargs1 evF
  have hres := world_transformBodies_typed_backward_N (u32D + 1) 1 haux hok.nodup
    (hrel.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    hOptHas hOrigProv hNonProg hLibN spec.toU32WorldSpec
    (hsigsEq ▸ hok'.wellTyped) hBodySim hsig hargs ev
  have hdEq : (1 + 1) * d + (u32D + 1) + 1 = 2 * d + u32D + 2 := by omega
  rw [hdEq] at hres
  exact hres

private def postInlineBody' (body : Lower.Expr) : Lower.Expr :=
  let flat := flattenLets 4096 (simpExpr 32 [] [] [] body)
  foldConstU32OfField (Peephole.rewriteExpr (simpExpr 32 [] [] [] flat))

private def hoistStep' (st : List Fn × Nat) (f : Fn) : List Fn × Nat :=
  let (body', c') := (hoistMatchTailCallM f.body).run st.2
  (st.1 ++ [{ f with body := body' }], c')

private theorem foldl_hoistStep_simN {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {c0 : Nat}
    (hok : ProgInlineFuseOk enums fns c0 extra) :
    ∀ (gs acc : List Fn) (c : Nat),
      c0 ≤ c →
      (∀ f ∈ gs, f ∈ fns) →
      let (res, _) := gs.foldl hoistStep' (acc, c)
      ∃ gs', res = acc ++ gs' ∧
        List.Forall₂ (fun f f' =>
          f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result ∧
          (∀ D args h r h', 0 ≤ D →
            List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args →
            EvalExprN world D [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
            EvalExprN world (D + 0) [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h')) gs gs'
  | [], acc, _, _, _ => ⟨[], by simp, .nil⟩
  | g :: rest, acc, c, hc0, hgs => by
    have hg : g ∈ fns := hgs g List.mem_cons_self
    have hnpG : ExprNoPrefixGe c g.body := (hok.noPrefix g hg).2.mono hc0
    have hvG := hoistMatchTailCallM_vars g.body c
    let body' := ((hoistMatchTailCallM g.body).run c).1
    let c1 := ((hoistMatchTailCallM g.body).run c).2
    let g' : Fn := { g with body := body' }
    have hsimG : ∀ D args h r h', 0 ≤ D →
        List.Forall₂ (ValOk enums h h.length) (g.params.map Prod.snd) args →
        EvalExprN world D [] ((g.params.map Prod.fst).zip args) (qualifyExprF F body') h r h' →
        EvalExprN world (D + 0) [] ((g.params.map Prod.fst).zip args) (qualifyExprF F g.body) h r h' := by
      intro D args h r h' _ _ ev
      exact evalExprN_hoistMatchTailCallM_backward c (hok.wellTyped g hg).isClean hnpG ev
    have hstep : hoistStep' (acc, c) g = (acc ++ [g'], c1) := rfl
    simp only [List.foldl_cons, hstep]
    have ih := foldl_hoistStep_simN (world := world) hok rest (acc ++ [g']) c1
      (Nat.le_trans hc0 hvG.1) (fun f hf => hgs f (List.mem_cons_of_mem _ hf))
    dsimp only at ih ⊢
    obtain ⟨rest', hresEq, hrelRest⟩ := ih
    refine ⟨g' :: rest', by rw [hresEq, List.append_assoc]; rfl, ?_⟩
    exact .cons ⟨rfl, rfl, rfl, hsimG⟩ hrelRest

private theorem hoistMatchTailCallsFns_backward_N {wOpt wOrig : World F}
    {enums : List Aiur.Generic.EnumDecl} {fns : List Fn} {c d : Nat}
    (hok : ProgInlineFuseOk enums fns c extra)
    (haux : SameAuxWorld wOpt wOrig)
    (hOptHas : WorldHasFns wOpt (hoistMatchTailCallsFns fns c).1)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wOpt.prepare m a = wOrig.prepare m a)
    (hLibN : LibSelfContainedN wOrig) (spec : U32WorldSpec wOrig)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOfExt enums extra fns qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (ev : EvalFnN wOpt d qnm args h r h') :
    EvalFnN wOrig d qnm args h r h' ∧ ValOk enums h' h'.length rty r := by
  have hprops := hoistMatchTailCallsFns_props (world := wOrig) hok
  dsimp only at hprops
  obtain ⟨_, hrel, hsigsEq, hok', _⟩ := hprops
  have hBodySim : ∀ f f', f ∈ fns → f' ∈ (hoistMatchTailCallsFns fns c).1 →
      f'.name = f.name → f'.params = f.params → f'.result = f.result →
      ∀ D args h r h', 0 ≤ D →
        List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args →
        EvalExprN wOrig D [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
        EvalExprN wOrig (D + 0) [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h' := by
    have heq : hoistMatchTailCallsFns fns c = fns.foldl hoistStep' ([], c) := rfl
    rw [heq]
    have hfold := foldl_hoistStep_simN (world := wOrig) hok fns [] c (Nat.le_refl c) (fun _ h => h)
    dsimp only at hfold
    obtain ⟨fns', hresEq, hrelSim⟩ := hfold
    simp only [List.nil_append] at hresEq
    rw [hresEq]
    intro f f' hf hf' hnm _ _ D args1 h1 r1 h2 hD hargs1 evF
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf'
    have hi' : i < fns.length := hrelSim.length_eq ▸ hi
    have h1' := (List.forall₂_iff_get.mp hrelSim).2 i hi' hi
    simp only [List.get_eq_getElem] at h1'
    have hfg : fns[i] = f := by
      have ha := find?_eq_of_nodup' hok.nodup hf
      have hb := find?_eq_of_nodup' hok.nodup (List.getElem_mem hi')
      rw [← h1'.1, hnm] at hb; rw [ha, Option.some.injEq] at hb; exact hb.symm
    have hsim := h1'.2.2.2
    rw [hfg] at hsim
    exact hsim D args1 h1 r1 h2 hD hargs1 evF
  have hres := world_transformBodies_typed_backward_N 0 0 haux hok.nodup
    (hrel.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    hOptHas hOrigProv hNonProg hLibN spec
    (hsigsEq ▸ hok'.wellTyped) hBodySim hsig hargs ev
  have hdEq : (0 + 1) * d + 0 + 0 = d := by omega
  rw [hdEq] at hres
  exact hres

/-- **Depth-Bounded `optimizeFns` Backward Simulation:**
composes `postInlineBody` (`d ↦ d + u32D + 1`), all 3 rounds of `inlineAndFoldOnce`
(`d ↦ 2 * d + u32D + 2`), and depth-preserving `hoistMatchTailCallsFns` (`d ↦ d`)
with exact depth bound `inlineFuseDepthBound u32D d = 8 * d + 15 * u32D + 22`. -/
theorem optimizeFns_backward_N {wOpt wOrig : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D d : Nat} {profileRows : Std.HashMap String Nat}
    (hok0 : ProgInlineFuseOk enums fns 0 extra)
    (haux : SameAuxWorld wOpt wOrig)
    (hOptHas : WorldHasFns wOpt (optimizeFns fns profileRows))
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wOpt.prepare m a = wOrig.prepare m a)
    (hLibN : LibSelfContainedN wOrig) (hHelpN : HelpersSelfContainedN wOrig fns)
    (spec0 : U32WorldSpecBounded wOrig u32D)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOfExt enums extra fns qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (ev : EvalFnN wOpt d qnm args h r h') :
    EvalFnN wOrig (inlineFuseDepthBound u32D d) qnm args h r h' ∧
      ValOk enums h' h'.length rty r := by
  let p0 := hoistMatchTailCallsFns fns 0
  let p1 := inlineAndFoldOnce p0.1 p0.2 profileRows
  let p1h := hoistMatchTailCallsFns p1.1 p1.2
  let p2 := inlineAndFoldOnce p1h.1 p1h.2 profileRows
  let p2h := hoistMatchTailCallsFns p2.1 p2.2
  let p3 := inlineAndFoldOnce p2h.1 p2h.2 profileRows
  have hoptEq : optimizeFns fns profileRows = p3.1.map (fun f => { f with body := postInlineBody' f.body }) := rfl
  rw [hoptEq] at hOptHas
  -- Round 0 (un-CPS tail-call hoisting) properties in wOrig
  have hp0 := hoistMatchTailCallsFns_props (world := wOrig) hok0
  dsimp only at hp0
  obtain ⟨_, hrel0, hsigs0, hok0', _⟩ := hp0
  have hfix0 : ∀ f ∈ fns, IsFixedHelper f → f ∈ p0.1 := fixedHelpers_mem_of_rel' hrel0
  -- Intermediate world w0
  let w0 := overlayPreserving wOrig fns p0.1
  have hHas0 : WorldHasFns w0 p0.1 := overlayPreserving_hasFns hok0'.nodup hOrigHas
  have hProv0 : WorldProvidesFns w0 p0.1 := overlayPreserving_providesFns hok0'.nodup hOrigProv
  have hLibN0 : LibSelfContainedN w0 := overlayPreserving_libSelfContainedN hLibN
  have spec0' : U32WorldSpecBounded w0 u32D := overlayPreserving_u32SpecBounded hok0'.nodup spec0 hLibN hHelpN hfix0
  -- Round 1 properties in w0
  have hp1 := inlineAndFoldOnce_props (profileRows := profileRows) hok0' hHas0 hProv0 hLibN0.toLibSelfContained spec0'.toU32WorldSpec
  dsimp only at hp1
  obtain ⟨_, hrel1, hsigs1, hok1, _⟩ := hp1
  have hfix1 : ∀ f ∈ fns, IsFixedHelper f → f ∈ p1.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel' hrel1 f (hfix0 f hf hfix) hfix
  -- Intermediate world w1
  let w1 := overlayPreserving wOrig fns p1.1
  have hHas1 : WorldHasFns w1 p1.1 := overlayPreserving_hasFns hok1.nodup hOrigHas
  have hProv1 : WorldProvidesFns w1 p1.1 := overlayPreserving_providesFns hok1.nodup hOrigProv
  have hLibN1 : LibSelfContainedN w1 := overlayPreserving_libSelfContainedN hLibN
  have spec1 : U32WorldSpecBounded w1 u32D := overlayPreserving_u32SpecBounded hok1.nodup spec0 hLibN hHelpN hfix1
  -- Round 1h (un-CPS hoisting) properties in w1
  have hp1h := hoistMatchTailCallsFns_props (world := w1) hok1
  dsimp only at hp1h
  obtain ⟨_, hrel1h, hsigs1h, hok1h, _⟩ := hp1h
  have hfix1h : ∀ f ∈ fns, IsFixedHelper f → f ∈ p1h.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel' hrel1h f (hfix1 f hf hfix) hfix
  -- Intermediate world w1h
  let w1h := overlayPreserving wOrig fns p1h.1
  have hHas1h : WorldHasFns w1h p1h.1 := overlayPreserving_hasFns hok1h.nodup hOrigHas
  have hProv1h : WorldProvidesFns w1h p1h.1 := overlayPreserving_providesFns hok1h.nodup hOrigProv
  have hLibN1h : LibSelfContainedN w1h := overlayPreserving_libSelfContainedN hLibN
  have spec1h : U32WorldSpecBounded w1h u32D := overlayPreserving_u32SpecBounded hok1h.nodup spec0 hLibN hHelpN hfix1h
  -- Round 2 properties in w1h
  have hp2 := inlineAndFoldOnce_props (profileRows := profileRows) hok1h hHas1h hProv1h hLibN1h.toLibSelfContained spec1h.toU32WorldSpec
  dsimp only at hp2
  obtain ⟨_, hrel2, hsigs2, hok2, _⟩ := hp2
  have hfix2 : ∀ f ∈ fns, IsFixedHelper f → f ∈ p2.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel' hrel2 f (hfix1h f hf hfix) hfix
  -- Intermediate world w2
  let w2 := overlayPreserving wOrig fns p2.1
  have hHas2 : WorldHasFns w2 p2.1 := overlayPreserving_hasFns hok2.nodup hOrigHas
  have hProv2 : WorldProvidesFns w2 p2.1 := overlayPreserving_providesFns hok2.nodup hOrigProv
  have hLibN2 : LibSelfContainedN w2 := overlayPreserving_libSelfContainedN hLibN
  have spec2 : U32WorldSpecBounded w2 u32D := overlayPreserving_u32SpecBounded hok2.nodup spec0 hLibN hHelpN hfix2
  -- Round 2h (un-CPS hoisting) properties in w2
  have hp2h := hoistMatchTailCallsFns_props (world := w2) hok2
  dsimp only at hp2h
  obtain ⟨_, hrel2h, hsigs2h, hok2h, _⟩ := hp2h
  have hfix2h : ∀ f ∈ fns, IsFixedHelper f → f ∈ p2h.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel' hrel2h f (hfix2 f hf hfix) hfix
  -- Intermediate world w2h
  let w2h := overlayPreserving wOrig fns p2h.1
  have hHas2h : WorldHasFns w2h p2h.1 := overlayPreserving_hasFns hok2h.nodup hOrigHas
  have hProv2h : WorldProvidesFns w2h p2h.1 := overlayPreserving_providesFns hok2h.nodup hOrigProv
  have hLibN2h : LibSelfContainedN w2h := overlayPreserving_libSelfContainedN hLibN
  have spec2h : U32WorldSpecBounded w2h u32D := overlayPreserving_u32SpecBounded hok2h.nodup spec0 hLibN hHelpN hfix2h
  -- Round 3 properties in w2h
  have hp3 := inlineAndFoldOnce_props (profileRows := profileRows) hok2h hHas2h hProv2h hLibN2h.toLibSelfContained spec2h.toU32WorldSpec
  dsimp only at hp3
  obtain ⟨_, hrel3, hsigs3, hok3, _⟩ := hp3
  have hfix3 : ∀ f ∈ fns, IsFixedHelper f → f ∈ p3.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel' hrel3 f (hfix2h f hf hfix) hfix
  -- Intermediate world w3
  let w3 := overlayPreserving wOrig fns p3.1
  have hHas3 : WorldHasFns w3 p3.1 := overlayPreserving_hasFns hok3.nodup hOrigHas
  have hProv3 : WorldProvidesFns w3 p3.1 := overlayPreserving_providesFns hok3.nodup hOrigProv
  have hLibN3 : LibSelfContainedN w3 := overlayPreserving_libSelfContainedN hLibN
  have hLib3 : LibSelfContained w3 := hLibN3.toLibSelfContained
  have spec3 : U32WorldSpecBounded w3 u32D := overlayPreserving_u32SpecBounded hok3.nodup spec0 hLibN hHelpN hfix3
  -- Step 1 (post-inlining 5-stage map): wOpt → w3 (depth d ↦ d + u32D + 1)
  have hsig0 : fnSigsOfExt enums extra p0.1 qnm = some (ptys, rty) := by rw [hsigs0]; exact hsig
  have hsig1 : fnSigsOfExt enums extra p1.1 qnm = some (ptys, rty) := by rw [hsigs1]; exact hsig0
  have hsig1h : fnSigsOfExt enums extra p1h.1 qnm = some (ptys, rty) := by rw [hsigs1h]; exact hsig1
  have hsig2 : fnSigsOfExt enums extra p2.1 qnm = some (ptys, rty) := by rw [hsigs2]; exact hsig1h
  have hsig2h : fnSigsOfExt enums extra p2h.1 qnm = some (ptys, rty) := by rw [hsigs2h]; exact hsig2
  have hsig3 : fnSigsOfExt enums extra p3.1 qnm = some (ptys, rty) := by rw [hsigs3]; exact hsig2h
  have hWTopt : ProgWellTyped (fnSigsOfExt enums extra p3.1) enums (p3.1.map fun f => { f with body := postInlineBody' f.body }) := by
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
  have hBodySim3 : ∀ f f', f ∈ p3.1 → f' ∈ (p3.1.map fun g => { g with body := postInlineBody' g.body }) →
      f'.name = f.name → f'.params = f.params → f'.result = f.result →
      ∀ D args1 h1 r1 h2, u32D + 1 ≤ D →
        List.Forall₂ (ValOk enums h1 h1.length) (f.params.map Prod.snd) args1 →
        EvalExprN w3 D [] ((f.params.map Prod.fst).zip args1) (qualifyExprF F f'.body) h1 r1 h2 →
        EvalExprN w3 (D + 0) [] ((f.params.map Prod.fst).zip args1) (qualifyExprF F f.body) h1 r1 h2 := by
    intro f f' hf hf' hnm _ _ D args1 h1 r1 h2 hD hargs1 evF
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
    have hfg : g = f := by
      have h1' := find?_eq_of_nodup' hok3.nodup hf
      have h2' := find?_eq_of_nodup' hok3.nodup hg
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
    have hu32D : u32D < D := by omega
    have evRw := evalExprN_foldConstU32OfField_backward spec3 hu32D evF
    have ev3 := evalExprN_peephole_backward hok3.nodup hHas3 hProv3 hLib3 spec3 hu32D
      hok3.wellTyped hok3.u32Sigs hlb3 hns3 ht3 henv1 evRw
    have ev2 := evalExprN_simpExpr_empty_backward hok3.nodup hHas3 hProv3 hLib3 spec3 hu32D
      hok3.wellTyped hok3.u32Sigs 32 ht2 henv1 ev3
    have ev1 := evalExprN_flattenLets_backward 4096 ht1.isClean ev2
    exact evalExprN_simpExpr_empty_backward hok3.nodup hHas3 hProv3 hLib3 spec3 hu32D
      hok3.wellTyped hok3.u32Sigs 32 ht0 henv1 ev1
  have hrelOpt : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result)
      p3.1 (p3.1.map fun f => { f with body := postInlineBody' f.body }) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl, rfl⟩)
  have ⟨evW3, _⟩ := world_transformBodies_typed_backward_N (u32D + 1) 0
    (haux.trans (sameAuxWorld_overlayPreserving wOrig fns p3.1).symm)
    hok3.nodup hrelOpt hOptHas hProv3
    (fun m a hm => (hNonProg m a hm).trans (overlayPreserving_prepare_nonProg wOrig fns p3.1 hm a).symm)
    hLibN3 spec3.toU32WorldSpec hWTopt hBodySim3 hsig3 hargs ev
  -- Step 2 (Round 3): w3 → w2h → w2
  have ⟨evW2h, _⟩ := inlineAndFoldOnce_backward_N hok2h
    ((sameAuxWorld_overlayPreserving wOrig fns p3.1).trans (sameAuxWorld_overlayPreserving wOrig fns p2h.1).symm)
    hHas3 hHas2h hProv2h
    (fun m a hm => (overlayPreserving_prepare_nonProg wOrig fns p3.1 hm a).trans
      (overlayPreserving_prepare_nonProg wOrig fns p2h.1 hm a).symm)
    hLibN2h spec2h hsig2h hargs evW3
  have ⟨evW2, _⟩ := hoistMatchTailCallsFns_backward_N hok2
    ((sameAuxWorld_overlayPreserving wOrig fns p2h.1).trans (sameAuxWorld_overlayPreserving wOrig fns p2.1).symm)
    hHas2h hProv2
    (fun m a hm => (overlayPreserving_prepare_nonProg wOrig fns p2h.1 hm a).trans
      (overlayPreserving_prepare_nonProg wOrig fns p2.1 hm a).symm)
    hLibN2 spec2.toU32WorldSpec hsig2 hargs evW2h
  -- Step 3 (Round 2): w2 → w1h → w1
  have ⟨evW1h, _⟩ := inlineAndFoldOnce_backward_N hok1h
    ((sameAuxWorld_overlayPreserving wOrig fns p2.1).trans (sameAuxWorld_overlayPreserving wOrig fns p1h.1).symm)
    hHas2 hHas1h hProv1h
    (fun m a hm => (overlayPreserving_prepare_nonProg wOrig fns p2.1 hm a).trans
      (overlayPreserving_prepare_nonProg wOrig fns p1h.1 hm a).symm)
    hLibN1h spec1h hsig1h hargs evW2
  have ⟨evW1, _⟩ := hoistMatchTailCallsFns_backward_N hok1
    ((sameAuxWorld_overlayPreserving wOrig fns p1h.1).trans (sameAuxWorld_overlayPreserving wOrig fns p1.1).symm)
    hHas1h hProv1
    (fun m a hm => (overlayPreserving_prepare_nonProg wOrig fns p1h.1 hm a).trans
      (overlayPreserving_prepare_nonProg wOrig fns p1.1 hm a).symm)
    hLibN1 spec1.toU32WorldSpec hsig1 hargs evW1h
  -- Step 4 (Round 1): w1 → w0
  have ⟨evW0, _⟩ := inlineAndFoldOnce_backward_N hok0'
    ((sameAuxWorld_overlayPreserving wOrig fns p1.1).trans (sameAuxWorld_overlayPreserving wOrig fns p0.1).symm)
    hHas1 hHas0 hProv0
    (fun m a hm => (overlayPreserving_prepare_nonProg wOrig fns p1.1 hm a).trans
      (overlayPreserving_prepare_nonProg wOrig fns p0.1 hm a).symm)
    hLibN0 spec0' hsig0 hargs evW1
  -- Step 5 (Round 0 un-CPS hoisting): w0 → wOrig (exact depth preservation!)
  have hfinal := hoistMatchTailCallsFns_backward_N hok0
    (sameAuxWorld_overlayPreserving wOrig fns p0.1)
    hHas0 hOrigProv
    (fun m a hm => overlayPreserving_prepare_nonProg wOrig fns p0.1 hm a)
    hLibN spec0.toU32WorldSpec hsig hargs evW0
  have hdEq : 2 * (2 * (2 * ((0 + 1) * d + (u32D + 1) + 0) + u32D + 2) + u32D + 2) + u32D + 2 =
      inlineFuseDepthBound u32D d := by
    unfold inlineFuseDepthBound; omega
  rw [hdEq] at hfinal
  exact hfinal

private theorem optimizeFns_nodup' {enums : List Aiur.Generic.EnumDecl}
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
  have hfix0 := fixedHelpers_mem_of_rel' hrel0
  have hp1 := inlineAndFoldOnce_props (profileRows := profileRows) hok0'
    (overlayPreserving_hasFns hok0'.nodup hOrigHas)
    (overlayPreserving_providesFns hok0'.nodup hOrigProv)
    (overlayPreserving_libSelfContained hLib)
    (overlayPreserving_u32Spec hok0'.nodup spec0 hLib hHelp hfix0)
  dsimp only at hp1
  obtain ⟨_, hrel1, _, hok1, _⟩ := hp1
  have hfix1 : ∀ f ∈ fns, IsFixedHelper f → f ∈ p1.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel' hrel1 f (hfix0 f hf hfix) hfix
  have hp1h := hoistMatchTailCallsFns_props (world := wOrig) hok1
  dsimp only at hp1h
  obtain ⟨_, hrel1h, _, hok1h, _⟩ := hp1h
  have hfix1h : ∀ f ∈ fns, IsFixedHelper f → f ∈ p1h.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel' hrel1h f (hfix1 f hf hfix) hfix
  have hp2 := inlineAndFoldOnce_props (profileRows := profileRows) hok1h
    (overlayPreserving_hasFns hok1h.nodup hOrigHas)
    (overlayPreserving_providesFns hok1h.nodup hOrigProv)
    (overlayPreserving_libSelfContained hLib)
    (overlayPreserving_u32Spec hok1h.nodup spec0 hLib hHelp hfix1h)
  dsimp only at hp2
  obtain ⟨_, hrel2, _, hok2, _⟩ := hp2
  have hfix2 : ∀ f ∈ fns, IsFixedHelper f → f ∈ p2.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel' hrel2 f (hfix1h f hf hfix) hfix
  have hp2h := hoistMatchTailCallsFns_props (world := wOrig) hok2
  dsimp only at hp2h
  obtain ⟨_, hrel2h, _, hok2h, _⟩ := hp2h
  have hp3 := inlineAndFoldOnce_props (profileRows := profileRows) hok2h
    (overlayPreserving_hasFns hok2h.nodup hOrigHas)
    (overlayPreserving_providesFns hok2h.nodup hOrigProv)
    (overlayPreserving_libSelfContained hLib)
    (overlayPreserving_u32Spec hok2h.nodup spec0 hLib hHelp
      (fun f hf hfix => fixedHelpers_mem_of_rel' hrel2h f (hfix2 f hf hfix) hfix))
  dsimp only at hp3
  obtain ⟨_, _, _, hok3, _⟩ := hp3
  unfold optimizeFns
  dsimp only
  rw [List.map_map]
  exact hok3.nodup

/-- **Depth-Bounded Full `InlineFuse` Backward Simulation (`H4` / `R1-1`):**
any `EvalFnN wPruned d` in the fused & pruned world lifts to `EvalFnN wOrig (inlineFuseDepthBound u32D d)`
with identical arguments, return value, and heap. -/
theorem inlineFuse_backward_N {wPruned wOrig : World F} {enums : List Aiur.Generic.EnumDecl}
    {roots : List String} {fns : List Fn} {u32D d : Nat} {profileRows : Std.HashMap String Nat}
    (hok0 : ProgInlineFuseOk enums fns 0 extra)
    (haux : SameAuxWorld wPruned wOrig)
    (hPrunedHas : WorldHasFns wPruned (pruneUnreachable roots (optimizeFns fns profileRows)))
    (hOnlyPruned : ∀ f ∈ optimizeFns fns profileRows, f ∉ pruneUnreachable roots (optimizeFns fns profileRows) →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wPruned.prepare m a = wOrig.prepare m a)
    (hLibN : LibSelfContainedN wOrig) (hHelpN : HelpersSelfContainedN wOrig fns)
    (spec0 : U32WorldSpecBounded wOrig u32D)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOfExt enums extra fns qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (ev : EvalFnN wPruned d qnm args h r h') :
    EvalFnN wOrig (inlineFuseDepthBound u32D d) qnm args h r h' ∧
      ValOk enums h' h'.length rty r := by
  have hndOpt := optimizeFns_nodup' (profileRows := profileRows) hok0 hOrigHas hOrigProv
    hLibN.toLibSelfContained hHelpN.toHelpersSelfContained spec0.toU32WorldSpec
  have evOpt : EvalFnN (overlayWorld wPruned (optimizeFns fns profileRows)) d qnm args h r h' :=
    pruneUnreachable_overlay_backward_N hndOpt hPrunedHas hOnlyPruned ev
  exact optimizeFns_backward_N hok0
    ((sameAuxWorld_overlayWorld wPruned (optimizeFns fns profileRows)).trans haux)
    (overlayWorld_hasFns wPruned hndOpt)
    hOrigHas hOrigProv
    (fun m a hm => (overlayWorld_prepare_nonProg wPruned (optimizeFns fns profileRows) hm a).trans (hNonProg m a hm))
    hLibN hHelpN spec0 hsig hargs evOpt

/-- **Depth-Bounded Entrypoint Specialization (`inlineFuse_entry_backward_N`):**
for any `Field`-only entrypoint `f ∈ fns`, lifts `EvalFnN wPruned d` straight to
`EvalFnN wOrig (inlineFuseDepthBound u32D d)`. -/
theorem inlineFuse_entry_backward_N {wPruned wOrig : World F} {enums : List Aiur.Generic.EnumDecl}
    {roots : List String} {fns : List Fn} {u32D d : Nat} {profileRows : Std.HashMap String Nat}
    (hok0 : ProgInlineFuseOk enums fns 0 extra)
    (haux : SameAuxWorld wPruned wOrig)
    (hPrunedHas : WorldHasFns wPruned (pruneUnreachable roots (optimizeFns fns profileRows)))
    (hOnlyPruned : ∀ f ∈ optimizeFns fns profileRows, f ∉ pruneUnreachable roots (optimizeFns fns profileRows) →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wPruned.prepare m a = wOrig.prepare m a)
    (hLibN : LibSelfContainedN wOrig) (hHelpN : HelpersSelfContainedN wOrig fns)
    (spec0 : U32WorldSpecBounded wOrig u32D)
    {f : Fn} (hf : f ∈ fns) (hfo : ∀ p ∈ f.params, isFieldOnlyTy p.2 = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = f.params.length)
    (ev : EvalFnN wPruned d (qualified f.name) args h r h') :
    EvalFnN wOrig (inlineFuseDepthBound u32D d) (qualified f.name) args h r h' := by
  have hsig : fnSigsOfExt enums extra fns (qualified f.name) = some (f.params.map Prod.snd, f.result) := by
    unfold fnSigsOfExt; rw [find?_eq_of_nodup' hok0.nodup hf]
  have hargs : List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args := by
    refine List.forall₂_iff_get.mpr ⟨by simp [hlen], fun i hi1 hi2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact ValOk_of_isFieldOnlyTy args[i] (hfo f.params[i] (List.getElem_mem _))
  exact (inlineFuse_backward_N hok0 haux hPrunedHas hOnlyPruned hOrigHas hOrigProv
    hNonProg hLibN hHelpN spec0 hsig hargs ev).1

end ExtraSigsBridge

/-- **Depth-Bounded Driver Bridge (`inlineFuse_driver_backward_bounded`):**
connects `checkInlineFuseDriver sPruned roots lpOrig = true` to `inlineFuse_backward_N`,
preserving call depth (`d ↦ inlineFuseDepthBound u32D d`). -/
theorem inlineFuse_driver_backward_bounded {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {u32D d : Nat} {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriver sPruned roots lpOrig profileRows = true)
    (spec0 : U32WorldSpecBounded (unfusedWorld sPruned.world lpOrig.program.functions) u32D)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hqnd : qnm.toList.head? ≠ some '$')
    (hsig : fnSigsOf lpOrig.program.functions qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk lpOrig.program.enums h h.length) ptys args)
    (ev : EvalFnN sPruned.world d qnm args h r h') :
    EvalFnN (unfusedWorld sPruned.world lpOrig.program.functions)
      (inlineFuseDepthBound u32D d) qnm args h r h' ∧
      ValOk lpOrig.program.enums h' h'.length rty r := by
  obtain ⟨hchk, _, hpruned, honly, hndCalls, hng, hmaps, hlib, hhelp⟩ :=
    unpack_checkInlineFuseDriver hdrv
  have hok0 := checkInlineFuseSideCond_sound hchk
  have evClean : EvalFnN (stripBogusProgDollar sPruned.world) d qnm args h r h' :=
    evalFnN_to_stripBogusProgDollar hndCalls hng hmaps hqnd ev
  exact inlineFuse_backward_N
    (wPruned := stripBogusProgDollar sPruned.world)
    (wOrig := unfusedWorld sPruned.world lpOrig.program.functions)
    hok0
    ((sameAuxWorld_stripBogusProgDollar sPruned.world).trans
      (sameAuxWorld_unfusedWorld sPruned.world lpOrig.program.functions).symm)
    (stripBogusProgDollar_worldHasFns sPruned.world (worldHasFns_of_checkPrunedFunctions hpruned))
    (onlyPruned_of_checkOnlyPruned honly)
    (overlayWorld_hasFns (stripProgWorld sPruned.world) hok0.nodup)
    (overlayWorld_providesFns (stripProgWorld sPruned.world) hok0.nodup)
    (fun m a hm => stripBogusProgDollar_prepare_nonProg sPruned.world lpOrig.program.functions hm a)
    (libSelfContainedN_unfusedWorld hlib lpOrig.program.functions)
    (helpersSelfContainedN_unfusedWorld hlib hok0.nodup hhelp)
    spec0 hsig hargs evClean

/-- **Depth-Bounded Driver Entrypoint Bridge (`inlineFuse_driver_entry_backward_bounded`):**
for any `Field`-only entrypoint `f ∈ lpOrig.program.functions`, lifts `EvalFnN sPruned.world d`
straight into `EvalFnN (unfusedWorld sPruned.world lpOrig.program.functions) (inlineFuseDepthBound u32D d)`. -/
theorem inlineFuse_driver_entry_backward_bounded {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {u32D d : Nat} {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriver sPruned roots lpOrig profileRows = true)
    (spec0 : U32WorldSpecBounded (unfusedWorld sPruned.world lpOrig.program.functions) u32D)
    {f : Fn} (hf : f ∈ lpOrig.program.functions)
    (hfo : ∀ p ∈ f.params, isFieldOnlyTy p.2 = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = f.params.length)
    (ev : EvalFnN sPruned.world d (qualified f.name) args h r h') :
    EvalFnN (unfusedWorld sPruned.world lpOrig.program.functions)
      (inlineFuseDepthBound u32D d) (qualified f.name) args h r h' := by
  obtain ⟨hchk, _, hpruned, honly, hndCalls, hng, hmaps, hlib, hhelp⟩ :=
    unpack_checkInlineFuseDriver hdrv
  have hok0 := checkInlineFuseSideCond_sound hchk
  have evClean : EvalFnN (stripBogusProgDollar sPruned.world) d (qualified f.name) args h r h' :=
    evalFnN_to_stripBogusProgDollar hndCalls hng hmaps (head?_ne_dollar_of_qualified f.name) ev
  exact inlineFuse_entry_backward_N
    (wPruned := stripBogusProgDollar sPruned.world)
    (wOrig := unfusedWorld sPruned.world lpOrig.program.functions)
    hok0
    ((sameAuxWorld_stripBogusProgDollar sPruned.world).trans
      (sameAuxWorld_unfusedWorld sPruned.world lpOrig.program.functions).symm)
    (stripBogusProgDollar_worldHasFns sPruned.world (worldHasFns_of_checkPrunedFunctions hpruned))
    (onlyPruned_of_checkOnlyPruned honly)
    (overlayWorld_hasFns (stripProgWorld sPruned.world) hok0.nodup)
    (overlayWorld_providesFns (stripProgWorld sPruned.world) hok0.nodup)
    (fun m a hm => stripBogusProgDollar_prepare_nonProg sPruned.world lpOrig.program.functions hm a)
    (libSelfContainedN_unfusedWorld hlib lpOrig.program.functions)
    (helpersSelfContainedN_unfusedWorld hlib hok0.nodup hhelp)
    spec0 hf hfo hlen evClean

private theorem unpack_checkInlineFuseDriverExcept {skip : List String} {sPruned : Generic.Source F}
    {roots : List String} {lpOrig : LoweredProgram} {profileRows : Std.HashMap String Nat}
    (h : checkInlineFuseDriverExcept skip sPruned roots lpOrig profileRows = true) :
    skip.all (fun nm => !isProgQName nm) = true ∧
    checkInlineFuseSideCond lpOrig.program.enums lpOrig.program.functions = true ∧
    checkTypedTier sPruned lpOrig.tier = true ∧
    checkPrunedFunctions sPruned roots lpOrig.program.functions profileRows = true ∧
    checkOnlyPruned sPruned roots lpOrig.program.functions profileRows = true ∧
    checkNoDollarCalls sPruned = true ∧
    checkNoCallsTo skip sPruned = true ∧
    checkProgNonGeneric sPruned = true ∧
    checkNoDollarMaps sPruned = true ∧
    checkLibNoProgCallsExcept skip sPruned = true ∧
    checkHelpersSelfContained lpOrig.program.functions = true := by
  unfold checkInlineFuseDriverExcept at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **Depth-Bounded Driver Bridge with Wrapper Exemption (`A1-7` + `H4`):**
same as `inlineFuse_driver_backward_bounded`, exempting outer non-`"Prog::"` wrappers listed
in `skip` (e.g. `skip := ["IxVM::verify_claim"]`). -/
theorem inlineFuse_driver_backward_except_bounded {skip : List String}
    {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {u32D d : Nat} {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriverExcept skip sPruned roots lpOrig profileRows = true)
    (spec0 : U32WorldSpecBounded (unfusedWorldExcept skip sPruned.world lpOrig.program.functions) u32D)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hqnd : qnm.toList.head? ≠ some '$')
    (hqns : skip.contains qnm = false)
    (hsig : fnSigsOf lpOrig.program.functions qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk lpOrig.program.enums h h.length) ptys args)
    (ev : EvalFnN sPruned.world d qnm args h r h') :
    EvalFnN (unfusedWorldExcept skip sPruned.world lpOrig.program.functions)
      (inlineFuseDepthBound u32D d) qnm args h r h' ∧
      ValOk lpOrig.program.enums h' h'.length rty r := by
  obtain ⟨hskipNP, hchk, _, hpruned, honly, hndCalls, hnoSkip, hng, hmaps, hlib, hhelp⟩ :=
    unpack_checkInlineFuseDriverExcept hdrv
  have hok0 := checkInlineFuseSideCond_sound hchk
  have evClean : EvalFnN (stripBogusProgDollarAndSkip skip sPruned.world) d qnm args h r h' :=
    evalFnN_to_stripBogusProgDollarAndSkip hndCalls hnoSkip hng hmaps hqnd hqns ev
  exact inlineFuse_backward_N
    (wPruned := stripBogusProgDollarAndSkip skip sPruned.world)
    (wOrig := unfusedWorldExcept skip sPruned.world lpOrig.program.functions)
    hok0
    ((sameAuxWorld_stripBogusProgDollarAndSkip skip sPruned.world).trans
      (sameAuxWorld_unfusedWorldExcept skip sPruned.world lpOrig.program.functions).symm)
    (stripBogusProgDollarAndSkip_worldHasFns sPruned.world hskipNP
      (worldHasFns_of_checkPrunedFunctions hpruned))
    (onlyPruned_of_checkOnlyPruned_skip hskipNP honly)
    (overlayWorld_hasFns (stripProgAndSkipWorld skip sPruned.world) hok0.nodup)
    (overlayWorld_providesFns (stripProgAndSkipWorld skip sPruned.world) hok0.nodup)
    (fun m a hm => stripBogusProgDollarAndSkip_prepare_nonProg skip sPruned.world lpOrig.program.functions hm a)
    (libSelfContainedN_unfusedWorldExcept hlib lpOrig.program.functions)
    (helpersSelfContainedN_unfusedWorldExcept hlib hok0.nodup hhelp)
    spec0 hsig hargs evClean

/-- **Depth-Bounded Driver Entrypoint Bridge with Wrapper Exemption (`A1-7` + `H4`):**
for any `Field`-only entrypoint `f ∈ lpOrig.program.functions`, lifts `EvalFnN sPruned.world d`
straight into `EvalFnN (unfusedWorldExcept skip sPruned.world lpOrig.program.functions) (inlineFuseDepthBound u32D d)`. -/
theorem inlineFuse_driver_entry_backward_except_bounded {skip : List String}
    {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {u32D d : Nat} {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriverExcept skip sPruned roots lpOrig profileRows = true)
    (spec0 : U32WorldSpecBounded (unfusedWorldExcept skip sPruned.world lpOrig.program.functions) u32D)
    {f : Fn} (hf : f ∈ lpOrig.program.functions)
    (hfo : ∀ p ∈ f.params, isFieldOnlyTy p.2 = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = f.params.length)
    (ev : EvalFnN sPruned.world d (qualified f.name) args h r h') :
    EvalFnN (unfusedWorldExcept skip sPruned.world lpOrig.program.functions)
      (inlineFuseDepthBound u32D d) (qualified f.name) args h r h' := by
  obtain ⟨hskipNP, hchk, _, hpruned, honly, hndCalls, hnoSkip, hng, hmaps, hlib, hhelp⟩ :=
    unpack_checkInlineFuseDriverExcept hdrv
  have hok0 := checkInlineFuseSideCond_sound hchk
  have hns : skip.contains (qualified f.name) = false := by
    cases hc : skip.contains (qualified f.name) with
    | false => rfl
    | true =>
      have hm := List.contains_iff_mem.mp hc
      have h1 := List.all_eq_true.mp hskipNP (qualified f.name) hm
      rw [isProgQName_qualified] at h1
      cases h1
  have evClean : EvalFnN (stripBogusProgDollarAndSkip skip sPruned.world) d (qualified f.name) args h r h' :=
    evalFnN_to_stripBogusProgDollarAndSkip hndCalls hnoSkip hng hmaps
      (head?_ne_dollar_of_qualified f.name) hns ev
  exact inlineFuse_entry_backward_N
    (wPruned := stripBogusProgDollarAndSkip skip sPruned.world)
    (wOrig := unfusedWorldExcept skip sPruned.world lpOrig.program.functions)
    hok0
    ((sameAuxWorld_stripBogusProgDollarAndSkip skip sPruned.world).trans
      (sameAuxWorld_unfusedWorldExcept skip sPruned.world lpOrig.program.functions).symm)
    (stripBogusProgDollarAndSkip_worldHasFns sPruned.world hskipNP
      (worldHasFns_of_checkPrunedFunctions hpruned))
    (onlyPruned_of_checkOnlyPruned_skip hskipNP honly)
    (overlayWorld_hasFns (stripProgAndSkipWorld skip sPruned.world) hok0.nodup)
    (overlayWorld_providesFns (stripProgAndSkipWorld skip sPruned.world) hok0.nodup)
    (fun m a hm => stripBogusProgDollarAndSkip_prepare_nonProg skip sPruned.world lpOrig.program.functions hm a)
    (libSelfContainedN_unfusedWorldExcept hlib lpOrig.program.functions)
    (helpersSelfContainedN_unfusedWorldExcept hlib hok0.nodup hhelp)
    spec0 hf hfo hlen evClean

end BoundedInlineFuse

/-! ## Axiom Fences -/

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_driver_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_backward

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_driver_entry_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_entry_backward

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_driver_typed_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_typed_backward

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_twoSource_driver_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_twoSource_driver_backward

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_backward_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_backward_N

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_entry_backward_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_entry_backward_N

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_driver_backward_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_backward_bounded

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_driver_entry_backward_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_entry_backward_bounded

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_driver_backward_except_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_backward_except_bounded

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_driver_entry_backward_except_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_entry_backward_except_bounded

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.u32WorldSpecBounded_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms u32WorldSpecBounded_of_check

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.u32WorldSpecBounded_unfusedWorld_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms u32WorldSpecBounded_unfusedWorld_of_check

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.u32WorldSpecBounded_unfusedWorldExcept_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms u32WorldSpecBounded_unfusedWorldExcept_of_check

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.u32WorldSpecBounded_nonvacuous_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms u32WorldSpecBounded_nonvacuous_goldilocks

end IxCC.AiurBackend.InlineFuseDriverBridge
