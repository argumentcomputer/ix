import IxVM_A_Refinement.Ordinary.BridgeRecs
import IxVM_A_Refinement.Decl.UniformTwin
import IxCK.Kernel.Semantics.Inductives.LeanRecEqSound
import IxCK.Kernel.Verify.Inductives.StoredRecsInv

/-! # Model-free twin recursor bridge from `BridgeRecs` to `Decl.Uniform.Inv.installTwin`

Connects the circuit-level recursor bridges in `BridgeRecs` (`ScopedHeaderFacts`,
`ScopedMajorFacts`, `ScopedRecSlotFacts`, `checkStoredRecs_of_scopedRecSlots`,
`tgtStoredRules_fire_ne_inert_of_scopedMajor`) to `DeclRecTwinRunJ rulesJ` and the
model-free invariant preservation step `IxVM.Refinement.Decl.Uniform.Inv.installTwin`:

1. `constantValCheckJ_of_scopedHeader` / `constantValCheckJ_of_scopedRecSlot`:
   discharges `ConstantValCheckJ rulesJ` for each twin recursor header from
   `ScopedHeaderFacts` / `ScopedRecSlotFacts` via `scopedHeader_sort_rulesJ`.
2. `twinPlain_of_scopedMajor` / `twinNested_of_nestedRuleSyn` / `twinNested_of_scopedMajor` /
   `twinRuleJ_of_scopedMajor`:
   discharges the plain and nested rule-shape obligations of `TwinRuleJ rulesJ` from
   `ScopedMajorFacts` (`memberMajor_of_scopedMajor`, `auxMajor_of_scopedMajor`), and
   `checkStoredRecs_wrapRel_of_scopedRecSlots` extracts `WrapRel` type and rule-RHS
   witnesses from `checkStoredRecs_of_scopedRecSlots`.
3. `declRecTwinRunJ_of_clean_parts` / `declRecTwinRunJ_of_scopedRecSlots`:
   assembles `DeclRecTwinRunJ rulesJ` under `Clean c.env` (`w.model? = none` for every twin
   witness, `twinModels ws = []`).
4. `uniformInv_of_twinRun` / `uniformInv_of_scopedTwinRecSlots`:
   invokes `IxVM.Refinement.Decl.Uniform.Inv.installTwin_preserves` to preserve
   `Uniform.Inv`, `claimedEnv env₂ = env₂`, `∀ k, ¬ HasModel env₂ k`, and
   `Nonempty (Model V (claimedEnv env₂))`.
-/

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency IxVM.Refinement.Decl.Uniform
open IxVM.Refinement.Core (KExpr KKey KLevel ScopedCtx)
open IxVM.Refinement.KernelLevels (RepKLevelList)
open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model
open Declared (Member Eliminator)

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-! ## Section 1: Header checks → `ConstantValCheckJ rulesJ` -/

private theorem levelParam_nodup_of_nodup :
    ∀ {l : List LevelParam}, l.Nodup → LevelParam.nodup l = true
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    simp [LevelParam.nodup, hx, levelParam_nodup_of_nodup hxs]

/-- Discharges `ConstantValCheckJ rulesJ` for a twin recursor constant from a call-tracked
`ScopedHeaderFacts` observation via `scopedHeader_sort_rulesJ`. -/
theorem constantValCheckJ_of_scopedHeader {c : ScopedCtx} {Γ : Nat → KExpr}
    {calls : List (Call F)} {rc block recBlock originals family addr count np bnl off k ci : SV}
    {h h' : Heap F} {nl : Nat} {cv : ConstantVal .anon} {tyA : KExpr} {ty : SV}
    (hnl : nl < 4294967296)
    (hlps : cv.levelParams = List.range nl)
    (hfresh : c.env.find? cv.name = none)
    (hunres : reservedBasisNames.contains cv.name = false)
    (hnproj : cv.name.isProjFnShape = false)
    (hlb : cv.type.looseBVarsBounded 0 = true)
    (hnfv : cv.type.hasFvar = false)
    (hann : rulesJ.annot c.env 0 cv.type tyA)
    (hresA : tyA.constsResolve c.env = true)
    (hrc : Core.RCRep c.t c.lim h rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hhdr : ScopedHeaderFacts calls rc block recBlock originals family addr count np bnl off k ci h h')
    (hty : ∀ nl' ty' ni nmin rules owner,
      ci = .construct "KernelTypes::KConstantInfo" "Rec"
        [nl', ty', np, ni, count, nmin, rules, .field 0, .field 0, owner, k] →
      nl' = .field (nl : F) ∧ ty' = ty)
    (hrep : Decl.TmExact c.κ 0 Γ h 0 tyA ty) :
    ConstantValCheckJ rulesJ c.env cv { cv with type := tyA } := by
  obtain ⟨hdefA, stype, u, hinf, hsort⟩ :=
    scopedHeader_sort_rulesJ hnl hrc hef hlf hgood hhdr hty hrep
  have hnd : LevelParam.nodup cv.levelParams = true := by
    rw [hlps]
    exact levelParam_nodup_of_nodup List.nodup_range
  rw [← hlps] at hdefA
  exact ⟨tyA, ⟨Option.isNone_iff_eq_none.mpr hfresh, hunres, hnproj, hnd, hlb, hnfv,
    hann, hdefA, hresA, stype, u, hinf, hsort⟩, rfl⟩

/-- Discharges `ConstantValCheckJ rulesJ` for a twin recursor slot from `ScopedRecSlotFacts`. -/
theorem constantValCheckJ_of_scopedRecSlot {c : ScopedCtx}
    {calls : List (Call F)} {rc block recBlock originals flat own family count np bnl off : SV}
    {j : Nat} {a : ByteAddr} {hStart hEnd : Heap F}
    {nl : Nat} {cv : ConstantVal .anon} {tyA : KExpr}
    (hnl : nl < 4294967296)
    (hlps : cv.levelParams = List.range nl)
    (hfresh : c.env.find? cv.name = none)
    (hunres : reservedBasisNames.contains cv.name = false)
    (hnproj : cv.name.isProjFnShape = false)
    (hlb : cv.type.looseBVarsBounded 0 = true)
    (hnfv : cv.type.hasFvar = false)
    (hann : rulesJ.annot c.env 0 cv.type tyA)
    (hresA : tyA.constsResolve c.env = true)
    (hrc : Core.RCRep c.t c.lim hStart rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hslot : ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
      j a hStart hEnd)
    (hslotRep : ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
      Heap.Extends hStart h →
      ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
      loadValue m₁ x = .ok ci →
      ci = .construct "KernelTypes::KConstantInfo" "Rec"
        [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
      ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
        (.field (j : F)) ci m₁ m₂ →
      nl' = .field (nl : F) ∧ ∃ Γ, Decl.TmExact c.κ 0 Γ m₁ 0 tyA ty) :
    ConstantValCheckJ rulesJ c.env cv { cv with type := tyA } := by
  obtain ⟨ptr, x, h, m₁, m₂, _, _, _, _, _, _, ci, nl', ty, ni, nmin, rules, owner,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    csCi, hExt₀, _, _, evCi, hld, hci, hhdr, _⟩ := hslot
  obtain ⟨rfl, Γ, hrep⟩ := hslotRep ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi
    hExt₀ evCi hld hci hhdr
  have hrcM₁ : Core.RCRep c.t c.lim m₁ rc := hrc.mono (hExt₀.trans evCi.heap_extends)
  have htyShape : ∀ nl'' ty'' ni'' nmin'' rules'' owner'',
      ci = .construct "KernelTypes::KConstantInfo" "Rec"
        [nl'', ty'', np, ni'', count, nmin'', rules'', .field 0, .field 0, owner'', .field (j : F)] →
      nl'' = .field (nl : F) ∧ ty'' = ty := by
    intro nl'' ty'' ni'' nmin'' rules'' owner'' heq
    have hf := (Value.construct.inj (hci.symm.trans heq)).2.2
    simp only [List.cons.injEq] at hf
    exact ⟨hf.1.symm, hf.2.1.symm⟩
  exact constantValCheckJ_of_scopedHeader hnl hlps hfresh hunres hnproj hlb hnfv hann hresA
    hrcM₁ hef hlf hgood hhdr htyShape hrep

/-! ## Section 2: Major checks and `checkStoredRecs` → `TwinRuleJ` shapes and `WrapRel` -/

/-- Plain-rule shape (`Expr.recRulePlain`) for a twin recursor from `ScopedMajorFacts`
on the member branch (`aux = .field 0`). -/
theorem twinPlain_of_scopedMajor {c : ScopedCtx}
    {calls : List (Call F)} {ty expected args levels : SV} {h h' : Heap F}
    {np nmot nmin ni : Nat} {ps : List LevelParam} {tyA : KExpr} {expLvls : List KLevel}
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hperm : ps.Perm (List.range ps.length))
    (hbound : np + nmot + nmin + ni < 549755813888)
    (hrepPos : c.tmk 0 Core.FireAux.Γ₀ 0 h (Core.posOf ps tyA) ty)
    (hrepEx : Decl.TmExact c.κ 0 Core.FireAux.Γ₀ h 0 (Core.posOf ps tyA) ty)
    (hlvls : RepKLevelList h expLvls levels)
    (hmaj : ScopedMajorFacts calls ty (.field (np : F)) (.field (nmot : F)) (.field (nmin : F))
      (.field (ni : F)) expected (.field 0) args levels h h') :
    ∀ (cjLps : List LevelParam),
      cjLps.map Level.param =
        expLvls.map (Level.subst (List.range ps.length) (ps.map Level.param)) →
      Expr.recRulePlain tyA (np + nmot + nmin + ni) (np + nmot + nmin) np cjLps = true := by
  obtain ⟨h1, h2, bs, dom, body, bm, D, hstrip, hfn, hargs⟩ :=
    memberMajor_of_scopedMajor hef hlf hgood hbound hperm hrepPos hrepEx hlvls hmaj
  intro cjLps hcj
  exact recRulePlain_of_major h1 h2 hstrip (by rw [hfn, hcj]) hargs

/-- Pure kernel lemma: `Expr.nestedRuleSyn` yields the exact major-premise `stripPis`,
head constant, and lifted-pins + index-bvars argument spine required by `TwinRuleJ`. -/
theorem twinNested_of_nestedRuleSyn {resolves : Expr .anon → Bool}
    {lps : List LevelParam} {tyA : Expr .anon} {mI rP cnP : Nat}
    {lvls : List Level} {pins : List (Expr .anon)}
    (hs : Expr.nestedRuleSyn resolves lps tyA mI rP cnP = some (lvls, pins)) :
    ∃ pre dom body bm D,
      tyA.stripPis mI = some (pre, .forallE dom body bm) ∧
      dom.getAppFn = .const D lvls ∧
      dom.getAppArgs =
        pins.map (Expr.liftLooseBVars (mI - rP) 0) ++
          (List.range (mI - rP)).map (fun i => Expr.bvar (mI - rP - 1 - i)) := by
  unfold Expr.nestedRuleSyn at hs
  split at hs
  · cases hst : tyA.stripPis mI with
    | none => rw [hst] at hs; exact nomatch hs
    | some pair =>
      rcases pair with ⟨pre, body⟩
      rw [hst] at hs
      cases hbo : body with
      | forallE dom cod bm =>
        rw [hbo] at hs
        dsimp only at hs
        cases hfn : dom.getAppFn with
        | const D ls =>
          rw [hfn] at hs
          dsimp only at hs
          split at hs
          · next hcond =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
            obtain ⟨_, hlift, hdrop, _, _⟩ := hcond
            refine ⟨pre, dom, cod, bm, D, rfl, hfn, ?_⟩
            exact (List.take_append_drop cnP dom.getAppArgs).symm.trans
              (congrArg₂ (· ++ ·) (beq_iff_eq.mp hlift) (beq_iff_eq.mp hdrop))
          · exact nomatch hs
        | _ => rw [hfn] at hs; exact nomatch hs
      | _ => rw [hbo] at hs; exact nomatch hs
  · exact nomatch hs

/-- Nested-rule shape for a twin recursor from `ScopedMajorFacts` via `auxMajor_of_scopedMajor`. -/
theorem twinNested_of_scopedMajor {c : ScopedCtx}
    {calls : List (Call F)} {p : BlockShape .anon} {j cnP : Nat}
    {ty expected aux args levels : SV} {h h' : Heap F}
    {np nmot nmin ni : Nat} {ps : List LevelParam} {tyA : KExpr}
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hbound : np + nmot + nmin + ni < 549755813888)
    (hrP_eq : p.rulePrefixAt j = np + nmot + nmin)
    (hmI_eq : p.majorIdxAt j = np + nmot + nmin + ni)
    (hrepPos : c.tmk 0 Core.FireAux.Γ₀ 0 h (Core.posOf ps tyA) ty)
    (hty_cr : tyA.constsResolve c.env = true)
    (hty_lps : tyA.allLevelParamsDefined ps = true)
    (hmaj : ScopedMajorFacts calls ty (.field (np : F)) (.field (nmot : F)) (.field (nmin : F))
      (.field (ni : F)) expected aux args levels h h')
    (hcnP : ∀ lvls pins,
      Ix.Kernel.Tier.nestedPins tyA (p.majorIdxAt j) (p.rulePrefixAt j) pins.length = some (lvls, pins) →
      pins.length = cnP) :
    ∃ lvls pins pre dom body bm D,
      auxMajorRead p j cnP ps tyA = some (lvls, pins) ∧
      (∀ q ∈ pins, q.constsResolve c.env = true) ∧
      tyA.stripPis (p.majorIdxAt j) = some (pre, .forallE dom body bm) ∧
      dom.getAppFn = .const D lvls ∧
      dom.getAppArgs =
        pins.map (Expr.liftLooseBVars (p.majorIdxAt j - p.rulePrefixAt j) 0) ++
          (List.range (p.majorIdxAt j - p.rulePrefixAt j)).map
            (fun i => Expr.bvar (p.majorIdxAt j - p.rulePrefixAt j - 1 - i)) := by
  obtain ⟨lvls, pins, hread, hres⟩ :=
    auxMajor_of_scopedMajor hef hlf hgood hbound hrP_eq hmI_eq hrepPos hty_cr hty_lps hmaj hcnP
  obtain ⟨pre, dom, body, bm, D, hstrip, hfn, hargs⟩ := twinNested_of_nestedRuleSyn hread
  exact ⟨lvls, pins, pre, dom, body, bm, D, hread, hres, hstrip, hfn, hargs⟩

/-- Assembles one `TwinRuleJ rulesJ` witness, discharging its `.plain` and `.nested` shape
obligations from `ScopedMajorFacts` (`twinPlain_of_scopedMajor`, `twinNested_of_scopedMajor`). -/
theorem twinRuleJ_of_scopedMajor {c : ScopedCtx} {envSelf : Env .anon}
    {calls : List (Call F)} {f : Key .anon → Key .anon}
    {recName : Key .anon} {lps : List LevelParam} {cvW' : ConstantVal .anon}
    {mI rP : Nat} {rW rW' rC : RecRule .anon}
    {ty expected aux args levels : SV} {h h' : Heap F}
    {np nmot nmin ni : Nat}
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hbound : np + nmot + nmin + ni < 549755813888)
    (hrP_eq : rP = np + nmot + nmin)
    (hmI_eq : mI = np + nmot + nmin + ni)
    (hrepPos : c.tmk 0 Core.FireAux.Γ₀ 0 h (Core.posOf cvW'.levelParams cvW'.type) ty)
    (hmaj : ScopedMajorFacts calls ty (.field (np : F)) (.field (nmot : F)) (.field (nmin : F))
      (.field (ni : F)) expected aux args levels h h')
    (hctorW : rW.ctor = rW'.ctor)
    (hnfW : rW.nfields = rW'.nfields)
    (hlbW : rW.rhs.looseBVarsBounded 0 = true)
    (hnfvW : rW.rhs.hasFvar = false)
    (hannW : rulesJ.annot envSelf 0 rW.rhs rW'.rhs)
    (hlpsW : rW'.rhs.allLevelParamsDefined lps = true)
    (hresW : rW'.rhs.constsResolve envSelf = true)
    (hlfW : letFree rW'.rhs = true)
    (hctorC : rW'.ctor = rC.ctor)
    (hnfC : rW'.nfields = rC.nfields)
    (hcpC : rW'.ctorParams = rC.ctorParams)
    (hfireC : rW'.fire = rC.fire)
    (hkC : rW'.k = rC.k)
    (hpbC : rW'.paramsBlind = rC.paramsBlind)
    (heta : rW'.eta = Ix.Kernel.recRuleEtaOf c.env.find? recName rC.ctor)
    (hplainBranch : rW'.fire = .plain →
      aux = .field 0 ∧ rW'.ctorParams = np ∧
      cvW'.levelParams.Perm (List.range cvW'.levelParams.length) ∧
      Decl.TmExact c.κ 0 Core.FireAux.Γ₀ h 0 (Core.posOf cvW'.levelParams cvW'.type) ty ∧
      ∃ expLvls, RepKLevelList h expLvls levels ∧
        ∀ cvj cnP cnF, c.env.find? rW'.ctor = some (.ctorInfo cvj cnP cnF) →
          cvj.levelParams.map Level.param =
            expLvls.map (Level.subst (List.range cvW'.levelParams.length)
              (cvW'.levelParams.map Level.param)))
    (hnestedBranch : ∀ lvls pins, rW'.fire = .nested lvls pins →
      ∃ p j, p.rulePrefixAt j = rP ∧ p.majorIdxAt j = mI ∧
        cvW'.type.constsResolve c.env = true ∧
        cvW'.type.allLevelParamsDefined cvW'.levelParams = true ∧
        auxMajorRead p j pins.length cvW'.levelParams cvW'.type = some (lvls, pins))
    (hwrap : ∃ rhsG : Expr .anon,
      WrapRel c.env.find? rhsG rC.rhs ∧
      WrapRel c.env.find? (rhsG.renameConsts f) rW'.rhs ∧
      (rhsG = rC.rhs ∨
        (rhsG.hasFvar = false ∧ rhsG.allLevelParamsDefined lps = true ∧
          rhsG.constsResolve c.env = true ∧ rhsG.looseBVarsBounded 0 = true ∧
          ∃ rty, rulesJ.infer c.env 0 rhsG rty) ∨
        TwinRuleMatch c.env.find? f cvW'.type rC.rhs rW'.rhs)) :
    TwinRuleJ rulesJ c.env envSelf f recName lps cvW' mI rP rW rW' rC := by
  refine ⟨hctorW, hnfW, hlbW, hnfvW, hannW, hlpsW, hresW, hlfW,
    hctorC, hnfC, hcpC, hfireC, hkC, hpbC, heta, ?_, ?_, hwrap⟩
  · intro hplain cvj cnP cnF hfind
    obtain ⟨rfl, hcp, hperm, hrepEx, expLvls, hlvls, hctLvls⟩ := hplainBranch hplain
    rw [hmI_eq, hrP_eq, hcp]
    exact twinPlain_of_scopedMajor hef hlf hgood hperm hbound hrepPos hrepEx hlvls hmaj
      cvj.levelParams (hctLvls cvj cnP cnF hfind)
  · intro lvls pins hnest
    obtain ⟨p, j, hrP', hmI', _, _, hread⟩ := hnestedBranch lvls pins hnest
    rw [← hrP', ← hmI']
    exact twinNested_of_nestedRuleSyn hread

/-- `checkStoredRecs_of_scopedRecSlots` directly yields `WrapRel` agreement between the
generated recursors `out` and the checked stored recursors `out'` (both types and rule RHSs). -/
theorem checkStoredRecs_wrapRel_of_scopedRecSlots {c : ScopedCtx}
    {calls : List (Call F)} {t : RoleTable} {envIx : Ixon.Env}
    {a b : ByteAddr} {ptrBlk : SV}
    {p : BlockShape .anon} {rd : ClassRead .anon}
    {data : List Member} {es : List Eliminator}
    {out out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hread : Declared.ReadsBlock calls t envIx a b ptrBlk data es)
    (helim : DeclaredElimination data es)
    (h1 : es.length = out.length)
    (h2 : out.length = out'.length)
    (hnoK : ∀ (j : Nat) (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some g → g.2.1.member.isSome = true →
      ∀ ct ∈ g.2.1.ctors, ∀ TKey cv caps, c.env.find? TKey = some (.indInfo cv caps) → caps.ruleK = false)
    (hslots : ∀ (j : Nat) (e : Eliminator)
      (g g' : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      es[j]? = some e → out[j]? = some g → out'[j]? = some g' →
      e.key = g.1.name ∧
      e.params = g.1.levelParams ∧
      e.rules.length = g.2.2.length ∧
      e.rules.length = g.2.1.ctors.length ∧
      (∀ (k : Nat) (r : RecRule .anon) (ct : ConstantVal .anon × Nat),
        e.rules[k]? = some r → g.2.1.ctors[k]? = some ct → r.ctor = ct.1.name ∧ r.nfields = ct.2) ∧
      ∃ sh ty rhss,
        g' = ({ g.1 with type := ty }, g.2.1, rhss) ∧
        storedRecShape p rd j g.2.1 = some sh ∧
        leanRecEq c.env.find? g.1.levelParams { sh with lets := blockHasLet p } g.1.type g.2.2 e.type
          (e.rules.map (·.rhs)) = .ok (ty, rhss) ∧
        (g.2.1.member.isNone = true →
          auxMajorRead p j g.2.1.nPc g.1.levelParams ty =
            auxMajorRead p j g.2.1.nPc g.1.levelParams g.1.type) ∧
        (blockHasLet p = true →
          g.2.1.member.isSome = true ∧
          checkStoredLets c.env.find? p rd g.2.1.ctors e.type (e.rules.map (·.rhs)) = true)) :
    checkStoredRecs (m := CheckM .anon) c.env.find? p rd (Declared.block data es) out = .ok out' ∧
    ∀ (j : Nat) (g g' : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some g → out'[j]? = some g' →
      g'.1.name = g.1.name ∧
      g'.1.levelParams = g.1.levelParams ∧
      g'.2.1 = g.2.1 ∧
      WrapRel c.env.find? g.1.type g'.1.type ∧
      Forall₂ (WrapRel c.env.find?) g.2.2 g'.2.2 := by
  refine ⟨checkStoredRecs_of_scopedRecSlots hread helim h1 h2 hnoK hslots, ?_⟩
  intro j g g' hg hg'
  have hjLt : j < es.length := by
    have := (List.getElem?_eq_some_iff.mp hg).1
    omega
  obtain ⟨e, he⟩ : ∃ e, es[j]? = some e := ⟨es[j], List.getElem?_eq_getElem hjLt⟩
  obtain ⟨_, _, _, _, _, sh, ty, rhss, rfl, _, hleq, _, _⟩ := hslots j e g g' he hg hg'
  obtain ⟨hty, hr⟩ := leanRecEq_sound hleq
  exact ⟨rfl, rfl, rfl, hty, hr⟩

/-! ## Section 3: Model-free `DeclRecTwinRunJ rulesJ` assembly under `Clean` -/

theorem twinModels_nil_of_none {ws : List (TwinRecPart .anon)}
    (hnone : ∀ w ∈ ws, w.model? = none) :
    twinModels ws = [] := by
  unfold twinModels
  rw [List.filterMap_eq_nil_iff]
  intro w hw
  simp [TwinRecPart.modelInfo?, hnone w hw]

/-- Assembles a model-free `DeclRecTwinRunJ rulesJ` step under `Clean env`: every twin witness
has `w.model? = none`, `twinModels ws = []`, and the `¬ HasModel env w.kC` obligation is
discharged automatically by `hClean.noModel`. -/
theorem declRecTwinRunJ_of_clean_parts {env : Env .anon} {block : List (ConstantInfo .anon)}
    {ws : List (TwinRecPart .anon)} {f : Key .anon → Key .anon}
    (hClean : Clean env)
    (hne : ws ≠ [])
    (hblk : block = ws.map (fun w => .recInfo w.cvW w.mI w.rP w.rulesW))
    (hnone : ∀ w ∈ ws, w.model? = none)
    (hnd : ((twinRecs ws).map (·.name)).Nodup)
    (hfresh : ∀ ci ∈ twinRecs ws, env.find? ci.name = none)
    (hf : ∀ k, f k = k ∨ ∃ w' ∈ ws, k = w'.kC ∧ f k = w'.cvW.name)
    (hws : ∀ w ∈ ws,
      ConstantValCheckJ rulesJ env w.cvW w.cvW' ∧
      letFree w.cvW'.type = true ∧
      env.find? w.kC = some (.recInfo w.cvC w.mI w.rP w.rulesC) ∧
      w.cvW.levelParams = w.cvC.levelParams ∧
      (∀ bsW domW bodyW bmW,
        w.cvW'.type.stripPis w.mI = some (bsW, .forallE domW bodyW bmW) →
        ∃ bsC domC bodyC bmC,
          w.cvC.type.stripPis w.mI = some (bsC, .forallE domC bodyC bmC) ∧
          domW.getAppFn = domC.getAppFn ∧
          domW.getAppArgs = domC.getAppArgs) ∧
      (∃ tyG : Expr .anon,
        WrapRel env.find? tyG w.cvC.type ∧
        WrapRel env.find? tyG w.cvW'.type ∧
        (tyG = w.cvC.type ∨
          (tyG.hasFvar = false ∧ tyG.allLevelParamsDefined w.cvC.levelParams = true ∧
            tyG.constsResolve env = true ∧ tyG.looseBVarsBounded 0 = true ∧
            ∃ sty, rulesJ.infer env 0 tyG sty) ∨
          SymWrapT env.find? w.cvC.type w.cvW'.type)) ∧
      w.rulesW.length = w.rulesW'.length ∧
      Forall₂ (fun (p : RecRule .anon × RecRule .anon) rC =>
        TwinRuleJ rulesJ env ⟨twinProv ws ++ env.consts⟩ f w.cvW.name w.cvC.levelParams
          w.cvW' w.mI w.rP p.1 p.2 rC)
        (w.rulesW.zip w.rulesW') w.rulesC) :
    DeclRecTwinRunJ rulesJ env block ⟨twinRecs ws ++ env.consts⟩ := by
  have htm : twinModels ws = [] := twinModels_nil_of_none hnone
  refine ⟨ws, f, hne, hblk, ?_, ?_, ?_, hf, fun w hw => ?_⟩
  · simp [htm]
  · simpa [htm] using hnd
  · simpa [htm] using hfresh
  · obtain ⟨hcv, hlf, hfind, hlps, hmaj, hty, hlen, hrules⟩ := hws w hw
    have hmodNone : w.model? = none := hnone w hw
    refine ⟨hcv, hlf, hfind, hlps, ?_, hty, hlen, ?_⟩
    · rw [hmodNone]
      refine ⟨fun cvm mval hint hfm => hClean.noModel w.kC ⟨cvm, mval, hint, hfm⟩, hmaj⟩
    · simpa [htm] using hrules

/-- End-to-end assembly of `DeclRecTwinRunJ rulesJ` from `ScopedRecSlotFacts` under `Clean c.env`,
discharging every twin header's `ConstantValCheckJ rulesJ` via `constantValCheckJ_of_scopedRecSlot`
and every `¬ HasModel c.env w.kC` obligation via `Clean.noModel`. -/
theorem declRecTwinRunJ_of_scopedRecSlots {c : ScopedCtx}
    {calls : List (Call F)} {rc block recBlock originals flat own family count np bnl off : SV}
    {hStart hEnd : Heap F}
    {declBlock : List (ConstantInfo .anon)}
    {ws : List (TwinRecPart .anon)} {f : Key .anon → Key .anon}
    (hClean : Clean c.env)
    (hrc : Core.RCRep c.t c.lim hStart rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hne : ws ≠ [])
    (hblk : declBlock = ws.map (fun w => .recInfo w.cvW w.mI w.rP w.rulesW))
    (hnone : ∀ w ∈ ws, w.model? = none)
    (hnd : ((twinRecs ws).map (·.name)).Nodup)
    (hf : ∀ k, f k = k ∨ ∃ w' ∈ ws, k = w'.kC ∧ f k = w'.cvW.name)
    (hslots : ∀ (j : Nat) (w : TwinRecPart .anon), ws[j]? = some w →
      ∃ (slotAddr : ByteAddr) (rnl : Nat) (tyA : KExpr),
        w.cvW' = { w.cvW with type := tyA } ∧
        rnl < 4294967296 ∧
        w.cvW.levelParams = List.range rnl ∧
        c.env.find? w.cvW.name = none ∧
        reservedBasisNames.contains w.cvW.name = false ∧
        w.cvW.name.isProjFnShape = false ∧
        w.cvW.type.looseBVarsBounded 0 = true ∧
        w.cvW.type.hasFvar = false ∧
        rulesJ.annot c.env 0 w.cvW.type tyA ∧
        tyA.constsResolve c.env = true ∧
        ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
          j slotAddr hStart hEnd ∧
        (∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
          Heap.Extends hStart h →
          ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
          loadValue m₁ x = .ok ci →
          ci = .construct "KernelTypes::KConstantInfo" "Rec"
            [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
          ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
            (.field (j : F)) ci m₁ m₂ →
          nl' = .field (rnl : F) ∧ ∃ Γ, Decl.TmExact c.κ 0 Γ m₁ 0 tyA ty) ∧
        letFree tyA = true ∧
        c.env.find? w.kC = some (.recInfo w.cvC w.mI w.rP w.rulesC) ∧
        w.cvW.levelParams = w.cvC.levelParams ∧
        (∀ bsW domW bodyW bmW,
          tyA.stripPis w.mI = some (bsW, .forallE domW bodyW bmW) →
          ∃ bsC domC bodyC bmC,
            w.cvC.type.stripPis w.mI = some (bsC, .forallE domC bodyC bmC) ∧
            domW.getAppFn = domC.getAppFn ∧
            domW.getAppArgs = domC.getAppArgs) ∧
        (∃ tyG : Expr .anon,
          WrapRel c.env.find? tyG w.cvC.type ∧
          WrapRel c.env.find? tyG tyA ∧
          (tyG = w.cvC.type ∨
            (tyG.hasFvar = false ∧ tyG.allLevelParamsDefined w.cvC.levelParams = true ∧
              tyG.constsResolve c.env = true ∧ tyG.looseBVarsBounded 0 = true ∧
              ∃ sty, rulesJ.infer c.env 0 tyG sty) ∨
            SymWrapT c.env.find? w.cvC.type tyA)) ∧
        w.rulesW.length = w.rulesW'.length ∧
        Forall₂ (fun (p : RecRule .anon × RecRule .anon) rC =>
          TwinRuleJ rulesJ c.env ⟨twinProv ws ++ c.env.consts⟩ f w.cvW.name w.cvC.levelParams
            { w.cvW with type := tyA } w.mI w.rP p.1 p.2 rC)
          (w.rulesW.zip w.rulesW') w.rulesC) :
    DeclRecTwinRunJ rulesJ c.env declBlock ⟨twinRecs ws ++ c.env.consts⟩ := by
  have hfresh : ∀ ci ∈ twinRecs ws, c.env.find? ci.name = none := by
    intro ci hci
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hci
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨_, _, tyA, hcv', _, _, hfr, _⟩ := hslots j w hj
    simp only [ConstantInfo.name, hcv']
    exact hfr
  refine declRecTwinRunJ_of_clean_parts hClean hne hblk hnone hnd hfresh hf ?_
  intro w hw
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
  obtain ⟨slotAddr, rnl, tyA, hcv', hnl, hlps, hfr, hunres, hnproj, hlb, hnfv, hann, hresA,
    hslot, hslotRep, hlfA, hfindC, hlpsC, hmaj, hwrap, hlenR, hrules⟩ := hslots j w hj
  have hcvCheck : ConstantValCheckJ rulesJ c.env w.cvW w.cvW' := by
    rw [hcv']
    exact constantValCheckJ_of_scopedRecSlot hnl hlps hfr hunres hnproj hlb hnfv hann hresA
      hrc hef hlf hgood hslot hslotRep
  refine ⟨hcvCheck, by rw [hcv']; exact hlfA, hfindC, hlpsC,
    by rw [hcv']; exact hmaj, by rw [hcv']; exact hwrap, hlenR,
    by rw [hcv']; exact hrules⟩

/-! ## Section 4: `Decl.Uniform.Inv` preservation via `Inv.installTwin_preserves` -/

/-- Preserves `Decl.Uniform.Inv`, `claimedEnv env₂ = env₂`, `∀ k, ¬ HasModel env₂ k`, and
`Nonempty (Model V (claimedEnv env₂))` across any `DeclRecTwinRunJ rulesJ` step. -/
theorem uniformInv_of_twinRun {V : Type _} [SetTheory V]
    {env env₂ : Env .anon} {block : List (ConstantInfo .anon)}
    (inv : IxVM.Refinement.Decl.Uniform.Inv V env)
    (names : ∀ ci ∈ block, IxVM.Refinement.Decl.NonAuxKey ci.name)
    (step : DeclRecTwinRunJ rulesJ env block env₂) :
    DeclRecTwinRunJ rulesJ env block env₂ ∧
    IxVM.Refinement.Decl.Uniform.Inv V env₂ ∧
    IxVM.Consistency.claimedEnv env₂ = env₂ ∧
    (∀ k, ¬ HasModel env₂ k) ∧
    Nonempty (Ix.Kernel.Model V (IxVM.Consistency.claimedEnv env₂)) :=
  ⟨step, inv.installTwin_preserves names step⟩

/-- Top-level model-free twin recursor step from `ScopedRecSlotFacts` to `Decl.Uniform.Inv`:
combines `declRecTwinRunJ_of_scopedRecSlots` (using `inv.clean` to eliminate `.model` companions)
with `IxVM.Refinement.Decl.Uniform.Inv.installTwin_preserves`. -/
theorem uniformInv_of_scopedTwinRecSlots {V : Type _} [SetTheory V]
    {c : ScopedCtx}
    {calls : List (Call F)} {rc block recBlock originals flat own family count np bnl off : SV}
    {hStart hEnd : Heap F}
    {declBlock : List (ConstantInfo .anon)}
    {ws : List (TwinRecPart .anon)} {f : Key .anon → Key .anon}
    (inv : IxVM.Refinement.Decl.Uniform.Inv V c.env)
    (names : ∀ ci ∈ declBlock, IxVM.Refinement.Decl.NonAuxKey ci.name)
    (hrc : Core.RCRep c.t c.lim hStart rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hne : ws ≠ [])
    (hblk : declBlock = ws.map (fun w => .recInfo w.cvW w.mI w.rP w.rulesW))
    (hnone : ∀ w ∈ ws, w.model? = none)
    (hnd : ((twinRecs ws).map (·.name)).Nodup)
    (hf : ∀ k, f k = k ∨ ∃ w' ∈ ws, k = w'.kC ∧ f k = w'.cvW.name)
    (hslots : ∀ (j : Nat) (w : TwinRecPart .anon), ws[j]? = some w →
      ∃ (slotAddr : ByteAddr) (rnl : Nat) (tyA : KExpr),
        w.cvW' = { w.cvW with type := tyA } ∧
        rnl < 4294967296 ∧
        w.cvW.levelParams = List.range rnl ∧
        c.env.find? w.cvW.name = none ∧
        reservedBasisNames.contains w.cvW.name = false ∧
        w.cvW.name.isProjFnShape = false ∧
        w.cvW.type.looseBVarsBounded 0 = true ∧
        w.cvW.type.hasFvar = false ∧
        rulesJ.annot c.env 0 w.cvW.type tyA ∧
        tyA.constsResolve c.env = true ∧
        ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
          j slotAddr hStart hEnd ∧
        (∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
          Heap.Extends hStart h →
          ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
          loadValue m₁ x = .ok ci →
          ci = .construct "KernelTypes::KConstantInfo" "Rec"
            [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
          ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
            (.field (j : F)) ci m₁ m₂ →
          nl' = .field (rnl : F) ∧ ∃ Γ, Decl.TmExact c.κ 0 Γ m₁ 0 tyA ty) ∧
        letFree tyA = true ∧
        c.env.find? w.kC = some (.recInfo w.cvC w.mI w.rP w.rulesC) ∧
        w.cvW.levelParams = w.cvC.levelParams ∧
        (∀ bsW domW bodyW bmW,
          tyA.stripPis w.mI = some (bsW, .forallE domW bodyW bmW) →
          ∃ bsC domC bodyC bmC,
            w.cvC.type.stripPis w.mI = some (bsC, .forallE domC bodyC bmC) ∧
            domW.getAppFn = domC.getAppFn ∧
            domW.getAppArgs = domC.getAppArgs) ∧
        (∃ tyG : Expr .anon,
          WrapRel c.env.find? tyG w.cvC.type ∧
          WrapRel c.env.find? tyG tyA ∧
          (tyG = w.cvC.type ∨
            (tyG.hasFvar = false ∧ tyG.allLevelParamsDefined w.cvC.levelParams = true ∧
              tyG.constsResolve c.env = true ∧ tyG.looseBVarsBounded 0 = true ∧
              ∃ sty, rulesJ.infer c.env 0 tyG sty) ∨
            SymWrapT c.env.find? w.cvC.type tyA)) ∧
        w.rulesW.length = w.rulesW'.length ∧
        Forall₂ (fun (p : RecRule .anon × RecRule .anon) rC =>
          TwinRuleJ rulesJ c.env ⟨twinProv ws ++ c.env.consts⟩ f w.cvW.name w.cvC.levelParams
            { w.cvW with type := tyA } w.mI w.rP p.1 p.2 rC)
          (w.rulesW.zip w.rulesW') w.rulesC) :
    DeclRecTwinRunJ rulesJ c.env declBlock ⟨twinRecs ws ++ c.env.consts⟩ ∧
    IxVM.Refinement.Decl.Uniform.Inv V ⟨twinRecs ws ++ c.env.consts⟩ ∧
    IxVM.Consistency.claimedEnv ⟨twinRecs ws ++ c.env.consts⟩ = ⟨twinRecs ws ++ c.env.consts⟩ ∧
    (∀ k, ¬ HasModel ⟨twinRecs ws ++ c.env.consts⟩ k) ∧
    Nonempty (Ix.Kernel.Model V (IxVM.Consistency.claimedEnv ⟨twinRecs ws ++ c.env.consts⟩)) := by
  have step := declRecTwinRunJ_of_scopedRecSlots inv.clean hrc hef hlf hgood hne hblk hnone hnd hf hslots
  exact uniformInv_of_twinRun inv names step

#guard_kernel_axioms IxVM_A.Ordinary.constantValCheckJ_of_scopedHeader [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.constantValCheckJ_of_scopedRecSlot [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.twinPlain_of_scopedMajor [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.twinNested_of_nestedRuleSyn [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.twinNested_of_scopedMajor [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.twinRuleJ_of_scopedMajor [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkStoredRecs_wrapRel_of_scopedRecSlots [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.twinModels_nil_of_none [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.declRecTwinRunJ_of_clean_parts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.declRecTwinRunJ_of_scopedRecSlots [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformInv_of_twinRun [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformInv_of_scopedTwinRecSlots [propext, Classical.choice, Quot.sound]

/-! ## Section 5: Permutation-generalized (`Perm (List.range rnl)` + `Core.posOf`) twin steps -/

private theorem wscoped_zero_iff_hasFvar_false_ts :
    ∀ (e : Expr .anon), Expr.WScoped 0 e ↔ e.hasFvar = false
  | .bvar _ | .sort _ | .const _ _ | .lit _ => by simp [Expr.WScoped, Expr.hasFvar]
  | .fvar _ _ => by simp [Expr.WScoped, Expr.hasFvar]
  | .app f a => by
    simp [Expr.WScoped, Expr.hasFvar, wscoped_zero_iff_hasFvar_false_ts f,
      wscoped_zero_iff_hasFvar_false_ts a]
  | .lam t b _ => by
    simp [Expr.WScoped, Expr.hasFvar, wscoped_zero_iff_hasFvar_false_ts t,
      wscoped_zero_iff_hasFvar_false_ts b]
  | .forallE t b _ => by
    simp [Expr.WScoped, Expr.hasFvar, wscoped_zero_iff_hasFvar_false_ts t,
      wscoped_zero_iff_hasFvar_false_ts b]
  | .letE t v b _ => by
    simp [Expr.WScoped, Expr.hasFvar, wscoped_zero_iff_hasFvar_false_ts t,
      wscoped_zero_iff_hasFvar_false_ts v, wscoped_zero_iff_hasFvar_false_ts b, and_assoc]
  | .proj _ _ e => by
    simp [Expr.WScoped, Expr.hasFvar, wscoped_zero_iff_hasFvar_false_ts e]

private theorem hasFvar_false_of_annot_zero_ts {e e' : Expr .anon}
    (h : Ix.Kernel.Rules.Annot 0 e e') (hfv : e.hasFvar = false) : e'.hasFvar = false :=
  (wscoped_zero_iff_hasFvar_false_ts e').mp
    (Ix.Kernel.Model.annot_wscoped h ((wscoped_zero_iff_hasFvar_false_ts e).mpr hfv))

/-- Permutation-generalized `ConstantValCheckJ rulesJ` from `ScopedHeaderFacts` via
`BridgeRecs.scopedHeader_sort_rulesJ_perm`, supporting any `cv.levelParams.Perm (List.range nl)`
(including large-eliminator recursors `nl₀ :: List.range nl₀`). -/
theorem constantValCheckJ_of_scopedHeader_perm {c : ScopedCtx} {Γ : Nat → KExpr}
    {calls : List (Call F)} {rc block recBlock originals family addr count np bnl off k ci : SV}
    {h h' : Heap F} {nl : Nat} {cv : ConstantVal .anon} {tyA : KExpr} {ty : SV}
    (hnl : nl < 4294967296)
    (hperm : cv.levelParams.Perm (List.range nl))
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hthm : Ix.Kernel.ThmLevels c.env)
    (har : Ix.Kernel.StoreAr c.env)
    (hfresh : c.env.find? cv.name = none)
    (hunres : reservedBasisNames.contains cv.name = false)
    (hnproj : cv.name.isProjFnShape = false)
    (hlb : cv.type.looseBVarsBounded 0 = true)
    (hnfv : cv.type.hasFvar = false)
    (hann : rulesJ.annot c.env 0 cv.type tyA)
    (hresA : tyA.constsResolve c.env = true)
    (hrc : Core.RCRep c.t c.lim h rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hhdr : ScopedHeaderFacts calls rc block recBlock originals family addr count np bnl off k ci h h')
    (hty : ∀ nl' ty' ni nmin rules owner,
      ci = .construct "KernelTypes::KConstantInfo" "Rec"
        [nl', ty', np, ni, count, nmin, rules, .field 0, .field 0, owner, k] →
      nl' = .field (nl : F) ∧ ty' = ty)
    (hrep : Decl.TmExact c.κ 0 Γ h 0 (Core.posOf cv.levelParams tyA) ty) :
    ConstantValCheckJ rulesJ c.env cv { cv with type := tyA } := by
  have hfvA : tyA.hasFvar = false := hasFvar_false_of_annot_zero_ts hann hnfv
  obtain ⟨hdefA, stype, u, hinf, hsort⟩ :=
    scopedHeader_sort_rulesJ_perm hnl hperm hfvA hstore hthm har hrc hef hlf hgood hhdr hty hrep
  have hnd : LevelParam.nodup cv.levelParams = true :=
    levelParam_nodup_of_nodup (hperm.nodup_iff.mpr List.nodup_range)
  exact ⟨tyA, ⟨Option.isNone_iff_eq_none.mpr hfresh, hunres, hnproj, hnd, hlb, hnfv,
    hann, hdefA, hresA, stype, u, hinf, hsort⟩, rfl⟩

/-- Permutation-generalized `ConstantValCheckJ rulesJ` from `ScopedRecSlotFacts`. -/
theorem constantValCheckJ_of_scopedRecSlot_perm {c : ScopedCtx}
    {calls : List (Call F)} {rc block recBlock originals flat own family count np bnl off : SV}
    {j : Nat} {a : ByteAddr} {hStart hEnd : Heap F}
    {nl : Nat} {cv : ConstantVal .anon} {tyA : KExpr}
    (hnl : nl < 4294967296)
    (hperm : cv.levelParams.Perm (List.range nl))
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hthm : Ix.Kernel.ThmLevels c.env)
    (har : Ix.Kernel.StoreAr c.env)
    (hfresh : c.env.find? cv.name = none)
    (hunres : reservedBasisNames.contains cv.name = false)
    (hnproj : cv.name.isProjFnShape = false)
    (hlb : cv.type.looseBVarsBounded 0 = true)
    (hnfv : cv.type.hasFvar = false)
    (hann : rulesJ.annot c.env 0 cv.type tyA)
    (hresA : tyA.constsResolve c.env = true)
    (hrc : Core.RCRep c.t c.lim hStart rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hslot : ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
      j a hStart hEnd)
    (hslotRep : ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
      Heap.Extends hStart h →
      ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
      loadValue m₁ x = .ok ci →
      ci = .construct "KernelTypes::KConstantInfo" "Rec"
        [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
      ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
        (.field (j : F)) ci m₁ m₂ →
      nl' = .field (nl : F) ∧ ∃ Γ, Decl.TmExact c.κ 0 Γ m₁ 0 (Core.posOf cv.levelParams tyA) ty) :
    ConstantValCheckJ rulesJ c.env cv { cv with type := tyA } := by
  obtain ⟨ptr, x, h, m₁, m₂, _, _, _, _, _, _, ci, nl', ty, ni, nmin, rules, owner,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    csCi, hExt₀, _, _, evCi, hld, hci, hhdr, _⟩ := hslot
  obtain ⟨rfl, Γ, hrep⟩ := hslotRep ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi
    hExt₀ evCi hld hci hhdr
  have hrcM₁ : Core.RCRep c.t c.lim m₁ rc := hrc.mono (hExt₀.trans evCi.heap_extends)
  have htyShape : ∀ nl'' ty'' ni'' nmin'' rules'' owner'',
      ci = .construct "KernelTypes::KConstantInfo" "Rec"
        [nl'', ty'', np, ni'', count, nmin'', rules'', .field 0, .field 0, owner'', .field (j : F)] →
      nl'' = .field (nl : F) ∧ ty'' = ty := by
    intro nl'' ty'' ni'' nmin'' rules'' owner'' heq
    have hf := (Value.construct.inj (hci.symm.trans heq)).2.2
    simp only [List.cons.injEq] at hf
    exact ⟨hf.1.symm, hf.2.1.symm⟩
  exact constantValCheckJ_of_scopedHeader_perm hnl hperm hstore hthm har hfresh hunres hnproj hlb
    hnfv hann hresA hrcM₁ hef hlf hgood hhdr htyShape hrep

/-- Permutation-generalized `DeclRecTwinRunJ rulesJ` assembly from `ScopedRecSlotFacts`
under `Clean c.env`. -/
theorem declRecTwinRunJ_of_scopedRecSlots_perm {c : ScopedCtx}
    {calls : List (Call F)} {rc block recBlock originals flat own family count np bnl off : SV}
    {hStart hEnd : Heap F}
    {declBlock : List (ConstantInfo .anon)}
    {ws : List (TwinRecPart .anon)} {f : Key .anon → Key .anon}
    (hClean : Clean c.env)
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hthm : Ix.Kernel.ThmLevels c.env)
    (har : Ix.Kernel.StoreAr c.env)
    (hrc : Core.RCRep c.t c.lim hStart rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hne : ws ≠ [])
    (hblk : declBlock = ws.map (fun w => .recInfo w.cvW w.mI w.rP w.rulesW))
    (hnone : ∀ w ∈ ws, w.model? = none)
    (hnd : ((twinRecs ws).map (·.name)).Nodup)
    (hf : ∀ k, f k = k ∨ ∃ w' ∈ ws, k = w'.kC ∧ f k = w'.cvW.name)
    (hslots : ∀ (j : Nat) (w : TwinRecPart .anon), ws[j]? = some w →
      ∃ (slotAddr : ByteAddr) (rnl : Nat) (tyA : KExpr),
        w.cvW' = { w.cvW with type := tyA } ∧
        rnl < 4294967296 ∧
        w.cvW.levelParams.Perm (List.range rnl) ∧
        c.env.find? w.cvW.name = none ∧
        reservedBasisNames.contains w.cvW.name = false ∧
        w.cvW.name.isProjFnShape = false ∧
        w.cvW.type.looseBVarsBounded 0 = true ∧
        w.cvW.type.hasFvar = false ∧
        rulesJ.annot c.env 0 w.cvW.type tyA ∧
        tyA.constsResolve c.env = true ∧
        ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
          j slotAddr hStart hEnd ∧
        (∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
          Heap.Extends hStart h →
          ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
          loadValue m₁ x = .ok ci →
          ci = .construct "KernelTypes::KConstantInfo" "Rec"
            [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
          ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
            (.field (j : F)) ci m₁ m₂ →
          nl' = .field (rnl : F) ∧
            ∃ Γ, Decl.TmExact c.κ 0 Γ m₁ 0 (Core.posOf w.cvW.levelParams tyA) ty) ∧
        letFree tyA = true ∧
        c.env.find? w.kC = some (.recInfo w.cvC w.mI w.rP w.rulesC) ∧
        w.cvW.levelParams = w.cvC.levelParams ∧
        (∀ bsW domW bodyW bmW,
          tyA.stripPis w.mI = some (bsW, .forallE domW bodyW bmW) →
          ∃ bsC domC bodyC bmC,
            w.cvC.type.stripPis w.mI = some (bsC, .forallE domC bodyC bmC) ∧
            domW.getAppFn = domC.getAppFn ∧
            domW.getAppArgs = domC.getAppArgs) ∧
        (∃ tyG : Expr .anon,
          WrapRel c.env.find? tyG w.cvC.type ∧
          WrapRel c.env.find? tyG tyA ∧
          (tyG = w.cvC.type ∨
            (tyG.hasFvar = false ∧ tyG.allLevelParamsDefined w.cvC.levelParams = true ∧
              tyG.constsResolve c.env = true ∧ tyG.looseBVarsBounded 0 = true ∧
              ∃ sty, rulesJ.infer c.env 0 tyG sty) ∨
            SymWrapT c.env.find? w.cvC.type tyA)) ∧
        w.rulesW.length = w.rulesW'.length ∧
        Forall₂ (fun (p : RecRule .anon × RecRule .anon) rC =>
          TwinRuleJ rulesJ c.env ⟨twinProv ws ++ c.env.consts⟩ f w.cvW.name w.cvC.levelParams
            { w.cvW with type := tyA } w.mI w.rP p.1 p.2 rC)
          (w.rulesW.zip w.rulesW') w.rulesC) :
    DeclRecTwinRunJ rulesJ c.env declBlock ⟨twinRecs ws ++ c.env.consts⟩ := by
  have hfresh : ∀ ci ∈ twinRecs ws, c.env.find? ci.name = none := by
    intro ci hci
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hci
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨_, _, tyA, hcv', _, _, hfr, _⟩ := hslots j w hj
    simp only [ConstantInfo.name, hcv']
    exact hfr
  refine declRecTwinRunJ_of_clean_parts hClean hne hblk hnone hnd hfresh hf ?_
  intro w hw
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
  obtain ⟨slotAddr, rnl, tyA, hcv', hnl, hperm, hfr, hunres, hnproj, hlb, hnfv, hann, hresA,
    hslot, hslotRep, hlfA, hfindC, hlpsC, hmaj, hwrap, hlenR, hrules⟩ := hslots j w hj
  have hcvCheck : ConstantValCheckJ rulesJ c.env w.cvW w.cvW' := by
    rw [hcv']
    exact constantValCheckJ_of_scopedRecSlot_perm hnl hperm hstore hthm har hfr hunres hnproj
      hlb hnfv hann hresA hrc hef hlf hgood hslot hslotRep
  refine ⟨hcvCheck, by rw [hcv']; exact hlfA, hfindC, hlpsC,
    by rw [hcv']; exact hmaj, by rw [hcv']; exact hwrap, hlenR,
    by rw [hcv']; exact hrules⟩

/-- Permutation-generalized top-level model-free twin recursor step to `Decl.Uniform.Inv`. -/
theorem uniformInv_of_scopedTwinRecSlots_perm {V : Type _} [SetTheory V]
    {c : ScopedCtx}
    {calls : List (Call F)} {rc block recBlock originals flat own family count np bnl off : SV}
    {hStart hEnd : Heap F}
    {declBlock : List (ConstantInfo .anon)}
    {ws : List (TwinRecPart .anon)} {f : Key .anon → Key .anon}
    (inv : IxVM.Refinement.Decl.Uniform.Inv V c.env)
    (hthm : Ix.Kernel.ThmLevels c.env)
    (har : Ix.Kernel.StoreAr c.env)
    (names : ∀ ci ∈ declBlock, IxVM.Refinement.Decl.NonAuxKey ci.name)
    (hrc : Core.RCRep c.t c.lim hStart rc)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hne : ws ≠ [])
    (hblk : declBlock = ws.map (fun w => .recInfo w.cvW w.mI w.rP w.rulesW))
    (hnone : ∀ w ∈ ws, w.model? = none)
    (hnd : ((twinRecs ws).map (·.name)).Nodup)
    (hf : ∀ k, f k = k ∨ ∃ w' ∈ ws, k = w'.kC ∧ f k = w'.cvW.name)
    (hslots : ∀ (j : Nat) (w : TwinRecPart .anon), ws[j]? = some w →
      ∃ (slotAddr : ByteAddr) (rnl : Nat) (tyA : KExpr),
        w.cvW' = { w.cvW with type := tyA } ∧
        rnl < 4294967296 ∧
        w.cvW.levelParams.Perm (List.range rnl) ∧
        c.env.find? w.cvW.name = none ∧
        reservedBasisNames.contains w.cvW.name = false ∧
        w.cvW.name.isProjFnShape = false ∧
        w.cvW.type.looseBVarsBounded 0 = true ∧
        w.cvW.type.hasFvar = false ∧
        rulesJ.annot c.env 0 w.cvW.type tyA ∧
        tyA.constsResolve c.env = true ∧
        ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
          j slotAddr hStart hEnd ∧
        (∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
          Heap.Extends hStart h →
          ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
          loadValue m₁ x = .ok ci →
          ci = .construct "KernelTypes::KConstantInfo" "Rec"
            [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
          ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
            (.field (j : F)) ci m₁ m₂ →
          nl' = .field (rnl : F) ∧
            ∃ Γ, Decl.TmExact c.κ 0 Γ m₁ 0 (Core.posOf w.cvW.levelParams tyA) ty) ∧
        letFree tyA = true ∧
        c.env.find? w.kC = some (.recInfo w.cvC w.mI w.rP w.rulesC) ∧
        w.cvW.levelParams = w.cvC.levelParams ∧
        (∀ bsW domW bodyW bmW,
          tyA.stripPis w.mI = some (bsW, .forallE domW bodyW bmW) →
          ∃ bsC domC bodyC bmC,
            w.cvC.type.stripPis w.mI = some (bsC, .forallE domC bodyC bmC) ∧
            domW.getAppFn = domC.getAppFn ∧
            domW.getAppArgs = domC.getAppArgs) ∧
        (∃ tyG : Expr .anon,
          WrapRel c.env.find? tyG w.cvC.type ∧
          WrapRel c.env.find? tyG tyA ∧
          (tyG = w.cvC.type ∨
            (tyG.hasFvar = false ∧ tyG.allLevelParamsDefined w.cvC.levelParams = true ∧
              tyG.constsResolve c.env = true ∧ tyG.looseBVarsBounded 0 = true ∧
              ∃ sty, rulesJ.infer c.env 0 tyG sty) ∨
            SymWrapT c.env.find? w.cvC.type tyA)) ∧
        w.rulesW.length = w.rulesW'.length ∧
        Forall₂ (fun (p : RecRule .anon × RecRule .anon) rC =>
          TwinRuleJ rulesJ c.env ⟨twinProv ws ++ c.env.consts⟩ f w.cvW.name w.cvC.levelParams
            { w.cvW with type := tyA } w.mI w.rP p.1 p.2 rC)
          (w.rulesW.zip w.rulesW') w.rulesC) :
    DeclRecTwinRunJ rulesJ c.env declBlock ⟨twinRecs ws ++ c.env.consts⟩ ∧
    IxVM.Refinement.Decl.Uniform.Inv V ⟨twinRecs ws ++ c.env.consts⟩ ∧
    IxVM.Consistency.claimedEnv ⟨twinRecs ws ++ c.env.consts⟩ = ⟨twinRecs ws ++ c.env.consts⟩ ∧
    (∀ k, ¬ HasModel ⟨twinRecs ws ++ c.env.consts⟩ k) ∧
    Nonempty (Ix.Kernel.Model V (IxVM.Consistency.claimedEnv ⟨twinRecs ws ++ c.env.consts⟩)) := by
  have step := declRecTwinRunJ_of_scopedRecSlots_perm inv.clean inv.store hthm har
    hrc hef hlf hgood hne hblk hnone hnd hf hslots
  exact uniformInv_of_twinRun inv names step

#guard_kernel_axioms IxVM_A.Ordinary.constantValCheckJ_of_scopedHeader_perm [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.constantValCheckJ_of_scopedRecSlot_perm [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.declRecTwinRunJ_of_scopedRecSlots_perm [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformInv_of_scopedTwinRecSlots_perm [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
