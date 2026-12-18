module

public import IxCK.Kernel.Semantics.Inductives.DeclNativeJ
public import IxCK.Kernel.Inductives.BlockTail

@[expose] public section

/-!
# The uniform checked inductive route over a judgement package (`DeclUniformJ`)

Base-layer (model-free, `Tests/Ix/Kernel/Layering.lean`-compliant) restated
rules-tier record for an arbitrary `k`-member uniform inductive block accepted
by `checkBlock` (`IxCK/Kernel/Inductives/BlockTail.lean`).

Parameterized over ANY `(J : Judgements md)` and weak-head-reduction relation
`(W : Env md → Nat → Expr md → Expr md → Prop)` — instantiated at:
* `(runJ μ F, fun env d e w => whnf μ env F d e = .ok w)` for pure `CheckM` /
  cached host driver (`BridgeCSDecl`),
* `(rulesJ, Rules.Red)` for full rules-tier soundness,
* `(rulesJND, Rules.RedND)` for theorem-blind `CoreFast` / `FinalCheck` /
  `Indexed` / `TrieCheck` / `IxVM-C` (`Verify/Inductives/BlockRun.lean`).

Provides:
* `PosFieldRunJ` / `PosTeleRunJ`: carried normal-form positivity derivations
  with executed `Expr.memberFree` / `Expr.noFvarIn` scans (`D13 §1.3`) and
  nested container `.cont` recursion;
* the stage records `BlockIndsRunJ` / `BlockCtorsRunJ` / `BlockIdxSortsRunJ` /
  `BlockTablesRunJ`, each with its covariant `mapJW`.

The recursor stage is `DeclUniformRecJ`; the bundled block record
`DeclUniformRunJ` (with `envExt` and `etaClosed`) is `DeclUniformRunJ.lean`.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam BinderMeta
  ConstantInfo ConstantVal IndCaps RecRule ProjTable EnvExt EtaFamiliesClosed
  BlockShape BlockParts MemberShape RecShape NestCtx NestFieldKind NestCtorNf
  TargetMajor ClassRead AuxClassEntry ClassCtor ClassGen
  blockParts? blockRawRec blockCapsAt consBlockInds consBlockCtors
  consBlockRecsBare consBlockRecsT tgtStoredRules blockElimOnlyAtZero
  blockNestedBit structCtorResidOk structProjBodies structProjGuards
  projFnName projTableName reservedBasisNames openPisAtFvars)

/-! ## Covariant morphisms on `(J, W)` -/

/-- Covariant morphism between `(J₁, W₁)` and `(J₂, W₂)` (all six relational
judgements used by uniform inductive blocks). -/
structure JudgeWHom (J₁ : Judgements md) (W₁ : Env md → Nat → Expr md → Expr md → Prop)
    (J₂ : Judgements md) (W₂ : Env md → Nat → Expr md → Expr md → Prop) : Prop where
  annot : ∀ {env d e e'}, J₁.annot env d e e' → J₂.annot env d e e'
  infer : ∀ {env d e t}, J₁.infer env d e t → J₂.infer env d e t
  defeq : ∀ {env d a b}, J₁.defeq env d a b → J₂.defeq env d a b
  sort : ∀ {env d t u}, J₁.sort env d t u → J₂.sort env d t u
  isZero : ∀ {u}, J₁.isZero u → J₂.isZero u
  whnf : ∀ {env d e w}, W₁ env d e w → W₂ env d e w

theorem ConstantValCheckJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop}
    (hH : JudgeWHom J₁ W₁ J₂ W₂) {env : Env md} {cv cv' : ConstantVal md}
    (h : ConstantValCheckJ J₁ env cv cv') : ConstantValCheckJ J₂ env cv cv' := by
  obtain ⟨ty, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, st, u, hi, hs⟩, rfl⟩ := h
  exact ⟨ty, ⟨h1, h2, h3, h4, h5, h6, hH.annot h7, h8, h9, st, u, hH.infer hi, hH.sort hs⟩, rfl⟩

theorem StructDomsJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop}
    (hH : JudgeWHom J₁ W₁ J₂ W₂) {env : Env md} {off : Nat} {fvs doms : List (Expr md)} {n : Nat}
    (h : StructDomsJ J₁ env off fvs doms n) : StructDomsJ J₂ env off fvs doms n :=
  fun i hi =>
    let ⟨a, b, ha, hb, hd⟩ := h i hi
    ⟨a, b, ha, hb, hH.defeq hd⟩

theorem FieldSortsJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop}
    (hH : JudgeWHom J₁ W₁ J₂ W₂) {env : Env md} {isProp large : Bool} {s : Level}
    {nP : Nat} {fvs idxArgs : List (Expr md)} {n : Nat} {sorts : List Level}
    (h : FieldSortsJ J₁ env isProp large s nP fvs idxArgs n sorts) :
    FieldSortsJ J₂ env isProp large s nP fvs idxArgs n sorts := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, hfv, hs, hinf, hsort, hle, hsub⟩ := h.2 i hi
  exact ⟨fv, ty, u, hfv, hs, hH.infer hinf, hH.sort hsort, hle, hsub⟩

/-! ## Field sorts with Gate G5 subsingleton flag -/

/-- Per-field universe bounds (enforced when `!isProp`) plus exact Gate G5
subsingleton tracking (`sub = true → ∀ j, Level.isZero u_j ∨ idxArgs.contains fv_j`). -/
def BlockFieldSortsJ (J : Judgements md) (env : Env md) (isProp : Bool) (s : Level)
    (nP : Nat) (fvs idxArgs : List (Expr md)) (n : Nat) (sorts : List Level) (sub : Bool) : Prop :=
  sorts.length = n ∧
  ∀ i, i < n → ∃ (fv ty : Expr md) (u : Level),
    fvs[i]? = some fv ∧ sorts[i]? = some u ∧
    J.infer env (nP + i) fv.fvarTypeD ty ∧
    J.sort env (nP + i) ty u ∧
    (isProp = false → ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ s) ∧
    (sub = true → Level.isZero u = true ∨ idxArgs.contains fv = true)

theorem BlockFieldSortsJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop}
    (hH : JudgeWHom J₁ W₁ J₂ W₂) {env : Env md} {isProp : Bool} {s : Level}
    {nP : Nat} {fvs idxArgs : List (Expr md)} {n : Nat} {sorts : List Level} {sub : Bool}
    (h : BlockFieldSortsJ J₁ env isProp s nP fvs idxArgs n sorts sub) :
    BlockFieldSortsJ J₂ env isProp s nP fvs idxArgs n sorts sub := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, hfv, hs, hinf, hsort, hle, hsub⟩ := h.2 i hi
  exact ⟨fv, ty, u, hfv, hs, hH.infer hinf, hH.sort hsort, hle, hsub⟩

/-! ## Carried normal-form positivity derivations (`PosFieldRunJ`, `PosTeleRunJ`) -/

/-- Minimal positivity context (model-free copy of `Model.Uniform.PosCtx`). -/
structure PosCtxJ (md : Mode) where
  names : List (Key md)
  nP : Nat
  nIdxs : List Nat
  sort : Level

def PosCtxJ.k (ctx : PosCtxJ md) : Nat := ctx.names.length
def PosCtxJ.hi (ctx : PosCtxJ md) : Nat := ctx.nP + ctx.names.length

/-- Look up hole `i ≥ nP` in a hole-image list `imgs`. -/
def holeImgFn (nP : Nat) (imgs : List (Expr md)) (i : Nat) : Option (Expr md) :=
  if nP ≤ i then imgs[i - nP]? else none

/-- Root-frame hole images: each block member applied to the block's level params and `params`. -/
def rootHoleImgs (names : List (Key md)) (lps : List LevelParam) (params : List (Expr md)) :
    List (Expr md) :=
  names.map fun nm => Expr.mkAppN (.const nm (lps.map .param)) params

mutual

/-- Carried normal-form positivity derivation for one field domain over `(J, W)`,
including nested containers (`.cont`) with their complete recursive container-frame
derivations. Parameterized by `rootImgs` (the root-frame hole readbacks) and `inTbl`
(membership in the walked normal-form table); indexed by `holeKeys : List (Key md × Nat)`
and `holeImgs : List (Expr md)` (the parallel `(cname, nPc)` keys and readback images of
`rootHoles ++ prog.reverse`; `hi = ctx.nP + holeKeys.length`). -/
inductive PosFieldRunJ (J : Judgements md) (W : Env md → Nat → Expr md → Expr md → Prop)
    (env : Env md) (ctx : PosCtxJ md) (rootImgs : List (Expr md))
    (inTbl : NestCtorNf md → Prop) :
    List (Key md × Nat) → List (Expr md) → Nat → Expr md → Expr md → Prop where
  | const {holeKeys : List (Key md × Nat)} {holeImgs : List (Expr md)} {dep : Nat} {e w : Expr md} :
      (e = w ∨ W env dep e w) →
      w.memberFree ctx.names = true →
      w.noFvarIn ctx.nP (ctx.nP + holeKeys.length) = true →
      PosFieldRunJ J W env ctx rootImgs inTbl holeKeys holeImgs dep e w
  | pi {holeKeys : List (Key md × Nat)} {holeImgs : List (Expr md)} {dep : Nat}
      {e dom body bodyNf : Expr md} {mb : BinderMeta} :
      W env dep e (.forallE dom body mb) →
      dom.memberFree ctx.names = true →
      dom.noFvarIn ctx.nP (ctx.nP + holeKeys.length) = true →
      PosFieldRunJ J W env ctx rootImgs inTbl holeKeys holeImgs (dep + 1)
        (body.instantiate1 (.fvar dep dom)) bodyNf →
      PosFieldRunJ J W env ctx rootImgs inTbl holeKeys holeImgs dep e
        (.forallE dom (bodyNf.abstract1 dep) mb)
  | hole {holeKeys : List (Key md × Nat)} {holeImgs : List (Expr md)} {dep i : Nat}
      {e hty : Expr md} {args : List (Expr md)} {C : Key md} {nPc : Nat} :
      W env dep e (Expr.mkAppN (.fvar i hty) args) →
      ctx.nP ≤ i →
      holeKeys[i - ctx.nP]? = some (C, nPc) →
      args.length + nPc = (match env.find? C with
        | some (.indInfo cv _) => cv.type.piBinders.1.length
        | _ => 0) →
      (∀ a ∈ args, a.memberFree ctx.names = true ∧
        a.noFvarIn ctx.nP (ctx.nP + holeKeys.length) = true) →
      PosFieldRunJ J W env ctx rootImgs inTbl holeKeys holeImgs dep e
        (Expr.mkAppN (.fvar i hty) args)
  | cont {holeKeys wpKeys : List (Key md × Nat)} {holeImgs wpImgs : List (Expr md)}
      {dep nPc : Nat} {e : Expr md} {C : Key md} {cvC : ConstantVal md} {caps : IndCaps md}
      {us : List Level} {pArgs iArgs : List (Expr md)}
      {grp : List (Key md × Expr md)} {ctors : List (ConstantVal md × Nat)} :
      W env dep e (Expr.mkAppN (.const C us) (pArgs ++ iArgs)) →
      env.find? C = some (.indInfo cvC caps) →
      C ≠ Ix.Kernel.quotName →
      ctx.names.contains C = false →
      pArgs.length = nPc →
      us.length = cvC.levelParams.length →
      (∀ a ∈ iArgs, a.memberFree ctx.names = true ∧
        a.noFvarIn ctx.nP (ctx.nP + holeKeys.length) = true) →
      (∀ d ∈ pArgs, d.bvarB = 0 ∧ d.fvarB ≤ ctx.nP + holeKeys.length) →
      ((wpKeys = holeKeys ∧ wpImgs = holeImgs) ∨
        (wpKeys = ctx.names.map (·, ctx.nP) ∧ wpImgs = rootImgs)) →
      (∀ d ∈ pArgs, d.fvarB ≤ ctx.nP + wpKeys.length) →
      (∃ C₀ cvC₀ caps₀, env.find? C₀ = some (.indInfo cvC₀ caps₀) ∧
        C ∈ grp.map (·.1) ∧
        grp.map (·.1) = C₀ :: ((caps₀.all.eraseDups).filter (· != C₀))) →
      (∀ (i : Nat) (hi : i < grp.length), ∃ cvM capsM sM ibs,
        env.find? grp[i].1 = some (.indInfo cvM capsM) ∧
        us.length = cvM.levelParams.length ∧
        Ix.Kernel.instPisWith pArgs (cvM.type.instantiateLevelParams cvM.levelParams us) =
          some grp[i].2 ∧
        grp[i].2.piBinders = (ibs, .sort sM) ∧
        (∀ b ∈ ibs, b.1.memberFree ctx.names = true ∧
          b.1.noFvarIn ctx.nP (ctx.nP + wpKeys.length) = true) ∧
        (∀ φ : LevelParam → Nat, Level.eval φ sM = Level.eval φ ctx.sort)) →
      (∀ g ∈ grp, ∀ cn ∈ (match env.find? g.1 with | some (.indInfo _ capsM) => capsM.ctors | _ => []),
        ∀ cvCj nFj, env.find? cn = some (.ctorInfo cvCj nPc nFj) →
          Ix.Kernel.nestCtorEntry g.1 (.ctorInfo cvCj nPc nFj) = some (cvCj, nPc, nFj) →
          (cvCj, nFj) ∈ ctors) →
      (∀ c ∈ ctors, PosContCtorRunJ J W env ctx rootImgs inTbl wpKeys wpImgs nPc us pArgs grp c) →
      (∃ csC, caps.ctors.mapM (fun n => (env.find? n).bind (Ix.Kernel.nestCtorEntry C)) = some csC ∧
        (match csC with
          | [] => nPc = caps.nparams
          | (_, nPc', _) :: _ => nPc' = nPc) ∧
        (∀ g ∈ grp, ∀ cvM capsM, env.find? g.1 = some (.indInfo cvM capsM) →
          ∀ cn ∈ capsM.ctors, ∃ cvCj nPc' nFj,
            env.find? cn = some (.ctorInfo cvCj nPc' nFj) ∧
            Ix.Kernel.nestCtorEntry g.1 (.ctorInfo cvCj nPc' nFj) = some (cvCj, nPc', nFj))) →
      (∃ (iC : Nat) (hiC : iC < grp.length), grp[iC].1 = C ∧
        iArgs.length = grp[iC].2.piBinders.1.length) →
      (∃ tyF, J.infer env (ctx.nP + wpKeys.length)
        (Expr.mkAppN (.const (grp.headD default).1 us) pArgs) tyF) →
      PosFieldRunJ J W env ctx rootImgs inTbl holeKeys holeImgs dep e
        (Expr.mkAppN (.const C us) (pArgs ++ iArgs))

/-- One container-frame constructor walked inside `PosFieldRunJ.cont`: its canonical
crest at the frame's holes, typed and sorted at the frame depth, with its carried
telescope derivation and membership of its read-back normal form in `inTbl`. -/
inductive PosContCtorRunJ (J : Judgements md) (W : Env md → Nat → Expr md → Expr md → Prop)
    (env : Env md) (ctx : PosCtxJ md) (rootImgs : List (Expr md))
    (inTbl : NestCtorNf md → Prop) :
    List (Key md × Nat) → List (Expr md) → Nat → List Level → List (Expr md) →
      List (Key md × Expr md) → ConstantVal md × Nat → Prop where
  | mk {wpKeys : List (Key md × Nat)} {wpImgs : List (Expr md)} {nPc : Nat}
      {us : List Level} {pArgs : List (Expr md)} {grp : List (Key md × Expr md)}
      {c : ConstantVal md × Nat} {crest tyC : Expr md} {sC : Level}
      {ords : List Bool} {domNfs : List (Expr md)} {absBms : List BinderMeta}
      {idx : Nat} {hty : Expr md} {resArgs : List (Expr md)} :
      Ix.Kernel.nestCrest (grp.map (·.1)) us pArgs
        (grp.mapIdx fun i (_, ty) => Expr.fvar (ctx.nP + wpKeys.length + i) ty)
        (c.1.type.instantiateLevelParams c.1.levelParams us) = some crest →
      J.infer env (ctx.nP + wpKeys.length + grp.length) crest tyC →
      J.sort env (ctx.nP + wpKeys.length + grp.length) tyC sC →
      PosTeleRunJ J W env ctx rootImgs inTbl
        (wpKeys ++ grp.map fun g => (g.1, nPc))
        (wpImgs ++ grp.map fun g =>
          Expr.mkAppN (.const g.1 us) (pArgs.map (·.replaceFVarsMemo (holeImgFn ctx.nP wpImgs))))
        (ctx.nP + wpKeys.length + grp.length) c.2 0 crest ords domNfs idx hty resArgs →
      (∀ d ∈ domNfs, d.memberFree ctx.names = true) →
      (∀ r ∈ resArgs, r.memberFree ctx.names = true) →
      absBms.length = c.2 →
      inTbl ⟨c.1.name, us,
        pArgs.map (·.replaceFVarsMemo (holeImgFn ctx.nP wpImgs)),
        (Ix.Kernel.closeTelescope (domNfs.zip absBms)
          (ctx.nP + wpKeys.length + grp.length)
          (Expr.mkAppN (.fvar idx hty) resArgs)).replaceFVarsMemo
            (holeImgFn ctx.nP (wpImgs ++ grp.map fun g =>
              Expr.mkAppN (.const g.1 us)
                (pArgs.map (·.replaceFVarsMemo (holeImgFn ctx.nP wpImgs)))))⟩ →
      PosContCtorRunJ J W env ctx rootImgs inTbl wpKeys wpImgs nPc us pArgs grp c

/-- Carried normal-form positivity derivation for a constructor telescope of `nF`
fields over `(J, W)` (indices: `holeKeys holeImgs base nF j cur ords domNfs idx hty resArgs`).
Mirrors `Model.Uniform.PosTeleD` and `Positivity.nestCtors` (fields peeled
syntactically; U4 on the carried post-walk normal forms). -/
inductive PosTeleRunJ (J : Judgements md) (W : Env md → Nat → Expr md → Expr md → Prop)
    (env : Env md) (ctx : PosCtxJ md) (rootImgs : List (Expr md))
    (inTbl : NestCtorNf md → Prop) :
    List (Key md × Nat) → List (Expr md) → Nat → Nat → Nat → Expr md → List Bool →
      List (Expr md) → Nat → Expr md → List (Expr md) → Prop where
  | nil {holeKeys : List (Key md × Nat)} {holeImgs : List (Expr md)} {base j i : Nat}
      {cur hty : Expr md} {resArgs : List (Expr md)} :
      cur = Expr.mkAppN (.fvar i hty) resArgs →
      (∀ a ∈ resArgs, a.memberFree ctx.names = true ∧
        a.noFvarIn ctx.nP (ctx.nP + holeKeys.length) = true) →
      PosTeleRunJ J W env ctx rootImgs inTbl holeKeys holeImgs base 0 j cur [] [] i hty resArgs
  | cons {holeKeys : List (Key md × Nat)} {holeImgs : List (Expr md)} {base nF j i : Nat}
      {cur dom body domNf hty : Expr md} {mb : BinderMeta} {ord : Bool} {ords : List Bool}
      {restNfs resArgs : List (Expr md)} :
      cur = .forallE dom body mb →
      PosFieldRunJ J W env ctx rootImgs inTbl holeKeys holeImgs (base + j) dom domNf →
      (ord = true → domNf.memberFree ctx.names = true ∧
        domNf.noFvarIn ctx.nP (ctx.nP + holeKeys.length) = true) →
      (ord = false →
        (∀ nf ∈ restNfs, nf.noFvarIn (base + j) (base + j + 1) = true) ∧
        (∀ a ∈ resArgs, a.noFvarIn (base + j) (base + j + 1) = true)) →
      PosTeleRunJ J W env ctx rootImgs inTbl holeKeys holeImgs base nF (j + 1)
        (body.instantiate1 (.fvar (base + j) dom)) ords restNfs i hty resArgs →
      PosTeleRunJ J W env ctx rootImgs inTbl holeKeys holeImgs base (nF + 1) j cur
        (ord :: ords) (domNf :: restNfs) i hty resArgs

end

mutual

theorem PosFieldRunJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop}
    (hH : JudgeWHom J₁ W₁ J₂ W₂) {env : Env md} {ctx : PosCtxJ md}
    {rootImgs : List (Expr md)} {inTbl : NestCtorNf md → Prop}
    {holeKeys : List (Key md × Nat)} {holeImgs : List (Expr md)} {dep : Nat} {e nf : Expr md} :
    PosFieldRunJ J₁ W₁ env ctx rootImgs inTbl holeKeys holeImgs dep e nf →
    PosFieldRunJ J₂ W₂ env ctx rootImgs inTbl holeKeys holeImgs dep e nf
  | .const hw hmf hnf =>
    .const (hw.elim Or.inl (fun w => Or.inr (hH.whnf w))) hmf hnf
  | .pi hw hmf hnf hb =>
    .pi (hH.whnf hw) hmf hnf (PosFieldRunJ.mapJW hH hb)
  | .hole hw hlo hmem hlen hargs =>
    .hole (hH.whnf hw) hlo hmem hlen hargs
  | .cont hw hf hnq hnc hnp hl hiargs hpargs hwp hpf hgrp hgm hcm hct hnpc har hinf =>
    .cont (hH.whnf hw) hf hnq hnc hnp hl hiargs hpargs hwp hpf hgrp hgm hcm
      (fun c hc => PosContCtorRunJ.mapJW hH (hct c hc)) hnpc har
      (let ⟨t, ht⟩ := hinf; ⟨t, hH.infer ht⟩)

theorem PosContCtorRunJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop}
    (hH : JudgeWHom J₁ W₁ J₂ W₂) {env : Env md} {ctx : PosCtxJ md}
    {rootImgs : List (Expr md)} {inTbl : NestCtorNf md → Prop}
    {wpKeys : List (Key md × Nat)} {wpImgs : List (Expr md)} {nPc : Nat}
    {us : List Level} {pArgs : List (Expr md)}
    {grp : List (Key md × Expr md)} {c : ConstantVal md × Nat} :
    PosContCtorRunJ J₁ W₁ env ctx rootImgs inTbl wpKeys wpImgs nPc us pArgs grp c →
    PosContCtorRunJ J₂ W₂ env ctx rootImgs inTbl wpKeys wpImgs nPc us pArgs grp c
  | .mk hcr hinf hsr hpt hdm hrm hbl htbl =>
    .mk hcr (hH.infer hinf) (hH.sort hsr) (PosTeleRunJ.mapJW hH hpt) hdm hrm hbl htbl

theorem PosTeleRunJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop}
    (hH : JudgeWHom J₁ W₁ J₂ W₂) {env : Env md} {ctx : PosCtxJ md}
    {rootImgs : List (Expr md)} {inTbl : NestCtorNf md → Prop}
    {holeKeys : List (Key md × Nat)} {holeImgs : List (Expr md)} {base nF j i : Nat}
    {cur hty : Expr md} {ords : List Bool} {domNfs resArgs : List (Expr md)} :
    PosTeleRunJ J₁ W₁ env ctx rootImgs inTbl holeKeys holeImgs base nF j cur ords domNfs i hty resArgs →
    PosTeleRunJ J₂ W₂ env ctx rootImgs inTbl holeKeys holeImgs base nF j cur ords domNfs i hty resArgs
  | .nil heq hargs => .nil heq hargs
  | .cons hcur hfd hord hnu hrest =>
    .cons hcur (PosFieldRunJ.mapJW hH hfd) hord hnu (PosTeleRunJ.mapJW hH hrest)

end

mutual

theorem PosFieldRunJ.monoTbl {J : Judgements md}
    {W : Env md → Nat → Expr md → Expr md → Prop}
    {env : Env md} {ctx : PosCtxJ md} {rootImgs : List (Expr md)}
    {inTbl₁ inTbl₂ : NestCtorNf md → Prop} (hsub : ∀ e, inTbl₁ e → inTbl₂ e)
    {holeKeys : List (Key md × Nat)} {holeImgs : List (Expr md)} {dep : Nat} {e nf : Expr md} :
    PosFieldRunJ J W env ctx rootImgs inTbl₁ holeKeys holeImgs dep e nf →
    PosFieldRunJ J W env ctx rootImgs inTbl₂ holeKeys holeImgs dep e nf
  | .const hw hmf hnf => .const hw hmf hnf
  | .pi hw hmf hnf hb => .pi hw hmf hnf (PosFieldRunJ.monoTbl hsub hb)
  | .hole hw hlo hmem hlen hargs => .hole hw hlo hmem hlen hargs
  | .cont hw hf hnq hnc hnp hl hiargs hpargs hwp hpf hgrp hgm hcm hct hnpc har hinf =>
    .cont hw hf hnq hnc hnp hl hiargs hpargs hwp hpf hgrp hgm hcm
      (fun c hc => PosContCtorRunJ.monoTbl hsub (hct c hc)) hnpc har hinf

theorem PosContCtorRunJ.monoTbl {J : Judgements md}
    {W : Env md → Nat → Expr md → Expr md → Prop}
    {env : Env md} {ctx : PosCtxJ md} {rootImgs : List (Expr md)}
    {inTbl₁ inTbl₂ : NestCtorNf md → Prop} (hsub : ∀ e, inTbl₁ e → inTbl₂ e)
    {wpKeys : List (Key md × Nat)} {wpImgs : List (Expr md)} {nPc : Nat}
    {us : List Level} {pArgs : List (Expr md)}
    {grp : List (Key md × Expr md)} {c : ConstantVal md × Nat} :
    PosContCtorRunJ J W env ctx rootImgs inTbl₁ wpKeys wpImgs nPc us pArgs grp c →
    PosContCtorRunJ J W env ctx rootImgs inTbl₂ wpKeys wpImgs nPc us pArgs grp c
  | .mk hcr hinf hsr hpt hdm hrm hbl htbl =>
    .mk hcr hinf hsr (PosTeleRunJ.monoTbl hsub hpt) hdm hrm hbl (hsub _ htbl)

theorem PosTeleRunJ.monoTbl {J : Judgements md}
    {W : Env md → Nat → Expr md → Expr md → Prop}
    {env : Env md} {ctx : PosCtxJ md} {rootImgs : List (Expr md)}
    {inTbl₁ inTbl₂ : NestCtorNf md → Prop} (hsub : ∀ e, inTbl₁ e → inTbl₂ e)
    {holeKeys : List (Key md × Nat)} {holeImgs : List (Expr md)} {base nF j i : Nat}
    {cur hty : Expr md} {ords : List Bool} {domNfs resArgs : List (Expr md)} :
    PosTeleRunJ J W env ctx rootImgs inTbl₁ holeKeys holeImgs base nF j cur ords domNfs i hty resArgs →
    PosTeleRunJ J W env ctx rootImgs inTbl₂ holeKeys holeImgs base nF j cur ords domNfs i hty resArgs
  | .nil heq hargs => .nil heq hargs
  | .cons hcur hfd hord hnu hrest =>
    .cons hcur (PosFieldRunJ.monoTbl hsub hfd) hord hnu (PosTeleRunJ.monoTbl hsub hrest)

end

/-! ## Stage records (strictly proof-only `Prop` structures) -/

/-- Stage 1 (`checkBlockInds`): every member's former checked, parameter domains
and result sorts agreed pairwise, and all `k` formers consed at `isRec`. -/
structure BlockIndsRunJ (J : Judgements md) (env : Env md) (p₀ : BlockParts md)
    (isRec : Bool) (env₁ : Env md) (cvTas : List (ConstantVal md))
    (sorts : List Level) (p₁ : BlockShape md) : Prop where
  k_pos : 0 < p₀.members.length
  len_eq : cvTas.length = p₀.members.length
  sorts_len : sorts.length = p₀.members.length
  head_sort : p₁ = p₀.toBlockShape.withSort (sorts.headD .zero)
  members_ok : ∀ (i : Nat) (ms : MemberShape md) (cvTa : ConstantVal md) (s : Level),
    p₀.members[i]? = some ms → cvTas[i]? = some cvTa → sorts[i]? = some s →
    ∃ rawTy bs,
      ConstantValCheckJ J env ⟨ms.cvT.name, ms.cvT.levelParams, rawTy⟩ cvTa ∧
      cvTa.type.stripPis (p₀.nP + ms.nIdx) = some (bs, .sort s) ∧
      (∀ φ : LevelParam → Nat, Level.eval φ s = Level.eval φ (sorts.headD .zero))
  agree_doms : ∀ (i : Nat) (cvTa0 cvTa : ConstantVal md),
    cvTas[0]? = some cvTa0 → cvTas[i]? = some cvTa → 0 < i →
    ∃ tq0 tq,
      openPisAtFvars p₀.nP cvTa0.type 0 = some tq0 ∧
      openPisAtFvars p₀.nP cvTa.type 0 = some tq ∧
      tq.1.length = tq0.1.length ∧
      StructDomsJ J env 0 tq.1 (tq0.1.map Expr.fvarTypeD) p₀.nP
  env_eq : env₁ = consBlockInds p₁ isRec cvTas 0 env

theorem BlockIndsRunJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop}
    (hH : JudgeWHom J₁ W₁ J₂ W₂) {env env₁ : Env md} {p₀ : BlockParts md}
    {isRec : Bool} {cvTas : List (ConstantVal md)} {sorts : List Level} {p₁ : BlockShape md}
    (h : BlockIndsRunJ J₁ env p₀ isRec env₁ cvTas sorts p₁) :
    BlockIndsRunJ J₂ env p₀ isRec env₁ cvTas sorts p₁ where
  k_pos := h.k_pos
  len_eq := h.len_eq
  sorts_len := h.sorts_len
  head_sort := h.head_sort
  members_ok := fun i ms cvTa s hm hc hs =>
    let ⟨rawTy, bs, hccv, hst, hev⟩ := h.members_ok i ms cvTa s hm hc hs
    ⟨rawTy, bs, hccv.mapJW hH, hst, hev⟩
  agree_doms := fun i cvTa0 cvTa h0 hi hpos =>
    let ⟨tq0, tq, hq0, hq, hlen, hdoms⟩ := h.agree_doms i cvTa0 cvTa h0 hi hpos
    ⟨tq0, tq, hq0, hq, hlen, hdoms.mapJW hH⟩
  env_eq := h.env_eq

/-- Stage 1b (`checkBlockCtors`): one constructor checked at `env₁` (annotated
as declared, pre-block & member-free index args, field sorts + Gate G5 flag). -/
def BlockCtorRunJ (J : Judgements md) (env₀ env₁ : Env md) (p : BlockShape md)
    (ms : MemberShape md) (cvTa : ConstantVal md) (cvC : ConstantVal md) (nF : Nat)
    (cvCa : ConstantVal md) (sorts : List Level) (sub : Bool) : Prop :=
  ConstantValCheckJ J env₁ cvC cvCa ∧
  (∃ cbs cbody, cvCa.type.stripPis (p.nP + nF) = some (cbs, cbody) ∧
    structCtorResidOk ms.cvT.name p.lps p.nP nF ms.nIdx cbody = true) ∧
  ∃ cq tq xq,
    openPisAtFvars p.nP cvCa.type 0 = some cq ∧
    openPisAtFvars p.nP cvTa.type 0 = some tq ∧
    StructDomsJ J env₁ 0 cq.1 (tq.1.map Expr.fvarTypeD) p.nP ∧
    openPisAtFvars nF cq.2 p.nP = some xq ∧
    xq.2.getAppFn = Expr.const ms.cvT.name (p.lps.map .param) ∧
    xq.2.getAppArgs.take p.nP = cq.1 ∧
    xq.2.getAppArgs.length = p.nP + ms.nIdx ∧
    (∀ x ∈ xq.1, x.fvarTypeD.constsResolve env₁ = true) ∧
    (∀ e ∈ xq.2.getAppArgs.drop p.nP,
      e.constsResolve env₀ = true ∧ e.memberFree p.memberNames = true) ∧
    BlockFieldSortsJ J env₁ p.isProp p.resSort p.nP xq.1 (xq.2.getAppArgs.drop p.nP) nF sorts sub

theorem BlockCtorRunJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop}
    (hH : JudgeWHom J₁ W₁ J₂ W₂) {env₀ env₁ : Env md} {p : BlockShape md}
    {ms : MemberShape md} {cvTa cvC cvCa : ConstantVal md} {nF : Nat}
    {sorts : List Level} {sub : Bool}
    (h : BlockCtorRunJ J₁ env₀ env₁ p ms cvTa cvC nF cvCa sorts sub) :
    BlockCtorRunJ J₂ env₀ env₁ p ms cvTa cvC nF cvCa sorts sub := by
  obtain ⟨hccv, hres, cq, tq, xq, hcq, htq, hdoms, hxq, hfn, htk, hlen, hfd, hidx, hsorts⟩ := h
  exact ⟨hccv.mapJW hH, hres, cq, tq, xq, hcq, htq, hdoms.mapJW hH, hxq, hfn, htk, hlen, hfd, hidx,
    hsorts.mapJW hH⟩

/-- Stage 1b across all members and their constructors. -/
def BlockCtorsRunJ (J : Judgements md) (env₀ env₁ : Env md) (p : BlockShape md)
    (cvTas : List (ConstantVal md)) (ctorsAs : List (List (ConstantVal md × Nat)))
    (sortsss : List (List (List Level))) (allSub : Bool) : Prop :=
  ctorsAs.length = p.members.length ∧
  sortsss.length = p.members.length ∧
  ∀ (mi : Nat) (ms : MemberShape md) (cvTa : ConstantVal md)
    (csA : List (ConstantVal md × Nat)) (ss : List (List Level)),
    p.members[mi]? = some ms → cvTas[mi]? = some cvTa →
    ctorsAs[mi]? = some csA → sortsss[mi]? = some ss →
    csA.length = ms.ctors.length ∧ ss.length = ms.ctors.length ∧
    ∀ (ci : Nat) (c : ConstantVal md × Nat) (cA : ConstantVal md × Nat) (sorts : List Level),
      ms.ctors[ci]? = some c → csA[ci]? = some cA → ss[ci]? = some sorts →
      cA.2 = c.2 ∧ ∃ sub, (allSub = true → sub = true) ∧
        BlockCtorRunJ J env₀ env₁ p ms cvTa c.1 c.2 cA.1 sorts sub

theorem BlockCtorsRunJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop}
    (hH : JudgeWHom J₁ W₁ J₂ W₂) {env₀ env₁ : Env md} {p : BlockShape md}
    {cvTas : List (ConstantVal md)} {ctorsAs : List (List (ConstantVal md × Nat))}
    {sortsss : List (List (List Level))} {allSub : Bool}
    (h : BlockCtorsRunJ J₁ env₀ env₁ p cvTas ctorsAs sortsss allSub) :
    BlockCtorsRunJ J₂ env₀ env₁ p cvTas ctorsAs sortsss allSub := by
  refine ⟨h.1, h.2.1, fun mi ms cvTa csA ss hm ht hc hs => ?_⟩
  obtain ⟨hl1, hl2, hall⟩ := h.2.2 mi ms cvTa csA ss hm ht hc hs
  refine ⟨hl1, hl2, fun ci c cA sorts hmc hcc hsc => ?_⟩
  obtain ⟨hnf, sub, hsub, hcr⟩ := hall ci c cA sorts hmc hcc hsc
  exact ⟨hnf, sub, hsub, hcr.mapJW hH⟩

/-- Stage 2a (`checkBlockIdxSorts`): every member's index binder sorts. -/
def BlockIdxSortsRunJ (J : Judgements md) (env₁ : Env md) (p : BlockShape md)
    (cvTas : List (ConstantVal md)) (isortss : List (List Level)) : Prop :=
  isortss.length = p.members.length ∧
  ∀ (mi : Nat) (ms : MemberShape md) (cvTa : ConstantVal md) (isorts : List Level),
    p.members[mi]? = some ms → cvTas[mi]? = some cvTa → isortss[mi]? = some isorts →
    ∃ tq, openPisAtFvars (p.nP + ms.nIdx) cvTa.type 0 = some tq ∧
      FieldSortsJ J env₁ true false p.resSort p.nP (tq.1.drop p.nP) [] ms.nIdx isorts

theorem BlockIdxSortsRunJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop}
    (hH : JudgeWHom J₁ W₁ J₂ W₂) {env₁ : Env md} {p : BlockShape md}
    {cvTas : List (ConstantVal md)} {isortss : List (List Level)}
    (h : BlockIdxSortsRunJ J₁ env₁ p cvTas isortss) :
    BlockIdxSortsRunJ J₂ env₁ p cvTas isortss := by
  refine ⟨h.1, fun mi ms cvTa isorts hm ht hi => ?_⟩
  obtain ⟨tq, hq, hfs⟩ := h.2 mi ms cvTa isorts hm ht hi
  exact ⟨tq, hq, hfs.mapJW hH⟩

/-- Stage 2c (`checkBlockTables`): deterministic projection table extension for
every 1-constructor, 0-index member (`off = 1`). -/
inductive BlockTablesRunJ (p : BlockShape md) :
    List (MemberShape md × List (ConstantVal md × Nat) × List (List Level)) →
    Env md → Env md → Prop where
  | nil {env : Env md} : BlockTablesRunJ p [] env env
  | cons_table {ms : MemberShape md} {cA : ConstantVal md × Nat} {sorts : List Level}
      {rest : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
      {env env' : Env md} {bodies : Array (Expr md)} :
      ms.nIdx = 0 →
      structProjBodies ms.cvT.name p.nP cA.2 cA.1.type = some bodies →
      bodies.size = cA.2 →
      (∀ b ∈ bodies.toList, !b.hasFvar = true ∧ b.allLevelParamsDefined p.lps = true ∧
        b.constsResolve env = true ∧ b.looseBVarsBounded (p.nP + 1) = true) →
      (∀ j, j < cA.2 → env.find? (projFnName ms.cvT.name j) = none) →
      env.find? (projTableName ms.cvT.name) = none →
      BlockTablesRunJ p rest
        ⟨.projInfo ⟨ms.cvT.name, p.lps, p.nP, cA.1.name, cA.2, p.resSort, bodies,
          structProjGuards cA.1.type p.nP cA.2 sorts, 1⟩ :: env.consts⟩ env' →
      BlockTablesRunJ p ((ms, [cA], [sorts]) :: rest) env env'
  | cons_skip {ms : MemberShape md} {ctorsA : List (ConstantVal md × Nat)}
      {sortss : List (List Level)}
      {rest : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
      {env env' : Env md} :
      (¬(ctorsA.length = 1 ∧ sortss.length = 1 ∧ ms.nIdx = 0)) →
      BlockTablesRunJ p rest env env' →
      BlockTablesRunJ p ((ms, ctorsA, sortss) :: rest) env env'

end Ix.Kernel.Semantics
