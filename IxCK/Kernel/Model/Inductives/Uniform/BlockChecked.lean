module

public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecord
public import IxCK.Kernel.Inductives.GenRec
public import IxCK.Kernel.Semantics.Inductives.DeclUniformJ
public import IxCK.Kernel.Semantics.Inductives.WrapRel
public import IxCK.Kernel.Verify.Denote.OpenVars

@[expose] public section

/-!
# Declarative checked uniform inductive block & recursor specs (`BlockChecked`)

Model-free declarative specifications over ANY `J : JudgementsW md`
(`rulesJW`, `rulesJNDW`, `runJW`) shared by:
* the host kernel uniform installer (`DeclUniformRunJ` / `BlockRun`),
* IxVM-A's checked-route refinement (`KernelModeled`), and
* the automatic ZFC model-extension proofs in `BlockSound.lean`
  (`declUniformBlockChecked_{rulesJW,rulesJNDW,runJW}`, standalone
  `declUniformRecsChecked_{rulesJW,rulesJNDW,runJW}`, and direct
  `declUniformRunJ_{rulesJW,rulesJNDW,runJW}`).

Key design points:
1. **Purely declarative over `J : JudgementsW md`**: no `checkBlock … = .ok`
   premise; every typing, reduction, sort, annotation, and definitional-equality
   step is carried as a covariant `J` judgement (with `mapJ`, `of_rulesJNDW`,
   `of_runJW`).
2. **Stage-2 nested positivity via `PosTeleD` with `.cont`**: matches
   `DeclUniformJ.PosTeleRunJ` and `PosDerivJ.PosTeleD` 1-to-1 over the block's
   root context `spec.posCtx`, supporting arbitrary nested containers (`PosFieldD.cont`),
   alias formers (via `J.defeq` to a syntactic Π-to-Sort former), and optional
   recursors (`spec.recs = []`) and projection tables (`spec.tables = []`).
3. **Standalone & in-block recursors (`UniformRecsChecked`)**:
   * `spec.recs = []` is allowed in `UniformBlockChecked` (still recording the
     block's `LfpDatum`/`LfpClause` in `EnvModelU`).
   * `UniformRecsChecked` states the exact Stage-3 recursor acceptance record
     against an arbitrary `env` already storing the block's formers and
     constructors (`envAfterCtors` inside a block, or `env` standalone):
     generated type `ConstantValCheckJ` and stream `J.defeq` at `env`, bare
     recursor rule `J.annot`/defeq at `consRecsBare spec.recs env`, `ClassGen`
     slot/class invariants, K.53′ recursive-target agreement, and Gate G5 with
     the exact per-field subsingleton criterion `Level.isZero u ∨ idxArgs.contains fv`.
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel (Mode Env Expr Key Level LevelParam BinderMeta
  ConstantInfo ConstantVal IndCaps RecRule ProjTable EnvExt
  ClassGen ClassSlot ClassCtor ClassField TargetMajor openPisAtFvars)

/-! ## Syntactic equivalence modulo display metadata, fvar types, and level/pw equivalence -/

/-- Structural expression equality modulo `BinderMeta.display`, `LetMeta`, `fvar` type
annotations, and `Level.eval` / `pwBit` equivalence. Strictly preserves `denoteMeta`
at every level valuation `φ` without needing definitional equality. -/
def ExprEqPW : Expr md → Expr md → Prop
  | .bvar i, .bvar j => i = j
  | .fvar i _, .fvar j _ => i = j
  | .sort u, .sort v => ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v
  | .const n₁ us₁, .const n₂ us₂ =>
      n₁ = n₂ ∧ us₁.length = us₂.length ∧
      ∀ φ : LevelParam → Nat, us₁.map (Level.eval φ) = us₂.map (Level.eval φ)
  | .app f₁ a₁, .app f₂ a₂ => ExprEqPW f₁ f₂ ∧ ExprEqPW a₁ a₂
  | .lam t₁ b₁ m₁, .lam t₂ b₂ m₂ =>
      ExprEqPW t₁ t₂ ∧ ExprEqPW b₁ b₂ ∧
      ∀ φ : LevelParam → Nat, Ix.Kernel.Model.pwBit φ m₁.pw = Ix.Kernel.Model.pwBit φ m₂.pw
  | .forallE t₁ b₁ m₁, .forallE t₂ b₂ m₂ =>
      ExprEqPW t₁ t₂ ∧ ExprEqPW b₁ b₂ ∧
      ∀ φ : LevelParam → Nat, Ix.Kernel.Model.pwBit φ m₁.pw = Ix.Kernel.Model.pwBit φ m₂.pw
  | .letE t₁ v₁ b₁ _, .letE t₂ v₂ b₂ _ =>
      ExprEqPW t₁ t₂ ∧ ExprEqPW v₁ v₂ ∧ ExprEqPW b₁ b₂
  | .lit l₁, .lit l₂ => l₁ = l₂
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ => s₁ = s₂ ∧ i₁ = i₂ ∧ ExprEqPW e₁ e₂
  | _, _ => False

theorem ExprEqPW.refl : ∀ e : Expr md, ExprEqPW e e
  | .bvar _ => rfl
  | .fvar _ _ => rfl
  | .sort _ => fun _ => rfl
  | .const _ _ => ⟨rfl, rfl, fun _ => rfl⟩
  | .app f a => ⟨ExprEqPW.refl f, ExprEqPW.refl a⟩
  | .lam t b _ => ⟨ExprEqPW.refl t, ExprEqPW.refl b, fun _ => rfl⟩
  | .forallE t b _ => ⟨ExprEqPW.refl t, ExprEqPW.refl b, fun _ => rfl⟩
  | .letE t v b _ => ⟨ExprEqPW.refl t, ExprEqPW.refl v, ExprEqPW.refl b⟩
  | .lit _ => rfl
  | .proj _ _ e => ⟨rfl, rfl, ExprEqPW.refl e⟩

theorem ExprEqPW.of_eq {e₁ e₂ : Expr md} (h : e₁ = e₂) : ExprEqPW e₁ e₂ :=
  h ▸ ExprEqPW.refl e₁

theorem ExprEqPW.symm {e₁ e₂ : Expr md} (h : ExprEqPW e₁ e₂) : ExprEqPW e₂ e₁ := by
  induction e₁ generalizing e₂ with
  | bvar i =>
    cases e₂ <;> first | exact False.elim h | exact Eq.symm h
  | fvar i _ =>
    cases e₂ <;> first | exact False.elim h | exact Eq.symm h
  | sort u =>
    cases e₂ <;> first | exact False.elim h | exact fun φ => Eq.symm (h φ)
  | const n us =>
    cases e₂ <;> first | exact False.elim h |
      exact ⟨Eq.symm h.1, Eq.symm h.2.1, fun φ => Eq.symm (h.2.2 φ)⟩
  | app f a ihf iha =>
    cases e₂ <;> first | exact False.elim h | exact ⟨ihf h.1, iha h.2⟩
  | lam t b m iht ihb =>
    cases e₂ <;> first | exact False.elim h |
      exact ⟨iht h.1, ihb h.2.1, fun φ => Eq.symm (h.2.2 φ)⟩
  | forallE t b m iht ihb =>
    cases e₂ <;> first | exact False.elim h |
      exact ⟨iht h.1, ihb h.2.1, fun φ => Eq.symm (h.2.2 φ)⟩
  | letE t v b _ iht ihv ihb =>
    cases e₂ <;> first | exact False.elim h | exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | lit l =>
    cases e₂ <;> first | exact False.elim h | exact Eq.symm h
  | proj s i e ihe =>
    cases e₂ <;> first | exact False.elim h | exact ⟨Eq.symm h.1, Eq.symm h.2.1, ihe h.2.2⟩

/-! ## Helper covariant maps and field-equality relations -/

theorem constantValCheckJ_mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env : Env md} {cv cv' : ConstantVal md}
    (h : ConstantValCheckJ J₁.toJudgements env cv cv') :
    ConstantValCheckJ J₂.toJudgements env cv cv' := by
  obtain ⟨ty, hrun, rfl⟩ := h
  exact ⟨ty, UniformBlockRecord.constantValRunJ_mapJ hH hrun, rfl⟩

theorem structDomsJ_mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env : Env md} {off : Nat} {fvs doms : List (Expr md)} {n : Nat}
    (h : StructDomsJ J₁.toJudgements env off fvs doms n) :
    StructDomsJ J₂.toJudgements env off fvs doms n :=
  fun i hi =>
    let ⟨a, b, ha, hb, hd⟩ := h i hi
    ⟨a, b, ha, hb, hH.defeq hd⟩

theorem sharedStructDomsJ_mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env : Env md} {fvs tfvs : List (Expr md)} {n : Nat}
    (h : SharedStructDomsJ J₁.toJudgements env fvs tfvs n) :
    SharedStructDomsJ J₂.toJudgements env fvs tfvs n :=
  fun i hi =>
    let ⟨a, b, a', ha, hb, heq, hd, hleaves⟩ := h i hi
    ⟨a, b, a', ha, hb, heq, hH.defeq hd, hleaves⟩

theorem blockFieldSortsJ_mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env : Env md} {isProp : Bool} {s : Level} {nP : Nat}
    {fvs idxArgs : List (Expr md)} {n : Nat} {sorts : List Level} {sub : Bool}
    (h : BlockFieldSortsJ J₁.toJudgements env isProp s nP fvs idxArgs n sorts sub) :
    BlockFieldSortsJ J₂.toJudgements env isProp s nP fvs idxArgs n sorts sub := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, hfv, hs, hinf, hsort, hle, hsub⟩ := h.2 i hi
  exact ⟨fv, ty, u, hfv, hs, hH.infer hinf, hH.sort hsort, hle, hsub⟩

/-- Root hole targets `[T_0.{lps} g.params, ..., T_{k-1}.{lps} g.params]` for a block. -/
def rootMemberTargets (spec : UniformBlockSpec md) (g : ClassGen md) : List (Expr md) :=
  (List.range spec.members.length).map fun m =>
    Expr.mkAppN (.const (spec.memberNames.getD m default) (spec.lps.map .param)) g.params

/-- Reverse hole substitution mapping hole fvar `nP + h` back to `targets[h]?`,
and field fvar `hi + r` to `dfvs[r]?`. -/
def recNfBackMap (nP hi : Nat) (targets dfvs : List (Expr md)) (i : Nat) : Option (Expr md) :=
  if i < nP then none
  else if i < hi then targets[i - nP]?
  else dfvs[i - hi]?

/-- Container-frame hole targets obtained by extending `targetsBase` with the back-substituted
applications `gN.{us} (pArgs.map backSub)` for each member `gN ∈ grpNames`. -/
def recContTargets (nP hi : Nat) (targetsBase : List (Expr md)) (us : List Level)
    (pArgs : List (Expr md)) (grpNames : List (Key md)) : List (Expr md) :=
  let pArgsBack := pArgs.map (uReplaceFVars (recNfBackMap nP hi targetsBase []))
  targetsBase ++ grpNames.map (fun gN => Expr.mkAppN (.const gN us) pArgsBack)

/-- Every free-variable leaf `(i, ty)` of `e` indexes into `fvs` with matching type annotation
`ty = fvs[i].fvarTypeD`, ensuring `CtxOk` and `Rules.Frame` for `J.defeq` / `J.infer`. -/
def FvarLeavesMatch (fvs : List (Expr md)) (e : Expr md) : Prop :=
  ∀ l ∈ e.fvarLeaves, ∃ fv, fvs[l.1]? = some fv ∧ l.2 = fv.fvarTypeD

/-- Class-parameter agreement (`ClassMatchJ` in `BlockChecked` spelling): universe levels
agree at every valuation `φ`, and parameter arguments agree pairwise either via `ExprEqPW`
or via `J.defeq` at `spec.nP + k` with root members abstracted to `targetHoles memberSynTys`
(carrying `looseBVarsBounded 0` and `FvarLeavesMatch params` on both sides of `J.defeq`). -/
def RecClassMatchJ (J : JudgementsW md) (env : Env md) (spec : UniformBlockSpec md)
    (memberSynTys params : List (Expr md)) (lvls₁ : List Level) (ds₁ : List (Expr md))
    (lvls₂ : List Level) (ds₂ : List (Expr md)) : Prop :=
  lvls₁.length = lvls₂.length ∧
  (∀ φ : LevelParam → Nat, lvls₁.map (Level.eval φ) = lvls₂.map (Level.eval φ)) ∧
  ds₁.length = ds₂.length ∧
  ∀ p, p < ds₁.length → ∃ d₁ d₂,
    ds₁[p]? = some d₁ ∧ ds₂[p]? = some d₂ ∧
    (ExprEqPW d₁ d₂ ∨
     (∃ d₂', ExprEqPW d₂ d₂' ∧
       d₁.looseBVarsBounded 0 = true ∧ FvarLeavesMatch params d₁ ∧
       d₂'.looseBVarsBounded 0 = true ∧ FvarLeavesMatch params d₂' ∧
       J.defeq env (spec.nP + spec.members.length)
         (Ix.Kernel.targetAbs spec.memberNames (spec.lps.map .param)
           (Ix.Kernel.targetHoles memberSynTys spec.nP) d₁)
         (Ix.Kernel.targetAbs spec.memberNames (spec.lps.map .param)
           (Ix.Kernel.targetHoles memberSynTys spec.nP) d₂')))

theorem RecClassMatchJ.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env : Env md} {spec : UniformBlockSpec md} {memberSynTys params : List (Expr md)}
    {lvls₁ lvls₂ : List Level} {ds₁ ds₂ : List (Expr md)}
    (h : RecClassMatchJ J₁ env spec memberSynTys params lvls₁ ds₁ lvls₂ ds₂) :
    RecClassMatchJ J₂ env spec memberSynTys params lvls₁ ds₁ lvls₂ ds₂ := by
  obtain ⟨hl1, hl2, hd1, hd2⟩ := h
  refine ⟨hl1, hl2, hd1, fun p hp => ?_⟩
  obtain ⟨d₁, d₂, h1, h2, hrel⟩ := hd2 p hp
  exact ⟨d₁, d₂, h1, h2,
    hrel.elim Or.inl
      (fun ⟨d₂', heq, hl1, hf1, hl2, hf2, hde⟩ => Or.inr ⟨d₂', heq, hl1, hf1, hl2, hf2, hH.defeq hde⟩)⟩

/-- K.53′ recursive-field agreement between a class's canonical field domain `wRef`
(from `targetPiDomsWith dfvs x.tyN`) and the back-substituted carried normal form `nfBack`
of a positivity-walked container or root constructor on a `.recursive t tele` field targeting
`ct = g.cls.getD t default`. -/
def RecFieldK53J (J : JudgementsW md) (env : Env md) (spec : UniformBlockSpec md)
    (memberSynTys params : List (Expr md)) (ct : TargetMajor md) (tele : Nat)
    (wRef nfBack : Expr md) : Prop :=
  exprMemberFree spec.memberNames nfBack = false ∧
  ∃ (teleRef : List (Expr md × BinderMeta)) (leafRef : Expr md)
    (teleW : List (Expr md × BinderMeta)) (leafW : Expr md)
    (I' : Key md) (us' : List Level),
    wRef.stripPis tele = some (teleRef, leafRef) ∧
    nfBack.stripPis tele = some (teleW, leafW) ∧
    teleW.length = teleRef.length ∧
    (∀ q, q < teleRef.length →
      ExprEqPW (teleW.getD q default).1 (teleRef.getD q default).1 ∧
      ∀ φ : LevelParam → Nat,
        Ix.Kernel.Model.pwBit φ (teleW.getD q default).2.pw =
          Ix.Kernel.Model.pwBit φ (teleRef.getD q default).2.pw) ∧
    leafW.getAppFn = .const I' us' ∧
    I' = ct.ind ∧
    leafW.getAppArgs.length = ct.nPc + ct.nIdx ∧
    leafRef.getAppArgs.length = ct.nPc + ct.nIdx ∧
    (∀ q, q < ct.nIdx →
      ExprEqPW (leafW.getAppArgs.getD (ct.nPc + q) default)
        (leafRef.getAppArgs.getD (ct.nPc + q) default)) ∧
    RecClassMatchJ J env spec memberSynTys params ct.lvls ct.ds us' (leafW.getAppArgs.take ct.nPc)

theorem RecFieldK53J.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env : Env md} {spec : UniformBlockSpec md} {memberSynTys params : List (Expr md)}
    {ct : TargetMajor md} {tele : Nat} {wRef nfBack : Expr md}
    (h : RecFieldK53J J₁ env spec memberSynTys params ct tele wRef nfBack) :
    RecFieldK53J J₂ env spec memberSynTys params ct tele wRef nfBack := by
  obtain ⟨hmf, teleRef, leafRef, teleW, leafW, I', us', h1, h2, h3, h4, h5, h6, h7, h8, h9, hcm⟩ := h
  exact ⟨hmf, teleRef, leafRef, teleW, leafW, I', us', h1, h2, h3, h4, h5, h6, h7, h8, h9, hcm.mapJ hH⟩

/-! ### Recursor-aligned positivity derivations (`RecPosFieldD` / `RecPosTeleD`)

Companion to `PosFieldD` / `PosTeleD` that projects 1-to-1 to `PosDerivJ`
(`toPosFieldD` / `toPosTeleD`) while threading a hole-to-class relation
`holeCls : Nat → Nat → Prop` (`rootHoleCls` at root / reset, extended by
`pushHoleCls` with `grpClsRel : Nat → Nat → Prop` at every `.cont` frame)
and attaching `RecClassMatchJ`, callee-class membership, and K.53′ field
agreement (`RecFieldK53J`) to every container frame reached along the walk.
Using a relation `grpClsRel` handles both strict 1-to-1 class assignment
(`fun cL c_cls => grpCls[cL]? = some c_cls`) and host `DeclUniformRunJ`
where multiple `ClassMatchJ`-equivalent auxiliary classes may share a node. -/

/-- Root hole-to-class relation for `spec.posCtx`: root hole `m < k` targets solely class `m`. -/
def rootHoleCls (k : Nat) : Nat → Nat → Prop :=
  fun m t => m < k ∧ t = m

/-- Extended hole-to-class relation after pushing a container frame onto `ctxBase`. -/
def pushHoleCls (nBase : Nat) (holeClsBase grpClsRel : Nat → Nat → Prop) :
    Nat → Nat → Prop :=
  fun m t => if m < nBase then holeClsBase m t else grpClsRel (m - nBase) t

mutual

/-- Recursor-aligned positivity derivation for a single field, tracking its callee-class
predicate `calleeCls : Nat → Prop` (`fun _ => False` on member-free leaves, `holeCls m`
on `.hole m`, `grpClsRel cC` on `.cont`) and `Π`-binder depth `tl`. -/
inductive RecPosFieldD (J : JudgementsW md) (env : Env md) (spec : UniformBlockSpec md)
    (g : ClassGen md) (memberSynTys : List (Expr md)) :
    PosCtx md → List (Expr md) → (Nat → Nat → Prop) → Nat → (Nat → Prop) → Nat →
    Expr md → Expr md → Prop where
  | constSelf {ctx : PosCtx md} {targets : List (Expr md)} {holeCls : Nat → Nat → Prop}
      {dep : Nat} {calleeCls : Nat → Prop} {e : Expr md} :
      exprMemberFree ctx.names e = true →
      exprNoFvarIn ctx.nP ctx.hi e = true →
      (∀ t, ¬ calleeCls t) →
      RecPosFieldD J env spec g memberSynTys ctx targets holeCls dep calleeCls 0 e e
  | const {ctx : PosCtx md} {targets : List (Expr md)} {holeCls : Nat → Nat → Prop}
      {dep : Nat} {calleeCls : Nat → Prop} {e w : Expr md} :
      J.whnf env dep e w →
      exprMemberFree ctx.names w = true →
      exprNoFvarIn ctx.nP ctx.hi w = true →
      (∀ t, ¬ calleeCls t) →
      RecPosFieldD J env spec g memberSynTys ctx targets holeCls dep calleeCls 0 e w
  | pi {ctx : PosCtx md} {targets : List (Expr md)} {holeCls : Nat → Nat → Prop}
      {dep : Nat} {calleeCls : Nat → Prop} {tl : Nat}
      {e dom body bodyNf : Expr md} {mb : BinderMeta} :
      J.whnf env dep e (.forallE dom body mb) →
      exprMemberFree ctx.names dom = true →
      exprNoFvarIn ctx.nP ctx.hi dom = true →
      RecPosFieldD J env spec g memberSynTys ctx targets holeCls (dep + 1) calleeCls tl
        (body.instantiate1 (.fvar dep dom)) bodyNf →
      RecPosFieldD J env spec g memberSynTys ctx targets holeCls dep calleeCls (tl + 1) e
        (.forallE dom (bodyNf.abstract1 dep) mb)
  | hole {ctx : PosCtx md} {targets : List (Expr md)} {holeCls : Nat → Nat → Prop}
      {dep m : Nat} {calleeCls : Nat → Prop} {e hty : Expr md} {args : List (Expr md)} :
      J.whnf env dep e (Expr.mkAppN (.fvar (ctx.nP + m) hty) args) →
      m < ctx.totalHoles →
      args.length = ctx.holeAr m →
      (∀ a ∈ args, exprMemberFree ctx.names a = true ∧ exprNoFvarIn ctx.nP ctx.hi a = true) →
      (∀ t, calleeCls t → holeCls m t) →
      RecPosFieldD J env spec g memberSynTys ctx targets holeCls dep calleeCls 0 e
        (Expr.mkAppN (.fvar (ctx.nP + m) hty) args)
  | cont {ctx ctxBase : PosCtx md} {targets targetsBase : List (Expr md)}
      {holeCls holeClsBase grpClsRel : Nat → Nat → Prop}
      {dep cC : Nat} {calleeCls : Nat → Prop} {e : Expr md} {C : Key md}
      {cvC : ConstantVal md} {capsC : IndCaps md}
      {us : List Level} {pArgs iArgs : List (Expr md)}
      {bs : Level} {grpNames : List (Key md)} {cIdxs : List Nat}
      {instTys : List (Expr md)} :
      ((ctxBase = ctx ∧ targetsBase = targets ∧ holeClsBase = holeCls) ∨
       (ctxBase = ctx.resetCont ∧ targetsBase = rootMemberTargets spec g ∧
         holeClsBase = rootHoleCls spec.members.length)) →
      J.whnf env dep e (Expr.mkAppN (.const C us) (pArgs ++ iArgs)) →
      env.find? C = some (.indInfo cvC capsC) →
      C ≠ Ix.Kernel.quotName →
      ctx.names.contains C = false →
      capsC.all ≠ [] →
      us.length = cvC.levelParams.length →
      pArgs.length = capsC.nparams →
      (∀ d ∈ pArgs, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow ctxBase.hi ∧
        exprMemberFree ctx.names d = true) →
      (∀ a ∈ iArgs, exprMemberFree ctx.names a = true ∧ exprNoFvarIn ctx.nP ctx.hi a = true) →
      ctx.sort = some bs →
      grpNames.Nodup →
      (∀ x, x ∈ grpNames ↔ x ∈ capsC.all) →
      cIdxs.length = grpNames.length →
      instTys.length = grpNames.length →
      cC < grpNames.length →
      grpNames.getD cC default = C →
      iArgs.length = cIdxs.getD cC 0 →
      (∀ t, calleeCls t → grpClsRel cC t) →
      (∃ tyF, J.infer env ctxBase.hi
        (Expr.mkAppN (.const (grpNames.getD 0 default) us) pArgs) tyF) →
      (∀ c, c < grpNames.length →
        RecPosContMem J env spec g memberSynTys ctx ctxBase targetsBase holeClsBase
          cvC.levelParams capsC.nparams us pArgs bs grpNames cIdxs instTys grpClsRel c) →
      RecPosFieldD J env spec g memberSynTys ctx targets holeCls dep calleeCls 0 e
        (Expr.mkAppN (.const C us) (pArgs ++ iArgs))

/-- Per-member container witness inside `RecPosFieldD.cont` and `UniformRecsProof.aux_seeds`. -/
inductive RecPosContMem (J : JudgementsW md) (env : Env md) (spec : UniformBlockSpec md)
    (g : ClassGen md) (memberSynTys : List (Expr md)) :
    PosCtx md → PosCtx md → List (Expr md) → (Nat → Nat → Prop) →
    List LevelParam → Nat → List Level → List (Expr md) → Level →
    List (Key md) → List Nat → List (Expr md) → (Nat → Nat → Prop) → Nat → Prop where
  | mk {ctx ctxBase : PosCtx md} {targetsBase : List (Expr md)}
      {holeClsBase grpClsRel : Nat → Nat → Prop}
      {lpsC : List LevelParam} {nPc : Nat}
      {us : List Level} {pArgs : List (Expr md)} {bs sM : Level}
      {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
      {c : Nat}
      {cvCm : ConstantVal md} {capsCm : IndCaps md}
      {ibs : List (Expr md × BinderMeta)} {ctors : List (ConstantVal md × Nat)} :
      env.find? (grpNames.getD c default) = some (.indInfo cvCm capsCm) →
      cvCm.levelParams = lpsC →
      uInstPisWith pArgs (cvCm.type.instantiateLevelParams lpsC us) = some (instTys.getD c default) →
      (instTys.getD c default).stripPis (cIdxs.getD c 0) = some (ibs, .sort sM) →
      (∀ φ : LevelParam → Nat, Level.eval φ sM = Level.eval φ bs) →
      (∀ b ∈ ibs, exprNoFvarIn ctx.nP ctxBase.hi b.1 = true) →
      (∀ c_cls, grpClsRel c c_cls →
        c_cls < g.cls.length ∧ ∃ ci', g.cls[c_cls]? = some ci' ∧
          ci'.ind = grpNames.getD c default ∧
          RecClassMatchJ J env spec memberSynTys g.params ci'.lvls ci'.ds us
            (pArgs.map (uReplaceFVars (recNfBackMap spec.nP ctxBase.hi targetsBase [])))) →
      ctors.length = capsCm.ctors.length →
      (∀ j (hj : j < ctors.length),
        RecPosContCtor J env spec g memberSynTys ctxBase targetsBase holeClsBase nPc us pArgs
          grpNames cIdxs instTys grpClsRel c j (capsCm.ctors.getD j default) ctors[j].1 ctors[j].2) →
      RecPosContMem J env spec g memberSynTys ctx ctxBase targetsBase holeClsBase
        lpsC nPc us pArgs bs grpNames cIdxs instTys grpClsRel c

/-- Per-constructor container witness inside `RecPosContMem`, carrying its single `RecPosTeleD`
walk together with callee-class alignment (`fieldCalls`) and K.53′ agreement (`RecFieldK53J`)
for every class `c_cls` related to slot `c` via `grpClsRel c c_cls`. -/
inductive RecPosContCtor (J : JudgementsW md) (env : Env md) (spec : UniformBlockSpec md)
    (g : ClassGen md) (memberSynTys : List (Expr md)) :
    PosCtx md → List (Expr md) → (Nat → Nat → Prop) → Nat → List Level → List (Expr md) →
    List (Key md) → List Nat → List (Expr md) → (Nat → Nat → Prop) →
    Nat → Nat → Key md → ConstantVal md → Nat → Prop where
  | mk {ctxBase : PosCtx md} {targetsBase : List (Expr md)}
      {holeClsBase grpClsRel : Nat → Nat → Prop}
      {nPc : Nat} {us : List Level} {pArgs : List (Expr md)}
      {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
      {c j : Nat}
      {ctorKey : Key md} {cvCj : ConstantVal md} {nFj : Nat}
      {instCur ty_cj : Expr md} {s_cj : Level}
      {ords : List Bool} {nfs resArgs : List (Expr md)}
      {fieldCalls : List ((Nat → Prop) × Nat)} :
      env.find? ctorKey = some (.ctorInfo cvCj nPc nFj) →
      uNestCrest grpNames us pArgs
        ((List.range grpNames.length).map fun c' =>
          .fvar (ctxBase.hi + c') (instTys.getD c' default))
        (cvCj.type.instantiateLevelParams cvCj.levelParams us) = some instCur →
      J.infer env (ctxBase.hi + grpNames.length) instCur ty_cj →
      J.sort env (ctxBase.hi + grpNames.length) ty_cj s_cj →
      RecPosTeleD J env spec g memberSynTys (ctxBase.pushCont cIdxs)
        (recContTargets spec.nP ctxBase.hi targetsBase us pArgs grpNames)
        (pushHoleCls ctxBase.totalHoles holeClsBase grpClsRel)
        (ctxBase.hi + grpNames.length) nFj 0 instCur ords nfs fieldCalls (ctxBase.totalHoles + c) resArgs →
      (∀ d ∈ nfs, exprMemberFree ctxBase.names d = true) →
      (∀ r ∈ resArgs, exprMemberFree ctxBase.names r = true) →
      (∀ c_cls ci' xs' x' dfvs' dres' ws',
        grpClsRel c c_cls →
        g.cls[c_cls]? = some ci' →
        g.ctors[c_cls]? = some xs' →
        xs'[j]? = some x' →
        openPisAtFvars x'.nF x'.tyD spec.nP = some (dfvs', dres') →
        Ix.Kernel.targetPiDomsWith dfvs' x'.tyN = some ws' →
        ∀ (i t tl : Nat), x'.kinds[i]? = some (ClassField.recursive t tl) →
          (∃ callP : Nat → Prop, fieldCalls[i]? = some (callP, tl) ∧ callP t) ∧
          RecFieldK53J J env spec memberSynTys g.params (g.cls.getD t default) tl (ws'.getD i default)
            (uReplaceFVars (recNfBackMap spec.nP (ctxBase.hi + grpNames.length)
              (recContTargets spec.nP ctxBase.hi targetsBase us pArgs grpNames) dfvs')
              (nfs.getD i default))) →
      RecPosContCtor J env spec g memberSynTys ctxBase targetsBase holeClsBase nPc us pArgs
        grpNames cIdxs instTys grpClsRel c j ctorKey cvCj nFj

/-- Recursor-aligned positivity telescope: walks every field with `RecPosFieldD`, recording
per-field `(calleeCls, tl)` in `fieldCalls` alongside `ords` and `domNfs`. -/
inductive RecPosTeleD (J : JudgementsW md) (env : Env md) (spec : UniformBlockSpec md)
    (g : ClassGen md) (memberSynTys : List (Expr md)) :
    PosCtx md → List (Expr md) → (Nat → Nat → Prop) → Nat → Nat → Nat →
    Expr md → List Bool → List (Expr md) → List ((Nat → Prop) × Nat) →
    Nat → List (Expr md) → Prop where
  | nil {ctx : PosCtx md} {targets : List (Expr md)} {holeCls : Nat → Nat → Prop}
      {base j m : Nat} {hty : Expr md} {resArgs : List (Expr md)} :
      m < ctx.totalHoles →
      resArgs.length = ctx.holeAr m →
      (∀ a ∈ resArgs, exprMemberFree ctx.names a = true ∧ exprNoFvarIn ctx.nP ctx.hi a = true) →
      RecPosTeleD J env spec g memberSynTys ctx targets holeCls base 0 j
        (Expr.mkAppN (.fvar (ctx.nP + m) hty) resArgs) [] [] [] m resArgs
  | cons {ctx : PosCtx md} {targets : List (Expr md)} {holeCls : Nat → Nat → Prop}
      {base nF j m tl : Nat} {calleeCls : Nat → Prop}
      {dom body domNf : Expr md} {mb : BinderMeta}
      {ord : Bool} {ords : List Bool} {restNfs resArgs : List (Expr md)}
      {restCalls : List ((Nat → Prop) × Nat)} :
      RecPosFieldD J env spec g memberSynTys ctx targets holeCls (base + j) calleeCls tl dom domNf →
      (ord = true → exprNoFvarIn ctx.nP ctx.hi domNf = true) →
      (ord = false → ∀ nf ∈ restNfs, exprNoFvarIn (base + j) (base + j + 1) nf = true) →
      RecPosTeleD J env spec g memberSynTys ctx targets holeCls base nF (j + 1)
        (body.instantiate1 (.fvar (base + j) dom)) ords restNfs restCalls m resArgs →
      RecPosTeleD J env spec g memberSynTys ctx targets holeCls base (nF + 1) j
        (.forallE dom body mb) (ord :: ords) (domNf :: restNfs) ((calleeCls, tl) :: restCalls)
        m resArgs

end

mutual

/-- Forget recursor annotations to recover a plain `PosFieldD` derivation. -/
theorem RecPosFieldD.toPosFieldD {J : JudgementsW md} {env : Env md} {spec : UniformBlockSpec md}
    {g : ClassGen md} {memberSynTys : List (Expr md)}
    {ctx : PosCtx md} {targets : List (Expr md)} {holeCls : Nat → Nat → Prop}
    {dep : Nat} {calleeCls : Nat → Prop} {tl : Nat} {e nf : Expr md} :
    RecPosFieldD J env spec g memberSynTys ctx targets holeCls dep calleeCls tl e nf →
    PosFieldD J env ctx dep e nf
  | .constSelf hmf hnf _ => .constSelf hmf hnf
  | .const hw hmf hnf _ => .const hw hmf hnf
  | .pi hw hmf hnf hb => .pi hw hmf hnf hb.toPosFieldD
  | .hole hw hm har hargs _ => .hole hw hm har hargs
  | .cont hbase hw hf hnq hnc hall hus hnp hpArgs hiArgs hsort hnd hiff hcLen hiLen
      hcC hC hia _ hinf hmem =>
    .cont (hbase.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
      hw hf hnq hnc hall hus hnp hpArgs hiArgs hsort hnd hiff hcLen hiLen
      ⟨_, hcC, hC, hia⟩ hinf (fun c hc => (hmem c hc).toPosContMem)

theorem RecPosContMem.toPosContMem {J : JudgementsW md} {env : Env md} {spec : UniformBlockSpec md}
    {g : ClassGen md} {memberSynTys : List (Expr md)}
    {ctx ctxBase : PosCtx md} {targetsBase : List (Expr md)}
    {holeClsBase grpClsRel : Nat → Nat → Prop}
    {lpsC : List LevelParam} {nPc : Nat} {us : List Level} {pArgs : List (Expr md)}
    {bs : Level} {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
    {c : Nat} :
    RecPosContMem J env spec g memberSynTys ctx ctxBase targetsBase holeClsBase
      lpsC nPc us pArgs bs grpNames cIdxs instTys grpClsRel c →
    PosContMem J env ctx ctxBase lpsC nPc us pArgs bs grpNames cIdxs instTys c
  | .mk hf hlps hinst hstrip hsM hibs _ hclen hctors =>
    .mk hf hlps hinst hstrip hsM hibs hclen (fun j hj => (hctors j hj).toPosContCtor)

theorem RecPosContCtor.toPosContCtor {J : JudgementsW md} {env : Env md}
    {spec : UniformBlockSpec md} {g : ClassGen md} {memberSynTys : List (Expr md)}
    {ctxBase : PosCtx md} {targetsBase : List (Expr md)}
    {holeClsBase grpClsRel : Nat → Nat → Prop}
    {nPc : Nat} {us : List Level}
    {pArgs : List (Expr md)} {grpNames : List (Key md)} {cIdxs : List Nat}
    {instTys : List (Expr md)} {c j : Nat}
    {ctorKey : Key md} {cvCj : ConstantVal md} {nFj : Nat} :
    RecPosContCtor J env spec g memberSynTys ctxBase targetsBase holeClsBase nPc us pArgs
      grpNames cIdxs instTys grpClsRel c j ctorKey cvCj nFj →
    PosContCtor J env ctxBase nPc us pArgs grpNames cIdxs instTys c ctorKey cvCj nFj
  | .mk hf hcr hinf hsort hpt _ _ _ => .mk hf hcr hinf hsort hpt.toPosTeleD

theorem RecPosTeleD.toPosTeleD {J : JudgementsW md} {env : Env md} {spec : UniformBlockSpec md}
    {g : ClassGen md} {memberSynTys : List (Expr md)}
    {ctx : PosCtx md} {targets : List (Expr md)} {holeCls : Nat → Nat → Prop}
    {base nF j m : Nat} {cur : Expr md} {ords : List Bool} {domNfs resArgs : List (Expr md)}
    {fieldCalls : List ((Nat → Prop) × Nat)} :
    RecPosTeleD J env spec g memberSynTys ctx targets holeCls base nF j cur ords domNfs fieldCalls m resArgs →
    PosTeleD J env ctx base nF j cur ords domNfs m resArgs
  | .nil hm har hargs => .nil hm har hargs
  | .cons hfd hord hnu hrest => .cons hfd.toPosFieldD hord hnu hrest.toPosTeleD

end

mutual

theorem RecPosFieldD.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env : Env md} {spec : UniformBlockSpec md} {g : ClassGen md} {memberSynTys : List (Expr md)}
    {ctx : PosCtx md} {targets : List (Expr md)} {holeCls : Nat → Nat → Prop}
    {dep : Nat} {calleeCls : Nat → Prop} {tl : Nat} {e nf : Expr md} :
    RecPosFieldD J₁ env spec g memberSynTys ctx targets holeCls dep calleeCls tl e nf →
    RecPosFieldD J₂ env spec g memberSynTys ctx targets holeCls dep calleeCls tl e nf
  | .constSelf hmf hnf hnc => .constSelf hmf hnf hnc
  | .const hw hmf hnf hnc => .const (hH.whnf hw) hmf hnf hnc
  | .pi hw hmf hnf hb => .pi (hH.whnf hw) hmf hnf (hb.mapJ hH)
  | .hole hw hm har hargs hcl => .hole (hH.whnf hw) hm har hargs hcl
  | .cont hbase hw hf hnq hnc hall hus hnp hpArgs hiArgs hsort hnd hiff hcLen hiLen
      hcC hC hia hcl ⟨tyF, hinf⟩ hmem =>
    .cont hbase (hH.whnf hw) hf hnq hnc hall hus hnp hpArgs hiArgs hsort hnd hiff hcLen hiLen
      hcC hC hia hcl ⟨tyF, hH.infer hinf⟩ (fun c hc => (hmem c hc).mapJ hH)

theorem RecPosContMem.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env : Env md} {spec : UniformBlockSpec md} {g : ClassGen md} {memberSynTys : List (Expr md)}
    {ctx ctxBase : PosCtx md} {targetsBase : List (Expr md)}
    {holeClsBase grpClsRel : Nat → Nat → Prop}
    {lpsC : List LevelParam} {nPc : Nat} {us : List Level} {pArgs : List (Expr md)}
    {bs : Level} {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
    {c : Nat} :
    RecPosContMem J₁ env spec g memberSynTys ctx ctxBase targetsBase holeClsBase
      lpsC nPc us pArgs bs grpNames cIdxs instTys grpClsRel c →
    RecPosContMem J₂ env spec g memberSynTys ctx ctxBase targetsBase holeClsBase
      lpsC nPc us pArgs bs grpNames cIdxs instTys grpClsRel c
  | .mk hf hlps hinst hstrip hsM hibs hrel hclen hctors =>
    .mk hf hlps hinst hstrip hsM hibs
      (fun c_cls hc_cls =>
        let ⟨hclt, ci', hci, hind, hcm⟩ := hrel c_cls hc_cls
        ⟨hclt, ci', hci, hind, hcm.mapJ hH⟩)
      hclen (fun j hj => (hctors j hj).mapJ hH)

theorem RecPosContCtor.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env : Env md} {spec : UniformBlockSpec md} {g : ClassGen md} {memberSynTys : List (Expr md)}
    {ctxBase : PosCtx md} {targetsBase : List (Expr md)}
    {holeClsBase grpClsRel : Nat → Nat → Prop}
    {nPc : Nat} {us : List Level}
    {pArgs : List (Expr md)} {grpNames : List (Key md)} {cIdxs : List Nat}
    {instTys : List (Expr md)} {c j : Nat}
    {ctorKey : Key md} {cvCj : ConstantVal md} {nFj : Nat} :
    RecPosContCtor J₁ env spec g memberSynTys ctxBase targetsBase holeClsBase nPc us pArgs
      grpNames cIdxs instTys grpClsRel c j ctorKey cvCj nFj →
    RecPosContCtor J₂ env spec g memberSynTys ctxBase targetsBase holeClsBase nPc us pArgs
      grpNames cIdxs instTys grpClsRel c j ctorKey cvCj nFj
  | .mk hf hcr hinf hsort hpt hdm hrm hk53 =>
    .mk hf hcr (hH.infer hinf) (hH.sort hsort) (hpt.mapJ hH) hdm hrm
      (fun c_cls ci' xs' x' dfvs' dres' ws' hrel h1 h2 h3 h4 h5 i t tl hk =>
        let ⟨hcall, hk'⟩ := hk53 c_cls ci' xs' x' dfvs' dres' ws' hrel h1 h2 h3 h4 h5 i t tl hk
        ⟨hcall, hk'.mapJ hH⟩)

theorem RecPosTeleD.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env : Env md} {spec : UniformBlockSpec md} {g : ClassGen md} {memberSynTys : List (Expr md)}
    {ctx : PosCtx md} {targets : List (Expr md)} {holeCls : Nat → Nat → Prop}
    {base nF j m : Nat} {cur : Expr md} {ords : List Bool} {domNfs resArgs : List (Expr md)}
    {fieldCalls : List ((Nat → Prop) × Nat)} :
    RecPosTeleD J₁ env spec g memberSynTys ctx targets holeCls base nF j cur ords domNfs fieldCalls m resArgs →
    RecPosTeleD J₂ env spec g memberSynTys ctx targets holeCls base nF j cur ords domNfs fieldCalls m resArgs
  | .nil hm har hargs => .nil hm har hargs
  | .cons hfd hord hnu hrest => .cons (hfd.mapJ hH) hord hnu (hrest.mapJ hH)

end

/-- Root-constructor positivity walk (`c < spec.members.length`) at depth 0 over `spec.posCtx`,
linking the opened crest `openedCur = uNestCrest ...` via `RecPosTeleD` to `x.tyD`, `ws`,
and recursive call targets `x.kinds` modulo `ExprEqPW`. -/
def RecRootCtorWalkJ (J : JudgementsW md) (env : Env md) (spec : UniformBlockSpec md)
    (g : ClassGen md) (memberSynTys : List (Expr md)) (c : Nat) (x : ClassCtor md)
    (dfvs ws : List (Expr md)) : Prop :=
  ∃ (holes0 : List (Expr md)) (openedCur tyC : Expr md) (sC : Level)
    (ords : List Bool) (domNfs resArgs : List (Expr md))
    (fieldCalls : List ((Nat → Prop) × Nat)),
    holes0.length = spec.members.length ∧
    (∀ m, m < spec.members.length → ∃ synM instM,
      memberSynTys[m]? = some synM ∧
      uInstPisWith g.params synM = some instM ∧
      holes0[m]? = some (.fvar (spec.nP + m) instM)) ∧
    uNestCrest spec.memberNames (spec.lps.map .param) g.params holes0
      (x.cv.type.instantiateLevelParams x.cv.levelParams (spec.lps.map .param)) = some openedCur ∧
    openedCur.looseBVarsBounded 0 = true ∧
    Expr.WScoped spec.posCtx.hi openedCur ∧
    openedCur.allLevelParamsDefined spec.lps = true ∧
    openedCur.constsResolve env = true ∧
    J.infer env spec.posCtx.hi openedCur tyC ∧
    J.sort env spec.posCtx.hi tyC sC ∧
    RecPosTeleD J env spec g memberSynTys spec.posCtx (rootMemberTargets spec g)
      (rootHoleCls spec.members.length)
      spec.posCtx.hi x.nF 0 openedCur ords domNfs fieldCalls c resArgs ∧
    (∀ d ∈ domNfs, exprMemberFree spec.memberNames d = true) ∧
    (∀ r ∈ resArgs, exprMemberFree spec.memberNames r = true) ∧
    (∀ (i t tl : Nat), x.kinds[i]? = some (ClassField.recursive t tl) →
      ∃ callP : Nat → Prop, fieldCalls[i]? = some (callP, tl) ∧ callP t) ∧
    ExprEqPW (uReplaceFVars (recNfBackMap spec.nP spec.posCtx.hi (rootMemberTargets spec g) [])
      openedCur) x.tyD ∧
    ∀ i, i < x.nF →
      ExprEqPW (uReplaceFVars (recNfBackMap spec.nP spec.posCtx.hi (rootMemberTargets spec g) dfvs)
        (domNfs.getD i default)) (ws.getD i default)

theorem RecRootCtorWalkJ.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env : Env md} {spec : UniformBlockSpec md} {g : ClassGen md} {memberSynTys : List (Expr md)}
    {c : Nat} {x : ClassCtor md} {dfvs ws : List (Expr md)}
    (h : RecRootCtorWalkJ J₁ env spec g memberSynTys c x dfvs ws) :
    RecRootCtorWalkJ J₂ env spec g memberSynTys c x dfvs ws := by
  obtain ⟨holes0, oc, tyC, sC, ords, domNfs, resArgs, fieldCalls,
    h1, h2, h3, h4, h5, h6, h7, hinf, hso, hpt, hdm, hrm, hcalls, hback, hws⟩ := h
  exact ⟨holes0, oc, tyC, sC, ords, domNfs, resArgs, fieldCalls,
    h1, h2, h3, h4, h5, h6, h7, hH.infer hinf, hH.sort hso, hpt.mapJ hH, hdm, hrm, hcalls,
    hback, hws⟩

/-! ## Stage 3: Standalone & in-block recursor acceptance (`UniformRecsChecked`) -/

/-- Data witness for a checked recursor family over a block's `g.cls` classes
(`members ++ auxs`). -/
structure UniformRecsWitness (md : Mode) where
  /-- Generated recursor specification (`g.cls` = `members ++ auxs`, `g.pre` populated). -/
  g : ClassGen md
  /-- Syntactic Π-to-Sort member former types (equals `mem.cv.type` for non-alias formers). -/
  memberSynTys : List (Expr md)
  /-- Checked generated recursor headers (used by the defeq arm; may be `[]` on the `WrapRel` arm). -/
  cvGs : List (ConstantVal md)
  /-- Checked stream recursor headers (length `g.cls.length`). -/
  cvRis : List (ConstantVal md)
  /-- Generated annotated ι-rule RHSs per class (used by the defeq arm; may be `[]` on the `WrapRel` arm). -/
  genRhss : List (List (Expr md))
  /-- Fresh elimination level parameter when `spec.largeElim = true`. -/
  elimLp : Option LevelParam

/-- Per-constructor check for class `c`, constructor `x = g.ctors[c][j]` inside
`UniformRecsProof`: links declared `x.tyD` and walked `x.tyN` (via `ExprEqPW` on flat blocks,
via depth-0 `RecRootCtorWalkJ` on root constructors `c < k`, or via `UniformRecsProof.aux_seeds`
on outside container classes `c ≥ k`), validates every field's `.ordinary` vs `.recursive t tele`
classification, and pins K.53′ parameter agreement on every recursive call target. -/
def RecCtorCheckedJ (J : JudgementsW md) (env : Env md) (spec : UniformBlockSpec md)
    (g : ClassGen md) (memberSynTys : List (Expr md)) (c : Nat) (ci : TargetMajor md)
    (x : ClassCtor md) : Prop :=
  x.kinds.length = x.nF ∧
  uInstPisWith ci.ds (Ix.Kernel.targetCtorAt ci x.cv) = some x.tyD ∧
  (∃ bsN resN, x.tyN.stripPis x.nF = some (bsN, resN) ∧
    ∀ (i t tl : Nat), x.kinds[i]? = some (ClassField.recursive t tl) →
      (bsN.getD i default).1.fvarsBelow spec.nP ∧
      (bsN.getD i default).1.looseBVarsBounded i = true) ∧
  ∃ dfvs dres ws,
    openPisAtFvars x.nF x.tyD spec.nP = some (dfvs, dres) ∧
    Ix.Kernel.targetPiDomsWith dfvs x.tyN = some ws ∧
    ws.length = x.nF ∧
    dres.getAppFn = .const ci.ind ci.lvls ∧
    dres.getAppArgs.length = ci.nPc + ci.nIdx ∧
    (∀ a ∈ dres.getAppArgs.drop ci.nPc, exprMemberFree spec.memberNames a = true) ∧
    (c < spec.members.length → dres.getAppArgs.take spec.nP = g.params) ∧
    ((g.cls.length = spec.members.length ∧
        ∀ i, i < x.nF → ExprEqPW (dfvs.getD i default).fvarTypeD (ws.getD i default)) ∨
      (c < spec.members.length ∧ RecRootCtorWalkJ J env spec g memberSynTys c x dfvs ws) ∨
      spec.members.length ≤ c) ∧
    ∀ i, i < x.nF →
      let w_i := ws.getD i default
      match x.kinds.getD i .ordinary with
      | .ordinary => True
      | .recursive t tele =>
        t < g.cls.length ∧
        let ct := g.cls.getD t default
        ∃ xs leaf I' us',
          openPisAtFvars tele w_i (spec.nP + i) = some (xs, leaf) ∧
          leaf.getAppFn = .const I' us' ∧
          I' = ct.ind ∧
          us'.length = ct.lvls.length ∧
          (∀ φ : LevelParam → Nat, us'.map (Level.eval φ) = ct.lvls.map (Level.eval φ)) ∧
          leaf.getAppArgs.length = ct.nPc + ct.nIdx ∧
          (∀ xfv ∈ xs, exprMemberFree spec.memberNames xfv.fvarTypeD = true) ∧
          (∀ a ∈ leaf.getAppArgs.drop ct.nPc, exprMemberFree spec.memberNames a = true) ∧
          ∀ p, p < ct.nPc → ∃ d₁ d₂,
            ct.ds[p]? = some d₁ ∧ leaf.getAppArgs[p]? = some d₂ ∧
            (ExprEqPW d₁ d₂ ∨
             (d₁.looseBVarsBounded 0 = true ∧ FvarLeavesMatch g.params d₁ ∧
              d₂.looseBVarsBounded 0 = true ∧ FvarLeavesMatch (g.params ++ dfvs.take i ++ xs) d₂ ∧
              J.defeq env (spec.nP + i + tele) d₁ d₂) ∨
             (d₂.fvarsBelow spec.nP ∧
              ∃ d₂', ExprEqPW d₂ d₂' ∧
                d₁.looseBVarsBounded 0 = true ∧ FvarLeavesMatch g.params d₁ ∧
                d₂'.looseBVarsBounded 0 = true ∧ FvarLeavesMatch g.params d₂' ∧
                J.defeq env (spec.nP + spec.members.length)
                  (Ix.Kernel.targetAbs spec.memberNames (spec.lps.map .param)
                    (Ix.Kernel.targetHoles memberSynTys spec.nP) d₁)
                  (Ix.Kernel.targetAbs spec.memberNames (spec.lps.map .param)
                    (Ix.Kernel.targetHoles memberSynTys spec.nP) d₂')))

theorem RecCtorCheckedJ.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env : Env md} {spec : UniformBlockSpec md} {g : ClassGen md} {memberSynTys : List (Expr md)}
    {c : Nat} {ci : TargetMajor md} {x : ClassCtor md}
    (h : RecCtorCheckedJ J₁ env spec g memberSynTys c ci x) :
    RecCtorCheckedJ J₂ env spec g memberSynTys c ci x := by
  obtain ⟨hk, htyD, htyN, dfvs, dres, ws, hopen, hws, hwslen, hfn, halen, hidxmf, hpar, hlink, hfields⟩ := h
  refine ⟨hk, htyD, htyN, dfvs, dres, ws, hopen, hws, hwslen, hfn, halen, hidxmf, hpar, ?_, fun i hi => ?_⟩
  · rcases hlink with hflat | ⟨hc, hwalk⟩ | haux
    · exact Or.inl hflat
    · exact Or.inr (Or.inl ⟨hc, hwalk.mapJ hH⟩)
    · exact Or.inr (Or.inr haux)
  · have hkind := hfields i hi
    dsimp only at hkind ⊢
    cases hki : x.kinds.getD i ClassField.ordinary with
    | ordinary => rw [hki] at hkind; exact hkind
    | recursive t tele =>
      rw [hki] at hkind
      obtain ⟨ht, xs, leaf, I', us', hox, hlf, hIe, hul, hue, hal, hxmf, hamf, hds⟩ := hkind
      refine ⟨ht, xs, leaf, I', us', hox, hlf, hIe, hul, hue, hal, hxmf, hamf, fun p hp => ?_⟩
      obtain ⟨d₁, d₂, hd1, hd2, hrel⟩ := hds p hp
      refine ⟨d₁, d₂, hd1, hd2, ?_⟩
      rcases hrel with h1 | ⟨hl1, hf1, hl2, hf2, h2⟩ | ⟨hws2, d₂', heq2, hl1, hf1, hl2, hf2, h3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨hl1, hf1, hl2, hf2, hH.defeq h2⟩)
      · exact Or.inr (Or.inr ⟨hws2, d₂', heq2, hl1, hf1, hl2, hf2, hH.defeq h3⟩)

/-- **Declarative Stage-3 recursor proof** over `J : JudgementsW md` against an
environment `env` already storing the block's formers and constructors
(`envAfterCtors` inside a block, or `env` for standalone `UniformRecsChecked`).
All recursor type checks live at `env`; all rule annotation and agreement checks
live in the rule-less bare environment `consRecsBare spec.recs env`. -/
structure UniformRecsProof (J : JudgementsW md) (env : Env md)
    (spec : UniformBlockSpec md) (env₂ : Env md) (w : UniformRecsWitness md) : Prop where
  /-- At least one block member. -/
  k_pos : 0 < spec.members.length
  /-- Distinct, fresh, non-reserved, non-proj-shaped recursor names. -/
  recs_nodup : (spec.recs.map (·.cv.name)).Nodup
  recs_fresh : ∀ r ∈ spec.recs, env.find? r.cv.name = none
  recs_notReserved : ∀ r ∈ spec.recs, Ix.Kernel.reservedBasisNames.contains r.cv.name = false
  recs_notProjShape : ∀ r ∈ spec.recs, r.cv.name.isProjFnShape = false
  recs_noOldTables : ∀ r ∈ spec.recs,
    ∀ {T : Key md} {cv : ConstantVal md} {caps : IndCaps md},
      env.find? T = some (.indInfo cv caps) → r.cv.name ≠ Ix.Kernel.projTableName T
  /-- Block members and constructors are stored in `env` at shared `spec.lps` with
  non-`Quot` names and aligned container metadata (`all`, `nparams`, `ctors`). -/
  member_lps : ∀ mem ∈ spec.members, mem.cv.levelParams = spec.lps
  members_stored : ∀ m, m < spec.members.length → ∃ mem,
    spec.members[m]? = some mem ∧
    mem.cv.name ≠ Ix.Kernel.quotName ∧
    mem.caps.all = spec.memberNames ∧
    mem.caps.nparams = spec.nP ∧
    mem.caps.ctors = mem.ctors.map (·.cv.name) ∧
    env.find? mem.cv.name = some (.indInfo mem.cv mem.caps) ∧
    ∀ c ∈ mem.ctors, env.find? c.cv.name = some (.ctorInfo c.cv spec.nP c.nF)
  /-- Syntactic Π-to-Sort member former types (equals `mem.cv.type` for non-alias formers,
  or `J.defeq` to `mem.cv.type` via a checked annotated sort-ending type for alias formers). -/
  memberSynTys_len : w.memberSynTys.length = spec.members.length
  member_syn_ok : ∀ m, m < spec.members.length → ∃ mem synTy bs s,
    spec.members[m]? = some mem ∧ w.memberSynTys[m]? = some synTy ∧
    synTy.stripPis (spec.nP + mem.nIdx) = some (bs, .sort s) ∧
    (∀ φ : LevelParam → Nat, Level.eval φ s = Level.eval φ spec.resSort) ∧
    (mem.cv.type = synTy ∨
      ∃ synRaw stype u,
        synRaw.looseBVarsBounded 0 = true ∧
        synRaw.hasFvar = false ∧
        J.annot env 0 synRaw synTy ∧
        synTy.allLevelParamsDefined mem.cv.levelParams = true ∧
        synTy.constsResolve env = true ∧
        J.infer env 0 synTy stype ∧
        J.sort env 0 stype u ∧
        J.defeq env 0 mem.cv.type synTy)
  /-- `ClassGen` dimensions and prefix binders. -/
  g_nP : w.g.nP = spec.nP
  g_params_len : w.g.params.length = spec.nP
  g_params_open : ∀ syn0, w.memberSynTys[0]? = some syn0 →
    ∃ rest, openPisAtFvars spec.nP syn0 0 = some (w.g.params, rest)
  g_pre : w.g.prefixBinders = some w.g.pre
  g_cls_ge : spec.members.length ≤ w.g.cls.length
  recs_len : spec.recs.length = w.g.cls.length
  cvRis_len : w.cvRis.length = w.g.cls.length
  g_ctors_len : w.g.ctors.length = w.g.cls.length
  g_formerTys_len : w.g.formerTys.length = w.g.cls.length
  /-- Unique `.motive` slot per class `c < g.cls.length` and unique `.minor c C _`
  slot per constructor `(c, C)`, with no extraneous `.minor` slots. -/
  motive_slots : ∀ c, c < w.g.cls.length →
    ∃ s, Ix.Kernel.ClassRead.motiveSlot ⟨w.g.slots, []⟩ c = some s ∧
      s < w.g.slots.length ∧
      (∃ k, w.g.slots[s]? = some (ClassSlot.motive k))
  motive_count : (w.g.slots.filter fun | ClassSlot.motive _ => true | ClassSlot.minor .. => false).length =
    w.g.cls.length
  minor_slots : ∀ c, c < w.g.cls.length → ∀ x ∈ w.g.ctors.getD c [],
    ∃ (s : Nat) (ihs : List (Nat × Nat)), w.g.slots[s]? = some (ClassSlot.minor c x.cv.name ihs) ∧
      (∀ mc, Ix.Kernel.ClassRead.motiveSlot ⟨w.g.slots, []⟩ c = some mc → mc < s) ∧
      (∀ (i t tl : Nat), x.kinds[i]? = some (ClassField.recursive t tl) →
        ∀ mt, Ix.Kernel.ClassRead.motiveSlot ⟨w.g.slots, []⟩ t = some mt → mt < s) ∧
      ∀ (s' c' : Nat) (C' : Key md) (ihs' : List (Nat × Nat)),
        w.g.slots[s']? = some (ClassSlot.minor c' C' ihs') →
        c' = c → C' = x.cv.name → s' = s
  minor_count : (w.g.slots.filter Ix.Kernel.ClassSlot.isMinor).length =
    (w.g.ctors.map List.length).sum
  /-- First `k` classes are block members `0 ..< k` in block order. -/
  member_classes : ∀ c, c < spec.members.length → ∃ mem synTy ci,
    spec.members[c]? = some mem ∧ w.memberSynTys[c]? = some synTy ∧ w.g.cls[c]? = some ci ∧
    ci.member = some c ∧ ci.ind = mem.cv.name ∧
    ci.lvls = spec.lps.map .param ∧ ci.ds = w.g.params ∧
    ci.nPc = spec.nP ∧ ci.nIdx = mem.nIdx ∧
    ci.ctors = mem.ctors.map (fun x => (x.cv, x.nF)) ∧
    w.g.formerTys[c]? = some synTy
  /-- Remaining classes `c ≥ k` are stored outside containers (`≠ quotName`,
  not a block member), with `ds` scoped at `spec.nP`, index-free index telescopes,
  matching result sort, and mutual-container group closure. -/
  aux_classes : ∀ c, spec.members.length ≤ c → c < w.g.cls.length → ∃ ci cvC capsC instTy ibs sC,
    w.g.cls[c]? = some ci ∧
    ci.member = none ∧ ci.ind ≠ Ix.Kernel.quotName ∧
    spec.memberNames.contains ci.ind = false ∧
    env.find? ci.ind = some (.indInfo cvC capsC) ∧
    ci.lvls.length = cvC.levelParams.length ∧
    ci.nPc = capsC.nparams ∧ ci.ds.length = ci.nPc ∧
    (∀ d ∈ ci.ds, d.looseBVarsBounded 0 = true ∧ Expr.WScoped spec.nP d ∧
      FvarLeavesMatch w.g.params d ∧ d.constsResolve env = true) ∧
    w.g.formerTys[c]? = some (cvC.type.instantiateLevelParams cvC.levelParams ci.lvls) ∧
    uInstPisWith ci.ds (cvC.type.instantiateLevelParams cvC.levelParams ci.lvls) = some instTy ∧
    instTy.stripPis ci.nIdx = some (ibs, .sort sC) ∧
    (∀ φ : LevelParam → Nat, Level.eval φ sC = Level.eval φ spec.resSort) ∧
    ci.ctors.length = capsC.ctors.length ∧
    (∀ j, j < ci.ctors.length → ∃ cA cn,
      capsC.ctors[j]? = some cn ∧ ci.ctors[j]? = some cA ∧
      cA.1.name = cn ∧ env.find? cn = some (.ctorInfo cA.1 ci.nPc cA.2)) ∧
    (∀ I' ∈ capsC.all, ∃ c', spec.members.length ≤ c' ∧ c' < w.g.cls.length ∧ ∃ ci',
      w.g.cls[c']? = some ci' ∧ ci'.ind = I' ∧
      ci'.lvls.length = ci.lvls.length ∧
      (∀ φ, ci'.lvls.map (Level.eval φ) = ci.lvls.map (Level.eval φ)) ∧
      ci'.ds.length = ci.ds.length ∧
      ∀ p, p < ci.ds.length → ∃ d d',
        ci.ds[p]? = some d ∧ ci'.ds[p]? = some d' ∧
        (ExprEqPW d' d ∨ Ix.Kernel.exprEqGeran d' d = true ∨ J.defeq env spec.nP d' d))
  /-- Full-group depth-1 positivity seed (`RecPosContMem`) for every outside container class
  `c ≥ k` over `spec.posCtx`, matching `nestSeeds` / `KeysInv`. -/
  aux_seeds : ∀ c, spec.members.length ≤ c → c < w.g.cls.length →
    ∃ (ci : TargetMajor md) (cvC : ConstantVal md) (capsC : IndCaps md)
      (holes0 : List (Expr md)) (pArgs : List (Expr md)) (grpNames : List (Key md))
      (cIdxs : List Nat) (instTys : List (Expr md)) (grpClsRel : Nat → Nat → Prop) (cLoc : Nat),
      w.g.cls[c]? = some ci ∧
      env.find? ci.ind = some (.indInfo cvC capsC) ∧
      ci.ind ≠ Ix.Kernel.quotName ∧
      spec.memberNames.contains ci.ind = false ∧
      capsC.all ≠ [] ∧
      ci.lvls.length = cvC.levelParams.length ∧
      holes0.length = spec.members.length ∧
      (∀ m, m < spec.members.length → ∃ synM instM,
        w.memberSynTys[m]? = some synM ∧
        uInstPisWith w.g.params synM = some instM ∧
        holes0[m]? = some (.fvar (spec.nP + m) instM)) ∧
      pArgs.length = capsC.nparams ∧
      (∀ d ∈ pArgs, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow spec.posCtx.hi ∧
        FvarLeavesMatch (w.g.params ++ holes0) d ∧ exprMemberFree spec.memberNames d = true) ∧
      pArgs.length = ci.ds.length ∧
      (∀ p, p < ci.ds.length →
        ExprEqPW (uReplaceFVars (recNfBackMap spec.nP spec.posCtx.hi
          (rootMemberTargets spec w.g) []) (pArgs.getD p default))
          (ci.ds.getD p default)) ∧
      grpNames.Nodup ∧
      (∀ x, x ∈ grpNames ↔ x ∈ capsC.all) ∧
      cIdxs.length = grpNames.length ∧
      instTys.length = grpNames.length ∧
      cLoc < grpNames.length ∧
      grpNames.getD cLoc default = ci.ind ∧
      grpClsRel cLoc c ∧
      (∃ tyF, J.infer env spec.posCtx.hi
        (Expr.mkAppN (.const (grpNames.getD 0 default) ci.lvls) pArgs) tyF) ∧
      ∀ cL, cL < grpNames.length →
        RecPosContMem J env spec w.g w.memberSynTys
          spec.posCtx spec.posCtx (rootMemberTargets spec w.g)
          (rootHoleCls spec.members.length)
          cvC.levelParams capsC.nparams ci.lvls pArgs spec.resSort
          grpNames cIdxs instTys grpClsRel cL
  /-- Per-class constructor classification and K.53′ link. -/
  ctors_ok : ∀ c, c < w.g.cls.length → ∃ ci xs,
    w.g.cls[c]? = some ci ∧ w.g.ctors[c]? = some xs ∧
    xs.length = ci.ctors.length ∧
    ∀ j, j < xs.length → ∃ cA x,
      ci.ctors[j]? = some cA ∧ xs[j]? = some x ∧
      x.cv = cA.1 ∧ x.nF = cA.2 ∧
      RecCtorCheckedJ J env spec w.g w.memberSynTys c ci x
  /-- Gate G5 elimination level and subsingleton gate (`Level.isZero u ∨ idxArgs.contains fv`). -/
  elim_ok :
    (spec.largeElim = false ∧ w.g.elim = .zero ∧
      ∀ r ∈ spec.recs, r.cv.levelParams = spec.lps) ∨
    (spec.largeElim = true ∧ ∃ elimLp, w.elimLp = some elimLp ∧
      elimLp ∉ spec.lps ∧ w.g.elim = .param elimLp ∧
      (∀ r ∈ spec.recs, r.cv.levelParams = elimLp :: spec.lps) ∧
      ((∃ φ : LevelParam → Nat, Level.eval φ spec.resSort = 0) →
        spec.members.length = 1 ∧ w.g.cls.length = 1 ∧
        ∀ mem0, spec.members[0]? = some mem0 →
          mem0.ctors.length ≤ 1 ∧
          ∀ c0, mem0.ctors = [c0] → ∃ cq xq sorts,
            openPisAtFvars spec.nP c0.cv.type 0 = some cq ∧
            openPisAtFvars c0.nF cq.2 spec.nP = some xq ∧
            BlockFieldSortsJ J.toJudgements env true spec.resSort spec.nP
              xq.1 (xq.2.getAppArgs.drop spec.nP) c0.nF sorts true))
  /-- Recursor type checks at `env` (BEFORE recursors) and rule checks in bare
  `consRecsBare spec.recs env` (no own ι-rules). Accepts EITHER:
  * the checked `ConstantValCheckJ` + `J.defeq` arm (host uniform installer), OR
  * the `WrapRel env.find?` + `letFree` arm (IxVM-A canonical wrapper check). -/
  recs_ok : ∀ c, c < w.g.cls.length → ∃ r ci cvRi xs gty,
    spec.recs[c]? = some r ∧ w.g.cls[c]? = some ci ∧
    w.cvRis[c]? = some cvRi ∧ w.g.ctors[c]? = some xs ∧
    r.numRecParams = w.g.pre.length ∧
    r.majorIdx = w.g.pre.length + ci.nIdx ∧
    cvRi.name = r.cv.name ∧ cvRi.levelParams = r.cv.levelParams ∧
    ConstantValCheckJ J.toJudgements env ⟨r.cv.name, r.cv.levelParams, r.rawType⟩ cvRi ∧
    Ix.Kernel.classGenRecTy w.g c = some gty ∧
    ((∃ cvG, w.cvGs[c]? = some cvG ∧
        cvG.name = r.cv.name ∧ cvG.levelParams = r.cv.levelParams ∧
        ConstantValCheckJ J.toJudgements env ⟨r.cv.name, r.cv.levelParams, gty⟩ cvG ∧
        (ExprEqPW gty cvG.type ∨
         (J.defeq env 0 gty cvG.type ∧
          (ci.member = none → ∀ rl ∈ r.rules, ∀ lvls pins, rl.fire = .nested lvls pins →
            lvls.length = ci.lvls.length ∧
            (∀ φ : LevelParam → Nat, lvls.map (Level.eval φ) = ci.lvls.map (Level.eval φ)) ∧
            pins.length = ci.nPc ∧
            ∃ os restPre, openPisAtFvars r.numRecParams cvG.type 0 = some (os, restPre) ∧
              ∀ i, i < ci.nPc → ∃ d pin,
                ci.ds[i]? = some d ∧ pins[i]? = some pin ∧
                (ExprEqPW (Expr.instSpine os (r.numRecParams - 1) pin) d ∨
                 J.defeq env r.numRecParams (Expr.instSpine os (r.numRecParams - 1) pin) d)))) ∧
        J.defeq env 0 cvRi.type cvG.type ∧
        r.cv.type = cvG.type) ∨
     (gty.hasFvar = false ∧ gty.looseBVarsBounded 0 = true ∧
      gty.allLevelParamsDefined r.cv.levelParams = true ∧
      gty.constsResolve env = true ∧
      Ix.Kernel.Semantics.WrapRel env.find? gty cvRi.type ∧
      Ix.Kernel.Semantics.letFree cvRi.type = true ∧
      r.cv.type = cvRi.type)) ∧
    r.rules.length = xs.length ∧
    ∀ j, j < xs.length → ∃ x rl gen,
      xs[j]? = some x ∧ r.rules[j]? = some rl ∧
      let envBare := consRecsBare spec.recs env
      let recOf : Nat → Option (Key md) := fun t => (spec.recs[t]?).map (·.cv.name)
      rl.ctor = x.cv.name ∧ rl.nfields = x.nF ∧
      Ix.Kernel.classGenRule w.g recOf (r.cv.levelParams.map .param) c x = some gen ∧
      gen.looseBVarsBounded 0 = true ∧ gen.hasFvar = false ∧
      ((∃ grhss genA tyG rbs rbody,
          w.genRhss[c]? = some grhss ∧ grhss[j]? = some genA ∧
          J.annot envBare 0 gen genA ∧
          (ExprEqPW gen genA ∨ J.defeq envBare 0 gen genA) ∧
          genA.allLevelParamsDefined r.cv.levelParams = true ∧
          genA.constsResolve envBare = true ∧
          J.infer envBare 0 genA tyG ∧
          genA.stripLams (r.numRecParams + x.nF) = some (rbs, rbody) ∧
          (∀ b ∈ rbs, b.1.constsResolve env = true ∧
            b.2.pw = Ix.Kernel.Level.zeronessOf w.g.elim) ∧
          (rl.rhs = genA ∨
            (rl.rhs.hasFvar = false ∧ rl.rhs.looseBVarsBounded 0 = true ∧
             rl.rhs.allLevelParamsDefined r.cv.levelParams = true ∧
             rl.rhs.constsResolve envBare = true ∧
             ∃ s sTy, J.annot envBare 0 s rl.rhs ∧ J.infer envBare 0 rl.rhs sTy ∧
               J.defeq envBare 0 rl.rhs genA))) ∨
       (gen.allLevelParamsDefined r.cv.levelParams = true ∧
        gen.constsResolve envBare = true ∧
        (∃ rbs rbody,
          gen.stripLams (r.numRecParams + x.nF) = some (rbs, rbody) ∧
          ∀ b ∈ rbs, b.1.constsResolve env = true ∧
            b.2.pw = Ix.Kernel.Level.zeronessOf w.g.elim) ∧
        rl.rhs.hasFvar = false ∧ rl.rhs.looseBVarsBounded 0 = true ∧
        rl.rhs.allLevelParamsDefined r.cv.levelParams = true ∧
        rl.rhs.constsResolve envBare = true ∧
        Ix.Kernel.Semantics.WrapRel env.find? gen rl.rhs ∧
        Ix.Kernel.Semantics.letFree rl.rhs = true ∧
        ∃ s, J.annot envBare 0 s rl.rhs)) ∧
      Ix.Kernel.RuleCtorOk env.find? r.cv r.majorIdx r.numRecParams rl ∧
      (rl.k = true → Ix.Kernel.recRuleKOf env.find? rl.ctor = true ∧ ci.member.isSome = true) ∧
      (rl.eta = true → Ix.Kernel.recRuleEtaOf env.find? r.cv.name rl.ctor = true) ∧
      (ci.member.isSome = true → rl.fire = .plain) ∧
      (ci.member.isNone = true →
        rl.fire = .inert ∨
        ∃ lvls pins, rl.fire = .nested lvls pins ∧
          r.numRecParams ≤ r.majorIdx ∧
          (∀ l ∈ lvls, l.allParamsDefined r.cv.levelParams = true) ∧
          (∀ pin ∈ pins, pin.hasFvar = false ∧
            pin.allLevelParamsDefined r.cv.levelParams = true ∧
            pin.constsResolve env = true ∧
            pin.looseBVarsBounded r.numRecParams = true) ∧
          ∃ pre dom body bm D,
            r.cv.type.stripPis r.majorIdx = some (pre, .forallE dom body bm) ∧
            dom.getAppFn = .const D lvls ∧
            dom.getAppArgs =
              pins.map (Expr.liftLooseBVars (r.majorIdx - r.numRecParams) 0) ++
                (List.range (r.majorIdx - r.numRecParams)).map
                  (fun i => Expr.bvar (r.majorIdx - r.numRecParams - 1 - i)))
  /-- Final environment equation. -/
  env_eq : env₂ = consRecs spec.recs env

/-- **Declarative standalone recursor acceptance record** over `J : JudgementsW md`
(usable both inside `UniformBlockChecked` and standalone via
`declUniformRecsChecked_{rulesJW,rulesJNDW,runJW}`). -/
def UniformRecsChecked (J : JudgementsW md) (env : Env md)
    (spec : UniformBlockSpec md) (env₂ : Env md) : Prop :=
  ∃ w : UniformRecsWitness md, UniformRecsProof J env spec env₂ w

theorem UniformRecsProof.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env env₂ : Env md} {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (h : UniformRecsProof J₁ env spec env₂ w) :
    UniformRecsProof J₂ env spec env₂ w where
  k_pos := h.k_pos
  recs_nodup := h.recs_nodup
  recs_fresh := h.recs_fresh
  recs_notReserved := h.recs_notReserved
  recs_notProjShape := h.recs_notProjShape
  recs_noOldTables := h.recs_noOldTables
  member_lps := h.member_lps
  members_stored := h.members_stored
  memberSynTys_len := h.memberSynTys_len
  member_syn_ok := fun m hm => by
    obtain ⟨mem, synTy, bs, s, h1, h2, hst, hs, hsyn⟩ := h.member_syn_ok m hm
    refine ⟨mem, synTy, bs, s, h1, h2, hst, hs, ?_⟩
    rcases hsyn with heq | ⟨synRaw, stype, u, a1, a2, ha, a3, a4, hinf, hso, hde⟩
    · exact Or.inl heq
    · exact Or.inr ⟨synRaw, stype, u, a1, a2, hH.annot ha, a3, a4,
        hH.infer hinf, hH.sort hso, hH.defeq hde⟩
  g_nP := h.g_nP
  g_params_len := h.g_params_len
  g_params_open := h.g_params_open
  g_pre := h.g_pre
  g_cls_ge := h.g_cls_ge
  recs_len := h.recs_len
  cvRis_len := h.cvRis_len
  g_ctors_len := h.g_ctors_len
  g_formerTys_len := h.g_formerTys_len
  motive_slots := h.motive_slots
  motive_count := h.motive_count
  minor_slots := h.minor_slots
  minor_count := h.minor_count
  member_classes := h.member_classes
  aux_classes := fun c hc1 hc2 => by
    obtain ⟨ci, cvC, capsC, instTy, ibs, sC, h1, h2, h3, h4, h5, h6, h7, h8, hds,
      h9, h10, h11, h12, h13, h14, hgrp⟩ := h.aux_classes c hc1 hc2
    refine ⟨ci, cvC, capsC, instTy, ibs, sC, h1, h2, h3, h4, h5, h6, h7, h8,
      hds, h9, h10, h11, h12, h13, h14, fun I' hI' => ?_⟩
    obtain ⟨c', hc'1, hc'2, ci', hci', hind, hlvl, hev, hdsl, hdp⟩ := hgrp I' hI'
    refine ⟨c', hc'1, hc'2, ci', hci', hind, hlvl, hev, hdsl, fun p hp => ?_⟩
    obtain ⟨d, d', hd, hd', hrel⟩ := hdp p hp
    refine ⟨d, d', hd, hd', ?_⟩
    rcases hrel with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (hH.defeq h3))
  aux_seeds := fun c hc1 hc2 => by
    obtain ⟨ci, cvC, capsC, holes0, pArgs, grpNames, cIdxs, instTys, grpClsRel, cLoc,
      s1, s2, s3, s4, s5, s6, sh1, sh2, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17,
      ⟨tyF, hinf⟩, hmem⟩ := h.aux_seeds c hc1 hc2
    exact ⟨ci, cvC, capsC, holes0, pArgs, grpNames, cIdxs, instTys, grpClsRel, cLoc,
      s1, s2, s3, s4, s5, s6, sh1, sh2, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17,
      ⟨tyF, hH.infer hinf⟩, fun cL hcL => (hmem cL hcL).mapJ hH⟩
  ctors_ok := fun c hc => by
    obtain ⟨ci, xs, hci, hxs, hlen, hall⟩ := h.ctors_ok c hc
    refine ⟨ci, xs, hci, hxs, hlen, fun j hj => ?_⟩
    obtain ⟨cA, x, hcA, hx, hcv, hnf, hrc⟩ := hall j hj
    exact ⟨cA, x, hcA, hx, hcv, hnf, hrc.mapJ hH⟩
  elim_ok := by
    rcases h.elim_ok with hs | ⟨hl, elimLp, hel, hnot, hge, hrl, hsub⟩
    · exact Or.inl hs
    · refine Or.inr ⟨hl, elimLp, hel, hnot, hge, hrl, fun h0 => ?_⟩
      obtain ⟨hk1, hc1, hmem0⟩ := hsub h0
      refine ⟨hk1, hc1, fun mem0 hm0 => ?_⟩
      obtain ⟨hcl, hc0⟩ := hmem0 mem0 hm0
      refine ⟨hcl, fun c0 heq => ?_⟩
      obtain ⟨cq, xq, sorts, hcq, hxq, hfs⟩ := hc0 c0 heq
      exact ⟨cq, xq, sorts, hcq, hxq, blockFieldSortsJ_mapJ hH hfs⟩
  recs_ok := fun c hc => by
    obtain ⟨r, ci, cvRi, xs, gty, hr, hci, hcvRi, hxs,
      hrp, hmi, hrn, hrl, hccRi, hgt, htyArm, hrlL, hrules⟩ := h.recs_ok c hc
    refine ⟨r, ci, cvRi, xs, gty, hr, hci, hcvRi, hxs,
      hrp, hmi, hrn, hrl, constantValCheckJ_mapJ hH hccRi, hgt, ?_, hrlL, fun j hj => ?_⟩
    · rcases htyArm with ⟨cvG, hcvG, hgn, hgl, hccG, hge, hdef, hty⟩ | hwrap
      · refine Or.inl ⟨cvG, hcvG, hgn, hgl, constantValCheckJ_mapJ hH hccG, ?_, hH.defeq hdef, hty⟩
        rcases hge with heq | ⟨hd, hpins⟩
        · exact Or.inl heq
        · refine Or.inr ⟨hH.defeq hd, fun hmn rl hrl lvls pins hfire => ?_⟩
          obtain ⟨hll, hle, hpl, os, restPre, hos, hpa⟩ := hpins hmn rl hrl lvls pins hfire
          refine ⟨hll, hle, hpl, os, restPre, hos, fun i hi => ?_⟩
          obtain ⟨d, pin, hd1, hp1, hrel⟩ := hpa i hi
          exact ⟨d, pin, hd1, hp1, hrel.elim Or.inl (fun hde => Or.inr (hH.defeq hde))⟩
      · exact Or.inr hwrap
    · obtain ⟨x, rl, gen, hx, hrl', hct, hnf, hgen, hglb, hgfv, hruleArm,
        hrcok, hrk, hre, hfp, hfn⟩ := hrules j hj
      refine ⟨x, rl, gen, hx, hrl', hct, hnf, hgen, hglb, hgfv, ?_, hrcok, hrk, hre, hfp, hfn⟩
      rcases hruleArm with
        ⟨grhss, genA, tyG, rbs, rbody, hgr, hga, han, hge, hal, hcr, hinf, hsl, hrbs, hagree⟩ |
        ⟨hal, hcr, hsl, hrfv, hrlb, hrlp, hrcr, hwr, hlf, s, hs⟩
      · refine Or.inl ⟨grhss, genA, tyG, rbs, rbody, hgr, hga, hH.annot han,
          hge.elim Or.inl (fun hd => Or.inr (hH.defeq hd)), hal, hcr,
          hH.infer hinf, hsl, hrbs, ?_⟩
        rcases hagree with heq | ⟨a1, a2, a3, a4, s, sTy, ha, hi, hd⟩
        · exact Or.inl heq
        · exact Or.inr ⟨a1, a2, a3, a4, s, sTy, hH.annot ha, hH.infer hi, hH.defeq hd⟩
      · exact Or.inr ⟨hal, hcr, hsl, hrfv, hrlb, hrlp, hrcr, hwr, hlf, s, hH.annot hs⟩
  env_eq := h.env_eq

theorem UniformRecsChecked.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (h : UniformRecsChecked J₁ env spec env₂) :
    UniformRecsChecked J₂ env spec env₂ :=
  let ⟨w, hw⟩ := h
  ⟨w, hw.mapJ hH⟩

theorem UniformRecsChecked.of_rulesJNDW {env env₂ : Env md} {spec : UniformBlockSpec md}
    (h : UniformRecsChecked (rulesJNDW (md := md)) env spec env₂) :
    UniformRecsChecked (rulesJW (md := md)) env spec env₂ :=
  h.mapJ rulesJNDW_to_rulesJW

theorem UniformRecsChecked.of_runJW {F : Nat} {env env₂ : Env md} {spec : UniformBlockSpec md}
    (h : UniformRecsChecked (runJW (md := md) .verified F) env spec env₂) :
    UniformRecsChecked (rulesJW (md := md)) env spec env₂ :=
  h.mapJ (runJW_to_rulesJW F)

/-! ## Complete uniform block acceptance (`UniformBlockChecked`) -/

/-- Data witness carried by a declaratively checked uniform inductive block. -/
structure UniformBlockWitness (md : Mode) where
  /-- Canonical block parameter free variables `0 ..< spec.nP` opened from member 0. -/
  params : List (Expr md)
  /-- Root member hole free variables `spec.nP ..< spec.nP + k`, typed by instantiated formers. -/
  holes : List (Expr md)
  /-- Syntactic Π-to-Sort member former types (equals `mem.cv.type` for non-alias formers). -/
  memberSynTys : List (Expr md)
  /-- Per-member index binder sorts (length `spec.members.length`). -/
  memberIdxSorts : List (List Level)
  /-- Per-member, per-constructor field sorts (declared telescope at `envAfterFormers`). -/
  ctorFieldSorts : List (List (List Level))
  /-- Optional Stage-3 recursor witness (`none` when `spec.recs = []`). -/
  recW : Option (UniformRecsWitness md)

/-- **Declarative uniform inductive block proof** over ANY `J : JudgementsW md`
(`rulesJW`, `rulesJNDW`, `runJW`), covering:
1. Hygiene, distinctness, freshness, non-reservedness, `IndCaps` alignment.
2. Stage 1 formers (including alias formers), parameter agreement, and index sorts.
3. Stage 2 constructors + `PosTeleD` positivity (including nested containers via
   `PosFieldD.cont`, U4 on carried normal forms, index-freeness, field sorts ≤
   `spec.resSort` when `!isProp`).
4. Optional Stage 3 recursors (`spec.recs = []` allowed; otherwise `UniformRecsProof`).
5. Optional Stage 4 projection tables (`spec.tables = []` allowed; 1-ctor, 0-idx
   `structProjBodies`/`structProjGuards` supporting dependent maybe-Prop fields). -/
structure UniformBlockProof (J : JudgementsW md) (env : Env md)
    (spec : UniformBlockSpec md) (env₂ : Env md) (w : UniformBlockWitness md) : Prop where
  /-- At least one member inductive. -/
  k_pos : 0 < spec.members.length
  /-- All keys introduced by the block are pairwise distinct, fresh, non-reserved,
  and do not collide with any pre-existing structure's projection table. -/
  names_nodup : ((blockInfos spec).map ConstantInfo.name).Nodup
  names_fresh : ∀ c ∈ blockInfos spec, env.find? c.name = none
  names_notReserved : ∀ c ∈ blockInfos spec,
    Ix.Kernel.reservedBasisNames.contains c.name = false
  names_noOldTables : ∀ c ∈ blockInfos spec,
    ∀ {T : Key md} {cv : ConstantVal md} {caps : IndCaps md},
      env.find? T = some (.indInfo cv caps) → c.name ≠ Ix.Kernel.projTableName T
  no_bool_true : Ix.Kernel.boolTrueName ∉ spec.memberNames
  no_bool_false : Ix.Kernel.boolFalseName ∉ spec.memberNames
  /-- No block member may supply a string-literal builder constant when
  `strLitSupported` holds on `envAfterFormers`: `.lit (.strVal s)` is scanned
  as member-free by positivity yet reads these four constants in `denoteMeta`.
  Automatic for all non-alias formers (whose syntactic type ends in `.sort s`,
  disjoint from all four `*TyOk` shapes). -/
  no_str_lit_members : Ix.Kernel.strLitSupported (envAfterFormers spec env) = true →
    Ix.Kernel.stringOfListName ∉ spec.memberNames ∧
    Ix.Kernel.listNilName ∉ spec.memberNames ∧
    Ix.Kernel.listConsName ∉ spec.memberNames ∧
    Ix.Kernel.charOfNatName ∉ spec.memberNames
  /-- Shared level parameters and `isProp` soundness. -/
  member_lps : ∀ mem ∈ spec.members, mem.cv.levelParams = spec.lps
  ctor_lps : ∀ e ∈ spec.flatCtors, e.2.2.cv.levelParams = spec.lps
  isProp_ok : spec.isProp = (Ix.Kernel.Level.isEquiv spec.resSort .zero == some true)
  /-- `IndCapsWF`, container metadata alignment (`all`, `nparams`, `ctors`),
  and capability-flag validity (`eta`, `unitlike`). -/
  members_capsWF : ∀ mem ∈ spec.members, Ix.Kernel.IndCapsWF (.indInfo mem.cv mem.caps)
  members_caps_ok : ∀ mem ∈ spec.members,
    mem.caps.all = spec.memberNames ∧
    mem.caps.nparams = spec.nP ∧
    mem.caps.ctors = mem.ctors.map (·.cv.name) ∧
    (mem.caps.unitlike = true →
      mem.nIdx = 0 ∧ mem.caps.unitParams = spec.nP ∧
      (mem.ctors = [] ∨ ∃ c0, mem.ctors = [c0] ∧ c0.nF = 0)) ∧
    (mem.caps.eta = true →
      mem.nIdx = 0 ∧ spec.isProp = false ∧
      (∀ j, j < mem.caps.etaFields → env.find? (Ix.Kernel.projFnName mem.cv.name j) = none) ∧
      ∃ c0, mem.ctors = [c0] ∧ mem.caps.etaCtor = some c0.cv.name ∧
        mem.caps.etaParams = spec.nP ∧ mem.caps.etaFields = c0.nF)
  /-- Stage 1: member formers (including alias formers), parameter agreement,
  root hole fvars, and index binder sorts. -/
  memberSynTys_len : w.memberSynTys.length = spec.members.length
  memberIdxSorts_len : w.memberIdxSorts.length = spec.members.length
  params_len : w.params.length = spec.nP
  params_open : ∀ syn0, w.memberSynTys[0]? = some syn0 →
    ∃ rest, openPisAtFvars spec.nP syn0 0 = some (w.params, rest)
  holes_len : w.holes.length = spec.members.length
  holes_ok : ∀ m, m < spec.members.length → ∃ synM instM,
    w.memberSynTys[m]? = some synM ∧
    uInstPisWith w.params synM = some instM ∧
    w.holes[m]? = some (.fvar (spec.nP + m) instM)
  formers_ok : ∀ m, m < spec.members.length → ∃ mem synTy isorts bs s tq,
    spec.members[m]? = some mem ∧
    w.memberSynTys[m]? = some synTy ∧
    w.memberIdxSorts[m]? = some isorts ∧
    ConstantValRunJ J.toJudgements env ⟨mem.cv.name, mem.cv.levelParams, mem.rawType⟩ mem.cv.type ∧
    (mem.cv.type = synTy ∨
      (∀ j, mem.cv.type.piBinders.2 ≠ .bvar j) ∧
      (∀ s₀, mem.cv.type.piBinders.2 = .sort s₀ →
        mem.cv.type.piBinders.1.length = spec.nP + mem.nIdx ∧
        ∀ φ : LevelParam → Nat, Level.eval φ s₀ = Level.eval φ spec.resSort) ∧
      ∃ synRaw,
        ConstantValRunJ J.toJudgements env ⟨mem.cv.name, mem.cv.levelParams, synRaw⟩ synTy ∧
        J.defeq env 0 mem.cv.type synTy) ∧
    synTy.stripPis (spec.nP + mem.nIdx) = some (bs, .sort s) ∧
    (∀ φ : LevelParam → Nat, Level.eval φ s = Level.eval φ spec.resSort) ∧
    openPisAtFvars (spec.nP + mem.nIdx) synTy 0 = some tq ∧
    BlockFieldSortsJ J.toJudgements (envAfterFormers spec env) true spec.resSort
      spec.nP (tq.1.drop spec.nP) [] mem.nIdx isorts false ∧
    (∀ u ∈ isorts, ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ mem.idxSort)
  formers_agree : ∀ m, 0 < m → m < spec.members.length → ∃ syn0 synM tq0 tqM,
    w.memberSynTys[0]? = some syn0 ∧ w.memberSynTys[m]? = some synM ∧
    openPisAtFvars spec.nP syn0 0 = some tq0 ∧
    openPisAtFvars spec.nP synM 0 = some tqM ∧
    tqM.1.length = tq0.1.length ∧
    (StructDomsJ J.toJudgements env 0 tqM.1 (tq0.1.map Expr.fvarTypeD) spec.nP ∨
     SharedStructDomsJ J.toJudgements env tqM.1 tq0.1 spec.nP)
  /-- Stage 2: block constructors checked at `envAfterFormers`, with declared
  telescopes, pre-block member-free result index args, field sorts, and `PosTeleD`
  derivations (including `.cont` for nested containers) over `spec.posCtx`. -/
  ctorFieldSorts_len : w.ctorFieldSorts.length = spec.members.length
  ctors_ok :
    let env₁ := envAfterFormers spec env
    let ctx := spec.posCtx
    ∀ m, m < spec.members.length → ∃ mem synM ss,
      spec.members[m]? = some mem ∧
      w.memberSynTys[m]? = some synM ∧
      w.ctorFieldSorts[m]? = some ss ∧
      ss.length = mem.ctors.length ∧
      ∀ j, j < mem.ctors.length → ∃ c sorts cbs cbody cq tq xq tyC sC,
        mem.ctors[j]? = some c ∧ ss[j]? = some sorts ∧
        ConstantValRunJ J.toJudgements env₁
          ⟨c.cv.name, c.cv.levelParams, c.rawType⟩ c.cv.type ∧
        c.cv.type.stripPis (spec.nP + c.nF) = some (cbs, cbody) ∧
        Ix.Kernel.structCtorResidOk mem.cv.name spec.lps spec.nP c.nF mem.nIdx cbody = true ∧
        openPisAtFvars spec.nP c.cv.type 0 = some cq ∧
        openPisAtFvars spec.nP synM 0 = some tq ∧
        (StructDomsJ J.toJudgements env₁ 0 cq.1 (tq.1.map Expr.fvarTypeD) spec.nP ∨
         SharedStructDomsJ J.toJudgements env₁ cq.1 tq.1 spec.nP) ∧
        openPisAtFvars c.nF cq.2 spec.nP = some xq ∧
        xq.2.getAppFn = .const mem.cv.name (spec.lps.map .param) ∧
        xq.2.getAppArgs.take spec.nP = cq.1 ∧
        xq.2.getAppArgs.length = spec.nP + mem.nIdx ∧
        (∀ x ∈ xq.1, x.fvarTypeD.constsResolve env₁ = true) ∧
        (∀ e ∈ xq.2.getAppArgs.drop spec.nP,
          (e.constsResolve env = true ∨ e.constsResolve env₁ = true) ∧
          exprMemberFree spec.memberNames e = true) ∧
        BlockFieldSortsJ J.toJudgements env₁ spec.isProp spec.resSort
          spec.nP xq.1 (xq.2.getAppArgs.drop spec.nP) c.nF sorts false ∧
        uNestCrest spec.memberNames (spec.lps.map .param) w.params w.holes c.cv.type =
          some c.openedCur ∧
        (∃ canon, uNestCanonCrest spec.memberNames (spec.lps.map .param) spec.nP c.cv.type =
          some canon ∧ uNestOcc spec.memberNames 0 0 canon = false) ∧
        J.infer env₁ ctx.hi c.openedCur tyC ∧
        J.sort env₁ ctx.hi tyC sC ∧
        PosTeleD J env₁ ctx ctx.hi c.nF 0 c.openedCur c.ords c.domNfs m c.resArgs ∧
        (c.domNfs.all (exprMemberFree spec.memberNames) &&
         c.resArgs.all (exprMemberFree spec.memberNames)) = true ∧
        ((∃ (absBms : List BinderMeta) (absRes : Expr md) (xqAbs : List (Expr md) × Expr md)
            (absSorts : List Level),
            absBms.length = c.nF ∧
            openPisAtFvars c.nF (Ix.Kernel.closeTelescope (c.domNfs.zip absBms) ctx.hi absRes) ctx.hi =
              some xqAbs ∧
            BlockFieldSortsJ J.toJudgements env₁ spec.isProp spec.resSort
              ctx.hi xqAbs.1 [] c.nF absSorts false) ∨
         (spec.isProp = false → ∀ φ : LevelParam → Nat, Level.eval φ sC ≤ Level.eval φ spec.resSort))
  /-- Stage 3: optional recursor family (`spec.recs = []` allowed; otherwise
  `UniformRecsProof` at `envAfterCtors spec env`). -/
  recs_ok :
    (spec.recs = [] ∧ w.recW = none) ∨
    ∃ rw, w.recW = some rw ∧
      UniformRecsProof J (envAfterCtors spec env) spec (envAfterRecs spec env) rw
  /-- Stage 4: optional projection tables (1-ctor, 0-idx structures at `off = 1`,
  supporting dependent maybe-Prop fields via `structProjBodies`/`structProjGuards`). -/
  tables_ok : ∀ tbl ∈ spec.tables,
    (∃ (m : Nat) (mem : UniformMemberSpec md) (c0 : UniformCtorSpec md) (sorts : List Level),
      spec.members[m]? = some mem ∧
      mem.cv.name = tbl.structName ∧
      mem.nIdx = 0 ∧ mem.ctors = [c0] ∧
      tbl.levelParams = spec.lps ∧ tbl.numParams = spec.nP ∧
      tbl.ctor = c0.cv.name ∧ tbl.numFields = c0.nF ∧
      tbl.structSort = spec.resSort ∧ tbl.off = 1 ∧
      w.ctorFieldSorts[m]? = some [sorts] ∧
      Ix.Kernel.structProjBodies mem.cv.name spec.nP c0.nF c0.cv.type = some tbl.bodies ∧
      tbl.guards = Ix.Kernel.structProjGuards c0.cv.type spec.nP c0.nF sorts) ∧
    tbl.bodies.size = tbl.numFields ∧
    (∀ (i : Nat) (b : Expr md), tbl.bodies[i]? = some b →
      b.hasFvar = false ∧
      b.allLevelParamsDefined tbl.levelParams = true ∧
      b.constsResolve (envAfterRecs spec env) = true ∧
      b.looseBVarsBounded (tbl.numParams + 1) = true) ∧
    (∀ j, j < tbl.numFields → env.find? (Ix.Kernel.projFnName tbl.structName j) = none) ∧
    (∀ i, i < tbl.numFields →
      Ix.Kernel.TowerHead (envAfterRecs spec env) (tbl.entry i) ∧
      TowerO5 (tbl.entry i))
  /-- Exact final environment equation. -/
  env_eq : env₂ = envAfterTables spec env

/-- **Declarative checked uniform inductive block** over ANY `J : JudgementsW md`
(`rulesJW`, `rulesJNDW`, `runJW`), consumed by `BlockSound.declUniformBlockChecked_*`. -/
def UniformBlockChecked (J : JudgementsW md) (env : Env md)
    (spec : UniformBlockSpec md) (env₂ : Env md) : Prop :=
  ∃ w : UniformBlockWitness md, UniformBlockProof J env spec env₂ w

theorem UniformBlockProof.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env env₂ : Env md} {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    (h : UniformBlockProof J₁ env spec env₂ w) :
    UniformBlockProof J₂ env spec env₂ w where
  k_pos := h.k_pos
  names_nodup := h.names_nodup
  names_fresh := h.names_fresh
  names_notReserved := h.names_notReserved
  names_noOldTables := h.names_noOldTables
  no_bool_true := h.no_bool_true
  no_bool_false := h.no_bool_false
  no_str_lit_members := h.no_str_lit_members
  member_lps := h.member_lps
  ctor_lps := h.ctor_lps
  isProp_ok := h.isProp_ok
  members_capsWF := h.members_capsWF
  members_caps_ok := h.members_caps_ok
  memberSynTys_len := h.memberSynTys_len
  memberIdxSorts_len := h.memberIdxSorts_len
  params_len := h.params_len
  params_open := h.params_open
  holes_len := h.holes_len
  holes_ok := h.holes_ok
  formers_ok := fun m hm => by
    obtain ⟨mem, synTy, isorts, bs, s, tq, h1, h2, h3, hrun, hsyn, hst, hs, hop, hfs, his⟩ :=
      h.formers_ok m hm
    refine ⟨mem, synTy, isorts, bs, s, tq, h1, h2, h3,
      UniformBlockRecord.constantValRunJ_mapJ hH hrun, ?_, hst, hs, hop,
      blockFieldSortsJ_mapJ hH hfs, his⟩
    rcases hsyn with heq | ⟨hnob, hsortEq, synRaw, hsr, hde⟩
    · exact Or.inl heq
    · exact Or.inr ⟨hnob, hsortEq, synRaw, UniformBlockRecord.constantValRunJ_mapJ hH hsr, hH.defeq hde⟩
  formers_agree := fun m hm1 hm2 => by
    obtain ⟨syn0, synM, tq0, tqM, h1, h2, h3, h4, h5, hdoms⟩ := h.formers_agree m hm1 hm2
    exact ⟨syn0, synM, tq0, tqM, h1, h2, h3, h4, h5,
      hdoms.elim (fun h' => Or.inl (structDomsJ_mapJ hH h'))
        (fun h' => Or.inr (sharedStructDomsJ_mapJ hH h'))⟩
  ctorFieldSorts_len := h.ctorFieldSorts_len
  ctors_ok := fun m hm => by
    obtain ⟨mem, synM, ss, h1, h2, h3, h4, hctors⟩ := h.ctors_ok m hm
    refine ⟨mem, synM, ss, h1, h2, h3, h4, fun j hj => ?_⟩
    obtain ⟨c, sorts, cbs, cbody, cq, tq, xq, tyC, sC,
      d1, d2, hrun, d4, d5, d6, d7, hdoms, d8, d9, d10, d11, d12, d13, hfs,
      hcrest, hcanon, hinf, hso, hpt, hmf, habs⟩ := hctors j hj
    exact ⟨c, sorts, cbs, cbody, cq, tq, xq, tyC, sC,
      d1, d2, UniformBlockRecord.constantValRunJ_mapJ hH hrun,
      d4, d5, d6, d7,
      hdoms.elim (fun h' => Or.inl (structDomsJ_mapJ hH h'))
        (fun h' => Or.inr (sharedStructDomsJ_mapJ hH h')),
      d8, d9, d10, d11, d12, d13,
      blockFieldSortsJ_mapJ hH hfs, hcrest, hcanon, hH.infer hinf, hH.sort hso,
      hpt.mapJ hH, hmf,
      habs.elim
        (fun ⟨absBms, absRes, xqAbs, absSorts, hbl, hop, hbfs⟩ =>
          Or.inl ⟨absBms, absRes, xqAbs, absSorts, hbl, hop, blockFieldSortsJ_mapJ hH hbfs⟩)
        Or.inr⟩
  recs_ok := by
    rcases h.recs_ok with hnil | ⟨rw, hrw, hproof⟩
    · exact Or.inl hnil
    · exact Or.inr ⟨rw, hrw, hproof.mapJ hH⟩
  tables_ok := h.tables_ok
  env_eq := h.env_eq

theorem UniformBlockChecked.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (h : UniformBlockChecked J₁ env spec env₂) :
    UniformBlockChecked J₂ env spec env₂ :=
  let ⟨w, hw⟩ := h
  ⟨w, hw.mapJ hH⟩

theorem UniformBlockChecked.of_rulesJNDW {env env₂ : Env md} {spec : UniformBlockSpec md}
    (h : UniformBlockChecked (rulesJNDW (md := md)) env spec env₂) :
    UniformBlockChecked (rulesJW (md := md)) env spec env₂ :=
  h.mapJ rulesJNDW_to_rulesJW

theorem UniformBlockChecked.of_runJW {F : Nat} {env env₂ : Env md} {spec : UniformBlockSpec md}
    (h : UniformBlockChecked (runJW (md := md) .verified F) env spec env₂) :
    UniformBlockChecked (rulesJW (md := md)) env spec env₂ :=
  h.mapJ (runJW_to_rulesJW F)

/-- Environment extension for any `UniformBlockChecked`. -/
theorem UniformBlockChecked.envExt {J : JudgementsW md} {env env₂ : Env md}
    {spec : UniformBlockSpec md} (h : UniformBlockChecked J env spec env₂) :
    EnvExt env env₂ := by
  obtain ⟨_, hw⟩ := h
  rw [hw.env_eq, envAfterTables_eq_consInfos]
  exact consInfos_envExt env (blockInfos spec) hw.names_fresh hw.names_noOldTables

/-- Environment extension for any standalone `UniformRecsChecked`. -/
theorem UniformRecsChecked.envExt {J : JudgementsW md} {env env₂ : Env md}
    {spec : UniformBlockSpec md} (h : UniformRecsChecked J env spec env₂) :
    EnvExt env env₂ := by
  obtain ⟨_, hw⟩ := h
  rw [hw.env_eq, consRecs]
  refine consInfos_envExt env (spec.recs.map UniformBlockSpec.recInfo) ?_ ?_
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact hw.recs_fresh r hr
  · intro c hc T cv caps hT
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact hw.recs_noOldTables r hr hT

end Ix.Kernel.Model.Uniform
