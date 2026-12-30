module

public import IxCK.ConIx.Verify.EnvBuildSound

public section

/-!
# Phase-A `ConIxEnv` Extension, Level/Expr Constructors, & Constant Installation Soundness

Shared Phase-A invariant preservation lemmas for `IxCK.ConIx.Verify.IxeV6Sound` and
`IxCK.ConIx.Verify.CfkFastSound`:
1. `isConIxEmptyKey`, `ConIxEnvKeysClean`, `ConIxEnvEmptyMetaZero`, `ConIxEnvExt`,
   `ceMapKey`, `exprMapKeys`, and monotonicity of `LvlDenotes`, `ExprDenotes`, `EnvSoAInv`.
2. Phase-A `EnvLevelSoA.{internRaw, mkZero, mkSucc, mkParam, mkMaxCore, mkMax, mkIMax}` specs.
3. Phase-A `EnvExprSoA.pushNode`, `pushEnvExtra`, `pushEnvLvlSlice`, `internEnvExpr2`, and all
   `ConIxEnv.{mkBVar, mkSort, mkConst0, mkConst1, mkConst, mkApp, mkLam, mkForallE, mkLetE,
   mkNatLit, mkStrLit, mkProj}` specs.
4. `ConIxEnv.setConstKey`, `ConstSoA.setEntry`, `installConstWithMasks`, `RecRuleSoA.pushRule`,
   `ProjTableSoA.pushTable`, and `computePropFlagsForConst` soundness.
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (Env Expr Key Level LevelParam Literal BinderMeta ConstantInfo ConstantVal)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## Section 1: `isConIxEmptyKey`, `ConIxEnvKeysClean`, `ConIxEnvExt`, & `ceMapKey` -/

/-- Predicate identifying the internal sentinel keys produced by `conIxEmptyKey idx`. -/
def isConIxEmptyKey : Key .anon → Prop
  | .aux (.aux (.id a) .projTable) (.projFn _) => a = conIxZeroAddr
  | _ => False

theorem isConIxEmptyKey_conIxEmptyKey (idx : Nat) : isConIxEmptyKey (conIxEmptyKey idx) := by
  unfold isConIxEmptyKey conIxEmptyKey; rfl

theorem not_isConIxEmptyKey_role (r : Ix.Kernel.Role) : ¬ isConIxEmptyKey (.role r) := by
  intro h; exact h

theorem not_isConIxEmptyKey_id (a : Address) : ¬ isConIxEmptyKey (.id a) := by
  intro h; exact h

/-- Key substitution transporting unbound `conIxEmptyKey idx` sentinels to `ce₂.keyOfCid idx`
while acting as the identity on EVERY real constant key. -/
noncomputable def ceMapKey (ce₂ : ConIxEnv) : Key .anon → Key .anon
  | .aux (.aux (.id a) .projTable) (.projFn idx) =>
      open Classical in
      if a = conIxZeroAddr then ce₂.keyOfCid (UInt32.ofNat idx)
      else .aux (.aux (.id a) .projTable) (.projFn idx)
  | k => k

theorem ceMapKey_eq_self {ce₂ : ConIxEnv} {k : Key .anon} (hk : ¬ isConIxEmptyKey k) :
    ceMapKey ce₂ k = k := by
  unfold ceMapKey
  split
  · next a idx =>
    have hne : a ≠ conIxZeroAddr := hk
    simp [hne]
  · rfl

theorem ceMapKey_conIxEmptyKey (ce₂ : ConIxEnv) (idx : Nat) :
    ceMapKey ce₂ (conIxEmptyKey idx) = ce₂.keyOfCid (UInt32.ofNat idx) := by
  unfold ceMapKey conIxEmptyKey
  simp

/-- Pure key-renaming morphism on `Expr .anon`. -/
def exprMapKeys (σ : Key .anon → Key .anon) : Expr .anon → Expr .anon
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i (exprMapKeys σ ty)
  | .sort u => .sort u
  | .const k us => .const (σ k) us
  | .app f x => .app (exprMapKeys σ f) (exprMapKeys σ x)
  | .lam ty b mb => .lam (exprMapKeys σ ty) (exprMapKeys σ b) mb
  | .forallE ty b mb => .forallE (exprMapKeys σ ty) (exprMapKeys σ b) mb
  | .letE ty v b lm => .letE (exprMapKeys σ ty) (exprMapKeys σ v) (exprMapKeys σ b) lm
  | .lit l => .lit l
  | .proj s i e => .proj (σ s) i (exprMapKeys σ e)

theorem exprMapKeys_id : ∀ (E : Expr .anon), exprMapKeys id E = E
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ ty => by simp [exprMapKeys, exprMapKeys_id ty]
  | .app f x => by simp [exprMapKeys, exprMapKeys_id f, exprMapKeys_id x]
  | .lam ty b _ => by simp [exprMapKeys, exprMapKeys_id ty, exprMapKeys_id b]
  | .forallE ty b _ => by simp [exprMapKeys, exprMapKeys_id ty, exprMapKeys_id b]
  | .letE ty v b _ => by simp [exprMapKeys, exprMapKeys_id ty, exprMapKeys_id v, exprMapKeys_id b]
  | .proj _ _ e => by simp [exprMapKeys, exprMapKeys_id e]

theorem exprMapKeys_getAppFn (σ : Key .anon → Key .anon) :
    ∀ (E : Expr .anon), (exprMapKeys σ E).getAppFn = exprMapKeys σ E.getAppFn
  | .app f _ => by simp [exprMapKeys, Expr.getAppFn, exprMapKeys_getAppFn σ f]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

theorem exprMapKeys_numArgs (σ : Key .anon → Key .anon) :
    ∀ (E : Expr .anon), (exprMapKeys σ E).numArgs = E.numArgs
  | .app f _ => by simp [exprMapKeys, Expr.numArgs, exprMapKeys_numArgs σ f]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

theorem exprMapKeys_hasLooseBVar (σ : Key .anon → Key .anon) :
    ∀ (E : Expr .anon) (k : Nat), exprHasLooseBVar (exprMapKeys σ E) k = exprHasLooseBVar E k
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, k => by simp [exprMapKeys, exprHasLooseBVar, exprMapKeys_hasLooseBVar σ f, exprMapKeys_hasLooseBVar σ a]
  | .lam t b _, k => by simp [exprMapKeys, exprHasLooseBVar, exprMapKeys_hasLooseBVar σ t, exprMapKeys_hasLooseBVar σ b]
  | .forallE t b _, k => by simp [exprMapKeys, exprHasLooseBVar, exprMapKeys_hasLooseBVar σ t, exprMapKeys_hasLooseBVar σ b]
  | .letE t v b _, k => by
    simp [exprMapKeys, exprHasLooseBVar, exprMapKeys_hasLooseBVar σ t, exprMapKeys_hasLooseBVar σ v,
          exprMapKeys_hasLooseBVar σ b]
  | .proj _ _ s, k => exprMapKeys_hasLooseBVar σ s k

theorem exprMapKeys_bvarBound (σ : Key .anon → Key .anon) :
    ∀ (E : Expr .anon), (exprMapKeys σ E).bvarBound = E.bvarBound
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by simp [exprMapKeys, Expr.bvarBound, exprMapKeys_bvarBound σ f, exprMapKeys_bvarBound σ a]
  | .lam t b _ => by simp [exprMapKeys, Expr.bvarBound, exprMapKeys_bvarBound σ t, exprMapKeys_bvarBound σ b]
  | .forallE t b _ => by simp [exprMapKeys, Expr.bvarBound, exprMapKeys_bvarBound σ t, exprMapKeys_bvarBound σ b]
  | .letE t v b _ => by
    simp [exprMapKeys, Expr.bvarBound, exprMapKeys_bvarBound σ t, exprMapKeys_bvarBound σ v, exprMapKeys_bvarBound σ b]
  | .proj _ _ s => exprMapKeys_bvarBound σ s

theorem exprMapKeys_hasFvar (σ : Key .anon → Key .anon) :
    ∀ (E : Expr .anon), (exprMapKeys σ E).hasFvar = E.hasFvar
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by simp [exprMapKeys, Expr.hasFvar, exprMapKeys_hasFvar σ f, exprMapKeys_hasFvar σ a]
  | .lam t b _ => by simp [exprMapKeys, Expr.hasFvar, exprMapKeys_hasFvar σ t, exprMapKeys_hasFvar σ b]
  | .forallE t b _ => by simp [exprMapKeys, Expr.hasFvar, exprMapKeys_hasFvar σ t, exprMapKeys_hasFvar σ b]
  | .letE t v b _ => by
    simp [exprMapKeys, Expr.hasFvar, exprMapKeys_hasFvar σ t, exprMapKeys_hasFvar σ v, exprMapKeys_hasFvar σ b]
  | .proj _ _ s => exprMapKeys_hasFvar σ s

theorem exprMapKeys_noLP (σ : Key .anon → Key .anon) :
    ∀ (E : Expr .anon), ExprNoLP E → ExprNoLP (exprMapKeys σ E)
  | .bvar _, _ | .lit _, _ => trivial
  | .sort _, h | .const _ _, h => h
  | .fvar _ ty, h => exprMapKeys_noLP σ ty h
  | .app f x, ⟨h1, h2⟩ => ⟨exprMapKeys_noLP σ f h1, exprMapKeys_noLP σ x h2⟩
  | .lam t b _, ⟨h1, h2, h3⟩ => ⟨exprMapKeys_noLP σ t h1, exprMapKeys_noLP σ b h2, h3⟩
  | .forallE t b _, ⟨h1, h2, h3⟩ => ⟨exprMapKeys_noLP σ t h1, exprMapKeys_noLP σ b h2, h3⟩
  | .letE t v b _, ⟨h1, h2, h3⟩ => ⟨exprMapKeys_noLP σ t h1, exprMapKeys_noLP σ v h2, exprMapKeys_noLP σ b h3⟩
  | .proj _ _ s, h => exprMapKeys_noLP σ s h

/-- Cleanliness invariant for `ConIxEnv.constKeys`:
1. Every empty-sentinel slot `cid` holds `conIxEmptyKey cid.toNat` (exact slot index).
2. Every role-pinned slot `cidToRole? cid = some r` holds `.role r`.
3. Every role-pinned slot `cidToRole? cid = some r` lies strictly within `ce.constKeys.size`.
4. Every installed constant (`cmetaKind ≠ ckindEmpty`) has a non-empty key (`¬ isConIxEmptyKey`). -/
structure ConIxEnvKeysClean (ce : ConIxEnv) : Prop where
  emptyIdx : ∀ cid : ConstId, isConIxEmptyKey (ce.keyOfCid cid) → ce.keyOfCid cid = conIxEmptyKey cid.toNat
  roles    : ∀ (cid : ConstId) (r : Ix.Kernel.Role), cidToRole? cid = some r → ce.keyOfCid cid = .role r
  rolesInBounds : ∀ (cid : ConstId) (r : Ix.Kernel.Role), cidToRole? cid = some r → cid.toNat < ce.constKeys.size
  instNonEmpty : ∀ cid : ConstId, cid.toNat < ce.consts.size →
    cmetaKind (ce.consts.meta0At cid) ≠ ckindEmpty → ¬ isConIxEmptyKey (ce.keyOfCid cid)

/-- Every empty slot (`cmetaKind = ckindEmpty`) in `ce.consts` has `meta0 = 0` (so all `propFlags` are `0`). -/
@[expose] def ConIxEnvEmptyMetaZero (ce : ConIxEnv) : Prop :=
  ∀ cid : ConstId, cmetaKind (ce.consts.meta0At cid) = ckindEmpty → ce.consts.meta0At cid = (0 : UInt32)

/-- Monotone extension relation on Phase-A `ConIxEnv`. -/
structure ConIxEnvExt (ce₁ ce₂ : ConIxEnv) : Prop where
  lvlsLe       : ce₁.levels.info.size ≤ ce₂.levels.info.size
  lvlsAgree    : ∀ i, i < ce₁.levels.info.size →
    ce₂.levels.infoAt i = ce₁.levels.infoAt i ∧
    ce₂.levels.arg0At i = ce₁.levels.arg0At i ∧
    ce₂.levels.arg1At i = ce₁.levels.arg1At i
  exprsLe      : ce₁.exprs.totalSize.toNat ≤ ce₂.exprs.totalSize.toNat
  exprsAgree   : ∀ e : ExprId, e.toNat < ce₁.exprs.totalSize.toNat →
    ce₂.exprs.infoAt e = ce₁.exprs.infoAt e ∧
    ce₂.exprs.arg0At e = ce₁.exprs.arg0At e ∧
    ce₂.exprs.arg1At e = ce₁.exprs.arg1At e ∧
    ce₂.exprs.maskLoAt e = ce₁.exprs.maskLoAt e ∧
    ce₂.exprs.maskHiAt e = ce₁.exprs.maskHiAt e
  lvlSlicesLe    : ce₁.exprs.lvlSlices.size ≤ ce₂.exprs.lvlSlices.size
  lvlSlicesAgree : ∀ i, i < ce₁.exprs.lvlSlices.size →
    ce₂.exprs.lvlSlices.getD i 0 = ce₁.exprs.lvlSlices.getD i 0
  extraLe      : ce₁.exprs.extra0.size ≤ ce₂.exprs.extra0.size
  extra1Le     : ce₁.exprs.extra1.size ≤ ce₂.exprs.extra1.size
  extraAgree   : ∀ i, i < ce₁.exprs.extra0.size →
    ce₂.exprs.extra0.getD i 0 = ce₁.exprs.extra0.getD i 0 ∧
    ce₂.exprs.extra1.getD i 0 = ce₁.exprs.extra1.getD i 0
  natLe        : ce₁.exprs.natPool.size ≤ ce₂.exprs.natPool.size
  natAgree     : ∀ i, i < ce₁.exprs.natPool.size →
    ce₂.exprs.natPool.getD i 0 = ce₁.exprs.natPool.getD i 0
  strOffLe     : ce₁.exprs.strOff.size ≤ ce₂.exprs.strOff.size
  strOffAgree  : ∀ i, i < ce₁.exprs.strOff.size →
    ce₂.exprs.strOff.getD i 0 = ce₁.exprs.strOff.getD i 0
  strBytesLe   : ce₁.exprs.strBytes.size ≤ ce₂.exprs.strBytes.size
  strBytesAgree : ∀ i, i < ce₁.exprs.strBytes.size →
    ce₂.exprs.strBytes.getD i 0 = ce₁.exprs.strBytes.getD i 0
  constsLe     : ce₁.consts.size ≤ ce₂.consts.size
  constsAgree  : ∀ cid : ConstId, cid.toNat < ce₁.consts.size →
    cmetaKind (ce₁.consts.meta0At cid) ≠ ckindEmpty →
    ce₂.consts.meta0At cid = ce₁.consts.meta0At cid ∧
    ce₂.consts.typeIdAt cid = ce₁.consts.typeIdAt cid ∧
    ce₂.consts.valAt cid = ce₁.consts.valAt cid ∧
    ce₂.consts.aux0At cid = ce₁.consts.aux0At cid ∧
    ce₂.consts.aux1At cid = ce₁.consts.aux1At cid ∧
    ce₂.consts.declLimitAt cid = ce₁.consts.declLimitAt cid
  recRulesLe   : ce₁.recRules.size ≤ ce₂.recRules.size
  recRulesAgree : ∀ i, i < ce₁.recRules.size →
    ce₂.recRules.ctorCid.getD i 0 = ce₁.recRules.ctorCid.getD i 0 ∧
    ce₂.recRules.ctorParams.getD i 0 = ce₁.recRules.ctorParams.getD i 0 ∧
    ce₂.recRules.nfields.getD i 0 = ce₁.recRules.nfields.getD i 0 ∧
    ce₂.recRules.rhs.getD i nullHandle = ce₁.recRules.rhs.getD i nullHandle ∧
    ce₂.recRules.flags.getD i 0 = ce₁.recRules.flags.getD i 0
  projTblsLe   : ce₁.projTbls.structCid.size ≤ ce₂.projTbls.structCid.size
  projBodiesLe : ce₁.projTbls.bodies.size ≤ ce₂.projTbls.bodies.size
  projGuardsLe : ce₁.projTbls.guards.size ≤ ce₂.projTbls.guards.size
  projTblsAgree : ∀ i, i < ce₁.projTbls.structCid.size →
    ce₂.projTbls.structCid.getD i 0 = ce₁.projTbls.structCid.getD i 0 ∧
    ce₂.projTbls.ctorCid.getD i 0 = ce₁.projTbls.ctorCid.getD i 0 ∧
    ce₂.projTbls.numLvls.getD i 0 = ce₁.projTbls.numLvls.getD i 0 ∧
    ce₂.projTbls.numParams.getD i 0 = ce₁.projTbls.numParams.getD i 0 ∧
    ce₂.projTbls.numFields.getD i 0 = ce₁.projTbls.numFields.getD i 0 ∧
    ce₂.projTbls.structSort.getD i 0 = ce₁.projTbls.structSort.getD i 0 ∧
    ce₂.projTbls.bodyStart.getD i 0 = ce₁.projTbls.bodyStart.getD i 0 ∧
    ce₂.projTbls.guardStart.getD i 0 = ce₁.projTbls.guardStart.getD i 0
  projBodiesAgree : ∀ i, i < ce₁.projTbls.bodies.size →
    ce₂.projTbls.bodies.getD i nullHandle = ce₁.projTbls.bodies.getD i nullHandle
  projGuardsAgree : ∀ i, i < ce₁.projTbls.guards.size →
    ce₂.projTbls.guards.getD i 0 = ce₁.projTbls.guards.getD i 0
  keysAgree    : ∀ cid : ConstId, ¬ isConIxEmptyKey (ce₁.keyOfCid cid) →
    ce₂.keyOfCid cid = ce₁.keyOfCid cid

theorem ConIxEnvExt.refl (ce : ConIxEnv) : ConIxEnvExt ce ce where
  lvlsLe := Nat.le_refl _
  lvlsAgree _ _ := ⟨rfl, rfl, rfl⟩
  exprsLe := Nat.le_refl _
  exprsAgree _ _ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  lvlSlicesLe := Nat.le_refl _
  lvlSlicesAgree _ _ := rfl
  extraLe := Nat.le_refl _
  extra1Le := Nat.le_refl _
  extraAgree _ _ := ⟨rfl, rfl⟩
  natLe := Nat.le_refl _
  natAgree _ _ := rfl
  strOffLe := Nat.le_refl _
  strOffAgree _ _ := rfl
  strBytesLe := Nat.le_refl _
  strBytesAgree _ _ := rfl
  constsLe := Nat.le_refl _
  constsAgree _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  recRulesLe := Nat.le_refl _
  recRulesAgree _ _ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  projTblsLe := Nat.le_refl _
  projBodiesLe := Nat.le_refl _
  projGuardsLe := Nat.le_refl _
  projTblsAgree _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  projBodiesAgree _ _ := rfl
  projGuardsAgree _ _ := rfl
  keysAgree _ _ := rfl

theorem ConIxEnvExt.trans {ce₁ ce₂ ce₃ : ConIxEnv}
    (h12 : ConIxEnvExt ce₁ ce₂) (h23 : ConIxEnvExt ce₂ ce₃) : ConIxEnvExt ce₁ ce₃ where
  lvlsLe := Nat.le_trans h12.lvlsLe h23.lvlsLe
  lvlsAgree i hi := by
    have a1 := h12.lvlsAgree i hi
    have a2 := h23.lvlsAgree i (Nat.lt_of_lt_of_le hi h12.lvlsLe)
    exact ⟨a2.1.trans a1.1, a2.2.1.trans a1.2.1, a2.2.2.trans a1.2.2⟩
  exprsLe := Nat.le_trans h12.exprsLe h23.exprsLe
  exprsAgree e he := by
    have a1 := h12.exprsAgree e he
    have a2 := h23.exprsAgree e (Nat.lt_of_lt_of_le he h12.exprsLe)
    exact ⟨a2.1.trans a1.1, a2.2.1.trans a1.2.1, a2.2.2.1.trans a1.2.2.1,
           a2.2.2.2.1.trans a1.2.2.2.1, a2.2.2.2.2.trans a1.2.2.2.2⟩
  lvlSlicesLe := Nat.le_trans h12.lvlSlicesLe h23.lvlSlicesLe
  lvlSlicesAgree i hi := (h23.lvlSlicesAgree i (Nat.lt_of_lt_of_le hi h12.lvlSlicesLe)).trans (h12.lvlSlicesAgree i hi)
  extraLe := Nat.le_trans h12.extraLe h23.extraLe
  extra1Le := Nat.le_trans h12.extra1Le h23.extra1Le
  extraAgree i hi := by
    have a1 := h12.extraAgree i hi
    have a2 := h23.extraAgree i (Nat.lt_of_lt_of_le hi h12.extraLe)
    exact ⟨a2.1.trans a1.1, a2.2.trans a1.2⟩
  natLe := Nat.le_trans h12.natLe h23.natLe
  natAgree i hi := (h23.natAgree i (Nat.lt_of_lt_of_le hi h12.natLe)).trans (h12.natAgree i hi)
  strOffLe := Nat.le_trans h12.strOffLe h23.strOffLe
  strOffAgree i hi := (h23.strOffAgree i (Nat.lt_of_lt_of_le hi h12.strOffLe)).trans (h12.strOffAgree i hi)
  strBytesLe := Nat.le_trans h12.strBytesLe h23.strBytesLe
  strBytesAgree i hi := (h23.strBytesAgree i (Nat.lt_of_lt_of_le hi h12.strBytesLe)).trans (h12.strBytesAgree i hi)
  constsLe := Nat.le_trans h12.constsLe h23.constsLe
  constsAgree cid hc hne := by
    have a1 := h12.constsAgree cid hc hne
    have a2 := h23.constsAgree cid (Nat.lt_of_lt_of_le hc h12.constsLe) (a1.1.symm ▸ hne)
    exact ⟨a2.1.trans a1.1, a2.2.1.trans a1.2.1, a2.2.2.1.trans a1.2.2.1,
           a2.2.2.2.1.trans a1.2.2.2.1, a2.2.2.2.2.1.trans a1.2.2.2.2.1, a2.2.2.2.2.2.trans a1.2.2.2.2.2⟩
  recRulesLe := Nat.le_trans h12.recRulesLe h23.recRulesLe
  recRulesAgree i hi := by
    have a1 := h12.recRulesAgree i hi
    have a2 := h23.recRulesAgree i (Nat.lt_of_lt_of_le hi h12.recRulesLe)
    exact ⟨a2.1.trans a1.1, a2.2.1.trans a1.2.1, a2.2.2.1.trans a1.2.2.1,
           a2.2.2.2.1.trans a1.2.2.2.1, a2.2.2.2.2.trans a1.2.2.2.2⟩
  projTblsLe := Nat.le_trans h12.projTblsLe h23.projTblsLe
  projBodiesLe := Nat.le_trans h12.projBodiesLe h23.projBodiesLe
  projGuardsLe := Nat.le_trans h12.projGuardsLe h23.projGuardsLe
  projTblsAgree i hi := by
    have a1 := h12.projTblsAgree i hi
    have a2 := h23.projTblsAgree i (Nat.lt_of_lt_of_le hi h12.projTblsLe)
    exact ⟨a2.1.trans a1.1, a2.2.1.trans a1.2.1, a2.2.2.1.trans a1.2.2.1,
           a2.2.2.2.1.trans a1.2.2.2.1, a2.2.2.2.2.1.trans a1.2.2.2.2.1,
           a2.2.2.2.2.2.1.trans a1.2.2.2.2.2.1, a2.2.2.2.2.2.2.1.trans a1.2.2.2.2.2.2.1,
           a2.2.2.2.2.2.2.2.trans a1.2.2.2.2.2.2.2⟩
  projBodiesAgree i hi := (h23.projBodiesAgree i (Nat.lt_of_lt_of_le hi h12.projBodiesLe)).trans (h12.projBodiesAgree i hi)
  projGuardsAgree i hi := (h23.projGuardsAgree i (Nat.lt_of_lt_of_le hi h12.projGuardsLe)).trans (h12.projGuardsAgree i hi)
  keysAgree cid hne := by
    have h1 := h12.keysAgree cid hne
    exact (h23.keysAgree cid (h1.symm ▸ hne)).trans h1

theorem ceMapKey_keyOfCid {ce₁ ce₂ : ConIxEnv} (hext : ConIxEnvExt ce₁ ce₂)
    (hclean : ConIxEnvKeysClean ce₁) (cid : ConstId) :
    ceMapKey ce₂ (ce₁.keyOfCid cid) = ce₂.keyOfCid cid := by
  by_cases hem : isConIxEmptyKey (ce₁.keyOfCid cid)
  · rw [hclean.emptyIdx cid hem, ceMapKey_conIxEmptyKey, UInt32.ofNat_toNat]
  · rw [ceMapKey_eq_self hem, hext.keysAgree cid hem]

/-! ### `ConIxEnv.empty` Cleanliness & Empty-Meta-Zero -/

private theorem mkDefaultKeysLoop_spec : ∀ (n : Nat) (acc : Array (Key .anon)),
    (∀ i, i < acc.size →
      acc.getD i (conIxEmptyKey i) =
        match cidToRole? (UInt32.ofNat i) with | some r => .role r | none => conIxEmptyKey i) →
    let out := ConIxEnv.mkDefaultKeysLoop n acc
    out.size = acc.size + n ∧
    ∀ i, i < acc.size + n →
      out.getD i (conIxEmptyKey i) =
        match cidToRole? (UInt32.ofNat i) with | some r => .role r | none => conIxEmptyKey i
  | 0, acc, hprev => ⟨rfl, hprev⟩
  | n + 1, acc, hprev => by
    unfold ConIxEnv.mkDefaultKeysLoop
    dsimp only
    let kNew : Key .anon := match cidToRole? (UInt32.ofNat acc.size) with
      | some r => .role r | none => conIxEmptyKey acc.size
    have hih := mkDefaultKeysLoop_spec n (acc.push kNew) (fun i hi => by
      simp only [Array.size_push] at hi
      have hi' : i < (acc.push kNew).size := by simp; omega
      simp only [Array.getD, hi', ↓reduceDIte]
      change (acc.push kNew)[i]'hi' = _
      by_cases hlt : i < acc.size
      · rw [Array.getElem_push_lt hlt]
        have hp := hprev i hlt
        simp only [Array.getD, hlt, ↓reduceDIte] at hp
        exact hp
      · have heq : i = acc.size := by omega
        subst i
        have hlast : (acc.push kNew)[acc.size]'hi' = kNew := Array.getElem_push_eq
        exact hlast)
    refine ⟨by change (ConIxEnv.mkDefaultKeysLoop n (acc.push kNew)).size = _; rw [hih.1, Array.size_push]; omega,
            fun i hi => by change (ConIxEnv.mkDefaultKeysLoop n (acc.push kNew)).getD i _ = _; exact hih.2 i (by rw [Array.size_push]; omega)⟩

theorem ConstSoA.empty_meta0At (cap : Nat) (cid : ConstId) :
    (ConstSoA.empty cap).meta0At cid = (0 : UInt32) := by
  unfold ConstSoA.empty ConstSoA.meta0At; dsimp only; rw [u32_or_zero]
  by_cases hlt : cid.toNat < (mkEnvFill32 (if Nat.blt cap cidFirstUser.toNat then cidFirstUser.toNat else cap) 0).size
  · rw [array_getD_eq_getElem! _ cid.toNat _ hlt,
        mkEnvFill32_getElem! (0 : UInt32) (by rw [mkEnvFill32_size] at hlt; exact hlt)]
  · simp only [Array.getD, hlt, ↓reduceDIte]

theorem ConIxEnv.empty_keysClean (constCap exprCap : Nat) :
    ConIxEnvKeysClean (ConIxEnv.empty constCap exprCap) := by
  let ce := ConIxEnv.empty constCap exprCap
  let c := if Nat.blt constCap cidFirstUser.toNat then cidFirstUser.toNat else constCap
  have hmk := mkDefaultKeysLoop_spec c (Array.emptyWithCapacity (c + 16))
    (fun i hi => by simp at hi)
  have hkey : ∀ cid : ConstId, ce.keyOfCid cid =
      match cidToRole? cid with | some r => .role r | none => conIxEmptyKey cid.toNat := by
    intro cid
    unfold ConIxEnv.keyOfCid
    change (if Nat.blt cid.toNat (ConIxEnv.mkDefaultKeysLoop c (Array.emptyWithCapacity (c + 16))).size = true then
      (ConIxEnv.mkDefaultKeysLoop c (Array.emptyWithCapacity (c + 16))).getD cid.toNat (conIxEmptyKey cid.toNat)
      else match cidToRole? cid with | some r => .role r | none => conIxEmptyKey cid.toNat) = _
    cases hb : Nat.blt cid.toNat (ConIxEnv.mkDefaultKeysLoop c (Array.emptyWithCapacity (c + 16))).size with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      have hlt : cid.toNat < (ConIxEnv.mkDefaultKeysLoop c (Array.emptyWithCapacity (c + 16))).size :=
        Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
      rw [hmk.1] at hlt
      rw [hmk.2 cid.toNat hlt, UInt32.ofNat_toNat]
  have hksSz : ce.constKeys.size = c := by
    change (ConIxEnv.mkDefaultKeysLoop c (Array.emptyWithCapacity (c + 16))).size = c
    rw [hmk.1]; simp
  have hcGe : cidFirstUser.toNat ≤ c := by
    dsimp only [c]
    cases hb : Nat.blt constCap cidFirstUser.toNat with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : constCap < cidFirstUser.toNat
      · exfalso; have : Nat.blt constCap cidFirstUser.toNat = true := Nat.ble_eq_true_of_le h0
        rw [this] at hb; exact Bool.noConfusion hb
      · omega
  refine ⟨fun cid hem => ?_, fun cid r hr => by rw [hkey cid, hr], fun cid r hr => ?_, fun cid _ hne => ?_⟩
  · rw [hkey cid] at hem ⊢
    cases hcr : cidToRole? cid with
    | some r => rw [hcr] at hem; exact absurd hem (not_isConIxEmptyKey_role r)
    | none => rfl
  · unfold cidToRole? at hr
    cases hb : Nat.blt cid.toNat 50 with
    | false => simp [hb] at hr
    | true =>
      have hlt50 : cid.toNat < 50 := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
      have hfu : cidFirstUser.toNat = 64 := by decide
      rw [hksSz]; omega
  · exfalso
    have hm0 : ce.consts.meta0At cid = 0 := ConstSoA.empty_meta0At c cid
    change cmetaKind (ce.consts.meta0At cid) ≠ ckindEmpty at hne
    rw [hm0] at hne; exact hne rfl

theorem ConIxEnv.empty_emptyMetaZero (constCap exprCap : Nat) :
    ConIxEnvEmptyMetaZero (ConIxEnv.empty constCap exprCap) := fun cid _ =>
  ConstSoA.empty_meta0At _ cid

/-! ### Monotonicity of `LvlDenotes`, `ExprDenotes`, and `EnvSoAInv` under `ConIxEnvExt` -/

theorem ofEnv_liveLvl_iff {ce : ConIxEnv} (ec lc : Nat) (u : LevelId) :
    LiveLvlHandle (ConIxArena.ofEnv ce ec lc) u ↔
      (isScratchHandle u = false ∧ u.toNat < ce.levels.info.size) := by
  unfold LiveLvlHandle
  cases hs : isScratchHandle u with
  | true =>
    have hc0 : (ConIxArena.ofEnv ce ec lc).scratchLvls.count.toNat = 0 := rfl
    simp only [↓reduceIte, Bool.true_eq_false, false_and, iff_false, hc0]; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, true_and, env_ofEnv]

theorem ofEnv_realExpr_iff {ce : ConIxEnv} (ec lc : Nat) (e : ExprId) :
    RealExprHandle (ConIxArena.ofEnv ce ec lc) e ↔
      (isScratchHandle e = false ∧ 1 ≤ e.toNat ∧ e.toNat < ce.exprs.totalSize.toNat) := by
  unfold RealExprHandle
  cases hs : isScratchHandle e with
  | true =>
    have hc2 : (ConIxArena.ofEnv ce ec lc).scratchExprs.exprCount.toNat = 2 := by
      change firstNodeHandle.toNat = 2; decide
    simp only [↓reduceIte, Bool.true_eq_false, false_and, iff_false, hc2]; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, true_and, env_ofEnv]

theorem liveLvl_of_envExt {a₁ a₂ : ConIxArena} (hext : ConIxEnvExt a₁.env a₂.env)
    (hscr : a₂.scratchLvls = a₁.scratchLvls) {u : LevelId} (hl : LiveLvlHandle a₁ u) :
    LiveLvlHandle a₂ u := by
  unfold LiveLvlHandle at hl ⊢
  cases hs : isScratchHandle u with
  | true => simp only [hs, ↓reduceIte, hscr] at hl ⊢; exact hl
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢; exact Nat.lt_of_lt_of_le hl hext.lvlsLe

theorem realExpr_of_envExt {a₁ a₂ : ConIxArena} (hext : ConIxEnvExt a₁.env a₂.env)
    (hscr : a₂.scratchExprs = a₁.scratchExprs) {e : ExprId} (hr : RealExprHandle a₁ e) :
    RealExprHandle a₂ e := by
  unfold RealExprHandle at hr ⊢
  cases hs : isScratchHandle e with
  | true => simp only [hs, ↓reduceIte, hscr] at hr ⊢; exact hr
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    exact ⟨hr.1, Nat.lt_of_lt_of_le hr.2 hext.exprsLe⟩

theorem liveExtra_of_envExt {a₁ a₂ : ConIxArena} (hext : ConIxEnvExt a₁.env a₂.env)
    (hscr : a₂.scratchExprs = a₁.scratchExprs) {h : UInt32} (hl : LiveExtraHandle a₁ h) :
    LiveExtraHandle a₂ h := by
  unfold LiveExtraHandle at hl ⊢
  cases hs : isScratchHandle h with
  | true => simp only [hs, ↓reduceIte, hscr] at hl ⊢; exact hl
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢
    exact ⟨Nat.lt_of_lt_of_le hl.1 hext.extraLe, Nat.lt_of_lt_of_le hl.2 hext.extra1Le⟩

theorem liveNat_of_envExt {a₁ a₂ : ConIxArena} (hext : ConIxEnvExt a₁.env a₂.env)
    (hscr : a₂.scratchExprs = a₁.scratchExprs) {h : UInt32} (hl : LiveNatHandle a₁ h) :
    LiveNatHandle a₂ h := by
  unfold LiveNatHandle at hl ⊢
  cases hs : isScratchHandle h with
  | true => simp only [hs, ↓reduceIte, hscr] at hl ⊢; exact hl
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢; exact Nat.lt_of_lt_of_le hl hext.natLe

theorem liveLvlSlice_of_envExt {a₁ a₂ : ConIxArena} (hext : ConIxEnvExt a₁.env a₂.env)
    (hscr : a₂.scratchExprs = a₁.scratchExprs) {p : UInt32} (hl : LiveLvlSlice a₁ p) :
    LiveLvlSlice a₂ p := by
  unfold LiveLvlSlice at hl ⊢; dsimp only at hl ⊢
  cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
  | true => simp only [hb, ↓reduceIte, hscr] at hl ⊢; exact hl
  | false => simp only [hb, Bool.false_eq_true, ↓reduceIte] at hl ⊢; exact Nat.le_trans hl hext.lvlSlicesLe

theorem liveStr_of_envExt {a₁ a₂ : ConIxArena} (hext : ConIxEnvExt a₁.env a₂.env)
    (hscr : a₂.scratchExprs = a₁.scratchExprs) {h : UInt32} {len : Nat} (hl : LiveStrHandle a₁ h len) :
    LiveStrHandle a₂ h len := by
  unfold LiveStrHandle at hl ⊢
  cases hs : isScratchHandle h with
  | true =>
    simp only [hs, ↓reduceIte, ConIxArena.strOffAt, hscr] at hl ⊢; exact hl
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte, ConIxArena.strOffAt, u32_or_zero] at hl ⊢
    refine ⟨Nat.lt_of_lt_of_le hl.1 hext.strOffLe, ?_⟩
    rw [hext.strOffAgree h.toNat hl.1]
    exact Nat.le_trans hl.2 hext.strBytesLe

theorem lvlInfo_of_envExt {a₁ a₂ : ConIxArena} (hext : ConIxEnvExt a₁.env a₂.env)
    (hscr : a₂.scratchLvls = a₁.scratchLvls) {u : LevelId} (hl : LiveLvlHandle a₁ u) :
    a₂.lvlInfo u = a₁.lvlInfo u ∧ a₂.lvlArg0 u = a₁.lvlArg0 u ∧ a₂.lvlArg1 u = a₁.lvlArg1 u := by
  unfold LiveLvlHandle at hl
  unfold ConIxArena.lvlInfo ConIxArena.lvlArg0 ConIxArena.lvlArg1
  cases hs : isScratchHandle u with
  | true => simp [hscr]
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢
    have ag := hext.lvlsAgree u.toNat hl
    exact ⟨congrArg (· ||| 0) ag.1, congrArg (· ||| 0) ag.2.1, congrArg (· ||| 0) ag.2.2⟩

theorem exprInfo_of_envExt {a₁ a₂ : ConIxArena} (hext : ConIxEnvExt a₁.env a₂.env)
    (hscr : a₂.scratchExprs = a₁.scratchExprs) {e : ExprId} (hr : RealExprHandle a₁ e) :
    a₂.exprInfo e = a₁.exprInfo e ∧ a₂.exprArg0 e = a₁.exprArg0 e ∧
    a₂.exprArg1 e = a₁.exprArg1 e ∧ a₂.exprMaskLo e = a₁.exprMaskLo e ∧
    a₂.exprMaskHi e = a₁.exprMaskHi e := by
  unfold RealExprHandle at hr
  unfold ConIxArena.exprInfo ConIxArena.exprArg0 ConIxArena.exprArg1
    ConIxArena.exprMaskLo ConIxArena.exprMaskHi
  cases hs : isScratchHandle e with
  | true => simp [hscr]
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    have ag := hext.exprsAgree e hr.2
    exact ⟨congrArg (· ||| 0) ag.1, congrArg (· ||| 0) ag.2.1, congrArg (· ||| 0) ag.2.2.1,
           congrArg (· ||| 0) ag.2.2.2.1, congrArg (· ||| 0) ag.2.2.2.2⟩

theorem lvlDenotes_of_envExt {a₁ a₂ : ConIxArena} (hext : ConIxEnvExt a₁.env a₂.env)
    (hscr : a₂.scratchLvls = a₁.scratchLvls) {u : LevelId} {L : Level}
    (hd : LvlDenotes a₁ u L) : LvlDenotes a₂ u L := by
  induction hd with
  | @zero u hl ht =>
    have ag := lvlInfo_of_envExt hext hscr hl
    exact .zero (liveLvl_of_envExt hext hscr hl) (by unfold ConIxArena.lvlTag at ht ⊢; rw [ag.1]; exact ht)
  | @succ u x L' hl ht ha0 _ ih =>
    have ag := lvlInfo_of_envExt hext hscr hl
    exact .succ (liveLvl_of_envExt hext hscr hl)
      (by unfold ConIxArena.lvlTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) ih
  | @max u x y Lx Ly hl ht ha0 ha1 _ _ ih0 ih1 =>
    have ag := lvlInfo_of_envExt hext hscr hl
    exact .max (liveLvl_of_envExt hext hscr hl)
      (by unfold ConIxArena.lvlTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.trans ha1) ih0 ih1
  | @imax u x y Lx Ly hl ht ha0 ha1 _ _ ih0 ih1 =>
    have ag := lvlInfo_of_envExt hext hscr hl
    exact .imax (liveLvl_of_envExt hext hscr hl)
      (by unfold ConIxArena.lvlTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.trans ha1) ih0 ih1
  | @param u p hl ht ha0 =>
    have ag := lvlInfo_of_envExt hext hscr hl
    exact .param (liveLvl_of_envExt hext hscr hl)
      (by unfold ConIxArena.lvlTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0)

theorem exprDenotes_of_envExt {a₁ a₂ : ConIxArena} (hext : ConIxEnvExt a₁.env a₂.env)
    (hclean : ConIxEnvKeysClean a₁.env)
    (hscrL : a₂.scratchLvls = a₁.scratchLvls) (hscrE : a₂.scratchExprs = a₁.scratchExprs)
    {e : ExprId} {E : Expr .anon} (hd : ExprDenotes a₁ e E) :
    ExprDenotes a₂ e (exprMapKeys (ceMapKey a₂.env) E) := by
  induction hd with
  | @bvar e idx hr ht ha0 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    exact .bvar (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0)
  | @fvar e fid ty Ty hr ht ha0 ha1 _ ih =>
    have ag := exprInfo_of_envExt hext hscrE hr
    exact .fvar (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1) ih
  | @sort e u L hr ht ha0 hu =>
    have ag := exprInfo_of_envExt hext hscrE hr
    exact .sort (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0)
      (lvlDenotes_of_envExt hext hscrL hu)
  | @const0 e cid hr ht ha0 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    dsimp only [exprMapKeys]
    rw [ceMapKey_keyOfCid hext hclean cid]
    exact .const0 (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0)
  | @const1 e cid u L hr ht ha0 ha1 hu =>
    have ag := exprInfo_of_envExt hext hscrE hr
    dsimp only [exprMapKeys]
    rw [ceMapKey_keyOfCid hext hclean cid]
    exact .const1 (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
      (lvlDenotes_of_envExt hext hscrL hu)
  | @const e cid p us hr ht ha0 ha1 hsl hlen hus =>
    have ag := exprInfo_of_envExt hext hscrE hr
    dsimp only [exprMapKeys]
    rw [ceMapKey_keyOfCid hext hclean cid]
    refine .const (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
      (liveLvlSlice_of_envExt hext hscrE hsl) hlen (fun i hi => ?_)
    have hEl : a₂.lvlSliceElemAt p i = a₁.lvlSliceElemAt p i := by
      unfold ConIxArena.lvlSliceElemAt; unfold LiveLvlSlice at hsl; dsimp only at hsl ⊢
      cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
      | true => simp [hscrE]
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsl ⊢
        exact congrArg (· ||| 0) (hext.lvlSlicesAgree (lvlSliceStart p + i) (by omega))
    rw [hEl]; exact lvlDenotes_of_envExt hext hscrL (hus i hi)
  | @app e f x F X hr ht ha0 ha1 _ _ ih0 ih1 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    exact .app (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1) ih0 ih1
  | @lam e dom bd Dom Bd hr ht ha0 ha1 _ _ ih0 ih1 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hpw : a₂.exprPwCode e = a₁.exprPwCode e := by unfold ConIxArena.exprPwCode; rw [ag.1]
    dsimp only [exprMapKeys]; rw [← hpw]
    exact .lam (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1) ih0 ih1
  | @forallE e dom bd Dom Bd hr ht ha0 ha1 _ _ ih0 ih1 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hpw : a₂.exprPwCode e = a₁.exprPwCode e := by unfold ConIxArena.exprPwCode; rw [ag.1]
    dsimp only [exprMapKeys]; rw [← hpw]
    exact .forallE (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1) ih0 ih1
  | @letE e ty ex v b Ty V B hr ht ha0 ha1 hex hx0 hx1 _ _ _ iht ihv ihb =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hxEq : a₂.extra0At ex = a₁.extra0At ex ∧ a₂.extra1At ex = a₁.extra1At ex := by
      unfold LiveExtraHandle at hex; unfold ConIxArena.extra0At ConIxArena.extra1At
      cases hs : isScratchHandle ex with
      | true => simp [hscrE]
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hex ⊢
        have ax := hext.extraAgree ex.toNat hex.1
        exact ⟨congrArg (· ||| 0) ax.1, congrArg (· ||| 0) ax.2⟩
    exact .letE (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
      (liveExtra_of_envExt hext hscrE hex) (hxEq.1.trans hx0) (hxEq.2.trans hx1) iht ihv ihb
  | @natImm e lo hi hr ht ha0 ha1 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    exact .natImm (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
  | @natBig e nh hr ht ha0 hnat =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hne : a₂.natPoolAt nh = a₁.natPoolAt nh := by
      unfold LiveNatHandle at hnat; unfold ConIxArena.natPoolAt
      cases hs : isScratchHandle nh with
      | true => simp [hscrE]
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hnat ⊢
        exact hext.natAgree nh.toNat hnat
    dsimp only [exprMapKeys]; rw [← hne]
    exact .natBig (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0)
      (liveNat_of_envExt hext hscrE hnat)
  | @strLit e sh len hr ht ha0 ha1 hstr =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hstrEq : a₂.strLitToString e = a₁.strLitToString e := by
      unfold ConIxArena.strLitToString; dsimp only
      rw [ag.2.1, ag.2.2.1, ha0, ha1]
      have hoff : a₂.strOffAt sh = a₁.strOffAt sh := by
        unfold LiveStrHandle at hstr; unfold ConIxArena.strOffAt
        cases hs : isScratchHandle sh with
        | true => simp [hscrE]
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte] at hstr ⊢
          exact congrArg (· ||| 0) (hext.strOffAgree sh.toNat hstr.1)
      rw [hoff]
      have hloop : ∀ r k acc, k + r = len.toNat →
          ConIxArena.strLitBytesLoop a₂ (isScratchHandle sh) (a₁.strOffAt sh).toNat len.toNat r k acc =
          ConIxArena.strLitBytesLoop a₁ (isScratchHandle sh) (a₁.strOffAt sh).toNat len.toNat r k acc := by
        intro r; induction r with
        | zero => intro _ _ _; rfl
        | succ r ih =>
          intro k acc hkr
          unfold ConIxArena.strLitBytesLoop
          have hnb : Nat.ble len.toNat k = false := by
            cases hb : Nat.ble len.toNat k with
            | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega
          simp only [hnb, Bool.false_eq_true, ↓reduceIte]
          have hbEq : a₂.strByteAt (isScratchHandle sh) ((a₁.strOffAt sh).toNat + k) =
              a₁.strByteAt (isScratchHandle sh) ((a₁.strOffAt sh).toNat + k) := by
            unfold ConIxArena.strByteAt; unfold LiveStrHandle at hstr
            cases hs : isScratchHandle sh with
            | true => simp [hscrE]
            | false =>
              simp only [hs, Bool.false_eq_true, ↓reduceIte] at hstr ⊢
              exact congrArg (· ||| (0 : UInt8)) (hext.strBytesAgree ((a₁.strOffAt sh).toNat + k) (by omega))
          rw [hbEq]; exact ih (k + 1) _ (by omega)
      rw [hloop len.toNat 0 ByteArray.empty (Nat.zero_add _)]
    dsimp only [exprMapKeys]; rw [← hstrEq]
    exact .strLit (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
      (liveStr_of_envExt hext hscrE hstr)
  | @proj e scid ex fidx sub Sub hr ht ha0 ha1 hex hx0 hx1 _ ih =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hxEq : a₂.extra0At ex = a₁.extra0At ex ∧ a₂.extra1At ex = a₁.extra1At ex := by
      unfold LiveExtraHandle at hex; unfold ConIxArena.extra0At ConIxArena.extra1At
      cases hs : isScratchHandle ex with
      | true => simp [hscrE]
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hex ⊢
        have ax := hext.extraAgree ex.toNat hex.1
        exact ⟨congrArg (· ||| 0) ax.1, congrArg (· ||| 0) ax.2⟩
    dsimp only [exprMapKeys]
    rw [ceMapKey_keyOfCid hext hclean scid]
    exact .proj (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
      (liveExtra_of_envExt hext hscrE hex) (hxEq.1.trans hx0) (hxEq.2.trans hx1) ih

theorem exprDenotes_of_envExt_sameKeys {a₁ a₂ : ConIxArena} (hext : ConIxEnvExt a₁.env a₂.env)
    (hkeys : a₂.env.constKeys = a₁.env.constKeys)
    (hscrL : a₂.scratchLvls = a₁.scratchLvls) (hscrE : a₂.scratchExprs = a₁.scratchExprs)
    {e : ExprId} {E : Expr .anon} (hd : ExprDenotes a₁ e E) : ExprDenotes a₂ e E := by
  have hk : ∀ cid, a₂.env.keyOfCid cid = a₁.env.keyOfCid cid := fun cid => by
    unfold ConIxEnv.keyOfCid; rw [hkeys]
  induction hd with
  | @bvar e idx hr ht ha0 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    exact .bvar (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0)
  | @fvar e fid ty Ty hr ht ha0 ha1 _ ih =>
    have ag := exprInfo_of_envExt hext hscrE hr
    exact .fvar (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1) ih
  | @sort e u L hr ht ha0 hu =>
    have ag := exprInfo_of_envExt hext hscrE hr
    exact .sort (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0)
      (lvlDenotes_of_envExt hext hscrL hu)
  | @const0 e cid hr ht ha0 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    rw [← hk cid]
    exact .const0 (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0)
  | @const1 e cid u L hr ht ha0 ha1 hu =>
    have ag := exprInfo_of_envExt hext hscrE hr
    rw [← hk cid]
    exact .const1 (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
      (lvlDenotes_of_envExt hext hscrL hu)
  | @const e cid p us hr ht ha0 ha1 hsl hlen hus =>
    have ag := exprInfo_of_envExt hext hscrE hr
    rw [← hk cid]
    refine .const (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
      (liveLvlSlice_of_envExt hext hscrE hsl) hlen (fun i hi => ?_)
    have hEl : a₂.lvlSliceElemAt p i = a₁.lvlSliceElemAt p i := by
      unfold ConIxArena.lvlSliceElemAt; unfold LiveLvlSlice at hsl; dsimp only at hsl ⊢
      cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
      | true => simp [hscrE]
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsl ⊢
        exact congrArg (· ||| 0) (hext.lvlSlicesAgree (lvlSliceStart p + i) (by omega))
    rw [hEl]; exact lvlDenotes_of_envExt hext hscrL (hus i hi)
  | @app e f x F X hr ht ha0 ha1 _ _ ih0 ih1 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    exact .app (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1) ih0 ih1
  | @lam e dom bd Dom Bd hr ht ha0 ha1 _ _ ih0 ih1 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hpw : a₂.exprPwCode e = a₁.exprPwCode e := by unfold ConIxArena.exprPwCode; rw [ag.1]
    rw [← hpw]
    exact .lam (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1) ih0 ih1
  | @forallE e dom bd Dom Bd hr ht ha0 ha1 _ _ ih0 ih1 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hpw : a₂.exprPwCode e = a₁.exprPwCode e := by unfold ConIxArena.exprPwCode; rw [ag.1]
    rw [← hpw]
    exact .forallE (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1) ih0 ih1
  | @letE e ty ex v b Ty V B hr ht ha0 ha1 hex hx0 hx1 _ _ _ iht ihv ihb =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hxEq : a₂.extra0At ex = a₁.extra0At ex ∧ a₂.extra1At ex = a₁.extra1At ex := by
      unfold LiveExtraHandle at hex; unfold ConIxArena.extra0At ConIxArena.extra1At
      cases hs : isScratchHandle ex with
      | true => simp [hscrE]
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hex ⊢
        have ax := hext.extraAgree ex.toNat hex.1
        exact ⟨congrArg (· ||| 0) ax.1, congrArg (· ||| 0) ax.2⟩
    exact .letE (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
      (liveExtra_of_envExt hext hscrE hex) (hxEq.1.trans hx0) (hxEq.2.trans hx1) iht ihv ihb
  | @natImm e lo hi hr ht ha0 ha1 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    exact .natImm (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
  | @natBig e nh hr ht ha0 hnat =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hne : a₂.natPoolAt nh = a₁.natPoolAt nh := by
      unfold LiveNatHandle at hnat; unfold ConIxArena.natPoolAt
      cases hs : isScratchHandle nh with
      | true => simp [hscrE]
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hnat ⊢
        exact hext.natAgree nh.toNat hnat
    rw [← hne]
    exact .natBig (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0)
      (liveNat_of_envExt hext hscrE hnat)
  | @strLit e sh len hr ht ha0 ha1 hstr =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hstrEq : a₂.strLitToString e = a₁.strLitToString e := by
      unfold ConIxArena.strLitToString; dsimp only
      rw [ag.2.1, ag.2.2.1, ha0, ha1]
      have hoff : a₂.strOffAt sh = a₁.strOffAt sh := by
        unfold LiveStrHandle at hstr; unfold ConIxArena.strOffAt
        cases hs : isScratchHandle sh with
        | true => simp [hscrE]
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte] at hstr ⊢
          exact congrArg (· ||| 0) (hext.strOffAgree sh.toNat hstr.1)
      rw [hoff]
      have hloop : ∀ r k acc, k + r = len.toNat →
          ConIxArena.strLitBytesLoop a₂ (isScratchHandle sh) (a₁.strOffAt sh).toNat len.toNat r k acc =
          ConIxArena.strLitBytesLoop a₁ (isScratchHandle sh) (a₁.strOffAt sh).toNat len.toNat r k acc := by
        intro r; induction r with
        | zero => intro _ _ _; rfl
        | succ r ih =>
          intro k acc hkr
          unfold ConIxArena.strLitBytesLoop
          have hnb : Nat.ble len.toNat k = false := by
            cases hb : Nat.ble len.toNat k with
            | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega
          simp only [hnb, Bool.false_eq_true, ↓reduceIte]
          have hbEq : a₂.strByteAt (isScratchHandle sh) ((a₁.strOffAt sh).toNat + k) =
              a₁.strByteAt (isScratchHandle sh) ((a₁.strOffAt sh).toNat + k) := by
            unfold ConIxArena.strByteAt; unfold LiveStrHandle at hstr
            cases hs : isScratchHandle sh with
            | true => simp [hscrE]
            | false =>
              simp only [hs, Bool.false_eq_true, ↓reduceIte] at hstr ⊢
              exact congrArg (· ||| (0 : UInt8)) (hext.strBytesAgree ((a₁.strOffAt sh).toNat + k) (by omega))
          rw [hbEq]; exact ih (k + 1) _ (by omega)
      rw [hloop len.toNat 0 ByteArray.empty (Nat.zero_add _)]
    rw [← hstrEq]
    exact .strLit (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
      (liveStr_of_envExt hext hscrE hstr)
  | @proj e scid ex fidx sub Sub hr ht ha0 ha1 hex hx0 hx1 _ ih =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hxEq : a₂.extra0At ex = a₁.extra0At ex ∧ a₂.extra1At ex = a₁.extra1At ex := by
      unfold LiveExtraHandle at hex; unfold ConIxArena.extra0At ConIxArena.extra1At
      cases hs : isScratchHandle ex with
      | true => simp [hscrE]
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hex ⊢
        have ax := hext.extraAgree ex.toNat hex.1
        exact ⟨congrArg (· ||| 0) ax.1, congrArg (· ||| 0) ax.2⟩
    rw [← hk scid]
    exact .proj (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
      (liveExtra_of_envExt hext hscrE hex) (hxEq.1.trans hx0) (hxEq.2.trans hx1) ih

theorem proofFastSpec_of_envExt {ce₁ ce₂ : ConIxEnv} (hext : ConIxEnvExt ce₁ ce₂)
    (hclean : ConIxEnvKeysClean ce₁) (hem0 : ConIxEnvEmptyMetaZero ce₁) {E : Expr .anon}
    (h : ProofFastSpec ce₁ E) : ProofFastSpec ce₂ (exprMapKeys (ceMapKey ce₂) E) := by
  rcases h with hS | ⟨cid, us, hfn, hlt, hpf, hlen⟩ | ⟨fid, dom, hfn, hdom⟩
  · left; rw [exprMapKeys_getAppFn, hS]; rfl
  · right; left
    have hne : cmetaKind (ce₁.consts.meta0At cid) ≠ ckindEmpty := fun hk => by
      have hm0 := hem0 cid hk
      rw [hm0] at hpf; exact hpf (by decide)
    have hc := hext.constsAgree cid hlt hne
    refine ⟨cid, us, ?_, Nat.lt_of_lt_of_le hlt hext.constsLe, by rw [hc.1]; exact hpf,
            by rw [hc.1]; exact hlen⟩
    rw [exprMapKeys_getAppFn, hfn]
    dsimp only [exprMapKeys]
    rw [ceMapKey_keyOfCid hext hclean cid]
  · right; right
    refine ⟨fid, exprMapKeys (ceMapKey ce₂) dom, by rw [exprMapKeys_getAppFn, hfn]; rfl, ?_⟩
    rcases hdom with ⟨d, b, rfl⟩ | ⟨dcid, dus, hdfn, hdlt, hdpf, hdar, hdna, hdlen⟩
    · exact Or.inl ⟨exprMapKeys (ceMapKey ce₂) d, exprMapKeys (ceMapKey ce₂) b, rfl⟩
    · right
      have hne : cmetaKind (ce₁.consts.meta0At dcid) ≠ ckindEmpty := fun hk => by
        have hm0 := hem0 dcid hk
        rw [hm0] at hdpf; exact hdpf (by decide)
      have hc := hext.constsAgree dcid hdlt hne
      refine ⟨dcid, dus, ?_, Nat.lt_of_lt_of_le hdlt hext.constsLe,
              by rw [hc.1]; exact hdpf, by rw [hc.1]; exact hdar,
              by rw [exprMapKeys_numArgs, hc.1]; exact hdna, by rw [hc.1]; exact hdlen⟩
      rw [exprMapKeys_getAppFn, hdfn]
      dsimp only [exprMapKeys]
      rw [ceMapKey_keyOfCid hext hclean dcid]

theorem proofFastSpec_of_same_consts_keys {ce₁ ce₂ : ConIxEnv}
    (hc : ce₂.consts = ce₁.consts) (hk : ce₂.constKeys = ce₁.constKeys) {E : Expr .anon}
    (h : ProofFastSpec ce₁ E) : ProofFastSpec ce₂ E := by
  have hkEq : ∀ cid, ce₂.keyOfCid cid = ce₁.keyOfCid cid := fun cid => by
    unfold ConIxEnv.keyOfCid; rw [hk]
  rcases h with hS | ⟨cid, us, hfn, hlt, hpf, hlen⟩ | ⟨fid, dom, hfn, hdom⟩
  · exact Or.inl hS
  · exact Or.inr (Or.inl ⟨cid, us, by rw [hkEq]; exact hfn, hc ▸ hlt, hc ▸ hpf, hc ▸ hlen⟩)
  · refine Or.inr (Or.inr ⟨fid, dom, hfn, ?_⟩)
    rcases hdom with h1 | ⟨dcid, dus, hdfn, hdlt, hdpf, hdar, hdna, hdlen⟩
    · exact Or.inl h1
    · exact Or.inr ⟨dcid, dus, by rw [hkEq]; exact hdfn, hc ▸ hdlt, hc ▸ hdpf, hc ▸ hdar, hc ▸ hdna, hc ▸ hdlen⟩

theorem envSoAInv_of_same_lvls_exprs {ce₁ ce₂ : ConIxEnv}
    (h1 : EnvSoAInv ce₁) (hext : ConIxEnvExt ce₁ ce₂)
    (hclean : ConIxEnvKeysClean ce₁) (hem0 : ConIxEnvEmptyMetaZero ce₁)
    (hlv : ce₂.levels = ce₁.levels) (hex : ce₂.exprs = ce₁.exprs)
    (hcs : ce₂.consts.wellFormed) : EnvSoAInv ce₂ := by
  have hwf2 : ce₂.wellFormed :=
    ⟨hlv ▸ h1.wf.1, hlv ▸ h1.wf.2.1, hlv ▸ h1.wf.2.2.1, hlv ▸ h1.wf.2.2.2.1,
     hex ▸ h1.wf.2.2.2.2.1, hex ▸ h1.wf.2.2.2.2.2.1, hex ▸ h1.wf.2.2.2.2.2.2.1, hcs⟩
  have hscrL : (ConIxArena.ofEnv ce₂ 64 64).scratchLvls = (ConIxArena.ofEnv ce₁ 64 64).scratchLvls := rfl
  have hscrE : (ConIxArena.ofEnv ce₂ 64 64).scratchExprs = (ConIxArena.ofEnv ce₁ 64 64).scratchExprs := rfl
  have hliveL : ∀ u, LiveLvlHandle (ConIxArena.ofEnv ce₂ 64 64) u ↔ LiveLvlHandle (ConIxArena.ofEnv ce₁ 64 64) u := by
    intro u; unfold LiveLvlHandle; simp only [env_ofEnv, hscrL, hlv]
  have hrealE : ∀ e, RealExprHandle (ConIxArena.ofEnv ce₂ 64 64) e ↔ RealExprHandle (ConIxArena.ofEnv ce₁ 64 64) e := by
    intro e; unfold RealExprHandle; simp only [env_ofEnv, hscrE, hex]
  have hlInvEq : ∀ u, (ConIxArena.ofEnv ce₂ 64 64).lvlInfo u = (ConIxArena.ofEnv ce₁ 64 64).lvlInfo u ∧
      (ConIxArena.ofEnv ce₂ 64 64).lvlArg0 u = (ConIxArena.ofEnv ce₁ 64 64).lvlArg0 u ∧
      (ConIxArena.ofEnv ce₂ 64 64).lvlArg1 u = (ConIxArena.ofEnv ce₁ 64 64).lvlArg1 u := by
    intro u; unfold ConIxArena.lvlInfo ConIxArena.lvlArg0 ConIxArena.lvlArg1
    simp only [env_ofEnv, hscrL, hlv, and_self]
  have heInfoEq : ∀ e, (ConIxArena.ofEnv ce₂ 64 64).exprInfo e = (ConIxArena.ofEnv ce₁ 64 64).exprInfo e ∧
      (ConIxArena.ofEnv ce₂ 64 64).exprArg0 e = (ConIxArena.ofEnv ce₁ 64 64).exprArg0 e ∧
      (ConIxArena.ofEnv ce₂ 64 64).exprArg1 e = (ConIxArena.ofEnv ce₁ 64 64).exprArg1 e ∧
      (ConIxArena.ofEnv ce₂ 64 64).exprMaskLo e = (ConIxArena.ofEnv ce₁ 64 64).exprMaskLo e ∧
      (ConIxArena.ofEnv ce₂ 64 64).exprMaskHi e = (ConIxArena.ofEnv ce₁ 64 64).exprMaskHi e := by
    intro e; unfold ConIxArena.exprInfo ConIxArena.exprArg0 ConIxArena.exprArg1 ConIxArena.exprMaskLo ConIxArena.exprMaskHi
    simp only [env_ofEnv, hscrE, hex, and_self]
  have hlDenBack : ∀ u L, LvlDenotes (ConIxArena.ofEnv ce₂ 64 64) u L → LvlDenotes (ConIxArena.ofEnv ce₁ 64 64) u L := by
    intro u L hd; induction hd with
    | @zero u hl ht =>
      exact .zero ((hliveL u).mp hl) (by unfold ConIxArena.lvlTag at ht ⊢; rw [← (hlInvEq u).1]; exact ht)
    | @succ u x L' hl ht ha0 _ ih =>
      exact .succ ((hliveL u).mp hl) (by unfold ConIxArena.lvlTag at ht ⊢; rw [← (hlInvEq u).1]; exact ht)
        ((hlInvEq u).2.1.symm.trans ha0) ih
    | @max u x y Lx Ly hl ht ha0 ha1 _ _ ih0 ih1 =>
      exact .max ((hliveL u).mp hl) (by unfold ConIxArena.lvlTag at ht ⊢; rw [← (hlInvEq u).1]; exact ht)
        ((hlInvEq u).2.1.symm.trans ha0) ((hlInvEq u).2.2.symm.trans ha1) ih0 ih1
    | @imax u x y Lx Ly hl ht ha0 ha1 _ _ ih0 ih1 =>
      exact .imax ((hliveL u).mp hl) (by unfold ConIxArena.lvlTag at ht ⊢; rw [← (hlInvEq u).1]; exact ht)
        ((hlInvEq u).2.1.symm.trans ha0) ((hlInvEq u).2.2.symm.trans ha1) ih0 ih1
    | @param u p hl ht ha0 =>
      exact .param ((hliveL u).mp hl) (by unfold ConIxArena.lvlTag at ht ⊢; rw [← (hlInvEq u).1]; exact ht)
        ((hlInvEq u).2.1.symm.trans ha0)
  have heExBack : ∀ e E, ExprDenotes (ConIxArena.ofEnv ce₂ 64 64) e E →
      ∃ E₁, ExprDenotes (ConIxArena.ofEnv ce₁ 64 64) e E₁ ∧ E = exprMapKeys (ceMapKey ce₂) E₁ := by
    intro e E hd
    induction hd with
    | @bvar e idx hr ht ha0 =>
      exact ⟨.bvar idx.toNat, .bvar ((hrealE e).mp hr)
        (by unfold ConIxArena.exprTag at ht ⊢; rw [← (heInfoEq e).1]; exact ht)
        ((heInfoEq e).2.1.symm.trans ha0), rfl⟩
    | @fvar e fid ty Ty hr ht ha0 ha1 _ ih =>
      obtain ⟨Ty₁, hd1, hEq⟩ := ih
      exact ⟨.fvar fid.toNat Ty₁, .fvar ((hrealE e).mp hr)
        (by unfold ConIxArena.exprTag at ht ⊢; rw [← (heInfoEq e).1]; exact ht)
        ((heInfoEq e).2.1.symm.trans ha0) ((heInfoEq e).2.2.1.symm.trans ha1) hd1, by simp [exprMapKeys, hEq]⟩
    | @sort e u L hr ht ha0 hu =>
      exact ⟨.sort L, .sort ((hrealE e).mp hr)
        (by unfold ConIxArena.exprTag at ht ⊢; rw [← (heInfoEq e).1]; exact ht)
        ((heInfoEq e).2.1.symm.trans ha0) (hlDenBack u L hu), rfl⟩
    | @const0 e cid hr ht ha0 =>
      refine ⟨.const (ce₁.keyOfCid cid) [], ?_, ?_⟩
      · have hkc : ce₁.keyOfCid cid = (ConIxArena.ofEnv ce₁ 64 64).env.keyOfCid cid := by rw [env_ofEnv]
        rw [hkc]
        exact .const0 ((hrealE e).mp hr)
          (by unfold ConIxArena.exprTag at ht ⊢; rw [← (heInfoEq e).1]; exact ht)
          ((heInfoEq e).2.1.symm.trans ha0)
      · dsimp only [exprMapKeys]; rw [env_ofEnv, ceMapKey_keyOfCid hext hclean cid]
    | @const1 e cid u L hr ht ha0 ha1 hu =>
      refine ⟨.const (ce₁.keyOfCid cid) [L], ?_, ?_⟩
      · have hkc : ce₁.keyOfCid cid = (ConIxArena.ofEnv ce₁ 64 64).env.keyOfCid cid := by rw [env_ofEnv]
        rw [hkc]
        exact .const1 ((hrealE e).mp hr)
          (by unfold ConIxArena.exprTag at ht ⊢; rw [← (heInfoEq e).1]; exact ht)
          ((heInfoEq e).2.1.symm.trans ha0) ((heInfoEq e).2.2.1.symm.trans ha1) (hlDenBack u L hu)
      · dsimp only [exprMapKeys]; rw [env_ofEnv, ceMapKey_keyOfCid hext hclean cid]
    | @const e cid p us hr ht ha0 ha1 hsl hlen hus =>
      have hsl1 : LiveLvlSlice (ConIxArena.ofEnv ce₁ 64 64) p := by
        unfold LiveLvlSlice at hsl ⊢; simpa only [env_ofEnv, hscrE, hex] using hsl
      refine ⟨.const (ce₁.keyOfCid cid) us, ?_, ?_⟩
      · have hkc : ce₁.keyOfCid cid = (ConIxArena.ofEnv ce₁ 64 64).env.keyOfCid cid := by rw [env_ofEnv]
        rw [hkc]
        refine .const ((hrealE e).mp hr)
          (by unfold ConIxArena.exprTag at ht ⊢; rw [← (heInfoEq e).1]; exact ht)
          ((heInfoEq e).2.1.symm.trans ha0) ((heInfoEq e).2.2.1.symm.trans ha1) hsl1 hlen (fun i hi => ?_)
        have hEl : (ConIxArena.ofEnv ce₁ 64 64).lvlSliceElemAt p i = (ConIxArena.ofEnv ce₂ 64 64).lvlSliceElemAt p i := by
          unfold ConIxArena.lvlSliceElemAt; simp only [env_ofEnv, hscrE, hex]
        rw [hEl]; exact hlDenBack _ _ (hus i hi)
      · dsimp only [exprMapKeys]; rw [env_ofEnv, ceMapKey_keyOfCid hext hclean cid]
    | @app e f x F X hr ht ha0 ha1 _ _ ih0 ih1 =>
      obtain ⟨F₁, hd0, hEq0⟩ := ih0; obtain ⟨X₁, hd1, hEq1⟩ := ih1
      exact ⟨.app F₁ X₁, .app ((hrealE e).mp hr)
        (by unfold ConIxArena.exprTag at ht ⊢; rw [← (heInfoEq e).1]; exact ht)
        ((heInfoEq e).2.1.symm.trans ha0) ((heInfoEq e).2.2.1.symm.trans ha1) hd0 hd1, by simp [exprMapKeys, hEq0, hEq1]⟩
    | @lam e dom bd Dom Bd hr ht ha0 ha1 _ _ ih0 ih1 =>
      obtain ⟨D₁, hd0, hEq0⟩ := ih0; obtain ⟨B₁, hd1, hEq1⟩ := ih1
      have hpw : (ConIxArena.ofEnv ce₂ 64 64).exprPwCode e = (ConIxArena.ofEnv ce₁ 64 64).exprPwCode e := by
        unfold ConIxArena.exprPwCode; rw [(heInfoEq e).1]
      exact ⟨.lam D₁ B₁ { pw := decodePwCode8 ((ConIxArena.ofEnv ce₁ 64 64).exprPwCode e) },
        .lam ((hrealE e).mp hr) (by unfold ConIxArena.exprTag at ht ⊢; rw [← (heInfoEq e).1]; exact ht)
          ((heInfoEq e).2.1.symm.trans ha0) ((heInfoEq e).2.2.1.symm.trans ha1) hd0 hd1,
        by simp [exprMapKeys, hEq0, hEq1, hpw]⟩
    | @forallE e dom bd Dom Bd hr ht ha0 ha1 _ _ ih0 ih1 =>
      obtain ⟨D₁, hd0, hEq0⟩ := ih0; obtain ⟨B₁, hd1, hEq1⟩ := ih1
      have hpw : (ConIxArena.ofEnv ce₂ 64 64).exprPwCode e = (ConIxArena.ofEnv ce₁ 64 64).exprPwCode e := by
        unfold ConIxArena.exprPwCode; rw [(heInfoEq e).1]
      exact ⟨.forallE D₁ B₁ { pw := decodePwCode8 ((ConIxArena.ofEnv ce₁ 64 64).exprPwCode e) },
        .forallE ((hrealE e).mp hr) (by unfold ConIxArena.exprTag at ht ⊢; rw [← (heInfoEq e).1]; exact ht)
          ((heInfoEq e).2.1.symm.trans ha0) ((heInfoEq e).2.2.1.symm.trans ha1) hd0 hd1,
        by simp [exprMapKeys, hEq0, hEq1, hpw]⟩
    | @letE e ty ex v b Ty V B hr ht ha0 ha1 hex' hx0 hx1 _ _ _ iht ihv ihb =>
      obtain ⟨T₁, hdt, hEqT⟩ := iht; obtain ⟨V₁, hdv, hEqV⟩ := ihv; obtain ⟨B₁, hdb, hEqB⟩ := ihb
      have hex1 : LiveExtraHandle (ConIxArena.ofEnv ce₁ 64 64) ex := by
        unfold LiveExtraHandle at hex' ⊢; simpa only [env_ofEnv, hscrE, hex] using hex'
      have hx0' : (ConIxArena.ofEnv ce₁ 64 64).extra0At ex = v := by
        unfold ConIxArena.extra0At at hx0 ⊢; simpa only [env_ofEnv, hscrE, hex] using hx0
      have hx1' : (ConIxArena.ofEnv ce₁ 64 64).extra1At ex = b := by
        unfold ConIxArena.extra1At at hx1 ⊢; simpa only [env_ofEnv, hscrE, hex] using hx1
      exact ⟨.letE T₁ V₁ B₁ { nonDep := false },
        .letE ((hrealE e).mp hr) (by unfold ConIxArena.exprTag at ht ⊢; rw [← (heInfoEq e).1]; exact ht)
          ((heInfoEq e).2.1.symm.trans ha0) ((heInfoEq e).2.2.1.symm.trans ha1) hex1 hx0' hx1' hdt hdv hdb,
        by simp [exprMapKeys, hEqT, hEqV, hEqB]⟩
    | @natImm e lo hi hr ht ha0 ha1 =>
      exact ⟨.lit (.natVal (lo.toNat + (hi.toNat <<< 32))),
        .natImm ((hrealE e).mp hr) (by unfold ConIxArena.exprTag at ht ⊢; rw [← (heInfoEq e).1]; exact ht)
          ((heInfoEq e).2.1.symm.trans ha0) ((heInfoEq e).2.2.1.symm.trans ha1), rfl⟩
    | @natBig e nh hr ht ha0 hnat =>
      have hnat1 : LiveNatHandle (ConIxArena.ofEnv ce₁ 64 64) nh := by
        unfold LiveNatHandle at hnat ⊢; simpa only [env_ofEnv, hscrE, hex] using hnat
      have hne : (ConIxArena.ofEnv ce₂ 64 64).natPoolAt nh = (ConIxArena.ofEnv ce₁ 64 64).natPoolAt nh := by
        unfold ConIxArena.natPoolAt; simp only [env_ofEnv, hscrE, hex]
      exact ⟨.lit (.natVal ((ConIxArena.ofEnv ce₁ 64 64).natPoolAt nh)),
        .natBig ((hrealE e).mp hr) (by unfold ConIxArena.exprTag at ht ⊢; rw [← (heInfoEq e).1]; exact ht)
          ((heInfoEq e).2.1.symm.trans ha0) hnat1, by simp [exprMapKeys, hne]⟩
    | @strLit e sh len hr ht ha0 ha1 hstr =>
      have hstr1 : LiveStrHandle (ConIxArena.ofEnv ce₁ 64 64) sh len.toNat := by
        unfold LiveStrHandle ConIxArena.strOffAt at hstr ⊢; simpa only [env_ofEnv, hscrE, hex] using hstr
      have hstreq : (ConIxArena.ofEnv ce₂ 64 64).strLitToString e = (ConIxArena.ofEnv ce₁ 64 64).strLitToString e := by
        unfold ConIxArena.strLitToString; dsimp only
        rw [(heInfoEq e).2.1, (heInfoEq e).2.2.1]
        have hoff : (ConIxArena.ofEnv ce₂ 64 64).strOffAt ((ConIxArena.ofEnv ce₁ 64 64).exprArg0 e) =
            (ConIxArena.ofEnv ce₁ 64 64).strOffAt ((ConIxArena.ofEnv ce₁ 64 64).exprArg0 e) := by
          unfold ConIxArena.strOffAt; simp only [env_ofEnv, hscrE, hex]
        rw [hoff]
        have hloop : ∀ isScr off l r k acc,
            ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce₂ 64 64) isScr off l r k acc =
            ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce₁ 64 64) isScr off l r k acc := by
          intro isScr off l r; induction r with
          | zero => intro _ _; rfl
          | succ r ih =>
            intro k acc; unfold ConIxArena.strLitBytesLoop; split
            · rfl
            · have hb : (ConIxArena.ofEnv ce₂ 64 64).strByteAt isScr (off + k) =
                  (ConIxArena.ofEnv ce₁ 64 64).strByteAt isScr (off + k) := by
                unfold ConIxArena.strByteAt; simp only [env_ofEnv, hscrE, hex]
              rw [hb]; exact ih (k + 1) _
        rw [hloop]
      exact ⟨.lit (.strVal ((ConIxArena.ofEnv ce₁ 64 64).strLitToString e)),
        .strLit ((hrealE e).mp hr) (by unfold ConIxArena.exprTag at ht ⊢; rw [← (heInfoEq e).1]; exact ht)
          ((heInfoEq e).2.1.symm.trans ha0) ((heInfoEq e).2.2.1.symm.trans ha1) hstr1,
        by simp [exprMapKeys, hstreq]⟩
    | @proj e scid ex fidx sub Sub hr ht ha0 ha1 hex' hx0 hx1 _ ih =>
      obtain ⟨S₁, hd1, hEq1⟩ := ih
      have hex1 : LiveExtraHandle (ConIxArena.ofEnv ce₁ 64 64) ex := by
        unfold LiveExtraHandle at hex' ⊢; simpa only [env_ofEnv, hscrE, hex] using hex'
      have hx0' : (ConIxArena.ofEnv ce₁ 64 64).extra0At ex = fidx := by
        unfold ConIxArena.extra0At at hx0 ⊢; simpa only [env_ofEnv, hscrE, hex] using hx0
      have hx1' : (ConIxArena.ofEnv ce₁ 64 64).extra1At ex = sub := by
        unfold ConIxArena.extra1At at hx1 ⊢; simpa only [env_ofEnv, hscrE, hex] using hx1
      refine ⟨.proj (ce₁.keyOfCid scid) fidx.toNat S₁, ?_, ?_⟩
      · have hkc : ce₁.keyOfCid scid = (ConIxArena.ofEnv ce₁ 64 64).env.keyOfCid scid := by rw [env_ofEnv]
        rw [hkc]
        exact .proj ((hrealE e).mp hr) (by unfold ConIxArena.exprTag at ht ⊢; rw [← (heInfoEq e).1]; exact ht)
          ((heInfoEq e).2.1.symm.trans ha0) ((heInfoEq e).2.2.1.symm.trans ha1) hex1 hx0' hx1' hd1
      · dsimp only [exprMapKeys]; rw [env_ofEnv, ceMapKey_keyOfCid hext hclean scid, hEq1]
  refine ⟨hwf2, hlv ▸ h1.lvlsMax, hex ▸ h1.pagesInv, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hcl := h1.lvlClosed u ((hliveL u).mp hu)
    have ag := hlInvEq u
    refine ⟨fun h => (hliveL _).mpr (by rw [ag.2.1]; exact hcl.1 (by unfold ConIxArena.lvlTag at h ⊢; rw [← ag.1]; exact h)),
            fun h => ?_⟩
    have ⟨c0, c1⟩ := hcl.2 (by unfold ConIxArena.lvlTag at h ⊢; rw [← ag.1]; exact h)
    exact ⟨(hliveL _).mpr (by rw [ag.2.1]; exact c0), (hliveL _).mpr (by rw [ag.2.2]; exact c1)⟩
  · intro u L hd
    have hf := h1.lvlFlags (hlDenBack u L hd)
    unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlIsNeverZero ConIxArena.lvlHasParam ConIxArena.lvlFlags at hf ⊢
    rw [(hlInvEq u).1]; exact hf
  · intro e hr
    have hcl := h1.exprClosed e ((hrealE e).mp hr)
    have ag := heInfoEq e
    have ht : (ConIxArena.ofEnv ce₂ 64 64).exprTag e = (ConIxArena.ofEnv ce₁ 64 64).exprTag e := by
      unfold ConIxArena.exprTag; rw [ag.1]
    rw [ht, ag.2.1, ag.2.2.1]
    refine ⟨fun h => (hrealE _).mpr (hcl.1 h),
            fun h => (hliveL _).mpr (hcl.2.1 h),
            fun h => (hliveL _).mpr (hcl.2.2.1 h),
            fun h => ?_,
            fun h => let ⟨c0, c1⟩ := hcl.2.2.2.2.1 h; ⟨(hrealE _).mpr c0, (hrealE _).mpr c1⟩,
            fun h => ?_,
            fun h => by
              have h0 := hcl.2.2.2.2.2.2.1 h
              unfold LiveNatHandle at h0 ⊢; simpa only [env_ofEnv, hscrE, hex] using h0,
            fun h => by
              have h0 := hcl.2.2.2.2.2.2.2.1 h
              unfold LiveStrHandle ConIxArena.strOffAt at h0 ⊢; simpa only [env_ofEnv, hscrE, hex] using h0,
            fun h => ?_⟩
    · obtain ⟨hsl, hel⟩ := hcl.2.2.2.1 h
      refine ⟨by unfold LiveLvlSlice at hsl ⊢; simpa only [env_ofEnv, hscrE, hex] using hsl,
              fun i hi => (hliveL _).mpr (by
                have hEl : (ConIxArena.ofEnv ce₂ 64 64).lvlSliceElemAt ((ConIxArena.ofEnv ce₁ 64 64).exprArg1 e) i =
                    (ConIxArena.ofEnv ce₁ 64 64).lvlSliceElemAt ((ConIxArena.ofEnv ce₁ 64 64).exprArg1 e) i := by
                  unfold ConIxArena.lvlSliceElemAt; simp only [env_ofEnv, hscrE, hex]
                rw [hEl]; exact hel i hi)⟩
    · obtain ⟨c0, cx, cx0, cx1⟩ := hcl.2.2.2.2.2.1 h
      have hx0 : (ConIxArena.ofEnv ce₂ 64 64).extra0At ((ConIxArena.ofEnv ce₁ 64 64).exprArg1 e) =
          (ConIxArena.ofEnv ce₁ 64 64).extra0At ((ConIxArena.ofEnv ce₁ 64 64).exprArg1 e) := by
        unfold ConIxArena.extra0At; simp only [env_ofEnv, hscrE, hex]
      have hx1 : (ConIxArena.ofEnv ce₂ 64 64).extra1At ((ConIxArena.ofEnv ce₁ 64 64).exprArg1 e) =
          (ConIxArena.ofEnv ce₁ 64 64).extra1At ((ConIxArena.ofEnv ce₁ 64 64).exprArg1 e) := by
        unfold ConIxArena.extra1At; simp only [env_ofEnv, hscrE, hex]
      exact ⟨(hrealE _).mpr c0, by unfold LiveExtraHandle at cx ⊢; simpa only [env_ofEnv, hscrE, hex] using cx,
             by rw [hx0]; exact (hrealE _).mpr cx0, by rw [hx1]; exact (hrealE _).mpr cx1⟩
    · obtain ⟨cx, cx1⟩ := hcl.2.2.2.2.2.2.2.2 h
      have hx1 : (ConIxArena.ofEnv ce₂ 64 64).extra1At ((ConIxArena.ofEnv ce₁ 64 64).exprArg1 e) =
          (ConIxArena.ofEnv ce₁ 64 64).extra1At ((ConIxArena.ofEnv ce₁ 64 64).exprArg1 e) := by
        unfold ConIxArena.extra1At; simp only [env_ofEnv, hscrE, hex]
      exact ⟨by unfold LiveExtraHandle at cx ⊢; simpa only [env_ofEnv, hscrE, hex] using cx,
             by rw [hx1]; exact (hrealE _).mpr cx1⟩
  · intro e E hd
    obtain ⟨E₁, hd1, rfl⟩ := heExBack e E hd
    have hm := h1.metaOk hd1
    have ag := heInfoEq e
    refine ⟨fun k hk => by rw [ag.2.2.2.1, ag.2.2.2.2]; exact hm.mask k (by rw [exprMapKeys_hasLooseBVar] at hk; exact hk),
            fun hb => by
              rw [exprMapKeys_bvarBound]
              unfold ConIxArena.exprBVarBound at hb ⊢
              rw [ag.1] at hb ⊢
              exact hm.bvb hb,
            fun hfv => by rw [exprMapKeys_hasFvar]; exact hm.noFVar (by unfold ConIxArena.exprHasFVar at hfv ⊢; rw [← ag.1]; exact hfv),
            fun hlp => exprMapKeys_noLP _ E₁ (hm.noLP (by unfold ConIxArena.exprHasLP at hlp ⊢; rw [← ag.1]; exact hlp)),
            fun hpf => by
              rw [env_ofEnv]
              have hpf1 : (ConIxArena.ofEnv ce₁ 64 64).exprIsProofFast e = true := by
                unfold ConIxArena.exprIsProofFast at hpf ⊢; rw [← ag.1]; exact hpf
              exact proofFastSpec_of_envExt hext hclean hem0 (by simpa [env_ofEnv] using hm.proofFast hpf1)⟩

/-! ## Section 2: Phase-A `EnvLevelSoA` Specs (`internRaw`, `mkSucc`, `mkParam`, `mkMax`, `mkIMax`) -/

private theorem envLvl_extend_one {ce : ConIxEnv} {el' : EnvLevelSoA}
    (hce : EnvSoAInv ce) (hsz : el'.info.size = ce.levels.info.size + 1)
    (hmax : el'.info.size < 2 ^ 29)
    (ha0sz : el'.arg0.size = el'.info.size) (ha1sz : el'.arg1.size = el'.info.size)
    (hagree : ∀ i, i < ce.levels.info.size →
      el'.infoAt i = ce.levels.infoAt i ∧ el'.arg0At i = ce.levels.arg0At i ∧ el'.arg1At i = ce.levels.arg1At i)
    {Lnew : Level}
    (hdenNew : LvlDenotes (ConIxArena.ofEnv { ce with levels := el' } 64 64) (UInt32.ofNat ce.levels.info.size) Lnew)
    (hclNew :
      (el'.tagAt ce.levels.info.size = ltagSucc →
        LiveLvlHandle (ConIxArena.ofEnv { ce with levels := el' } 64 64) (el'.arg0At ce.levels.info.size)) ∧
      ((el'.tagAt ce.levels.info.size = ltagMax ∨ el'.tagAt ce.levels.info.size = ltagIMax) →
        LiveLvlHandle (ConIxArena.ofEnv { ce with levels := el' } 64 64) (el'.arg0At ce.levels.info.size) ∧
        LiveLvlHandle (ConIxArena.ofEnv { ce with levels := el' } 64 64) (el'.arg1At ce.levels.info.size)))
    (hflNew :
      (el'.isAlwaysZeroAt ce.levels.info.size = true → ∀ φ, Level.eval φ Lnew = 0) ∧
      (el'.isNeverZeroAt ce.levels.info.size = true → ∀ φ, 0 < Level.eval φ Lnew) ∧
      (el'.hasParamAt ce.levels.info.size = false → ∀ φ₁ φ₂, Level.eval φ₁ Lnew = Level.eval φ₂ Lnew)) :
    ConIxEnvExt ce { ce with levels := el' } ∧ EnvSoAInv { ce with levels := el' } := by
  let ce' : ConIxEnv := { ce with levels := el' }
  have hext : ConIxEnvExt ce ce' :=
    { ConIxEnvExt.refl ce with lvlsLe := by dsimp [ce']; omega, lvlsAgree := hagree }
  have hwf' : ce'.wellFormed :=
    ⟨by dsimp [ce']; omega, ha0sz, ha1sz,
     by unfold EnvLevelSoA.tagAt; rw [(hagree 0 hce.wf.1).1]; exact hce.wf.2.2.2.1,
     hce.wf.2.2.2.2.1, hce.wf.2.2.2.2.2.1, hce.wf.2.2.2.2.2.2.1, hce.wf.2.2.2.2.2.2.2⟩
  have hScr : (ConIxArena.ofEnv ce' 64 64).scratchLvls = (ConIxArena.ofEnv ce 64 64).scratchLvls := rfl
  have hScrE : (ConIxArena.ofEnv ce' 64 64).scratchExprs = (ConIxArena.ofEnv ce 64 64).scratchExprs := rfl
  have hlSplit : ∀ u, LiveLvlHandle (ConIxArena.ofEnv ce' 64 64) u →
      LiveLvlHandle (ConIxArena.ofEnv ce 64 64) u ∨
      (isScratchHandle u = false ∧ u.toNat = ce.levels.info.size) := by
    intro u hu
    unfold LiveLvlHandle at hu ⊢
    cases hs : isScratchHandle u with
    | true => simp only [hs, ↓reduceIte, hScr] at hu ⊢; exact Or.inl hu
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hu ⊢
      by_cases hlt : u.toNat < ce.levels.info.size
      · exact Or.inl hlt
      · exact Or.inr ⟨trivial, by dsimp [ce'] at hu; omega⟩
  have hnewId : (UInt32.ofNat ce.levels.info.size).toNat = ce.levels.info.size :=
    u32_ofNat_toNat (by have := hce.lvlsMax; omega)
  have hLC : ArenaLvlClosed (ConIxArena.ofEnv ce' 64 64) := by
    intro u hu
    rcases hlSplit u hu with hu0 | ⟨hns, huEq⟩
    · have hcl := hce.lvlClosed u hu0
      have ag := lvlInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScr hu0
      have ht : (ConIxArena.ofEnv ce' 64 64).lvlTag u = (ConIxArena.ofEnv ce 64 64).lvlTag u := by
        unfold ConIxArena.lvlTag; rw [ag.1]
      rw [ht, ag.2.1, ag.2.2]
      exact ⟨fun h => liveLvl_of_envExt (by simpa [env_ofEnv] using hext) hScr (hcl.1 h),
             fun h => let ⟨c0, c1⟩ := hcl.2 h
               ⟨liveLvl_of_envExt (by simpa [env_ofEnv] using hext) hScr c0,
                liveLvl_of_envExt (by simpa [env_ofEnv] using hext) hScr c1⟩⟩
    · have ht : (ConIxArena.ofEnv ce' 64 64).lvlTag u = el'.tagAt ce.levels.info.size := by
        unfold ConIxArena.lvlTag ConIxArena.lvlInfo EnvLevelSoA.tagAt
        simp [hns, env_ofEnv, ce', huEq]
      have ha0 : (ConIxArena.ofEnv ce' 64 64).lvlArg0 u = el'.arg0At ce.levels.info.size := by
        unfold ConIxArena.lvlArg0; simp [hns, env_ofEnv, ce', huEq]
      have ha1 : (ConIxArena.ofEnv ce' 64 64).lvlArg1 u = el'.arg1At ce.levels.info.size := by
        unfold ConIxArena.lvlArg1; simp [hns, env_ofEnv, ce', huEq]
      rw [ht, ha0, ha1]; exact hclNew
  have hlBack : ∀ u L, LvlDenotes (ConIxArena.ofEnv ce' 64 64) u L →
      LiveLvlHandle (ConIxArena.ofEnv ce 64 64) u → LvlDenotes (ConIxArena.ofEnv ce 64 64) u L := by
    intro u L hd
    induction hd with
    | @zero u _ ht =>
      intro hl0
      have ag := lvlInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScr hl0
      exact .zero hl0 (by unfold ConIxArena.lvlTag at ht ⊢; rw [← ag.1]; exact ht)
    | @succ u x L' _ ht ha0 _ ih =>
      intro hl0
      have ag := lvlInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScr hl0
      have ht0 : (ConIxArena.ofEnv ce 64 64).lvlTag u = ltagSucc := by unfold ConIxArena.lvlTag at ht ⊢; rw [← ag.1]; exact ht
      have ha0' : (ConIxArena.ofEnv ce 64 64).lvlArg0 u = x := ag.2.1.symm.trans ha0
      exact .succ hl0 ht0 ha0' (ih (ha0' ▸ (hce.lvlClosed u hl0).1 ht0))
    | @max u x y Lx Ly _ ht ha0 ha1 _ _ ih0 ih1 =>
      intro hl0
      have ag := lvlInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScr hl0
      have ht0 : (ConIxArena.ofEnv ce 64 64).lvlTag u = ltagMax := by unfold ConIxArena.lvlTag at ht ⊢; rw [← ag.1]; exact ht
      have ha0' : (ConIxArena.ofEnv ce 64 64).lvlArg0 u = x := ag.2.1.symm.trans ha0
      have ha1' : (ConIxArena.ofEnv ce 64 64).lvlArg1 u = y := ag.2.2.symm.trans ha1
      have ⟨c0, c1⟩ := (hce.lvlClosed u hl0).2 (Or.inl ht0)
      exact .max hl0 ht0 ha0' ha1' (ih0 (ha0' ▸ c0)) (ih1 (ha1' ▸ c1))
    | @imax u x y Lx Ly _ ht ha0 ha1 _ _ ih0 ih1 =>
      intro hl0
      have ag := lvlInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScr hl0
      have ht0 : (ConIxArena.ofEnv ce 64 64).lvlTag u = ltagIMax := by unfold ConIxArena.lvlTag at ht ⊢; rw [← ag.1]; exact ht
      have ha0' : (ConIxArena.ofEnv ce 64 64).lvlArg0 u = x := ag.2.1.symm.trans ha0
      have ha1' : (ConIxArena.ofEnv ce 64 64).lvlArg1 u = y := ag.2.2.symm.trans ha1
      have ⟨c0, c1⟩ := (hce.lvlClosed u hl0).2 (Or.inr ht0)
      exact .imax hl0 ht0 ha0' ha1' (ih0 (ha0' ▸ c0)) (ih1 (ha1' ▸ c1))
    | @param u p _ ht ha0 =>
      intro hl0
      have ag := lvlInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScr hl0
      exact .param hl0 (by unfold ConIxArena.lvlTag at ht ⊢; rw [← ag.1]; exact ht) (ag.2.1.symm.trans ha0)
  have hLF : LvlFlagsSound (ConIxArena.ofEnv ce' 64 64) := by
    intro u L hd
    rcases hlSplit u hd.live with hu0 | ⟨hns, huEq⟩
    · have hf := hce.lvlFlags (hlBack u L hd hu0)
      have ag := lvlInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScr hu0
      unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlIsNeverZero ConIxArena.lvlHasParam ConIxArena.lvlFlags at hf ⊢
      rw [ag.1]; exact hf
    · have huId : u = UInt32.ofNat ce.levels.info.size := u32_eq_of_toNat_eq (by omega)
      subst huId
      have hLeq : L = Lnew := hd.det hdenNew
      subst hLeq
      unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlIsNeverZero ConIxArena.lvlHasParam
        ConIxArena.lvlFlags ConIxArena.lvlInfo
      simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, ce', hnewId, u32_or_zero]
      exact hflNew
  have hEC : ArenaExprClosed (ConIxArena.ofEnv ce' 64 64) := by
    intro e hr
    have hr0 : RealExprHandle (ConIxArena.ofEnv ce 64 64) e := by
      unfold RealExprHandle at hr ⊢; simpa only [env_ofEnv, hScrE, ce'] using hr
    have hcl := hce.exprClosed e hr0
    have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
      (by simpa [env_ofEnv] using hext) hScrE hr0
    have ht : (ConIxArena.ofEnv ce' 64 64).exprTag e = (ConIxArena.ofEnv ce 64 64).exprTag e := by
      unfold ConIxArena.exprTag; rw [ag.1]
    rw [ht, ag.2.1, ag.2.2.1]
    refine ⟨fun h => realExpr_of_envExt (by simpa [env_ofEnv] using hext) hScrE (hcl.1 h),
            fun h => liveLvl_of_envExt (by simpa [env_ofEnv] using hext) hScr (hcl.2.1 h),
            fun h => liveLvl_of_envExt (by simpa [env_ofEnv] using hext) hScr (hcl.2.2.1 h),
            fun h => let ⟨hsl, hel⟩ := hcl.2.2.2.1 h
              ⟨liveLvlSlice_of_envExt (by simpa [env_ofEnv] using hext) hScrE hsl, fun i hi => by
                have hEl : (ConIxArena.ofEnv ce' 64 64).lvlSliceElemAt ((ConIxArena.ofEnv ce 64 64).exprArg1 e) i =
                    (ConIxArena.ofEnv ce 64 64).lvlSliceElemAt ((ConIxArena.ofEnv ce 64 64).exprArg1 e) i := by
                  unfold ConIxArena.lvlSliceElemAt; simp only [env_ofEnv, hScrE, ce']
                rw [hEl]; exact liveLvl_of_envExt (by simpa [env_ofEnv] using hext) hScr (hel i hi)⟩,
            fun h => let ⟨c0, c1⟩ := hcl.2.2.2.2.1 h
              ⟨realExpr_of_envExt (by simpa [env_ofEnv] using hext) hScrE c0,
               realExpr_of_envExt (by simpa [env_ofEnv] using hext) hScrE c1⟩,
            fun h => let ⟨c0, cx, cx0, cx1⟩ := hcl.2.2.2.2.2.1 h
              ⟨realExpr_of_envExt (by simpa [env_ofEnv] using hext) hScrE c0,
               liveExtra_of_envExt (by simpa [env_ofEnv] using hext) hScrE cx,
               by have hx : (ConIxArena.ofEnv ce' 64 64).extra0At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) =
                      (ConIxArena.ofEnv ce 64 64).extra0At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) := by
                    unfold ConIxArena.extra0At; simp only [env_ofEnv, hScrE, ce']
                  rw [hx]; exact realExpr_of_envExt (by simpa [env_ofEnv] using hext) hScrE cx0,
               by have hx : (ConIxArena.ofEnv ce' 64 64).extra1At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) =
                      (ConIxArena.ofEnv ce 64 64).extra1At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) := by
                    unfold ConIxArena.extra1At; simp only [env_ofEnv, hScrE, ce']
                  rw [hx]; exact realExpr_of_envExt (by simpa [env_ofEnv] using hext) hScrE cx1⟩,
            fun h => liveNat_of_envExt (by simpa [env_ofEnv] using hext) hScrE (hcl.2.2.2.2.2.2.1 h),
            fun h => liveStr_of_envExt (by simpa [env_ofEnv] using hext) hScrE (hcl.2.2.2.2.2.2.2.1 h),
            fun h => let ⟨cx, cx1⟩ := hcl.2.2.2.2.2.2.2.2 h
              ⟨liveExtra_of_envExt (by simpa [env_ofEnv] using hext) hScrE cx,
               by have hx : (ConIxArena.ofEnv ce' 64 64).extra1At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) =
                      (ConIxArena.ofEnv ce 64 64).extra1At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) := by
                    unfold ConIxArena.extra1At; simp only [env_ofEnv, hScrE, ce']
                  rw [hx]; exact realExpr_of_envExt (by simpa [env_ofEnv] using hext) hScrE cx1⟩⟩
  have heBack : ∀ e E, ExprDenotes (ConIxArena.ofEnv ce' 64 64) e E → ExprDenotes (ConIxArena.ofEnv ce 64 64) e E := by
    intro e E hd
    induction hd with
    | @bvar e idx hr ht ha0 =>
      have hr0 : RealExprHandle (ConIxArena.ofEnv ce 64 64) e := by
        unfold RealExprHandle at hr ⊢; simpa only [env_ofEnv, hScrE, ce'] using hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      exact .bvar hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (ag.2.1.symm.trans ha0)
    | @fvar e fid ty Ty hr ht ha0 ha1 _ ih =>
      have hr0 : RealExprHandle (ConIxArena.ofEnv ce 64 64) e := by
        unfold RealExprHandle at hr ⊢; simpa only [env_ofEnv, hScrE, ce'] using hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      exact .fvar hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht)
        (ag.2.1.symm.trans ha0) (ag.2.2.1.symm.trans ha1) ih
    | @sort e u L hr ht ha0 hu =>
      have hr0 : RealExprHandle (ConIxArena.ofEnv ce 64 64) e := by
        unfold RealExprHandle at hr ⊢; simpa only [env_ofEnv, hScrE, ce'] using hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagSort := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha0' : (ConIxArena.ofEnv ce 64 64).exprArg0 e = u := ag.2.1.symm.trans ha0
      exact .sort hr0 ht0 ha0' (hlBack u L hu (ha0' ▸ (hce.exprClosed e hr0).2.1 ht0))
    | @const0 e cid hr ht ha0 =>
      have hr0 : RealExprHandle (ConIxArena.ofEnv ce 64 64) e := by
        unfold RealExprHandle at hr ⊢; simpa only [env_ofEnv, hScrE, ce'] using hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have hk : (ConIxArena.ofEnv ce' 64 64).env.keyOfCid cid = (ConIxArena.ofEnv ce 64 64).env.keyOfCid cid := by
        simp only [env_ofEnv, ce', ConIxEnv.keyOfCid]
      rw [hk]
      exact .const0 hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (ag.2.1.symm.trans ha0)
    | @const1 e cid u L hr ht ha0 ha1 hu =>
      have hr0 : RealExprHandle (ConIxArena.ofEnv ce 64 64) e := by
        unfold RealExprHandle at hr ⊢; simpa only [env_ofEnv, hScrE, ce'] using hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagConst1 := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha0' : (ConIxArena.ofEnv ce 64 64).exprArg0 e = cid := ag.2.1.symm.trans ha0
      have ha1' : (ConIxArena.ofEnv ce 64 64).exprArg1 e = u := ag.2.2.1.symm.trans ha1
      have hk : (ConIxArena.ofEnv ce' 64 64).env.keyOfCid cid = (ConIxArena.ofEnv ce 64 64).env.keyOfCid cid := by
        simp only [env_ofEnv, ce', ConIxEnv.keyOfCid]
      rw [hk]
      exact .const1 hr0 ht0 ha0' ha1' (hlBack u L hu (ha1' ▸ (hce.exprClosed e hr0).2.2.1 ht0))
    | @const e cid p us hr ht ha0 ha1 hsl hlen hus =>
      have hr0 : RealExprHandle (ConIxArena.ofEnv ce 64 64) e := by
        unfold RealExprHandle at hr ⊢; simpa only [env_ofEnv, hScrE, ce'] using hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagConst := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha0' : (ConIxArena.ofEnv ce 64 64).exprArg0 e = cid := ag.2.1.symm.trans ha0
      have ha1' : (ConIxArena.ofEnv ce 64 64).exprArg1 e = p := ag.2.2.1.symm.trans ha1
      obtain ⟨hsl0, hel0⟩ := (hce.exprClosed e hr0).2.2.2.1 ht0
      rw [ha1'] at hsl0 hel0
      have hk : (ConIxArena.ofEnv ce' 64 64).env.keyOfCid cid = (ConIxArena.ofEnv ce 64 64).env.keyOfCid cid := by
        simp only [env_ofEnv, ce', ConIxEnv.keyOfCid]
      rw [hk]
      refine .const hr0 ht0 ha0' ha1' hsl0 hlen (fun i hi => ?_)
      have hEl : (ConIxArena.ofEnv ce' 64 64).lvlSliceElemAt p i = (ConIxArena.ofEnv ce 64 64).lvlSliceElemAt p i := by
        unfold ConIxArena.lvlSliceElemAt; simp only [env_ofEnv, hScrE, ce']
      exact hlBack _ _ (hEl ▸ hus i hi) (hel0 i (hlen ▸ hi))
    | @app e f x F X hr ht ha0 ha1 _ _ ih0 ih1 =>
      have hr0 : RealExprHandle (ConIxArena.ofEnv ce 64 64) e := by
        unfold RealExprHandle at hr ⊢; simpa only [env_ofEnv, hScrE, ce'] using hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      exact .app hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht)
        (ag.2.1.symm.trans ha0) (ag.2.2.1.symm.trans ha1) ih0 ih1
    | @lam e dom bd Dom Bd hr ht ha0 ha1 _ _ ih0 ih1 =>
      have hr0 : RealExprHandle (ConIxArena.ofEnv ce 64 64) e := by
        unfold RealExprHandle at hr ⊢; simpa only [env_ofEnv, hScrE, ce'] using hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have hpw : (ConIxArena.ofEnv ce' 64 64).exprPwCode e = (ConIxArena.ofEnv ce 64 64).exprPwCode e := by
        unfold ConIxArena.exprPwCode; rw [ag.1]
      rw [hpw]
      exact .lam hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht)
        (ag.2.1.symm.trans ha0) (ag.2.2.1.symm.trans ha1) ih0 ih1
    | @forallE e dom bd Dom Bd hr ht ha0 ha1 _ _ ih0 ih1 =>
      have hr0 : RealExprHandle (ConIxArena.ofEnv ce 64 64) e := by
        unfold RealExprHandle at hr ⊢; simpa only [env_ofEnv, hScrE, ce'] using hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have hpw : (ConIxArena.ofEnv ce' 64 64).exprPwCode e = (ConIxArena.ofEnv ce 64 64).exprPwCode e := by
        unfold ConIxArena.exprPwCode; rw [ag.1]
      rw [hpw]
      exact .forallE hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht)
        (ag.2.1.symm.trans ha0) (ag.2.2.1.symm.trans ha1) ih0 ih1
    | @letE e ty ex v b Ty V B hr ht ha0 ha1 hex' hx0 hx1 _ _ _ iht ihv ihb =>
      have hr0 : RealExprHandle (ConIxArena.ofEnv ce 64 64) e := by
        unfold RealExprHandle at hr ⊢; simpa only [env_ofEnv, hScrE, ce'] using hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      exact .letE hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht)
        (ag.2.1.symm.trans ha0) (ag.2.2.1.symm.trans ha1)
        (by unfold LiveExtraHandle at hex' ⊢; simpa only [env_ofEnv, hScrE, ce'] using hex')
        (by unfold ConIxArena.extra0At at hx0 ⊢; simpa only [env_ofEnv, hScrE, ce'] using hx0)
        (by unfold ConIxArena.extra1At at hx1 ⊢; simpa only [env_ofEnv, hScrE, ce'] using hx1) iht ihv ihb
    | @natImm e lo hi hr ht ha0 ha1 =>
      have hr0 : RealExprHandle (ConIxArena.ofEnv ce 64 64) e := by
        unfold RealExprHandle at hr ⊢; simpa only [env_ofEnv, hScrE, ce'] using hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      exact .natImm hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht)
        (ag.2.1.symm.trans ha0) (ag.2.2.1.symm.trans ha1)
    | @natBig e nh hr ht ha0 hnat =>
      have hr0 : RealExprHandle (ConIxArena.ofEnv ce 64 64) e := by
        unfold RealExprHandle at hr ⊢; simpa only [env_ofEnv, hScrE, ce'] using hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have hne : (ConIxArena.ofEnv ce' 64 64).natPoolAt nh = (ConIxArena.ofEnv ce 64 64).natPoolAt nh := by
        unfold ConIxArena.natPoolAt; simp only [env_ofEnv, hScrE, ce']
      rw [hne]
      exact .natBig hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht)
        (ag.2.1.symm.trans ha0) (by unfold LiveNatHandle at hnat ⊢; simpa only [env_ofEnv, hScrE, ce'] using hnat)
    | @strLit e sh len hr ht ha0 ha1 hstr =>
      have hr0 : RealExprHandle (ConIxArena.ofEnv ce 64 64) e := by
        unfold RealExprHandle at hr ⊢; simpa only [env_ofEnv, hScrE, ce'] using hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have hstreq : (ConIxArena.ofEnv ce' 64 64).strLitToString e = (ConIxArena.ofEnv ce 64 64).strLitToString e := by
        unfold ConIxArena.strLitToString; dsimp only
        rw [ag.2.1, ag.2.2.1]
        have hoff : (ConIxArena.ofEnv ce' 64 64).strOffAt ((ConIxArena.ofEnv ce 64 64).exprArg0 e) =
            (ConIxArena.ofEnv ce 64 64).strOffAt ((ConIxArena.ofEnv ce 64 64).exprArg0 e) := by
          unfold ConIxArena.strOffAt; simp only [env_ofEnv, hScrE, ce']
        rw [hoff]
        have hloop : ∀ isScr off l r k acc,
            ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce' 64 64) isScr off l r k acc =
            ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce 64 64) isScr off l r k acc := by
          intro isScr off l r; induction r with
          | zero => intro _ _; rfl
          | succ r ih =>
            intro k acc; unfold ConIxArena.strLitBytesLoop; split
            · rfl
            · have hb : (ConIxArena.ofEnv ce' 64 64).strByteAt isScr (off + k) =
                  (ConIxArena.ofEnv ce 64 64).strByteAt isScr (off + k) := by
                unfold ConIxArena.strByteAt; simp only [env_ofEnv, hScrE, ce']
              rw [hb]; exact ih (k + 1) _
        rw [hloop]
      rw [hstreq]
      exact .strLit hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht)
        (ag.2.1.symm.trans ha0) (ag.2.2.1.symm.trans ha1)
        (by unfold LiveStrHandle ConIxArena.strOffAt at hstr ⊢; simpa only [env_ofEnv, hScrE, ce'] using hstr)
    | @proj e scid ex fidx sub Sub hr ht ha0 ha1 hex' hx0 hx1 _ ih =>
      have hr0 : RealExprHandle (ConIxArena.ofEnv ce 64 64) e := by
        unfold RealExprHandle at hr ⊢; simpa only [env_ofEnv, hScrE, ce'] using hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have hk : (ConIxArena.ofEnv ce' 64 64).env.keyOfCid scid = (ConIxArena.ofEnv ce 64 64).env.keyOfCid scid := by
        simp only [env_ofEnv, ce', ConIxEnv.keyOfCid]
      rw [hk]
      exact .proj hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht)
        (ag.2.1.symm.trans ha0) (ag.2.2.1.symm.trans ha1)
        (by unfold LiveExtraHandle at hex' ⊢; simpa only [env_ofEnv, hScrE, ce'] using hex')
        (by unfold ConIxArena.extra0At at hx0 ⊢; simpa only [env_ofEnv, hScrE, ce'] using hx0)
        (by unfold ConIxArena.extra1At at hx1 ⊢; simpa only [env_ofEnv, hScrE, ce'] using hx1) ih
  refine ⟨hext, ⟨hwf', hmax, hce.pagesInv, hLC, hLF, hEC, fun {e E} hd => ?_⟩⟩
  have hd0 := heBack e E hd
  have hm := hce.metaOk hd0
  have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
    (by simpa [env_ofEnv] using hext) hScrE hd0.real
  refine ⟨by rw [ag.2.2.2.1, ag.2.2.2.2]; exact hm.mask,
          by unfold ConIxArena.exprBVarBound; rw [ag.1]; exact hm.bvb,
          by unfold ConIxArena.exprHasFVar; rw [ag.1]; exact hm.noFVar,
          by unfold ConIxArena.exprHasLP; rw [ag.1]; exact hm.noLP,
          fun hpf => by
            rw [env_ofEnv]
            have hpf0 : (ConIxArena.ofEnv ce 64 64).exprIsProofFast e = true := by
              unfold ConIxArena.exprIsProofFast at hpf ⊢; rw [← ag.1]; exact hpf
            have hp0 := hm.proofFast hpf0
            rw [env_ofEnv] at hp0
            exact proofFastSpec_of_same_consts_keys (ce₂ := ce') rfl rfl hp0⟩

theorem EnvLevelSoA.internRaw_spec (a : EnvLevelSoA) (tag x y flags : UInt32)
    (hsz0 : a.arg0.size = a.info.size) (hsz1 : a.arg1.size = a.info.size)
    (hmax : a.info.size < 2 ^ 29) :
    let (a', id) := a.internRaw tag x y flags
    (a' = a ∧ id = fallbackSentinel32) ∨
    (a' = a ∧ id.toNat < a.info.size ∧ isScratchHandle id = false ∧
      a.tagAt id.toNat = (tag &&& 0x0F) ∧ a.arg0At id.toNat = x ∧ a.arg1At id.toNat = y) ∨
    (a'.info.size = a.info.size + 1 ∧ a'.info.size < 2 ^ 29 ∧
      a'.arg0.size = a'.info.size ∧ a'.arg1.size = a'.info.size ∧
      id = UInt32.ofNat a.info.size ∧ isScratchHandle id = false ∧
      (∀ i, i < a.info.size →
        a'.infoAt i = a.infoAt i ∧ a'.arg0At i = a.arg0At i ∧ a'.arg1At i = a.arg1At i) ∧
      a'.infoAt a.info.size = packLvlInfo (tag &&& 0x0F) (flags &&& 0x0F) ∧
      a'.arg0At a.info.size = x ∧ a'.arg1At a.info.size = y) := by
  rcases a with ⟨info, arg0, arg1, hc⟩
  unfold EnvLevelSoA.internRaw
  dsimp only at hsz0 hsz1 hmax ⊢
  have hPush : ∀ (hc' : EnvHashMap64),
      info.size + 1 < maxPhaseAHandles →
      let a' : EnvLevelSoA :=
        ⟨info.push (packLvlInfo (tag &&& 0x0F) (flags &&& 0x0F)),
         arg0.push (x ||| 0), arg1.push (y ||| 0), hc'⟩
      a'.info.size = info.size + 1 ∧ a'.info.size < 2 ^ 29 ∧
      a'.arg0.size = a'.info.size ∧ a'.arg1.size = a'.info.size ∧
      True ∧
      isScratchHandle (UInt32.ofNat info.size) = false ∧
      (∀ i, i < info.size →
        a'.infoAt i = EnvLevelSoA.infoAt ⟨info, arg0, arg1, hc⟩ i ∧
        a'.arg0At i = EnvLevelSoA.arg0At ⟨info, arg0, arg1, hc⟩ i ∧
        a'.arg1At i = EnvLevelSoA.arg1At ⟨info, arg0, arg1, hc⟩ i) ∧
      a'.infoAt info.size = packLvlInfo (tag &&& 0x0F) (flags &&& 0x0F) ∧
      a'.arg0At info.size = x ∧ a'.arg1At info.size = y := by
    intro hc' hltM
    have hmaxVal : maxPhaseAHandles = 2 ^ 29 := by decide
    have hlt29 : info.size + 1 < 2 ^ 29 := by omega
    have hns : isScratchHandle (UInt32.ofNat info.size) = false :=
      isScratchHandle_false_of_lt_maxPhaseA (by rw [u32_ofNat_toNat (by omega)]; omega)
    refine ⟨by simp, by simp; omega, by simp [hsz0], by simp [hsz1], trivial, hns, ?_, ?_, ?_, ?_⟩
    · intro i hi
      refine ⟨?_, ?_, ?_⟩
      · unfold EnvLevelSoA.infoAt; dsimp only; simp only [u32_or_zero]
        rw [array_getD_eq_getElem! _ i _ (by simp; omega), getElem!_pos _ i (by simp; omega),
            Array.getElem_push_lt hi, ← getElem!_pos info i hi, ← array_getD_eq_getElem! info i _ hi]
      · unfold EnvLevelSoA.arg0At; dsimp only; simp only [u32_or_zero]
        rw [array_getD_eq_getElem! _ i _ (by simp; omega), getElem!_pos _ i (by simp; omega),
            Array.getElem_push_lt (by omega), ← getElem!_pos arg0 i (by omega), ← array_getD_eq_getElem! arg0 i _ (by omega)]
      · unfold EnvLevelSoA.arg1At; dsimp only; simp only [u32_or_zero]
        rw [array_getD_eq_getElem! _ i _ (by simp; omega), getElem!_pos _ i (by simp; omega),
            Array.getElem_push_lt (by omega), ← getElem!_pos arg1 i (by omega), ← array_getD_eq_getElem! arg1 i _ (by omega)]
    · unfold EnvLevelSoA.infoAt; dsimp only; rw [u32_or_zero]
      rw [array_getD_eq_getElem! _ info.size _ (by simp), getElem!_pos _ info.size (by simp), Array.getElem_push_eq]
    · unfold EnvLevelSoA.arg0At; dsimp only; rw [u32_or_zero, u32_or_zero]
      rw [array_getD_eq_getElem! _ info.size _ (by simp [hsz0]), getElem!_pos _ info.size (by simp [hsz0])]
      have hlast : (arg0.push x)[info.size]'(by simp [hsz0]) = (arg0.push x)[arg0.size]'(by simp) := by congr 1; exact hsz0.symm
      rw [hlast, Array.getElem_push_eq]
    · unfold EnvLevelSoA.arg1At; dsimp only; rw [u32_or_zero, u32_or_zero]
      rw [array_getD_eq_getElem! _ info.size _ (by simp [hsz1]), getElem!_pos _ info.size (by simp [hsz1])]
      have hlast : (arg1.push y)[info.size]'(by simp [hsz1]) = (arg1.push y)[arg1.size]'(by simp) := by congr 1; exact hsz1.symm
      rw [hlast, Array.getElem_push_eq]
  let tag' := tag &&& (0x0F : UInt32)
  let x' := x ||| (0 : UInt32)
  let y' := y ||| (0 : UInt32)
  let flags' := flags &&& (0x0F : UInt32)
  have hxEq : x' = x := u32_or_zero x
  have hyEq : y' = y := u32_or_zero y
  cases hEx : (((x' ||| y') &&& (0xE0000000 : UInt32)) == (0 : UInt32)) with
  | true =>
    simp only [↓reduceIte]
    let key := packTagPair29 tag'.toUInt8 x' y'
    let hit := hc.getRaw key
    cases hHit : (hit != notFound32 && Nat.blt hit.toNat info.size &&
        lvlInfoTag ((info.getD hit.toNat (0 : UInt32)) ||| (0 : UInt32)) == tag' &&
        ((arg0.getD hit.toNat (0 : UInt32)) ||| (0 : UInt32)) == x' &&
        ((arg1.getD hit.toNat (0 : UInt32)) ||| (0 : UInt32)) == y') with
    | true =>
      simp only [↓reduceIte]
      right; left
      simp only [Bool.and_eq_true] at hHit
      have hlt : hit.toNat < info.size := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hHit.1.1.1.2)
      have hmaxVal : maxPhaseAHandles = 2 ^ 29 := by decide
      have hns : isScratchHandle hit = false :=
        isScratchHandle_false_of_lt_maxPhaseA (by omega)
      refine ⟨trivial, hlt, hns, ?_, ?_, ?_⟩
      · exact (beqU32_eq_true _ _).mp hHit.1.1.2
      · have h0 := (beqU32_eq_true _ _).mp hHit.1.2; rw [hxEq] at h0; exact h0
      · have h1 := (beqU32_eq_true _ _).mp hHit.2; rw [hyEq] at h1; exact h1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hCap : (!Nat.blt (info.size + 1) maxPhaseAHandles) with
      | true => simp only [↓reduceIte]; exact Or.inl ⟨trivial, trivial⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        right; right
        have hltM : info.size + 1 < maxPhaseAHandles := by
          cases hb : Nat.blt (info.size + 1) maxPhaseAHandles with
          | true => exact Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
          | false => rw [hb] at hCap; exact Bool.noConfusion hCap
        exact hPush (if hit == notFound32 then hc.insert key (UInt32.ofNat info.size) else hc) hltM
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hCap : (!Nat.blt (info.size + 1) maxPhaseAHandles) with
    | true => simp only [↓reduceIte]; exact Or.inl ⟨trivial, trivial⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      right; right
      have hltM : info.size + 1 < maxPhaseAHandles := by
        cases hb : Nat.blt (info.size + 1) maxPhaseAHandles with
        | true => exact Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
        | false => rw [hb] at hCap; exact Bool.noConfusion hCap
      exact hPush hc hltM

private theorem or_mul16_eq_add (a b : Fin 16) : (a.val ||| (b.val * 16)) = a.val + b.val * 16 := by
  revert a b; decide

private theorem packLvlInfo_decode (tag flags : UInt32) (ht : tag.toNat < 16) (hf : flags.toNat < 16) :
    lvlInfoTag (packLvlInfo tag flags) = tag ∧ lvlInfoFlags (packLvlInfo tag flags) = flags := by
  have h1 : (tag &&& (0x0F : UInt32)).toNat = tag.toNat := by
    rw [UInt32.toNat_and, show (0x0F : UInt32).toNat = 2 ^ 4 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ht]
  have h2 : (flags &&& (0x0F : UInt32)).toNat = flags.toNat := by
    rw [UInt32.toNat_and, show (0x0F : UInt32).toNat = 2 ^ 4 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hf]
  have hsh : ((flags &&& (0x0F : UInt32)) <<< (4 : UInt32)).toNat = flags.toNat * 16 := by
    rw [UInt32.toNat_shiftLeft, show (4 : UInt32).toNat % 32 = 4 by decide, h2,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hor : (packLvlInfo tag flags).toNat = tag.toNat + flags.toNat * 16 := by
    unfold packLvlInfo
    rw [UInt32.toNat_or, h1, hsh]
    exact or_mul16_eq_add ⟨tag.toNat, ht⟩ ⟨flags.toNat, hf⟩
  constructor
  · apply u32_eq_of_toNat_eq
    unfold lvlInfoTag
    rw [UInt32.toNat_and, show (0x0F : UInt32).toNat = 2 ^ 4 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, hor, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  · apply u32_eq_of_toNat_eq
    unfold lvlInfoFlags
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, show (4 : UInt32).toNat % 32 = 4 by decide,
        show (0x0F : UInt32).toNat = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftRight_eq_div_pow, hor,
        show (tag.toNat + flags.toNat * 16) / 2 ^ 4 = flags.toNat by omega, Nat.mod_eq_of_lt hf]

private theorem u32_and_bit_ne0 (w mask : UInt32) (k : Nat) (_hk : k < 32)
    (hm : mask.toNat = 2 ^ k) : ((w &&& mask) != (0 : UInt32)) = Nat.testBit w.toNat k := by
  have h1 : (w &&& mask).toNat = if Nat.testBit w.toNat k then 2 ^ k else 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [UInt32.toNat_and, Nat.testBit_and, hm, Nat.testBit_two_pow]
    by_cases hjk : k = j
    · subst j; cases Nat.testBit w.toNat k <;> simp
    · cases Nat.testBit w.toNat k <;> simp [hjk]
  cases hb : Nat.testBit w.toNat k with
  | true =>
    have hne : (w &&& mask) ≠ (0 : UInt32) := fun heq => by
      have : (w &&& mask).toNat = 0 := by rw [heq]; rfl
      rw [h1] at this; simp only [hb, ↓reduceIte] at this
      have := Nat.two_pow_pos k; omega
    cases hbe : beqU32 (w &&& mask) (0 : UInt32) with
    | false => show (!beqU32 (w &&& mask) 0) = true; rw [hbe]; rfl
    | true => exact absurd ((beqU32_eq_true _ _).mp hbe) hne
  | false =>
    have heq : (w &&& mask) = (0 : UInt32) := u32_eq_of_toNat_eq (by rw [h1, hb]; rfl)
    rw [heq]; decide

theorem EnvLevelSoA.mkSucc_spec {ce : ConIxEnv} (hce : EnvSoAInv ce) {u : LevelId} {L : Level}
    (hu : LvlDenotes (ConIxArena.ofEnv ce 64 64) u L) :
    let (el', id) := ce.levels.mkSucc u
    let ce' := { ce with levels := el' }
    ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false → LvlDenotes (ConIxArena.ofEnv ce' 64 64) id (.succ L)) := by
  have hfl := hce.lvlFlags hu
  have ⟨hnsU, hltU⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hu.live
  let fl := (ce.levels.flagsAt u.toNat &&& lflagHasParam) ||| lflagNeverZero
  have hraw := EnvLevelSoA.internRaw_spec ce.levels ltagSucc u 0 fl
    hce.wf.2.1 hce.wf.2.2.1 hce.lvlsMax
  unfold EnvLevelSoA.mkSucc
  rcases h : ce.levels.internRaw ltagSucc u 0 fl with ⟨el', id⟩
  simp only [h] at hraw ⊢
  rcases hraw with ⟨rfl, rfl⟩ | ⟨rfl, hlt, hns, htag, ha0, _⟩ |
    ⟨hsz, hmax, ha0sz, ha1sz, rfl, hns, hagree, hinfNew, ha0New, ha1New⟩
  · exact ⟨ConIxEnvExt.refl _, hce, fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
  · refine ⟨ConIxEnvExt.refl _, hce, fun _ => ?_⟩
    have htag' : ce.levels.tagAt id.toNat = ltagSucc := htag.trans (by decide)
    exact .succ ((ofEnv_liveLvl_iff 64 64 id).mpr ⟨hns, hlt⟩)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hns, env_ofEnv]; exact htag')
      (by unfold ConIxArena.lvlArg0; simp [hns, env_ofEnv]; exact ha0) hu
  · let ce' : ConIxEnv := { ce with levels := el' }
    have hlt16 : fl.toNat < 16 := by
      have hle : (ce.levels.flagsAt u.toNat &&& lflagHasParam).toNat ≤ 1 := by
        rw [UInt32.toNat_and, show lflagHasParam.toNat = 2 ^ 1 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod]; omega
      have hnz4 : lflagNeverZero.toNat = 4 := by decide
      dsimp only [fl]
      rw [UInt32.toNat_or, hnz4]
      have : (ce.levels.flagsAt u.toNat &&& lflagHasParam).toNat ||| 4 ≤
          (ce.levels.flagsAt u.toNat &&& lflagHasParam).toNat + 4 := by
        cases hv : (ce.levels.flagsAt u.toNat &&& lflagHasParam).toNat with
        | zero => decide
        | succ m => have hm0 : m = 0 := by omega
                    subst m; decide
      omega
    have htagEq : (ltagSucc &&& (0x0F : UInt32)) = ltagSucc := by decide
    have hflEq : (fl &&& (0x0F : UInt32)) = fl := u32_eq_of_toNat_eq (by
      rw [UInt32.toNat_and, show (0x0F : UInt32).toNat = 2 ^ 4 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt16])
    rw [htagEq, hflEq] at hinfNew
    have hdec := packLvlInfo_decode ltagSucc fl (by decide) hlt16
    have hext0 : ConIxEnvExt ce ce' :=
      { ConIxEnvExt.refl ce with lvlsLe := by dsimp [ce']; omega, lvlsAgree := hagree }
    have hu' : LvlDenotes (ConIxArena.ofEnv ce' 64 64) u L :=
      lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext0) rfl hu
    have hidNat : (UInt32.ofNat ce.levels.info.size).toNat = ce.levels.info.size :=
      u32_ofNat_toNat (by have := hce.lvlsMax; omega)
    have hdenNew : LvlDenotes (ConIxArena.ofEnv ce' 64 64) (UInt32.ofNat ce.levels.info.size) (.succ L) :=
      .succ ((ofEnv_liveLvl_iff 64 64 _).mpr ⟨hns, by rw [hidNat]; dsimp [ce']; omega⟩)
        (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hns, env_ofEnv, ce', hidNat, hinfNew]; exact hdec.1)
        (by unfold ConIxArena.lvlArg0; simp [hns, env_ofEnv, ce', hidNat, ha0New]) hu'
    have ⟨hext, hce'⟩ := envLvl_extend_one hce hsz hmax ha0sz ha1sz hagree hdenNew
      ⟨fun _ => by rw [ha0New]; exact hu'.live,
       fun h => by unfold EnvLevelSoA.tagAt at h; rw [hinfNew, hdec.1] at h; rcases h with h | h <;> exact absurd h (by decide)⟩
      ⟨fun haz => by
        exfalso; unfold EnvLevelSoA.isAlwaysZeroAt EnvLevelSoA.flagsAt at haz
        rw [hinfNew, hdec.2, u32_and_bit_ne0 _ lflagAlwaysZero 1 (by omega) (by decide)] at haz
        simp only [fl, UInt32.toNat_or, UInt32.toNat_and, Nat.testBit_or, Nat.testBit_and,
          show Nat.testBit lflagHasParam.toNat 1 = false by decide,
          show Nat.testBit lflagNeverZero.toNat 1 = false by decide, Bool.and_false, Bool.or_false] at haz
        exact Bool.noConfusion haz,
       fun _ φ => by simp [Level.eval],
       fun hnp φ₁ φ₂ => by
        unfold EnvLevelSoA.hasParamAt EnvLevelSoA.flagsAt at hnp
        rw [hinfNew, hdec.2, u32_and_bit_ne0 _ lflagHasParam 0 (by omega) (by decide)] at hnp
        simp only [fl, UInt32.toNat_or, UInt32.toNat_and, Nat.testBit_or, Nat.testBit_and,
          show Nat.testBit lflagHasParam.toNat 0 = true by decide,
          show Nat.testBit lflagNeverZero.toNat 0 = false by decide, Bool.and_true, Bool.or_false] at hnp
        have hnpU : (ConIxArena.ofEnv ce 64 64).lvlHasParam u = false := by
          unfold ConIxArena.lvlHasParam ConIxArena.lvlFlags ConIxArena.lvlInfo
          simp only [hnsU, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
          change ((ce.levels.flagsAt u.toNat &&& lflagHasParam) != 0) = false
          rw [u32_and_bit_ne0 _ lflagHasParam 0 (by omega) (by decide)]; exact hnp
        simp only [Level.eval, hfl.2.2 hnpU φ₁ φ₂]⟩
    exact ⟨hext, hce', fun _ => hdenNew⟩

theorem EnvLevelSoA.mkParam_spec {ce : ConIxEnv} (hce : EnvSoAInv ce) (p : UInt32) :
    let (el', id) := ce.levels.mkParam p
    let ce' := { ce with levels := el' }
    ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false → LvlDenotes (ConIxArena.ofEnv ce' 64 64) id (.param p.toNat)) := by
  have hraw := EnvLevelSoA.internRaw_spec ce.levels ltagParam p 0 lflagHasParam
    hce.wf.2.1 hce.wf.2.2.1 hce.lvlsMax
  unfold EnvLevelSoA.mkParam
  rcases h : ce.levels.internRaw ltagParam p 0 lflagHasParam with ⟨el', id⟩
  simp only [h] at hraw ⊢
  rcases hraw with ⟨rfl, rfl⟩ | ⟨rfl, hlt, hns, htag, ha0, _⟩ |
    ⟨hsz, hmax, ha0sz, ha1sz, rfl, hns, hagree, hinfNew, ha0New, ha1New⟩
  · exact ⟨ConIxEnvExt.refl _, hce, fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
  · refine ⟨ConIxEnvExt.refl _, hce, fun _ => ?_⟩
    have htag' : ce.levels.tagAt id.toNat = ltagParam := htag.trans (by decide)
    exact .param ((ofEnv_liveLvl_iff 64 64 id).mpr ⟨hns, hlt⟩)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hns, env_ofEnv]; exact htag')
      (by unfold ConIxArena.lvlArg0; simp [hns, env_ofEnv]; exact ha0)
  · let ce' : ConIxEnv := { ce with levels := el' }
    have htagEq : (ltagParam &&& (0x0F : UInt32)) = ltagParam := by decide
    have hflEq : (lflagHasParam &&& (0x0F : UInt32)) = lflagHasParam := by decide
    rw [htagEq, hflEq] at hinfNew
    have hdec := packLvlInfo_decode ltagParam lflagHasParam (by decide) (by decide)
    have hidNat : (UInt32.ofNat ce.levels.info.size).toNat = ce.levels.info.size :=
      u32_ofNat_toNat (by have := hce.lvlsMax; omega)
    have hdenNew : LvlDenotes (ConIxArena.ofEnv ce' 64 64) (UInt32.ofNat ce.levels.info.size) (.param p.toNat) :=
      .param ((ofEnv_liveLvl_iff 64 64 _).mpr ⟨hns, by rw [hidNat]; dsimp [ce']; omega⟩)
        (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hns, env_ofEnv, ce', hidNat, hinfNew]; exact hdec.1)
        (by unfold ConIxArena.lvlArg0; simp [hns, env_ofEnv, ce', hidNat, ha0New])
    have ⟨hext, hce'⟩ := envLvl_extend_one hce hsz hmax ha0sz ha1sz hagree hdenNew
      ⟨fun ht => by unfold EnvLevelSoA.tagAt at ht; rw [hinfNew, hdec.1] at ht; exact absurd ht (by decide),
       fun ht => by unfold EnvLevelSoA.tagAt at ht; rw [hinfNew, hdec.1] at ht; rcases ht with h | h <;> exact absurd h (by decide)⟩
      ⟨fun h => by exfalso; unfold EnvLevelSoA.isAlwaysZeroAt EnvLevelSoA.flagsAt at h; rw [hinfNew, hdec.2] at h; revert h; decide,
       fun h => by exfalso; unfold EnvLevelSoA.isNeverZeroAt EnvLevelSoA.flagsAt at h; rw [hinfNew, hdec.2] at h; revert h; decide,
       fun h => by exfalso; unfold EnvLevelSoA.hasParamAt EnvLevelSoA.flagsAt at h; rw [hinfNew, hdec.2] at h; revert h; decide⟩
    exact ⟨hext, hce', fun _ => hdenNew⟩

private theorem env_lvlIsAlwaysZero_eval {ce : ConIxEnv} (hce : EnvSoAInv ce) {u : LevelId} {L : Level}
    (hu : LvlDenotes (ConIxArena.ofEnv ce 64 64) u L) (h : ce.levels.isAlwaysZeroAt u.toNat = true) :
    ∀ φ, Level.eval φ L = 0 := by
  have ⟨hns, _⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hu.live
  exact (hce.lvlFlags hu).1 (by
    unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlFlags ConIxArena.lvlInfo
    simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]; exact h)

private theorem env_lvlIsNeverZero_eval {ce : ConIxEnv} (hce : EnvSoAInv ce) {u : LevelId} {L : Level}
    (hu : LvlDenotes (ConIxArena.ofEnv ce 64 64) u L) (h : ce.levels.isNeverZeroAt u.toNat = true) :
    ∀ φ, 0 < Level.eval φ L := by
  have ⟨hns, _⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hu.live
  exact (hce.lvlFlags hu).2.1 (by
    unfold ConIxArena.lvlIsNeverZero ConIxArena.lvlFlags ConIxArena.lvlInfo
    simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]; exact h)

private theorem env_lvlHasParam_false_eval {ce : ConIxEnv} (hce : EnvSoAInv ce) {u : LevelId} {L : Level}
    (hu : LvlDenotes (ConIxArena.ofEnv ce 64 64) u L) (h : ce.levels.hasParamAt u.toNat = false) :
    ∀ φ₁ φ₂, Level.eval φ₁ L = Level.eval φ₂ L := by
  have ⟨hns, _⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hu.live
  exact (hce.lvlFlags hu).2.2 (by
    unfold ConIxArena.lvlHasParam ConIxArena.lvlFlags ConIxArena.lvlInfo
    simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]; exact h)

private theorem u32_lt_16_of_mask {w : UInt32} (h : ∀ k, 4 ≤ k → Nat.testBit w.toNat k = false) :
    w.toNat < 16 := by
  have hmod : w.toNat % 2 ^ 4 = w.toNat := by
    rw [← Nat.and_two_pow_sub_one_eq_mod]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 4
    · simp [hk]
    · simp [hk, h k (by omega)]
  have := Nat.mod_lt w.toNat (by decide : 0 < 2 ^ 4)
  omega

private theorem envLvl_internMax_spec {ce : ConIxEnv} (hce : EnvSoAInv ce) {u v : LevelId}
    {Lu Lv : Level} (hu : LvlDenotes (ConIxArena.ofEnv ce 64 64) u Lu)
    (hv : LvlDenotes (ConIxArena.ofEnv ce 64 64) v Lv) (includeAZ : Bool) :
    let fu := ce.levels.flagsAt u.toNat
    let fv := ce.levels.flagsAt v.toNat
    let fl := if includeAZ then
        ((fu ||| fv) &&& (lflagHasParam ||| lflagNeverZero)) ||| ((fu &&& fv) &&& lflagAlwaysZero)
      else (fu ||| fv) &&& (lflagHasParam ||| lflagNeverZero)
    let (el', id) := ce.levels.internRaw ltagMax u v fl
    let ce' := { ce with levels := el' }
    ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false → LvlDenotes (ConIxArena.ofEnv ce' 64 64) id (.max Lu Lv)) := by
  intro fu fv fl
  have hflLt : fl.toNat < 16 := u32_lt_16_of_mask fun k hk => by
    have h1 : Nat.testBit lflagHasParam.toNat k = false := by
      have hp1 : 16 ≤ 2 ^ k := Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hk)
      have hp2 : lflagHasParam.toNat < 16 := by decide
      exact Nat.testBit_lt_two_pow (by omega)
    have h2 : Nat.testBit lflagNeverZero.toNat k = false := by
      have hp1 : 16 ≤ 2 ^ k := Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hk)
      have hp2 : lflagNeverZero.toNat < 16 := by decide
      exact Nat.testBit_lt_two_pow (by omega)
    have h3 : Nat.testBit lflagAlwaysZero.toNat k = false := by
      have hp1 : 16 ≤ 2 ^ k := Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hk)
      have hp2 : lflagAlwaysZero.toNat < 16 := by decide
      exact Nat.testBit_lt_two_pow (by omega)
    cases includeAZ <;> simp [fl, UInt32.toNat_or, UInt32.toNat_and, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
  have hraw := EnvLevelSoA.internRaw_spec ce.levels ltagMax u v fl hce.wf.2.1 hce.wf.2.2.1 hce.lvlsMax
  rcases h : ce.levels.internRaw ltagMax u v fl with ⟨el', id⟩
  simp only [h] at hraw ⊢
  rcases hraw with ⟨rfl, rfl⟩ | ⟨rfl, hlt, hns, htag, ha0, ha1⟩ |
    ⟨hsz, hmax, ha0sz, ha1sz, rfl, hns, hagree, hinfNew, ha0New, ha1New⟩
  · exact ⟨ConIxEnvExt.refl _, hce, fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
  · refine ⟨ConIxEnvExt.refl _, hce, fun _ => ?_⟩
    have htag' : ce.levels.tagAt id.toNat = ltagMax := htag.trans (by decide)
    exact .max ((ofEnv_liveLvl_iff 64 64 id).mpr ⟨hns, hlt⟩)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hns, env_ofEnv]; exact htag')
      (by unfold ConIxArena.lvlArg0; simp [hns, env_ofEnv]; exact ha0)
      (by unfold ConIxArena.lvlArg1; simp [hns, env_ofEnv]; exact ha1) hu hv
  · let ce' : ConIxEnv := { ce with levels := el' }
    have htagEq : (ltagMax &&& (0x0F : UInt32)) = ltagMax := by decide
    have hflEq : (fl &&& (0x0F : UInt32)) = fl := u32_eq_of_toNat_eq (by
      rw [UInt32.toNat_and, show (0x0F : UInt32).toNat = 2 ^ 4 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hflLt])
    rw [htagEq, hflEq] at hinfNew
    have hdec := packLvlInfo_decode ltagMax fl (by decide) hflLt
    have hext0 : ConIxEnvExt ce ce' :=
      { ConIxEnvExt.refl ce with lvlsLe := by dsimp [ce']; omega, lvlsAgree := hagree }
    have hu' := lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
      (by simpa [env_ofEnv] using hext0) rfl hu
    have hv' := lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
      (by simpa [env_ofEnv] using hext0) rfl hv
    have hidNat : (UInt32.ofNat ce.levels.info.size).toNat = ce.levels.info.size :=
      u32_ofNat_toNat (by have := hce.lvlsMax; omega)
    have hdenNew : LvlDenotes (ConIxArena.ofEnv ce' 64 64) (UInt32.ofNat ce.levels.info.size) (.max Lu Lv) :=
      .max ((ofEnv_liveLvl_iff 64 64 _).mpr ⟨hns, by rw [hidNat]; dsimp [ce']; omega⟩)
        (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hns, env_ofEnv, ce', hidNat, hinfNew]; exact hdec.1)
        (by unfold ConIxArena.lvlArg0; simp [hns, env_ofEnv, ce', hidNat, ha0New])
        (by unfold ConIxArena.lvlArg1; simp [hns, env_ofEnv, ce', hidNat, ha1New]) hu' hv'
    have ⟨hext, hce'⟩ := envLvl_extend_one hce hsz hmax ha0sz ha1sz hagree hdenNew
      ⟨fun ht => by unfold EnvLevelSoA.tagAt at ht; rw [hinfNew, hdec.1] at ht; exact absurd ht (by decide),
       fun _ => by rw [ha0New, ha1New]; exact ⟨hu'.live, hv'.live⟩⟩
      ⟨fun haz φ => by
        unfold EnvLevelSoA.isAlwaysZeroAt EnvLevelSoA.flagsAt at haz
        rw [hinfNew, hdec.2, u32_and_bit_ne0 _ lflagAlwaysZero 1 (by omega) (by decide)] at haz
        cases includeAZ with
        | false =>
          simp only [fl, Bool.false_eq_true, ↓reduceIte, UInt32.toNat_and, UInt32.toNat_or,
            Nat.testBit_and, Nat.testBit_or, show Nat.testBit lflagHasParam.toNat 1 = false by decide,
            show Nat.testBit lflagNeverZero.toNat 1 = false by decide, Bool.or_false, Bool.and_false] at haz
        | true =>
          simp only [fl, ↓reduceIte, UInt32.toNat_and, UInt32.toNat_or, Nat.testBit_and, Nat.testBit_or,
            show Nat.testBit lflagHasParam.toNat 1 = false by decide,
            show Nat.testBit lflagNeverZero.toNat 1 = false by decide,
            show Nat.testBit lflagAlwaysZero.toNat 1 = true by decide,
            Bool.or_false, Bool.and_false, Bool.false_or, Bool.and_true] at haz
          obtain ⟨hz1, hz2⟩ := Bool.and_eq_true_iff.mp haz
          have hazu : ce.levels.isAlwaysZeroAt u.toNat = true := by
            unfold EnvLevelSoA.isAlwaysZeroAt; rw [u32_and_bit_ne0 _ lflagAlwaysZero 1 (by omega) (by decide)]; exact hz1
          have hazv : ce.levels.isAlwaysZeroAt v.toNat = true := by
            unfold EnvLevelSoA.isAlwaysZeroAt; rw [u32_and_bit_ne0 _ lflagAlwaysZero 1 (by omega) (by decide)]; exact hz2
          simp [Level.eval, env_lvlIsAlwaysZero_eval hce hu hazu φ, env_lvlIsAlwaysZero_eval hce hv hazv φ],
       fun hnz φ => by
        unfold EnvLevelSoA.isNeverZeroAt EnvLevelSoA.flagsAt at hnz
        rw [hinfNew, hdec.2, u32_and_bit_ne0 _ lflagNeverZero 2 (by omega) (by decide)] at hnz
        have hor : Nat.testBit fu.toNat 2 = true ∨ Nat.testBit fv.toNat 2 = true := by
          cases includeAZ with
          | false =>
            simp only [fl, Bool.false_eq_true, ↓reduceIte, UInt32.toNat_and, UInt32.toNat_or,
              Nat.testBit_and, Nat.testBit_or, show Nat.testBit lflagHasParam.toNat 2 = false by decide,
              show Nat.testBit lflagNeverZero.toNat 2 = true by decide, Bool.false_or, Bool.and_true] at hnz
            exact Bool.or_eq_true_iff.mp hnz
          | true =>
            simp only [fl, ↓reduceIte, UInt32.toNat_and, UInt32.toNat_or, Nat.testBit_and, Nat.testBit_or,
              show Nat.testBit lflagHasParam.toNat 2 = false by decide,
              show Nat.testBit lflagNeverZero.toNat 2 = true by decide,
              show Nat.testBit lflagAlwaysZero.toNat 2 = false by decide,
              Bool.false_or, Bool.and_true, Bool.and_false, Bool.or_false] at hnz
            exact Bool.or_eq_true_iff.mp hnz
        simp only [Level.eval]
        rcases hor with h1 | h2
        · have hnzu : ce.levels.isNeverZeroAt u.toNat = true := by
            unfold EnvLevelSoA.isNeverZeroAt; rw [u32_and_bit_ne0 _ lflagNeverZero 2 (by omega) (by decide)]; exact h1
          have := env_lvlIsNeverZero_eval hce hu hnzu φ; omega
        · have hnzv : ce.levels.isNeverZeroAt v.toNat = true := by
            unfold EnvLevelSoA.isNeverZeroAt; rw [u32_and_bit_ne0 _ lflagNeverZero 2 (by omega) (by decide)]; exact h2
          have := env_lvlIsNeverZero_eval hce hv hnzv φ; omega,
       fun hnp φ₁ φ₂ => by
        unfold EnvLevelSoA.hasParamAt EnvLevelSoA.flagsAt at hnp
        rw [hinfNew, hdec.2, u32_and_bit_ne0 _ lflagHasParam 0 (by omega) (by decide)] at hnp
        have hboth : Nat.testBit fu.toNat 0 = false ∧ Nat.testBit fv.toNat 0 = false := by
          cases includeAZ with
          | false =>
            simp only [fl, Bool.false_eq_true, ↓reduceIte, UInt32.toNat_and, UInt32.toNat_or,
              Nat.testBit_and, Nat.testBit_or, show Nat.testBit lflagHasParam.toNat 0 = true by decide,
              show Nat.testBit lflagNeverZero.toNat 0 = false by decide, Bool.or_false, Bool.and_true] at hnp
            exact Bool.or_eq_false_iff.mp hnp
          | true =>
            simp only [fl, ↓reduceIte, UInt32.toNat_and, UInt32.toNat_or, Nat.testBit_and, Nat.testBit_or,
              show Nat.testBit lflagHasParam.toNat 0 = true by decide,
              show Nat.testBit lflagNeverZero.toNat 0 = false by decide,
              show Nat.testBit lflagAlwaysZero.toNat 0 = false by decide,
              Bool.or_false, Bool.and_true, Bool.and_false] at hnp
            exact Bool.or_eq_false_iff.mp hnp
        have hnpu : ce.levels.hasParamAt u.toNat = false := by
          unfold EnvLevelSoA.hasParamAt; rw [u32_and_bit_ne0 _ lflagHasParam 0 (by omega) (by decide)]; exact hboth.1
        have hnpv : ce.levels.hasParamAt v.toNat = false := by
          unfold EnvLevelSoA.hasParamAt; rw [u32_and_bit_ne0 _ lflagHasParam 0 (by omega) (by decide)]; exact hboth.2
        simp [Level.eval, env_lvlHasParam_false_eval hce hu hnpu φ₁ φ₂, env_lvlHasParam_false_eval hce hv hnpv φ₁ φ₂]⟩
    exact ⟨hext, hce', fun _ => hdenNew⟩

theorem EnvLevelSoA.mkMaxCore_spec : ∀ (fuel : Nat) {ce : ConIxEnv} (_hce : EnvSoAInv ce)
    {u v : LevelId} {Lu Lv : Level},
    LvlDenotes (ConIxArena.ofEnv ce 64 64) u Lu →
    LvlDenotes (ConIxArena.ofEnv ce 64 64) v Lv →
    let (el', id) := EnvLevelSoA.mkMaxCore fuel ce.levels u v
    let ce' := { ce with levels := el' }
    ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false → ∃ L',
      LvlDenotes (ConIxArena.ofEnv ce' 64 64) id L' ∧
      LevelEquiv L' (.max Lu Lv) ∧
      (∀ ps, Lu.allParamsDefined ps = true → Lv.allParamsDefined ps = true → L'.allParamsDefined ps = true))
  | 0, ce, hce, u, v, Lu, Lv, hu, hv => by
    have hsp := envLvl_internMax_spec hce hu hv true
    unfold EnvLevelSoA.mkMaxCore
    simp only [↓reduceIte] at hsp
    dsimp only at hsp ⊢
    cases h : ce.levels.internRaw ltagMax u v
      (((ce.levels.flagsAt u.toNat ||| ce.levels.flagsAt v.toNat) &&& (lflagHasParam ||| lflagNeverZero)) |||
        ((ce.levels.flagsAt u.toNat &&& ce.levels.flagsAt v.toNat) &&& lflagAlwaysZero)) with
    | mk el' id =>
      simp only [h] at hsp ⊢
      exact ⟨hsp.1, hsp.2.1, fun hns => ⟨.max Lu Lv, hsp.2.2 hns, fun _ => rfl, fun ps h1 h2 => by simp [Level.allParamsDefined, h1, h2]⟩⟩
  | fuel + 1, ce, hce, u, v, Lu, Lv, hu, hv => by
    unfold EnvLevelSoA.mkMaxCore
    cases heq : (u == v) with
    | true =>
      simp only [↓reduceIte]
      have huv := (beqU32_eq_true _ _).mp heq; subst huv
      have hLL : Lu = Lv := hu.det hv; subst hLL
      exact ⟨ConIxEnvExt.refl _, hce, fun _ => ⟨Lu, hu, fun φ => by simp [Level.eval], fun _ h1 _ => h1⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hzu : ce.levels.isAlwaysZeroAt u.toNat with
      | true =>
        simp only [↓reduceIte]
        have hz := env_lvlIsAlwaysZero_eval hce hu hzu
        exact ⟨ConIxEnvExt.refl _, hce, fun _ => ⟨Lv, hv, fun φ => by simp [Level.eval, hz φ], fun _ _ h2 => h2⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hzv : ce.levels.isAlwaysZeroAt v.toNat with
        | true =>
          simp only [↓reduceIte]
          have hz := env_lvlIsAlwaysZero_eval hce hv hzv
          exact ⟨ConIxEnvExt.refl _, hce, fun _ => ⟨Lu, hu, fun φ => by simp [Level.eval, hz φ], fun _ h1 _ => h1⟩⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hss : (ce.levels.tagAt u.toNat == ltagSucc && ce.levels.tagAt v.toNat == ltagSucc) with
          | true =>
            simp only [↓reduceIte]
            obtain ⟨hsu, hsv⟩ := Bool.and_eq_true_iff.mp hss
            have htu := (beqU32_eq_true _ _).mp hsu
            have htv := (beqU32_eq_true _ _).mp hsv
            have ⟨hnsU, _⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hu.live
            have ⟨hnsV, _⟩ := (ofEnv_liveLvl_iff 64 64 v).mp hv.live
            have ⟨Lu0, hLuEq, hu0⟩ : ∃ Lu0, Lu = .succ Lu0 ∧ LvlDenotes (ConIxArena.ofEnv ce 64 64) (ce.levels.arg0At u.toNat) Lu0 := by
              cases hu with
              | @succ _ u0 _ _ _ ha0 hd0 =>
                have ha0' : ce.levels.arg0At u.toNat = u0 := by
                  unfold ConIxArena.lvlArg0 at ha0; simp only [hnsU, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero] at ha0; exact ha0
                exact ⟨_, rfl, ha0'.symm ▸ hd0⟩
              | zero _ ht | max _ ht _ _ _ _ | imax _ ht _ _ _ _ | param _ ht _ =>
                unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht
                simp only [hnsU, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero] at ht
                change ce.levels.tagAt u.toNat = _ at ht; rw [htu] at ht; exact absurd ht (by decide)
            have ⟨Lv0, hLvEq, hv0⟩ : ∃ Lv0, Lv = .succ Lv0 ∧ LvlDenotes (ConIxArena.ofEnv ce 64 64) (ce.levels.arg0At v.toNat) Lv0 := by
              cases hv with
              | @succ _ v0 _ _ _ ha0 hd0 =>
                have ha0' : ce.levels.arg0At v.toNat = v0 := by
                  unfold ConIxArena.lvlArg0 at ha0; simp only [hnsV, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero] at ha0; exact ha0
                exact ⟨_, rfl, ha0'.symm ▸ hd0⟩
              | zero _ ht | max _ ht _ _ _ _ | imax _ ht _ _ _ _ | param _ ht _ =>
                unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht
                simp only [hnsV, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero] at ht
                change ce.levels.tagAt v.toNat = _ at ht; rw [htv] at ht; exact absurd ht (by decide)
            subst hLuEq; subst hLvEq
            have hih := EnvLevelSoA.mkMaxCore_spec fuel hce hu0 hv0
            rcases hm : EnvLevelSoA.mkMaxCore fuel ce.levels (ce.levels.arg0At u.toNat) (ce.levels.arg0At v.toNat) with ⟨el1, m⟩
            simp only [hm] at hih ⊢
            obtain ⟨hext1, hce1, hmSpec⟩ := hih
            cases hms : isSentinel32 m with
            | true =>
              simp only [↓reduceIte]
              exact ⟨hext1, hce1, fun h => by rw [hms] at h; exact Bool.noConfusion h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨Lm, hdm, hEqm, hDefm⟩ := hmSpec hms
              have hsSpec := EnvLevelSoA.mkSucc_spec hce1 hdm
              rcases hs : el1.mkSucc m with ⟨el2, r⟩
              simp only [hs] at hsSpec ⊢
              obtain ⟨hext2, hce2, hrSpec⟩ := hsSpec
              refine ⟨hext1.trans hext2, hce2, fun hns => ⟨.succ Lm, hrSpec hns, fun φ => ?_, fun ps h1 h2 => ?_⟩⟩
              · have := hEqm φ; simp only [Level.eval] at this ⊢; omega
              · simp only [Level.allParamsDefined] at h1 h2 ⊢; exact hDefm ps h1 h2
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hsp := envLvl_internMax_spec hce hu hv false
            simp only [Bool.false_eq_true, ↓reduceIte] at hsp
            cases h : ce.levels.internRaw ltagMax u v
              ((ce.levels.flagsAt u.toNat ||| ce.levels.flagsAt v.toNat) &&& (lflagHasParam ||| lflagNeverZero)) with
            | mk el' id =>
              simp only [h] at hsp ⊢
              exact ⟨hsp.1, hsp.2.1, fun hns => ⟨.max Lu Lv, hsp.2.2 hns, fun _ => rfl, fun ps h1 h2 => by simp [Level.allParamsDefined, h1, h2]⟩⟩

theorem EnvLevelSoA.mkMax_spec {ce : ConIxEnv} (hce : EnvSoAInv ce)
    {u v : LevelId} {Lu Lv : Level}
    (hu : LvlDenotes (ConIxArena.ofEnv ce 64 64) u Lu)
    (hv : LvlDenotes (ConIxArena.ofEnv ce 64 64) v Lv) :
    let (el', id) := ce.levels.mkMax u v
    let ce' := { ce with levels := el' }
    ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false → ∃ L',
      LvlDenotes (ConIxArena.ofEnv ce' 64 64) id L' ∧
      LevelEquiv L' (.max Lu Lv) ∧
      (∀ ps, Lu.allParamsDefined ps = true → Lv.allParamsDefined ps = true → L'.allParamsDefined ps = true)) :=
  EnvLevelSoA.mkMaxCore_spec 64 hce hu hv

theorem EnvLevelSoA.mkIMax_spec {ce : ConIxEnv} (hce : EnvSoAInv ce)
    {u v : LevelId} {Lu Lv : Level}
    (hu : LvlDenotes (ConIxArena.ofEnv ce 64 64) u Lu)
    (hv : LvlDenotes (ConIxArena.ofEnv ce 64 64) v Lv) :
    let (el', id) := ce.levels.mkIMax u v
    let ce' := { ce with levels := el' }
    ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false → ∃ L',
      LvlDenotes (ConIxArena.ofEnv ce' 64 64) id L' ∧
      LevelEquiv L' (.imax Lu Lv) ∧
      (∀ ps, Lu.allParamsDefined ps = true → Lv.allParamsDefined ps = true → L'.allParamsDefined ps = true)) := by
  unfold EnvLevelSoA.mkIMax
  have hzero : LvlDenotes (ConIxArena.ofEnv ce 64 64) (0 : UInt32) .zero :=
    .zero ((ofEnv_liveLvl_iff 64 64 0).mpr ⟨by decide, hce.wf.1⟩)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo
          simp only [show isScratchHandle (0 : UInt32) = false by decide, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
          exact hce.wf.2.2.2.1)
  cases hzv : ce.levels.isAlwaysZeroAt v.toNat with
  | true =>
    simp only [↓reduceIte]
    have hz := env_lvlIsAlwaysZero_eval hce hv hzv
    exact ⟨ConIxEnvExt.refl _, hce, fun _ => ⟨.zero, hzero, fun φ => by simp [Level.eval, hz φ], fun _ _ _ => rfl⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hnzv : ce.levels.isNeverZeroAt v.toNat with
    | true =>
      simp only [↓reduceIte]
      have hnz := env_lvlIsNeverZero_eval hce hv hnzv
      have hmx := EnvLevelSoA.mkMax_spec hce hu hv
      rcases hm : ce.levels.mkMax u v with ⟨el', id⟩
      simp only [hm] at hmx ⊢
      refine ⟨hmx.1, hmx.2.1, fun hns => ?_⟩
      obtain ⟨L', hd', hEq', hDef'⟩ := hmx.2.2 hns
      exact ⟨L', hd', fun φ => by
        have h1 := hEq' φ; have h2 := hnz φ
        simp only [Level.eval] at h1 ⊢
        have hne0 : Level.eval φ Lv ≠ 0 := by omega
        simp [hne0, h1], hDef'⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hzu : ce.levels.isAlwaysZeroAt u.toNat with
      | true =>
        simp only [↓reduceIte]
        have hz := env_lvlIsAlwaysZero_eval hce hu hzu
        exact ⟨ConIxEnvExt.refl _, hce, fun _ => ⟨Lv, hv, fun φ => by
          simp only [Level.eval, hz φ]; split <;> omega, fun _ _ h2 => h2⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hsu1 : (ce.levels.tagAt u.toNat == ltagSucc && ce.levels.isAlwaysZeroAt (ce.levels.arg0At u.toNat).toNat) with
        | true =>
          simp only [↓reduceIte]
          obtain ⟨hsu, hz0⟩ := Bool.and_eq_true_iff.mp hsu1
          have htu := (beqU32_eq_true _ _).mp hsu
          have ⟨hnsU, _⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hu.live
          have ⟨Lu0, hLuEq, hu0⟩ : ∃ Lu0, Lu = .succ Lu0 ∧ LvlDenotes (ConIxArena.ofEnv ce 64 64) (ce.levels.arg0At u.toNat) Lu0 := by
            cases hu with
            | @succ _ u0 _ _ _ ha0 hd0 =>
              have ha0' : ce.levels.arg0At u.toNat = u0 := by
                unfold ConIxArena.lvlArg0 at ha0; simp only [hnsU, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero] at ha0; exact ha0
              exact ⟨_, rfl, ha0'.symm ▸ hd0⟩
            | zero _ ht | max _ ht _ _ _ _ | imax _ ht _ _ _ _ | param _ ht _ =>
              unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht
              simp only [hnsU, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero] at ht
              change ce.levels.tagAt u.toNat = _ at ht; rw [htu] at ht; exact absurd ht (by decide)
          subst hLuEq
          have hz := env_lvlIsAlwaysZero_eval hce hu0 hz0
          exact ⟨ConIxEnvExt.refl _, hce, fun _ => ⟨Lv, hv, fun φ => by
            simp only [Level.eval, hz φ]; split <;> omega, fun _ _ h2 => h2⟩⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases huv : (u == v) with
          | true =>
            simp only [↓reduceIte]
            have huvEq := (beqU32_eq_true _ _).mp huv; subst huvEq
            have hLL := hu.det hv; subst hLL
            exact ⟨ConIxEnvExt.refl _, hce, fun _ => ⟨Lu, hu, fun φ => by
              simp only [Level.eval]; split <;> omega, fun _ h1 _ => h1⟩⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            let fl := (ce.levels.flagsAt u.toNat ||| ce.levels.flagsAt v.toNat) &&& lflagHasParam
            have hflLt : fl.toNat < 16 := u32_lt_16_of_mask fun k hk => by
              have hp1 : 16 ≤ 2 ^ k := Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hk)
              have hp2 : lflagHasParam.toNat < 16 := by decide
              have h1 : Nat.testBit lflagHasParam.toNat k = false := Nat.testBit_lt_two_pow (by omega)
              simp [fl, UInt32.toNat_and, Nat.testBit_and, h1]
            have hraw := EnvLevelSoA.internRaw_spec ce.levels ltagIMax u v fl hce.wf.2.1 hce.wf.2.2.1 hce.lvlsMax
            rcases h : ce.levels.internRaw ltagIMax u v fl with ⟨el', id⟩
            simp only [h] at hraw ⊢
            rcases hraw with ⟨rfl, rfl⟩ | ⟨rfl, hlt, hns, htag, ha0, ha1⟩ |
              ⟨hsz, hmax, ha0sz, ha1sz, rfl, hns, hagree, hinfNew, ha0New, ha1New⟩
            · exact ⟨ConIxEnvExt.refl _, hce, fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
            · refine ⟨ConIxEnvExt.refl _, hce, fun _ => ⟨.imax Lu Lv, ?_, fun _ => rfl, fun ps h1 h2 => by simp [Level.allParamsDefined, h1, h2]⟩⟩
              have htag' : ce.levels.tagAt id.toNat = ltagIMax := htag.trans (by decide)
              exact .imax ((ofEnv_liveLvl_iff 64 64 id).mpr ⟨hns, hlt⟩)
                (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hns, env_ofEnv]; exact htag')
                (by unfold ConIxArena.lvlArg0; simp [hns, env_ofEnv]; exact ha0)
                (by unfold ConIxArena.lvlArg1; simp [hns, env_ofEnv]; exact ha1) hu hv
            · let ce' : ConIxEnv := { ce with levels := el' }
              have htagEq : (ltagIMax &&& (0x0F : UInt32)) = ltagIMax := by decide
              have hflEq : (fl &&& (0x0F : UInt32)) = fl := u32_eq_of_toNat_eq (by
                rw [UInt32.toNat_and, show (0x0F : UInt32).toNat = 2 ^ 4 - 1 by decide,
                    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hflLt])
              rw [htagEq, hflEq] at hinfNew
              have hdec := packLvlInfo_decode ltagIMax fl (by decide) hflLt
              have hext0 : ConIxEnvExt ce ce' :=
                { ConIxEnvExt.refl ce with lvlsLe := by dsimp [ce']; omega, lvlsAgree := hagree }
              have hu' := lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
                (by simpa [env_ofEnv] using hext0) rfl hu
              have hv' := lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
                (by simpa [env_ofEnv] using hext0) rfl hv
              have hidNat : (UInt32.ofNat ce.levels.info.size).toNat = ce.levels.info.size :=
                u32_ofNat_toNat (by have := hce.lvlsMax; omega)
              have hdenNew : LvlDenotes (ConIxArena.ofEnv ce' 64 64) (UInt32.ofNat ce.levels.info.size) (.imax Lu Lv) :=
                .imax ((ofEnv_liveLvl_iff 64 64 _).mpr ⟨hns, by rw [hidNat]; dsimp [ce']; omega⟩)
                  (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hns, env_ofEnv, ce', hidNat, hinfNew]; exact hdec.1)
                  (by unfold ConIxArena.lvlArg0; simp [hns, env_ofEnv, ce', hidNat, ha0New])
                  (by unfold ConIxArena.lvlArg1; simp [hns, env_ofEnv, ce', hidNat, ha1New]) hu' hv'
              have ⟨hext, hce'⟩ := envLvl_extend_one hce hsz hmax ha0sz ha1sz hagree hdenNew
                ⟨fun ht => by unfold EnvLevelSoA.tagAt at ht; rw [hinfNew, hdec.1] at ht; exact absurd ht (by decide),
                 fun _ => by rw [ha0New, ha1New]; exact ⟨hu'.live, hv'.live⟩⟩
                ⟨fun haz => by
                  exfalso; unfold EnvLevelSoA.isAlwaysZeroAt EnvLevelSoA.flagsAt at haz
                  rw [hinfNew, hdec.2, u32_and_bit_ne0 _ lflagAlwaysZero 1 (by omega) (by decide)] at haz
                  simp only [fl, UInt32.toNat_and, Nat.testBit_and,
                    show Nat.testBit lflagHasParam.toNat 1 = false by decide, Bool.and_false] at haz
                  exact Bool.noConfusion haz,
                 fun hnz => by
                  exfalso; unfold EnvLevelSoA.isNeverZeroAt EnvLevelSoA.flagsAt at hnz
                  rw [hinfNew, hdec.2, u32_and_bit_ne0 _ lflagNeverZero 2 (by omega) (by decide)] at hnz
                  simp only [fl, UInt32.toNat_and, Nat.testBit_and,
                    show Nat.testBit lflagHasParam.toNat 2 = false by decide, Bool.and_false] at hnz
                  exact Bool.noConfusion hnz,
                 fun hnp φ₁ φ₂ => by
                  unfold EnvLevelSoA.hasParamAt EnvLevelSoA.flagsAt at hnp
                  rw [hinfNew, hdec.2, u32_and_bit_ne0 _ lflagHasParam 0 (by omega) (by decide)] at hnp
                  simp only [fl, UInt32.toNat_and, UInt32.toNat_or, Nat.testBit_and, Nat.testBit_or,
                    show Nat.testBit lflagHasParam.toNat 0 = true by decide, Bool.and_true] at hnp
                  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hnp
                  have hnpu : ce.levels.hasParamAt u.toNat = false := by
                    unfold EnvLevelSoA.hasParamAt; rw [u32_and_bit_ne0 _ lflagHasParam 0 (by omega) (by decide)]; exact h1
                  have hnpv : ce.levels.hasParamAt v.toNat = false := by
                    unfold EnvLevelSoA.hasParamAt; rw [u32_and_bit_ne0 _ lflagHasParam 0 (by omega) (by decide)]; exact h2
                  simp [Level.eval, env_lvlHasParam_false_eval hce hu hnpu φ₁ φ₂,
                        env_lvlHasParam_false_eval hce hv hnpv φ₁ φ₂]⟩
              exact ⟨hext, hce', fun _ => ⟨.imax Lu Lv, hdenNew, fun _ => rfl, fun ps h1 h2 => by simp [Level.allParamsDefined, h1, h2]⟩⟩

/-! ## Section 3: `RecRuleSoA.pushRule` & `ProjTableSoA.pushTable` Specs -/

theorem RecRuleSoA.pushRule_spec (r : RecRuleSoA) (ctorCid ctorParams nfields rhs flags : UInt32)
    (hsz1 : r.ctorParams.size = r.ctorCid.size) (hsz2 : r.nfields.size = r.ctorCid.size)
    (hsz3 : r.rhs.size = r.ctorCid.size) (hsz4 : r.flags.size = r.ctorCid.size) :
    let (r', idx) := r.pushRule ctorCid ctorParams nfields rhs flags
    idx = UInt32.ofNat r.ctorCid.size ∧
    r'.ctorCid.size = r.ctorCid.size + 1 ∧
    r'.ctorParams.size = r'.ctorCid.size ∧ r'.nfields.size = r'.ctorCid.size ∧
    r'.rhs.size = r'.ctorCid.size ∧ r'.flags.size = r'.ctorCid.size ∧
    (∀ i, i < r.ctorCid.size →
      r'.ctorCid.getD i 0 = r.ctorCid.getD i 0 ∧
      r'.ctorParams.getD i 0 = r.ctorParams.getD i 0 ∧
      r'.nfields.getD i 0 = r.nfields.getD i 0 ∧
      r'.rhs.getD i nullHandle = r.rhs.getD i nullHandle ∧
      r'.flags.getD i 0 = r.flags.getD i 0) ∧
    r'.ctorCid.getD r.ctorCid.size 0 = ctorCid ∧
    r'.ctorParams.getD r.ctorCid.size 0 = ctorParams ∧
    r'.nfields.getD r.ctorCid.size 0 = nfields ∧
    r'.rhs.getD r.ctorCid.size nullHandle = rhs ∧
    r'.flags.getD r.ctorCid.size 0 = flags := by
  rcases r with ⟨cc, cp, nf, rh, fl⟩
  unfold RecRuleSoA.pushRule; dsimp only at hsz1 hsz2 hsz3 hsz4 ⊢
  simp only [u32_or_zero]
  have hPushOld : ∀ (arr : Array UInt32) (v d : UInt32) (i : Nat), i < arr.size →
      (arr.push v).getD i d = arr.getD i d := fun arr v d i hi => by
    rw [array_getD_eq_getElem! _ i _ (by simp; omega), getElem!_pos (arr.push v) i (by simp; omega),
        Array.getElem_push_lt hi, ← getElem!_pos arr i hi, ← array_getD_eq_getElem! arr i _ hi]
  have hPushEnd : ∀ (arr : Array UInt32) (v d : UInt32) (k : Nat), arr.size = k →
      (arr.push v).getD k d = v := fun arr v d k hk => by
    subst k
    rw [array_getD_eq_getElem! _ arr.size _ (by simp), getElem!_pos (arr.push v) arr.size (by simp),
        Array.getElem_push_eq]
  exact ⟨trivial, by simp, by simp [hsz1], by simp [hsz2], by simp [hsz3], by simp [hsz4],
         fun i hi => ⟨hPushOld cc _ _ i hi, hPushOld cp _ _ i (by omega), hPushOld nf _ _ i (by omega),
                      hPushOld rh _ _ i (by omega), hPushOld fl _ _ i (by omega)⟩,
         hPushEnd cc _ _ _ rfl, hPushEnd cp _ _ _ hsz1, hPushEnd nf _ _ _ hsz2,
         hPushEnd rh _ _ _ hsz3, hPushEnd fl _ _ _ hsz4⟩

theorem appendU32Loop_spec (src : Array UInt32) : ∀ (rem i : Nat) (acc : Array UInt32),
    i + rem = src.size →
    let out := ProjTableSoA.appendU32Loop src rem i acc
    out.size = acc.size + rem ∧
    (∀ k, k < acc.size → out.getD k 0 = acc.getD k 0) ∧
    (∀ k, k < rem → out.getD (acc.size + k) 0 = src.getD (i + k) 0)
  | 0, _, acc, _ => by
    unfold ProjTableSoA.appendU32Loop; exact ⟨rfl, fun _ _ => rfl, fun _ hk => by omega⟩
  | rem + 1, i, acc, h => by
    unfold ProjTableSoA.appendU32Loop
    have hnb : Nat.ble src.size i = false := by
      cases hb : Nat.ble src.size i with
      | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega
    simp only [hnb, Bool.false_eq_true, ↓reduceIte, u32_or_zero]
    have hih := appendU32Loop_spec src rem (i + 1) (acc.push (src.getD i 0)) (by omega)
    dsimp only at hih
    refine ⟨by rw [hih.1, Array.size_push]; omega, fun k hk => ?_, fun k hk => ?_⟩
    · rw [hih.2.1 k (by simp; omega),
          array_getD_eq_getElem! _ k _ (by simp; omega), getElem!_pos _ k (by simp; omega),
          Array.getElem_push_lt hk, ← getElem!_pos acc k hk, ← array_getD_eq_getElem! acc k _ hk]
    · cases k with
      | zero =>
        simp only [Nat.add_zero]
        rw [hih.2.1 acc.size (by simp),
            array_getD_eq_getElem! _ acc.size _ (by simp), getElem!_pos _ acc.size (by simp),
            Array.getElem_push_eq]
      | succ k' =>
        have h1 : acc.size + (k' + 1) = (acc.push (src.getD i 0)).size + k' := by simp; omega
        have h2 : i + (k' + 1) = (i + 1) + k' := by omega
        rw [h1, h2]; exact hih.2.2 k' (by omega)

end Ix.ConIx.Verify
