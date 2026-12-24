module

public import IxCK.Kernel.Semantics.Inductives.DeclUniformRecJ
public import IxCK.Kernel.Semantics.Inductives.DeclUniformPosJ

@[expose] public section

/-!
# The complete uniform block run record (`DeclUniformRunJ`)

The rules-tier acceptance record of one inductive block accepted by the uniform
checked installer `checkBlock` (`IxCK/Kernel/Inductives/BlockTail.lean`), over
ANY judgement package `(J, W)`: the stage records of `DeclUniformJ` (formers,
constructors, positivity, index sorts, tables) and the recursor stage of
`DeclUniformRecJ` (classes, generated recursors, stream recursors), bundled as
`DeclUniformWitness` + `DeclUniformProof`.

Provides `DeclUniformRunJ`, its covariant transport `DeclUniformRunJ.mapJW`,
monotone environment extension `DeclUniformRunJ.envExt`, and
`EtaFamiliesClosed` preservation `DeclUniformRunJ.etaClosed`.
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

/-! ## Complete uniform block run record (`DeclUniformWitness` + `DeclUniformProof`) -/

/-- Data witness carried by an accepted uniform inductive block run. -/
structure DeclUniformWitness (md : Mode) where
  p₀ : BlockParts md
  env₁ : Env md
  cvTas : List (ConstantVal md)
  sorts : List Level
  p₁ : BlockShape md
  ctorsAs : List (List (ConstantVal md × Nat))
  sortsss : List (List (List Level))
  singleCtorSub : Bool
  params : List (Expr md)
  holes : List (Expr md)
  posCtx : PosCtxJ md
  isortss : List (List Level)
  out : List (ConstantVal md × TargetMajor md × List (Expr md))
  /-- Per-member, per-constructor field kinds read by positivity. -/
  kinds : List (List (List NestFieldKind))
  /-- The class read, the class majors and Lean's auxiliary list `A_L`. -/
  rd : ClassRead md
  Ms : List (TargetMajor md)
  auxList : List (AuxClassEntry md)
  /-- The walked constructor normal-form table (`nestSeeds`' `ctorNfs`). -/
  tbl : List (NestCtorNf md)
  /-- The generated recursor family, its checked headers and the stream headers. -/
  g : ClassGen md
  cvGs : List (ConstantVal md)
  cvRis : List (ConstantVal md)

/-- Proof obligations of an accepted uniform inductive block run over `(J, W)`. -/
structure DeclUniformProof (J : Judgements md) (W : Env md → Nat → Expr md → Expr md → Prop)
    (env : Env md) (block : List (ConstantInfo md)) (nP : Nat) (env₂ : Env md)
    (w : DeclUniformWitness md) : Prop where
  parts_ok : blockParts? nP block = some w.p₀
  ctors_nodup : (w.p₀.allCtors.map (·.1.name)).Nodup
  members_nodup : w.p₀.memberNames.Nodup
  no_bool_true : boolTrueName ∉ w.p₀.memberNames
  no_bool_false : boolFalseName ∉ w.p₀.memberNames
  inds_ok : BlockIndsRunJ J env w.p₀ (blockRawRec w.p₀) w.env₁ w.cvTas w.sorts w.p₁
  ctors_ok : BlockCtorsRunJ J env w.env₁ w.p₁ w.cvTas w.ctorsAs w.sortsss w.singleCtorSub
  params_ok : ∃ cvTa0 rest, w.cvTas[0]? = some cvTa0 ∧
    openPisAtFvars w.p₁.nP cvTa0.type 0 = some (w.params, rest)
  holes_ok : Ix.Kernel.nestHoles (w.p₁.nestCtx w.params w.env₁.find?) = some w.holes
  nest_raw_ok : ∀ ms ∈ w.p₁.members, ∀ c ∈ ms.ctors,
    Ix.Kernel.nestUniformOk (w.p₁.nestCtx w.params w.env₁.find?) c.1 = true
  nest_ann_ok : ∀ csA ∈ w.ctorsAs, ∀ cA ∈ csA,
    Ix.Kernel.nestUniformOk (w.p₁.nestCtx w.params w.env₁.find?) cA.1 = true
  posCtx_eq : w.posCtx = ⟨w.p₁.memberNames, w.p₁.nP, w.p₁.nIdxs, w.p₁.resSort⟩
  ctors_pos : ∀ (mi : Nat) (csA : List (ConstantVal md × Nat)),
    w.ctorsAs[mi]? = some csA →
    ∀ (ci : Nat) (cA : ConstantVal md × Nat), csA[ci]? = some cA →
    ∃ openedCur tyC sC ords domNfs idx hty resArgs,
      Ix.Kernel.nestCrest w.p₁.memberNames (w.p₁.lps.map .param) w.params w.holes
        (cA.1.type.instantiateLevelParams cA.1.levelParams (w.p₁.lps.map .param)) = some openedCur ∧
      J.infer w.env₁ w.posCtx.hi openedCur tyC ∧
      J.sort w.env₁ w.posCtx.hi tyC sC ∧
      PosTeleRunJ J W w.env₁ w.posCtx
        (rootHoleImgs w.p₁.memberNames w.p₁.lps w.params) (· ∈ w.tbl)
        (w.posCtx.names.map (·, w.posCtx.nP))
        (rootHoleImgs w.p₁.memberNames w.p₁.lps w.params) w.posCtx.hi
        cA.2 0 openedCur ords domNfs idx hty resArgs ∧
      (∀ d ∈ domNfs, d.memberFree w.p₁.memberNames = true) ∧
      (∀ r ∈ resArgs, r.memberFree w.p₁.memberNames = true) ∧
      (∃ (absBms : List BinderMeta) (xqAbs : List (Expr md) × Expr md) (absSorts : List Level),
        absBms.length = cA.2 ∧
        openPisAtFvars cA.2
          (Ix.Kernel.closeTelescope (domNfs.zip absBms) w.posCtx.hi
            (Expr.mkAppN (.fvar idx hty) resArgs))
          w.posCtx.hi = some xqAbs ∧
        BlockFieldSortsJ J w.env₁ w.p₁.isProp w.p₁.resSort w.posCtx.hi xqAbs.1 [] cA.2 absSorts false)
  idxSorts_ok : BlockIdxSortsRunJ J w.env₁ w.p₁ w.cvTas w.isortss
  recs_ok : UniformRecsRunJ J w.env₁ w.p₁ (blockNestedBit w.p₁ w.kinds) w.singleCtorSub w.params
    w.ctorsAs w.tbl w.cvTas block w.rd w.Ms w.auxList w.g w.cvGs w.cvRis w.out
  /-- Every walked normal form of the table read by the recursor stage is a walked
  constructor (root or container frame). -/
  tbl_ok : ∀ e ∈ w.tbl,
    TblEntryOk J W w.env₁ (w.p₁.nestCtx w.params w.env₁.find?) w.holes w.ctorsAs (· ∈ w.tbl) e
  /-- Every outside class seed walked by `nestSeeds` carries its full-group root
  container-frame derivation (`ContKeyPayload`) with table membership in `w.tbl`. -/
  keys_ok : ∀ M ∈ w.Ms, M.member = none →
    let key := (Ix.Kernel.nestSeedOf (w.p₁.nestCtx w.params w.env₁.find?) w.holes M.ind M.lvls
      M.ds M.nPc).1
    (∀ d ∈ key.ds, d.bvarB = 0 ∧ d.fvarB ≤ w.posCtx.hi ∧ d.memberFree w.p₁.memberNames = true) ∧
    ContKeyPayload J W w.env₁ w.posCtx
      (rootHoleImgs w.p₁.memberNames w.p₁.lps w.params) (· ∈ w.tbl) key
  tables_ok : BlockTablesRunJ w.p₁
    (w.p₁.members.zip (w.ctorsAs.zip w.sortsss))
    (consBlockRecsT (consBlockCtors w.p₁.nP w.ctorsAs w.env₁).find?
      (·.constsResolve (consBlockCtors w.p₁.nP w.ctorsAs w.env₁)) w.p₁ 0 w.out
      (consBlockCtors w.p₁.nP w.ctorsAs w.env₁))
    env₂

/-- **Complete rules-tier acceptance record** for a uniform checked inductive block
over `(J, W)`. -/
def DeclUniformRunJ (J : Judgements md) (W : Env md → Nat → Expr md → Expr md → Prop)
    (env : Env md) (block : List (ConstantInfo md)) (nP : Nat) (env₂ : Env md) : Prop :=
  ∃ w : DeclUniformWitness md, DeclUniformProof J W env block nP env₂ w

theorem DeclUniformProof.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop}
    (hH : JudgeWHom J₁ W₁ J₂ W₂)
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat} {w : DeclUniformWitness md}
    (h : DeclUniformProof J₁ W₁ env block nP env₂ w) :
    DeclUniformProof J₂ W₂ env block nP env₂ w where
  parts_ok := h.parts_ok
  ctors_nodup := h.ctors_nodup
  members_nodup := h.members_nodup
  no_bool_true := h.no_bool_true
  no_bool_false := h.no_bool_false
  inds_ok := h.inds_ok.mapJW hH
  ctors_ok := h.ctors_ok.mapJW hH
  params_ok := h.params_ok
  holes_ok := h.holes_ok
  nest_raw_ok := h.nest_raw_ok
  nest_ann_ok := h.nest_ann_ok
  posCtx_eq := h.posCtx_eq
  ctors_pos := fun mi csA hcs ci cA hc =>
    let ⟨oc, tyC, sC, ords, dns, idx, hty, ras, hcr, hinf, hsr, hpt, hdm, hrm,
      absBms, xqAbs, absSorts, hbl, hop, hbfs⟩ :=
      h.ctors_pos mi csA hcs ci cA hc
    ⟨oc, tyC, sC, ords, dns, idx, hty, ras, hcr, hH.infer hinf, hH.sort hsr,
      hpt.mapJW hH, hdm, hrm, absBms, xqAbs, absSorts, hbl, hop, hbfs.mapJW hH⟩
  idxSorts_ok := h.idxSorts_ok.mapJW hH
  recs_ok := h.recs_ok.mapJW hH
  tbl_ok := fun e he => (h.tbl_ok e he).mapJW hH
  keys_ok := fun M hM hnone =>
    let ⟨hds, hcp⟩ := h.keys_ok M hM hnone
    ⟨hds, hcp.mapJW hH⟩
  tables_ok := h.tables_ok

/-- Covariant transport of `DeclUniformRunJ` along any `(J₁, W₁) → (J₂, W₂)`. -/
theorem DeclUniformRunJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop}
    (hH : JudgeWHom J₁ W₁ J₂ W₂)
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (h : DeclUniformRunJ J₁ W₁ env block nP env₂) :
    DeclUniformRunJ J₂ W₂ env block nP env₂ :=
  let ⟨w, hw⟩ := h
  ⟨w, hw.mapJW hH⟩

/-! ## Environment extension (`EnvExt`) and `EtaFamiliesClosed` preservation -/

private theorem ne_projTableName_of_not_shape {n : Key md} (h : n.isProjFnShape = false)
    (T : Key md) : n ≠ projTableName T := by
  intro heq
  rw [heq, projTableName_isProjFnShape] at h
  exact nomatch h

private theorem consBlockInds_envExt (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat) (env : Env md),
      (∀ cv ∈ cvTas, env.find? cv.name = none) →
      (cvTas.map (·.name)).Nodup →
      (∀ cv ∈ cvTas, cv.name.isProjFnShape = false) →
      EnvExt env (consBlockInds p₁ isRec cvTas i env)
  | [], _, _, _, _, _ => EnvExt.refl _
  | cvTa :: rest, i, env, hfr, hnd, hsh => by
    simp only [consBlockInds]
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hstep : EnvExt env ⟨.indInfo cvTa (blockCapsAt p₁ i isRec) :: env.consts⟩ :=
      EnvExt.cons (hfr cvTa List.mem_cons_self)
        (fun _ => ne_projTableName_of_not_shape (hsh cvTa List.mem_cons_self) _)
    refine EnvExt.trans hstep (consBlockInds_envExt p₁ isRec rest (i + 1) _ ?_ hnd.2 ?_)
    · intro cv hcv
      rw [Ix.Kernel.Env.find?_cons]
      split
      · next heq =>
        simp only [ConstantInfo.name] at heq
        exact absurd (heq ▸ List.mem_map_of_mem hcv) hnd.1
      · exact hfr cv (List.mem_cons_of_mem _ hcv)
    · intro cv hcv; exact hsh cv (List.mem_cons_of_mem _ hcv)

private theorem consSumCtors_envExt (nP : Nat) :
    ∀ (cs : List (ConstantVal md × Nat)) (env : Env md),
      (∀ c ∈ cs, env.find? c.1.name = none) →
      (cs.map (·.1.name)).Nodup →
      (∀ c ∈ cs, c.1.name.isProjFnShape = false) →
      EnvExt env (Ix.Kernel.consSumCtors nP cs env)
  | [], _, _, _, _ => EnvExt.refl _
  | c :: rest, env, hfr, hnd, hsh => by
    simp only [Ix.Kernel.consSumCtors]
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hstep : EnvExt env ⟨.ctorInfo c.1 nP c.2 :: env.consts⟩ :=
      EnvExt.cons (hfr c List.mem_cons_self)
        (fun _ => ne_projTableName_of_not_shape (hsh c List.mem_cons_self) _)
    refine EnvExt.trans hstep (consSumCtors_envExt nP rest _ ?_ hnd.2 ?_)
    · intro c' hc'
      rw [Ix.Kernel.Env.find?_cons]
      split
      · next heq =>
        simp only [ConstantInfo.name] at heq
        exact absurd (heq ▸ List.mem_map_of_mem hc') hnd.1
      · exact hfr c' (List.mem_cons_of_mem _ hc')
    · intro c' hc'; exact hsh c' (List.mem_cons_of_mem _ hc')

private theorem consSumCtors_find?_none_of (nP : Nat) {k : Key md} :
    ∀ {cs : List (ConstantVal md × Nat)} {env : Env md},
      env.find? k = none → k ∉ cs.map (·.1.name) →
      (Ix.Kernel.consSumCtors nP cs env).find? k = none
  | [], _, hfr, _ => hfr
  | c :: rest, env, hfr, hnm => by
    simp only [Ix.Kernel.consSumCtors]
    simp only [List.map_cons, List.mem_cons, not_or] at hnm
    refine consSumCtors_find?_none_of nP ?_ hnm.2
    rw [Ix.Kernel.Env.find?_cons, if_neg (fun heq => hnm.1 heq.symm)]
    exact hfr

private theorem consBlockCtors_envExt (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))) (env : Env md),
      (∀ cs ∈ css, ∀ c ∈ cs, env.find? c.1.name = none) →
      ((css.flatten).map (·.1.name)).Nodup →
      (∀ cs ∈ css, ∀ c ∈ cs, c.1.name.isProjFnShape = false) →
      EnvExt env (consBlockCtors nP css env)
  | [], _, _, _, _ => EnvExt.refl _
  | cs :: rest, env, hfr, hnd, hsh => by
    simp only [consBlockCtors]
    simp only [List.flatten_cons, List.map_append, List.nodup_append] at hnd
    have hstep := consSumCtors_envExt nP cs env
      (fun c hc => hfr cs List.mem_cons_self c hc) hnd.1
      (fun c hc => hsh cs List.mem_cons_self c hc)
    refine EnvExt.trans hstep (consBlockCtors_envExt nP rest _ ?_ hnd.2.1 ?_)
    · intro cs' hcs' c' hc'
      refine consSumCtors_find?_none_of nP (hfr cs' (List.mem_cons_of_mem _ hcs') c' hc') ?_
      intro hmem
      have hmem2 : c'.1.name ∈ rest.flatten.map (·.1.name) :=
        List.mem_map.mpr ⟨c', List.mem_flatten.mpr ⟨cs', hcs', hc'⟩, rfl⟩
      exact hnd.2.2 _ hmem _ hmem2 rfl
    · intro cs' hcs' c' hc'; exact hsh cs' (List.mem_cons_of_mem _ hcs') c' hc'

private theorem consBlockRecsT_envExt (find? : Key md → Option (ConstantInfo md))
    (resolves : Expr md → Bool) (p : BlockShape md) :
    ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))) (env : Env md),
      (∀ e ∈ out, env.find? e.1.name = none) →
      (out.map (·.1.name)).Nodup →
      (∀ e ∈ out, e.1.name.isProjFnShape = false) →
      EnvExt env (consBlockRecsT find? resolves p m out env)
  | _, [], _, _, _, _ => EnvExt.refl _
  | m, (cv, M, rhss) :: rest, env, hfr, hnd, hsh => by
    simp only [consBlockRecsT]
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hstep : EnvExt env
        ⟨.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
          (tgtStoredRules find? resolves cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss) :: env.consts⟩ :=
      EnvExt.cons (hfr (cv, M, rhss) List.mem_cons_self)
        (fun _ => ne_projTableName_of_not_shape (hsh (cv, M, rhss) List.mem_cons_self) _)
    refine EnvExt.trans hstep (consBlockRecsT_envExt find? resolves p (m + 1) rest _ ?_ hnd.2 ?_)
    · intro e he
      rw [Ix.Kernel.Env.find?_cons]
      split
      · next heq =>
        simp only [ConstantInfo.name] at heq
        exact absurd (heq ▸ List.mem_map_of_mem he) hnd.1
      · exact hfr e (List.mem_cons_of_mem _ he)
    · intro e he; exact hsh e (List.mem_cons_of_mem _ he)

private theorem projTableName_inj {a b : Key md} (h : projTableName a = projTableName b) :
    a = b := by
  unfold projTableName at h
  cases h
  rfl

private theorem envExt_cons_over {env X : Env md} {c : ConstantInfo md} (hX : EnvExt env X)
    (hfresh : X.find? c.name = none)
    (hnt : ∀ {T : Key md} {cv : ConstantVal md} {caps : IndCaps md},
      env.find? T = some (.indInfo cv caps) → c.name ≠ projTableName T) :
    EnvExt env ⟨c :: X.consts⟩ where
  find := fun {k} {c'} h => by
    have h' := hX.find h
    have hne : c.name ≠ k := fun e => by rw [e, h'] at hfresh; exact nomatch hfresh
    rw [Ix.Kernel.Env.find?_cons, if_neg hne]
    exact h'
  tables := fun hT => by
    rw [Ix.Kernel.Env.find?_cons, if_neg (hnt hT)]
    exact hX.tables hT

private theorem blockTablesRunJ_envExt {p : BlockShape md} {env0 : Env md}
    {rows : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
    {env env' : Env md}
    (h : BlockTablesRunJ p rows env env')
    (hfreshRows : ∀ r ∈ rows, env0.find? r.1.cvT.name = none) :
    EnvExt env0 env → EnvExt env0 env' := by
  induction h with
  | nil => exact id
  | @cons_table ms cA sorts rest envCur envEnd bodies _ _ _ _ _ hfrT _ ih =>
    intro hext
    have hfreshMs : env0.find? ms.cvT.name = none := hfreshRows _ List.mem_cons_self
    have hstep : EnvExt env0
        ⟨.projInfo ⟨ms.cvT.name, p.lps, p.nP, cA.1.name, cA.2, p.resSort, bodies,
          structProjGuards cA.1.type p.nP cA.2 sorts, 1⟩ :: envCur.consts⟩ :=
      envExt_cons_over hext hfrT (fun {T} {cvT} {caps} hT hEq => by
        have hmt : ms.cvT.name = T := projTableName_inj hEq
        rw [hmt, hT] at hfreshMs
        exact nomatch hfreshMs)
    exact ih (fun r hr => hfreshRows r (List.mem_cons_of_mem _ hr)) hstep
  | cons_skip _ _ ih =>
    intro hext
    exact ih (fun r hr => hfreshRows r (List.mem_cons_of_mem _ hr)) hext

private theorem blockTablesRunJ_find?_of_not_proj {p : BlockShape md} {k : Key md}
    (hnp : k.isProjFnShape = false)
    {rows : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
    {env env' : Env md} (h : BlockTablesRunJ p rows env env') :
    env'.find? k = env.find? k := by
  induction h with
  | nil => rfl
  | @cons_table ms cA sorts rest envCur envEnd bodies _ _ _ _ _ _ _ ih =>
    rw [ih]
    exact EnvExt.find?_cons_ne (fun heq => ne_projTableName_of_not_shape hnp ms.cvT.name heq.symm)
  | cons_skip _ _ ih => exact ih

private theorem consBlockRecsT_find?_of_fresh (find? : Key md → Option (ConstantInfo md))
    (resolves : Expr md → Bool) (p : BlockShape md) {k : Key md} :
    ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))) (env : Env md),
      (∀ e ∈ out, e.1.name ≠ k) →
      (consBlockRecsT find? resolves p m out env).find? k = env.find? k
  | _, [], _, _ => rfl
  | m, (cv, M, rhss) :: rest, env, hne => by
    simp only [consBlockRecsT]
    rw [consBlockRecsT_find?_of_fresh find? resolves p (m + 1) rest _ (fun e he => hne e (List.mem_cons_of_mem _ he))]
    exact EnvExt.find?_cons_ne (hne (cv, M, rhss) List.mem_cons_self)

private theorem consSumCtors_find?_of_not_mem' (nP : Nat) {k : Key md} :
    ∀ {cs : List (ConstantVal md × Nat)} {env : Env md},
      k ∉ cs.map (·.1.name) → (Ix.Kernel.consSumCtors nP cs env).find? k = env.find? k
  | [], _, _ => rfl
  | c :: rest, env, hnm => by
    simp only [Ix.Kernel.consSumCtors]
    simp only [List.map_cons, List.mem_cons, not_or] at hnm
    rw [consSumCtors_find?_of_not_mem' nP hnm.2]
    exact EnvExt.find?_cons_ne (fun heq => hnm.1 heq.symm)

private theorem consSumCtors_find?_mem (nP : Nat) :
    ∀ (cs : List (ConstantVal md × Nat)) (env : Env md),
      (cs.map (·.1.name)).Nodup →
      ∀ c ∈ cs, (Ix.Kernel.consSumCtors nP cs env).find? c.1.name = some (.ctorInfo c.1 nP c.2)
  | [], _, _, _, hc => nomatch hc
  | c₀ :: rest, env, hnd, c, hc => by
    simp only [Ix.Kernel.consSumCtors]
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hc with rfl | hc'
    · rw [consSumCtors_find?_of_not_mem' nP hnd.1]
      exact Ix.Kernel.Env.find?_cons_self (.ctorInfo c.1 nP c.2) env
    · exact consSumCtors_find?_mem nP rest _ hnd.2 c hc'

private theorem consBlockCtors_find?_of_not_mem (nP : Nat) {k : Key md} :
    ∀ {css : List (List (ConstantVal md × Nat))} {env : Env md},
      k ∉ css.flatten.map (·.1.name) →
      (consBlockCtors nP css env).find? k = env.find? k
  | [], _, _ => rfl
  | cs :: rest, env, hnm => by
    simp only [consBlockCtors]
    simp only [List.flatten_cons, List.map_append, List.mem_append, not_or] at hnm
    rw [consBlockCtors_find?_of_not_mem nP hnm.2, consSumCtors_find?_of_not_mem' nP hnm.1]

private theorem consBlockCtors_find?_mem (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))) (env : Env md),
      (css.flatten.map (·.1.name)).Nodup →
      ∀ cs ∈ css, ∀ c ∈ cs,
        (consBlockCtors nP css env).find? c.1.name = some (.ctorInfo c.1 nP c.2)
  | [], _, _, _, hcs, _, _ => nomatch hcs
  | cs₀ :: rest, env, hnd, cs, hcs, c, hc => by
    simp only [consBlockCtors]
    simp only [List.flatten_cons, List.map_append, List.nodup_append] at hnd
    rcases List.mem_cons.mp hcs with rfl | hcs'
    · have hnm : c.1.name ∉ rest.flatten.map (·.1.name) := fun hmem =>
        hnd.2.2 c.1.name (List.mem_map_of_mem hc) c.1.name hmem rfl
      rw [consBlockCtors_find?_of_not_mem nP hnm]
      exact consSumCtors_find?_mem nP cs env hnd.1 c hc
    · exact consBlockCtors_find?_mem nP rest _ hnd.2.1 cs hcs' c hc

private theorem consBlockInds_find?_eq (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat) (env : Env md) (T : Key md) (ci : ConstantInfo md),
      (consBlockInds p₁ isRec cvTas i env).find? T = some ci →
      env.find? T = some ci ∨
        ∃ j cvTa, cvTas[j]? = some cvTa ∧ cvTa.name = T ∧
          ci = .indInfo cvTa (blockCapsAt p₁ (i + j) isRec)
  | [], _, _, _, _, h => Or.inl h
  | cvTa :: rest, i, env, T, ci, h => by
    simp only [consBlockInds] at h
    rcases consBlockInds_find?_eq p₁ isRec rest (i + 1) _ T ci h with hprev | ⟨j, cv', hj, hn, hci⟩
    · rw [Ix.Kernel.Env.find?_cons] at hprev
      split at hprev
      · next heq =>
        obtain rfl := Option.some.inj hprev
        exact Or.inr ⟨0, cvTa, rfl, heq, by simp⟩
      · exact Or.inl hprev
    · exact Or.inr ⟨j + 1, cv', by simpa using hj, hn, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hci⟩

private theorem ctorsAs_names_eq {J : Judgements md}
    {W : Env md → Nat → Expr md → Expr md → Prop}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat} {w : DeclUniformWitness md}
    (h : DeclUniformProof J W env block nP env₂ w) :
    (w.ctorsAs.flatten).map (·.1.name) = w.p₀.allCtors.map (·.1.name) := by
  have hp1_members : w.p₁.members = w.p₀.members := by rw [h.inds_ok.head_sort]; rfl
  have hmap_eq : w.ctorsAs.map (List.map (·.1.name)) =
      w.p₀.members.map (fun ms => ms.ctors.map (·.1.name)) := by
    apply List.ext_getElem
    · simp [h.ctors_ok.1, hp1_members]
    · intro i hi1 hi2
      have hi_c : i < w.ctorsAs.length := by simpa using hi1
      have hi_p0 : i < w.p₀.members.length := by simpa using hi2
      have hi_p1 : i < w.p₁.members.length := by rw [hp1_members]; exact hi_p0
      have hi_s : i < w.sortsss.length := by rw [h.ctors_ok.2.1]; exact hi_p1
      have hi_cv : i < w.cvTas.length := by rw [h.inds_ok.len_eq]; exact hi_p0
      obtain ⟨hl1, hl2, hall⟩ := h.ctors_ok.2.2 i w.p₁.members[i] w.cvTas[i] w.ctorsAs[i] w.sortsss[i]
        (List.getElem?_eq_getElem hi_p1) (List.getElem?_eq_getElem hi_cv)
        (List.getElem?_eq_getElem hi_c) (List.getElem?_eq_getElem hi_s)
      simp only [List.getElem_map]
      have hm_eq : w.p₁.members[i] = w.p₀.members[i] := by
        have := congrArg (fun l => l[i]?) hp1_members
        rw [List.getElem?_eq_getElem hi_p1, List.getElem?_eq_getElem hi_p0] at this
        exact Option.some.inj this
      rw [← hm_eq]
      apply List.ext_getElem
      · simp [hl1]
      · intro j hj1 hj2
        have hj_c : j < w.ctorsAs[i].length := by simpa using hj1
        have hj_m : j < w.p₁.members[i].ctors.length := by simpa using hj2
        have hj_s : j < w.sortsss[i].length := by rw [hl2]; exact hj_m
        simp only [List.getElem_map]
        obtain ⟨_, _, _, ⟨_, _, hEq⟩, _⟩ := hall j w.p₁.members[i].ctors[j] w.ctorsAs[i][j]
          w.sortsss[i][j] (List.getElem?_eq_getElem hj_m) (List.getElem?_eq_getElem hj_c)
          (List.getElem?_eq_getElem hj_s)
        rw [hEq]
  calc (w.ctorsAs.flatten).map (·.1.name)
      = (w.ctorsAs.map (List.map (·.1.name))).flatten := by rw [List.map_flatten]
    _ = (w.p₀.members.map (fun ms => ms.ctors.map (·.1.name))).flatten := by rw [hmap_eq]
    _ = (w.p₀.members.flatMap (·.ctors)).map (·.1.name) := by
        simp only [List.flatMap, List.map_flatten, List.map_map]; rfl
    _ = w.p₀.allCtors.map (·.1.name) := rfl

private theorem ctorsAs_fresh {J : Judgements md}
    {W : Env md → Nat → Expr md → Expr md → Prop}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat} {w : DeclUniformWitness md}
    (h : DeclUniformProof J W env block nP env₂ w) :
    ∀ cs ∈ w.ctorsAs, ∀ c ∈ cs,
      w.env₁.find? c.1.name = none ∧ c.1.name.isProjFnShape = false := by
  have hp1_members : w.p₁.members = w.p₀.members := by rw [h.inds_ok.head_sort]; rfl
  intro cs hcs c hc
  obtain ⟨mi, hmi, rfl⟩ := List.getElem_of_mem hcs
  obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hc
  have hmi1 : mi < w.p₁.members.length := by rw [← h.ctors_ok.1]; exact hmi
  have hmi2 : mi < w.sortsss.length := by rw [h.ctors_ok.2.1]; exact hmi1
  have hmi3 : mi < w.cvTas.length := by rw [h.inds_ok.len_eq, ← hp1_members]; exact hmi1
  obtain ⟨hl1, hl2, hall⟩ := h.ctors_ok.2.2 mi w.p₁.members[mi] w.cvTas[mi] w.ctorsAs[mi] w.sortsss[mi]
    (List.getElem?_eq_getElem hmi1) (List.getElem?_eq_getElem hmi3)
    (List.getElem?_eq_getElem hmi) (List.getElem?_eq_getElem hmi2)
  have hci1 : ci < w.p₁.members[mi].ctors.length := by rw [← hl1]; exact hci
  have hci2 : ci < w.sortsss[mi].length := by rw [hl2]; exact hci1
  obtain ⟨_, _, _, ⟨_, hcrun, hEq⟩, _⟩ := hall ci w.p₁.members[mi].ctors[ci] w.ctorsAs[mi][ci]
    w.sortsss[mi][ci] (List.getElem?_eq_getElem hci1) (List.getElem?_eq_getElem hci)
    (List.getElem?_eq_getElem hci2)
  rw [hEq]
  exact ⟨Option.isNone_iff_eq_none.mp hcrun.1, hcrun.2.2.1⟩

/-- The `m`-th generated recursor is the `m`-th stream recursor's name, fresh in
the constructor environment and not projection-shaped. -/
private theorem out_rec {J : Judgements md}
    {W : Env md → Nat → Expr md → Expr md → Prop}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat} {w : DeclUniformWitness md}
    (h : DeclUniformProof J W env block nP env₂ w) (m : Nat) (hm : m < w.out.length) :
    ∃ rc, w.p₁.recs[m]? = some rc ∧ w.out[m].1.name = rc.cvR.name ∧
      ((consBlockCtors w.p₁.nP w.ctorsAs w.env₁).find? rc.cvR.name).isNone = true ∧
      rc.cvR.name.isProjFnShape = false := by
  have hG := h.recs_ok.gen
  have hmr : m < w.p₁.recs.length := by rw [← hG.out_len]; exact hm
  have hone := h.recs_ok.classes.recs_one
  simp only [Bool.and_eq_true, beq_iff_eq] at hone
  obtain ⟨hlenM, hrecCls⟩ := hone
  have hrc : w.rd.recCls[m]? = some m := by
    rw [hrecCls, List.getElem?_range (by rw [← hlenM]; exact hmr)]
  have hcg : m < w.cvGs.length := by rw [hG.cvGs_len]; exact hmr
  have hcr : m < w.cvRis.length := by rw [hG.cvRis_len]; exact hmr
  obtain ⟨he1, _⟩ := hG.out_ok m w.cvGs[m] m w.out[m] (List.getElem?_eq_getElem hcg) hrc
    (List.getElem?_eq_getElem hm)
  obtain ⟨_, _, _, gty, _, ⟨ty, hrun, hcv⟩, _, _, _⟩ := hG.recTys_ok m w.p₁.recs[m] w.cvRis[m] m
    w.cvGs[m] (List.getElem?_eq_getElem hmr) (List.getElem?_eq_getElem hcr) hrc
    (List.getElem?_eq_getElem hcg)
  refine ⟨w.p₁.recs[m], List.getElem?_eq_getElem hmr, ?_, hrun.1, hrun.2.2.1⟩
  rw [he1, hcv]

private theorem out_fresh {J : Judgements md}
    {W : Env md → Nat → Expr md → Expr md → Prop}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat} {w : DeclUniformWitness md}
    (h : DeclUniformProof J W env block nP env₂ w) :
    ∀ e ∈ w.out,
      (consBlockCtors w.p₁.nP w.ctorsAs w.env₁).find? e.1.name = none ∧
      e.1.name.isProjFnShape = false := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem he
  obtain ⟨rc, hrc, hn, hfr, hsh⟩ := out_rec h m hm
  rw [hn]
  exact ⟨Option.isNone_iff_eq_none.mp hfr, hsh⟩

private theorem out_names_eq {J : Judgements md}
    {W : Env md → Nat → Expr md → Expr md → Prop}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat} {w : DeclUniformWitness md}
    (h : DeclUniformProof J W env block nP env₂ w) :
    w.out.map (·.1.name) = w.p₁.recs.map (·.cvR.name) := by
  apply List.ext_getElem
  · simp [h.recs_ok.gen.out_len]
  · intro m hm1 _
    have hm : m < w.out.length := by simpa using hm1
    have hmr : m < w.p₁.recs.length := by rw [← h.recs_ok.gen.out_len]; exact hm
    obtain ⟨rc, hrc, hn, _⟩ := out_rec h m hm
    rw [List.getElem?_eq_getElem hmr] at hrc
    cases hrc
    simp [hn]

/-- **Environment extension (`EnvExt`)**: every uniform block accepted by
`DeclUniformRunJ` monotonically extends `env`. -/
theorem DeclUniformRunJ.envExt {J : Judgements md} {W : Env md → Nat → Expr md → Expr md → Prop}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (hrun : DeclUniformRunJ J W env block nP env₂) : EnvExt env env₂ := by
  obtain ⟨w, h⟩ := hrun
  have hp1_members : w.p₁.members = w.p₀.members := by rw [h.inds_ok.head_sort]; rfl
  have hcvNames : w.cvTas.map (·.name) = w.p₀.memberNames := by
    apply List.ext_getElem
    · simp [h.inds_ok.len_eq, BlockShape.memberNames]
    · intro i hi1 hi2
      have hi_cv : i < w.cvTas.length := by simpa using hi1
      have hi_m : i < w.p₀.members.length := by rw [← h.inds_ok.len_eq]; exact hi_cv
      have hi_s : i < w.sorts.length := by rw [h.inds_ok.sorts_len]; exact hi_m
      obtain ⟨_, _, ⟨_, _, hEq⟩, _, _⟩ :=
        h.inds_ok.members_ok i w.p₀.members[i] w.cvTas[i] w.sorts[i]
          (List.getElem?_eq_getElem hi_m) (List.getElem?_eq_getElem hi_cv)
          (List.getElem?_eq_getElem hi_s)
      have hn : w.cvTas[i].name = w.p₀.members[i].cvT.name := by rw [hEq]
      simpa [BlockShape.memberNames] using hn
  have hcvFresh : ∀ cv ∈ w.cvTas, env.find? cv.name = none ∧ cv.name.isProjFnShape = false := by
    intro cv hcv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcv
    have hmi : i < w.p₀.members.length := by rw [← h.inds_ok.len_eq]; exact hi
    have hsi : i < w.sorts.length := by rw [h.inds_ok.sorts_len]; exact hmi
    obtain ⟨_, _, ⟨_, hcrun, hEq⟩, _, _⟩ :=
      h.inds_ok.members_ok i w.p₀.members[i] w.cvTas[i] w.sorts[i]
        (List.getElem?_eq_getElem hmi) (List.getElem?_eq_getElem hi)
        (List.getElem?_eq_getElem hsi)
    have hnm : w.cvTas[i].name = w.p₀.members[i].cvT.name := by rw [hEq]
    rw [hnm]
    exact ⟨Option.isNone_iff_eq_none.mp hcrun.1, hcrun.2.2.1⟩
  have hExt1 : EnvExt env w.env₁ := by
    rw [h.inds_ok.env_eq]
    exact consBlockInds_envExt w.p₁ (blockRawRec w.p₀) w.cvTas 0 env
      (fun cv hcv => (hcvFresh cv hcv).1)
      (by rw [hcvNames]; exact h.members_nodup)
      (fun cv hcv => (hcvFresh cv hcv).2)
  have hCtorsNames := ctorsAs_names_eq h
  have hCtorFresh := ctorsAs_fresh h
  have hExt2 : EnvExt w.env₁ (consBlockCtors w.p₁.nP w.ctorsAs w.env₁) :=
    consBlockCtors_envExt w.p₁.nP w.ctorsAs w.env₁
      (fun cs hcs c hc => (hCtorFresh cs hcs c hc).1)
      (by rw [hCtorsNames]; exact h.ctors_nodup)
      (fun cs hcs c hc => (hCtorFresh cs hcs c hc).2)
  have hRecFresh := out_fresh h
  have hExt3 : EnvExt (consBlockCtors w.p₁.nP w.ctorsAs w.env₁)
      (consBlockRecsT (consBlockCtors w.p₁.nP w.ctorsAs w.env₁).find?
        (·.constsResolve (consBlockCtors w.p₁.nP w.ctorsAs w.env₁)) w.p₁ 0 w.out
        (consBlockCtors w.p₁.nP w.ctorsAs w.env₁)) :=
    consBlockRecsT_envExt _ _ w.p₁ 0 w.out _
      (fun e he => (hRecFresh e he).1)
      (by rw [out_names_eq h]; exact h.recs_ok.gen.names_nodup)
      (fun e he => (hRecFresh e he).2)
  have hExt123 := EnvExt.trans (EnvExt.trans hExt1 hExt2) hExt3
  refine blockTablesRunJ_envExt h.tables_ok ?_ hExt123
  intro r hr
  have hmem : r.1 ∈ w.p₁.members := (List.of_mem_zip hr).1
  rw [hp1_members] at hmem
  obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hmem
  have hcv : i < w.cvTas.length := by rw [h.inds_ok.len_eq]; exact hi
  have hsi : i < w.sorts.length := by rw [h.inds_ok.sorts_len]; exact hi
  obtain ⟨_, _, ⟨_, hcrun, _⟩, _, _⟩ :=
    h.inds_ok.members_ok i w.p₀.members[i] w.cvTas[i] w.sorts[i]
      (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hcv)
      (List.getElem?_eq_getElem hsi)
  rw [← hri]
  exact Option.isNone_iff_eq_none.mp hcrun.1

/-- **η-family closure**: every uniform block accepted by `DeclUniformRunJ`
preserves `EtaFamiliesClosed`. -/
theorem DeclUniformRunJ.etaClosed {J : Judgements md}
    {W : Env md → Nat → Expr md → Expr md → Prop}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (hE : EtaFamiliesClosed env)
    (hrun : DeclUniformRunJ J W env block nP env₂) : EtaFamiliesClosed env₂ := by
  have hext := hrun.envExt
  obtain ⟨w, h⟩ := hrun
  have hp1_members : w.p₁.members = w.p₀.members := by rw [h.inds_ok.head_sort]; rfl
  let envC := consBlockCtors w.p₁.nP w.ctorsAs w.env₁
  let envR := consBlockRecsT envC.find? (·.constsResolve envC) w.p₁ 0 w.out envC
  have hCtorFresh := ctorsAs_fresh h
  have hRecFresh := out_fresh h
  have hCtorsNames := ctorsAs_names_eq h
  intro T cvT caps hf heta hnr
  have hR_find : envR.find? T = some (.indInfo cvT caps) := by
    have aux : ∀ {rows e1 e2}, BlockTablesRunJ w.p₁ rows e1 e2 →
        e2.find? T = some (.indInfo cvT caps) → e1.find? T = some (.indInfo cvT caps) := by
      intro rows e1 e2 hbt
      induction hbt with
      | nil => exact id
      | cons_table _ _ _ _ _ _ _ ih =>
        intro hf2
        have hf1 := ih hf2
        rw [Ix.Kernel.Env.find?_cons] at hf1
        split at hf1
        · exact nomatch hf1
        · exact hf1
      | cons_skip _ _ ih => exact ih
    exact aux h.tables_ok hf
  have hC_find : envC.find? T = some (.indInfo cvT caps) := by
    have aux : ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md)))
        (e : Env md),
        (consBlockRecsT envC.find? (·.constsResolve envC) w.p₁ m out e).find? T =
          some (.indInfo cvT caps) →
        e.find? T = some (.indInfo cvT caps) := by
      intro m out
      induction out generalizing m with
      | nil => intro e h1; exact h1
      | cons x rest ih =>
        intro e h1
        simp only [consBlockRecsT] at h1
        have h2 := ih (m + 1) _ h1
        rw [Ix.Kernel.Env.find?_cons] at h2
        split at h2
        · exact nomatch h2
        · exact h2
    exact aux 0 w.out envC hR_find
  have h1_find : w.env₁.find? T = some (.indInfo cvT caps) := by
    have auxS : ∀ (cs : List (ConstantVal md × Nat)) (e : Env md),
        (Ix.Kernel.consSumCtors w.p₁.nP cs e).find? T = some (.indInfo cvT caps) →
        e.find? T = some (.indInfo cvT caps) := by
      intro cs
      induction cs with
      | nil => intro e h1; exact h1
      | cons c rest ih =>
        intro e h1
        simp only [Ix.Kernel.consSumCtors] at h1
        have h2 := ih _ h1
        rw [Ix.Kernel.Env.find?_cons] at h2
        split at h2
        · exact nomatch h2
        · exact h2
    have auxB : ∀ (css : List (List (ConstantVal md × Nat))) (e : Env md),
        (consBlockCtors w.p₁.nP css e).find? T = some (.indInfo cvT caps) →
        e.find? T = some (.indInfo cvT caps) := by
      intro css
      induction css with
      | nil => intro e h1; exact h1
      | cons cs rest ih =>
        intro e h1
        simp only [consBlockCtors] at h1
        exact auxS cs e (ih _ h1)
    exact auxB w.ctorsAs w.env₁ hC_find
  rw [h.inds_ok.env_eq] at h1_find
  rcases consBlockInds_find?_eq w.p₁ (blockRawRec w.p₀) w.cvTas 0 env T (.indInfo cvT caps) h1_find
    with hold | ⟨j, cvTa, hj, hname, hci⟩
  · obtain ⟨C, cvC, hC, hfC⟩ := hE T cvT caps hold heta hnr
    exact ⟨C, cvC, hC, hext.find hfC⟩
  · simp only [Nat.zero_add, ConstantInfo.indInfo.injEq] at hci
    obtain ⟨rfl, rfl⟩ := hci
    have hj_len : j < w.p₁.members.length := by
      rw [hp1_members, ← h.inds_ok.len_eq]
      exact (List.getElem?_eq_some_iff.mp hj).1
    have hms_gd : w.p₁.members.getD j default = w.p₁.members[j] := by
      simp [List.getD_eq_getElem?_getD, hj_len]
    unfold blockCapsAt at heta ⊢
    rw [hms_gd] at heta ⊢
    cases hcs_eq : w.p₁.members[j].ctors with
    | nil => simp [hcs_eq] at heta
    | cons c0 rest =>
      cases rest with
      | cons _ _ => simp [hcs_eq] at heta
      | nil =>
        have hj_c : j < w.ctorsAs.length := by rw [h.ctors_ok.1]; exact hj_len
        have hj_s : j < w.sortsss.length := by rw [h.ctors_ok.2.1]; exact hj_len
        obtain ⟨hl1, hl2, hall⟩ := h.ctors_ok.2.2 j w.p₁.members[j] cvT w.ctorsAs[j] w.sortsss[j]
          (List.getElem?_eq_getElem hj_len) hj
          (List.getElem?_eq_getElem hj_c) (List.getElem?_eq_getElem hj_s)
        simp only [hcs_eq, List.length_cons, List.length_nil] at hl1 hl2
        have h0_c : 0 < w.ctorsAs[j].length := by omega
        have h0_s : 0 < w.sortsss[j].length := by omega
        have hc0_mem : w.ctorsAs[j][0]'h0_c ∈ w.ctorsAs[j] := List.getElem_mem h0_c
        obtain ⟨hnF, _, _, ⟨_, _, hEq⟩, _⟩ :=
          hall 0 c0 (w.ctorsAs[j][0]'h0_c) (w.sortsss[j][0]'h0_s)
            (by rw [hcs_eq]; rfl) (List.getElem?_eq_getElem h0_c) (List.getElem?_eq_getElem h0_s)
        have hnameC : (w.ctorsAs[j][0]'h0_c).1.name = c0.1.name := by rw [hEq]
        refine ⟨c0.1.name, (w.ctorsAs[j][0]'h0_c).1, rfl, ?_⟩
        have hfindC : envC.find? c0.1.name = some (.ctorInfo (w.ctorsAs[j][0]'h0_c).1 w.p₁.nP c0.2) := by
          rw [← hnameC, ← hnF]
          exact consBlockCtors_find?_mem w.p₁.nP w.ctorsAs w.env₁
            (by rw [hCtorsNames]; exact h.ctors_nodup)
            w.ctorsAs[j] (List.getElem_mem hj_c) _ hc0_mem
        have hnotProjC : c0.1.name.isProjFnShape = false := by
          rw [← hnameC]
          exact (hCtorFresh _ (List.getElem_mem hj_c) _ hc0_mem).2
        have hnotRecC : ∀ e ∈ w.out, e.1.name ≠ c0.1.name := by
          intro e he heq
          have hfrE := (hRecFresh e he).1
          rw [heq, hfindC] at hfrE
          exact nomatch hfrE
        rw [blockTablesRunJ_find?_of_not_proj hnotProjC h.tables_ok,
          consBlockRecsT_find?_of_fresh _ _ w.p₁ 0 w.out envC hnotRecC, hfindC]

end Ix.Kernel.Semantics
