module

public import IxCK.Kernel.Semantics.Inductives.DeclUniformJ

@[expose] public section

/-!
# Positivity walk-state facts over a judgement package (`DeclUniformPosJ`)

Base-layer (model-free) statement of what an accepted positivity walk of the
uniform inductive installer (`Positivity.lean`: `nestRoot`, `nestSeeds`)
establishes about its state, over ANY `(J, W)`:
* `KeysInv`: every cached container key in `st.keys` carries its complete
  container-frame derivation (`ContKeyPayload` / `ContFrameJ`);
* `TblInv`: every recorded normal form in `st.ctorNfs` (the table read by the
  recursor stage's `targetMajorNfs` / K.53′) is a walked constructor
  (`TblEntryOk`): its frame stack is walked (`NestProgOk`), its frame data
  (`NestFrameOk`: root frame or container frame), its walk facts (`WalkedJ`:
  crest, typing, sort, `PosTeleRunJ`), and the entry equation
  `e = nestCtorNf ctx prog hi us ds cv nds (mkAppN (fvar idx hty) resArgs)`;
* `StInv = KeysInv ∧ TblInv`, with covariant `mapJW` transport along `JudgeWHom`.

The inversion proofs live in `IxCK/Kernel/Verify/Inductives/BlockRunPos.lean`.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Mode Env Expr Key Level LevelParam BinderMeta ConstantInfo ConstantVal
  NestCtx NestHole NestKey NestState NestCtorNf instPisWith nestCrest nestCtorEntry nestCtorNf)

/-! ## Statements -/

/-- The judgement-level positivity context of a walk context. -/
def posCtxOf (ctx : NestCtx md) : PosCtxJ md := ⟨ctx.names, ctx.nP, ctx.nIdxs, ctx.sort⟩

/-- Hole keys `(cname, nPc)` of `ctx.rootHoles ++ prog.reverse`. -/
def progHoleKeys (ctx : NestCtx md) (prog : List (NestHole md)) : List (Key md × Nat) :=
  ctx.names.map (·, ctx.nP) ++ prog.reverse.map fun h => (h.key.cname, h.key.ds.length)

/-- Hole readback images for `ctx.rootHoles ++ prog.reverse`, matching `nestHoleImg ctx prog`. -/
def progHoleImgs (ctx : NestCtx md) (prog : List (NestHole md)) : List (Expr md) :=
  (List.range (ctx.names.length + prog.length)).map fun k =>
    (Ix.Kernel.nestHoleImg ctx prog (ctx.nP + k)).getD default

/-- Container group facts at key `(us, ds)`: the group is `C₀` followed by its
block mates, and every member's instantiated former has a hole-free (below
`bound`) member-free index telescope ending in the block's sort. -/
def NestGroupJ (env : Env md) (ctxJ : PosCtxJ md) (bound : Nat) (us : List Level)
    (ds : List (Expr md)) (grp : List (Key md × Expr md)) : Prop :=
  (∃ C₀ cvC₀ caps₀, env.find? C₀ = some (.indInfo cvC₀ caps₀) ∧
    grp.map (·.1) = C₀ :: ((caps₀.all.eraseDups).filter (· != C₀))) ∧
  (∀ (i : Nat) (hi : i < grp.length), ∃ cvM capsM sM ibs,
    env.find? grp[i].1 = some (.indInfo cvM capsM) ∧
    us.length = cvM.levelParams.length ∧
    instPisWith ds (cvM.type.instantiateLevelParams cvM.levelParams us) = some grp[i].2 ∧
    grp[i].2.piBinders = (ibs, .sort sM) ∧
    (∀ b ∈ ibs, b.1.memberFree ctxJ.names = true ∧ b.1.noFvarIn ctxJ.nP bound = true) ∧
    (∀ φ : LevelParam → Nat, Level.eval φ sM = Level.eval φ ctxJ.sort))

/-- Every stored constructor of every group member (at `nPc`) is walked. -/
def NestCtorsCoverJ (env : Env md) (nPc : Nat) (grp : List (Key md × Expr md))
    (ctors : List (ConstantVal md × Nat)) : Prop :=
  ∀ g ∈ grp, ∀ cn ∈ (match env.find? g.1 with | some (.indInfo _ capsM) => capsM.ctors | _ => []),
    ∀ cvCj nFj, env.find? cn = some (.ctorInfo cvCj nPc nFj) →
      nestCtorEntry g.1 (.ctorInfo cvCj nPc nFj) = some (cvCj, nPc, nFj) →
      (cvCj, nFj) ∈ ctors

/-- A walked container frame (everything `PosFieldRunJ.cont` needs about the frame). -/
def ContFrameJ (J : Judgements md) (W : Env md → Nat → Expr md → Expr md → Prop)
    (env : Env md) (ctxJ : PosCtxJ md) (rootImgs : List (Expr md))
    (inTbl : NestCtorNf md → Prop) (wpKeys : List (Key md × Nat)) (wpImgs : List (Expr md))
    (us : List Level) (ds : List (Expr md)) (grp : List (Key md × Expr md))
    (ctors : List (ConstantVal md × Nat)) : Prop :=
  NestGroupJ env ctxJ (ctxJ.nP + wpKeys.length) us ds grp ∧
  NestCtorsCoverJ env ds.length grp ctors ∧
  (∀ c ∈ ctors, PosContCtorRunJ J W env ctxJ rootImgs inTbl wpKeys wpImgs ds.length us ds grp c) ∧
  (∃ tyF, J.infer env (ctxJ.nP + wpKeys.length)
    (Expr.mkAppN (.const (grp.headD default).1 us) ds) tyF) ∧
  (∀ g ∈ grp, ∀ cvM capsM, env.find? g.1 = some (.indInfo cvM capsM) →
    ∀ cn ∈ capsM.ctors, ∃ cvCj nPc' nFj,
      env.find? cn = some (.ctorInfo cvCj nPc' nFj) ∧
      nestCtorEntry g.1 (.ctorInfo cvCj nPc' nFj) = some (cvCj, nPc', nFj))

/-- Payload of a cached container key (walked from the root frame stack). -/
def ContKeyPayload (J : Judgements md) (W : Env md → Nat → Expr md → Expr md → Prop)
    (env : Env md) (ctxJ : PosCtxJ md) (rootImgs : List (Expr md))
    (inTbl : NestCtorNf md → Prop) (key : NestKey md) : Prop :=
  ∃ (grp : List (Key md × Expr md)) (ctors : List (ConstantVal md × Nat)),
    key.cname ∈ grp.map (·.1) ∧
    ContFrameJ J W env ctxJ rootImgs inTbl (ctxJ.names.map (·, ctxJ.nP)) rootImgs
      key.lvls key.ds grp ctors

/-- Every cached key carries its payload. -/
def KeysInv (J : Judgements md) (W : Env md → Nat → Expr md → Expr md → Prop)
    (env : Env md) (ctxJ : PosCtxJ md) (rootImgs : List (Expr md))
    (inTbl : NestCtorNf md → Prop) (st : NestState md) : Prop :=
  ∀ key ∈ st.keys.toList, ContKeyPayload J W env ctxJ rootImgs inTbl key

/-- A walked frame stack: every container frame `(grp, us, ds)` pushed by
`nestFrame` over its stack `wp` has its group facts (at bound `ctx.hiAt wp.length`)
and the frame's typing judgement on `C₀.{us} ds` at depth `ctx.hiAt wp.length`. -/
inductive NestProgOk (J : Judgements md) (env : Env md) (ctx : NestCtx md) :
    List (NestHole md) → Prop where
  | nil : NestProgOk J env ctx []
  | frame {wp : List (NestHole md)} {grp : List (Key md × Expr md)} {us : List Level}
      {ds : List (Expr md)} {ty : Expr md} :
      NestProgOk J env ctx wp →
      (∀ d ∈ ds, d.bvarB = 0 ∧ d.fvarB ≤ ctx.hiAt wp.length) →
      NestGroupJ env (posCtxOf ctx) (ctx.hiAt wp.length) us ds grp →
      J.infer env (ctx.hiAt wp.length) (Expr.mkAppN (.const (grp.headD default).1 us) ds) ty →
      NestProgOk J env ctx ((grp.mapIdx fun _ (c, _) =>
        ({ key := ⟨c, us, ds⟩, base := ctx.hiAt wp.length } : NestHole md)).reverse ++ wp)

/-- Origin of a container-frame constructor: a stored constructor of a group member. -/
def NestCtorOriginJ (env : Env md) (grp : List (Key md × Expr md))
    (c : ConstantVal md × Nat) : Prop :=
  ∃ g ∈ grp, ∃ cvG capsG, env.find? g.1 = some (.indInfo cvG capsG) ∧
    ∃ cn ∈ capsG.ctors, ∃ nPc', env.find? cn = some (.ctorInfo c.1 nPc' c.2) ∧
      nestCtorEntry g.1 (.ctorInfo c.1 nPc' c.2) = some (c.1, nPc', c.2)

/-- Frame data of a walked constructor `c`: either the root frame (a constructor
of `ctorss`, at the block's levels/params/holes) or a container frame pushed by
`nestFrame` over the stack `wp`. -/
def NestFrameOk (env : Env md) (ctx : NestCtx md) (holes0 : List (Expr md))
    (ctorss : List (List (ConstantVal md × Nat))) (prog : List (NestHole md))
    (us : List Level) (ds : List (Expr md)) (names : List (Key md)) (holes : List (Expr md))
    (c : ConstantVal md × Nat) : Prop :=
  (prog = [] ∧ us = ctx.lps.map .param ∧ ds = ctx.params ∧ names = ctx.names ∧
    holes = holes0 ∧ ∃ cs ∈ ctorss, c ∈ cs) ∨
  (∃ (wp : List (NestHole md)) (grp : List (Key md × Expr md)),
    prog = (grp.mapIdx fun _ (c, _) =>
      ({ key := ⟨c, us, ds⟩, base := ctx.hiAt wp.length } : NestHole md)).reverse ++ wp ∧
    names = grp.map (·.1) ∧
    holes = grp.mapIdx (fun i (_, ty) => Expr.fvar (ctx.hiAt wp.length + i) ty) ∧
    NestGroupJ env (posCtxOf ctx) (ctx.hiAt wp.length) us ds grp ∧
    NestCtorOriginJ env grp c)

/-- Walk facts of one constructor in frame `(prog, us, ds, names, holes)`. -/
def WalkedJ (J : Judgements md) (W : Env md → Nat → Expr md → Expr md → Prop)
    (env : Env md) (ctx : NestCtx md) (inTbl : NestCtorNf md → Prop) (prog : List (NestHole md))
    (us : List Level) (ds : List (Expr md)) (names : List (Key md)) (holes : List (Expr md))
    (c : ConstantVal md × Nat) (crest tyC : Expr md) (sC : Level) (ords : List Bool)
    (nds : List (Expr md × BinderMeta)) (idx : Nat) (hty : Expr md)
    (resArgs : List (Expr md)) : Prop :=
  nestCrest names us ds holes (c.1.type.instantiateLevelParams c.1.levelParams us) = some crest ∧
  J.infer env (ctx.hiAt prog.length) crest tyC ∧
  J.sort env (ctx.hiAt prog.length) tyC sC ∧
  PosTeleRunJ J W env (posCtxOf ctx) (rootHoleImgs ctx.names ctx.lps ctx.params) inTbl
    (progHoleKeys ctx prog) (progHoleImgs ctx prog) (ctx.hiAt prog.length) c.2 0 crest
    ords (nds.map Prod.fst) idx hty resArgs ∧
  (∀ d ∈ nds.map Prod.fst, d.memberFree ctx.names = true) ∧
  (∀ r ∈ resArgs, r.memberFree ctx.names = true)

/-- A recorded normal form is a walked constructor. -/
def TblEntryOk (J : Judgements md) (W : Env md → Nat → Expr md → Expr md → Prop)
    (env : Env md) (ctx : NestCtx md) (holes0 : List (Expr md))
    (ctorss : List (List (ConstantVal md × Nat))) (inTbl : NestCtorNf md → Prop)
    (e : NestCtorNf md) : Prop :=
  ∃ (prog : List (NestHole md)) (us : List Level) (ds : List (Expr md)) (names : List (Key md))
    (holes : List (Expr md)) (c : ConstantVal md × Nat) (crest tyC : Expr md) (sC : Level)
    (ords : List Bool) (nds : List (Expr md × BinderMeta)) (idx : Nat) (hty : Expr md)
    (resArgs : List (Expr md)),
    NestProgOk J env ctx prog ∧
    NestFrameOk env ctx holes0 ctorss prog us ds names holes c ∧
    WalkedJ J W env ctx inTbl prog us ds names holes c crest tyC sC ords nds idx hty resArgs ∧
    e = nestCtorNf ctx prog (ctx.hiAt prog.length) us ds c.1 nds
      (Expr.mkAppN (.fvar idx hty) resArgs)

/-- Every recorded normal form of the walk state is a walked constructor. -/
def TblInv (J : Judgements md) (W : Env md → Nat → Expr md → Expr md → Prop)
    (env : Env md) (ctx : NestCtx md) (holes0 : List (Expr md))
    (ctorss : List (List (ConstantVal md × Nat))) (inTbl : NestCtorNf md → Prop)
    (st : NestState md) : Prop :=
  ∀ e ∈ st.ctorNfs.toList, TblEntryOk J W env ctx holes0 ctorss inTbl e

/-- The positivity walk-state invariant. -/
def StInv (J : Judgements md) (W : Env md → Nat → Expr md → Expr md → Prop)
    (env : Env md) (ctx : NestCtx md) (holes0 : List (Expr md))
    (ctorss : List (List (ConstantVal md × Nat))) (st : NestState md) : Prop :=
  KeysInv J W env (posCtxOf ctx) (rootHoleImgs ctx.names ctx.lps ctx.params)
    (· ∈ st.ctorNfs.toList) st ∧
  TblInv J W env ctx holes0 ctorss (· ∈ st.ctorNfs.toList) st

theorem stInv_empty {J : Judgements md} {W : Env md → Nat → Expr md → Expr md → Prop}
    {env : Env md} {ctx : NestCtx md} {holes0 : List (Expr md)}
    {ctorss : List (List (ConstantVal md × Nat))} :
    StInv J W env ctx holes0 ctorss {} :=
  ⟨fun _ hk => by simp at hk, fun _ he => by simp at he⟩

theorem progHoleKeys_hi (ctx : NestCtx md) (prog : List (NestHole md)) :
    (posCtxOf ctx).nP + (progHoleKeys ctx prog).length = ctx.hiAt prog.length := by
  simp only [posCtxOf, progHoleKeys, NestCtx.hiAt, List.length_append, List.length_map,
    List.length_reverse]
  omega

theorem progHoleKeys_hi' (ctx : NestCtx md) (prog : List (NestHole md)) :
    ctx.nP + (progHoleKeys ctx prog).length = ctx.hiAt prog.length :=
  progHoleKeys_hi ctx prog

theorem progHoleKeys_nil (ctx : NestCtx md) :
    progHoleKeys ctx [] = ctx.names.map (·, ctx.nP) := by
  simp [progHoleKeys]

/-! ## Covariant transport along `inTbl` -/

section MonoTbl

variable {J : Judgements md} {W : Env md → Nat → Expr md → Expr md → Prop}
  {inTbl₁ inTbl₂ : NestCtorNf md → Prop}

theorem ContFrameJ.monoTbl (hsub : ∀ e, inTbl₁ e → inTbl₂ e) {env : Env md} {ctxJ : PosCtxJ md}
    {rootImgs : List (Expr md)} {wpKeys : List (Key md × Nat)} {wpImgs : List (Expr md)}
    {us : List Level} {ds : List (Expr md)} {grp : List (Key md × Expr md)}
    {ctors : List (ConstantVal md × Nat)}
    (h : ContFrameJ J W env ctxJ rootImgs inTbl₁ wpKeys wpImgs us ds grp ctors) :
    ContFrameJ J W env ctxJ rootImgs inTbl₂ wpKeys wpImgs us ds grp ctors :=
  ⟨h.1, h.2.1, fun c hc => (h.2.2.1 c hc).monoTbl hsub, h.2.2.2.1, h.2.2.2.2⟩

theorem ContKeyPayload.monoTbl (hsub : ∀ e, inTbl₁ e → inTbl₂ e) {env : Env md} {ctxJ : PosCtxJ md}
    {rootImgs : List (Expr md)} {key : NestKey md}
    (h : ContKeyPayload J W env ctxJ rootImgs inTbl₁ key) :
    ContKeyPayload J W env ctxJ rootImgs inTbl₂ key :=
  let ⟨grp, ctors, hmem, hfr⟩ := h
  ⟨grp, ctors, hmem, hfr.monoTbl hsub⟩

theorem KeysInv.monoTbl (hsub : ∀ e, inTbl₁ e → inTbl₂ e) {env : Env md} {ctxJ : PosCtxJ md}
    {rootImgs : List (Expr md)} {st : NestState md}
    (h : KeysInv J W env ctxJ rootImgs inTbl₁ st) : KeysInv J W env ctxJ rootImgs inTbl₂ st :=
  fun key hk => (h key hk).monoTbl hsub

theorem WalkedJ.monoTbl (hsub : ∀ e, inTbl₁ e → inTbl₂ e) {env : Env md} {ctx : NestCtx md}
    {prog : List (NestHole md)} {us : List Level} {ds : List (Expr md)} {names : List (Key md)}
    {holes : List (Expr md)} {c : ConstantVal md × Nat} {crest tyC : Expr md} {sC : Level}
    {ords : List Bool} {nds : List (Expr md × BinderMeta)} {idx : Nat} {hty : Expr md}
    {resArgs : List (Expr md)}
    (h : WalkedJ J W env ctx inTbl₁ prog us ds names holes c crest tyC sC ords nds idx hty resArgs) :
    WalkedJ J W env ctx inTbl₂ prog us ds names holes c crest tyC sC ords nds idx hty resArgs :=
  let ⟨hcr, hinf, hsr, hpt, hdm, hrm⟩ := h
  ⟨hcr, hinf, hsr, hpt.monoTbl hsub, hdm, hrm⟩

theorem TblEntryOk.monoTbl (hsub : ∀ e, inTbl₁ e → inTbl₂ e) {env : Env md} {ctx : NestCtx md}
    {holes0 : List (Expr md)} {ctorss : List (List (ConstantVal md × Nat))} {e : NestCtorNf md}
    (h : TblEntryOk J W env ctx holes0 ctorss inTbl₁ e) :
    TblEntryOk J W env ctx holes0 ctorss inTbl₂ e :=
  let ⟨prog, us, ds, names, holes, c, crest, tyC, sC, ords, nds, idx, hty, resArgs,
    hprog, hfr, hw, he⟩ := h
  ⟨prog, us, ds, names, holes, c, crest, tyC, sC, ords, nds, idx, hty, resArgs,
    hprog, hfr, hw.monoTbl hsub, he⟩

theorem TblInv.monoTbl (hsub : ∀ e, inTbl₁ e → inTbl₂ e) {env : Env md} {ctx : NestCtx md}
    {holes0 : List (Expr md)} {ctorss : List (List (ConstantVal md × Nat))} {st : NestState md}
    (h : TblInv J W env ctx holes0 ctorss inTbl₁ st) :
    TblInv J W env ctx holes0 ctorss inTbl₂ st :=
  fun e he => (h e he).monoTbl hsub

end MonoTbl

/-! ## Covariant transport along `JudgeWHom` -/

section MapJW

variable {J₁ J₂ : Judgements md} {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop}

theorem ContFrameJ.mapJW (hH : JudgeWHom J₁ W₁ J₂ W₂) {env : Env md} {ctxJ : PosCtxJ md}
    {rootImgs : List (Expr md)} {inTbl : NestCtorNf md → Prop}
    {wpKeys : List (Key md × Nat)} {wpImgs : List (Expr md)} {us : List Level} {ds : List (Expr md)}
    {grp : List (Key md × Expr md)} {ctors : List (ConstantVal md × Nat)}
    (h : ContFrameJ J₁ W₁ env ctxJ rootImgs inTbl wpKeys wpImgs us ds grp ctors) :
    ContFrameJ J₂ W₂ env ctxJ rootImgs inTbl wpKeys wpImgs us ds grp ctors :=
  ⟨h.1, h.2.1, fun c hc => (h.2.2.1 c hc).mapJW hH,
    (let ⟨t, ht⟩ := h.2.2.2.1; ⟨t, hH.infer ht⟩), h.2.2.2.2⟩

theorem ContKeyPayload.mapJW (hH : JudgeWHom J₁ W₁ J₂ W₂) {env : Env md} {ctxJ : PosCtxJ md}
    {rootImgs : List (Expr md)} {inTbl : NestCtorNf md → Prop}
    {key : NestKey md} (h : ContKeyPayload J₁ W₁ env ctxJ rootImgs inTbl key) :
    ContKeyPayload J₂ W₂ env ctxJ rootImgs inTbl key :=
  let ⟨grp, ctors, hmem, hfr⟩ := h
  ⟨grp, ctors, hmem, hfr.mapJW hH⟩

theorem KeysInv.mapJW (hH : JudgeWHom J₁ W₁ J₂ W₂) {env : Env md} {ctxJ : PosCtxJ md}
    {rootImgs : List (Expr md)} {inTbl : NestCtorNf md → Prop}
    {st : NestState md} (h : KeysInv J₁ W₁ env ctxJ rootImgs inTbl st) :
    KeysInv J₂ W₂ env ctxJ rootImgs inTbl st :=
  fun key hk => (h key hk).mapJW hH

theorem NestProgOk.mapJW (hH : JudgeWHom J₁ W₁ J₂ W₂) {env : Env md} {ctx : NestCtx md}
    {prog : List (NestHole md)} (h : NestProgOk J₁ env ctx prog) : NestProgOk J₂ env ctx prog := by
  induction h with
  | nil => exact .nil
  | frame _ hds hg hinf ih => exact .frame ih hds hg (hH.infer hinf)

theorem WalkedJ.mapJW (hH : JudgeWHom J₁ W₁ J₂ W₂) {env : Env md} {ctx : NestCtx md}
    {inTbl : NestCtorNf md → Prop} {prog : List (NestHole md)} {us : List Level}
    {ds : List (Expr md)} {names : List (Key md)} {holes : List (Expr md)}
    {c : ConstantVal md × Nat} {crest tyC : Expr md} {sC : Level}
    {ords : List Bool} {nds : List (Expr md × BinderMeta)} {idx : Nat} {hty : Expr md}
    {resArgs : List (Expr md)}
    (h : WalkedJ J₁ W₁ env ctx inTbl prog us ds names holes c crest tyC sC ords nds idx hty resArgs) :
    WalkedJ J₂ W₂ env ctx inTbl prog us ds names holes c crest tyC sC ords nds idx hty resArgs :=
  let ⟨hcr, hinf, hsr, hpt, hdm, hrm⟩ := h
  ⟨hcr, hH.infer hinf, hH.sort hsr, hpt.mapJW hH, hdm, hrm⟩

theorem TblEntryOk.mapJW (hH : JudgeWHom J₁ W₁ J₂ W₂) {env : Env md} {ctx : NestCtx md}
    {holes0 : List (Expr md)} {ctorss : List (List (ConstantVal md × Nat))}
    {inTbl : NestCtorNf md → Prop} {e : NestCtorNf md}
    (h : TblEntryOk J₁ W₁ env ctx holes0 ctorss inTbl e) :
    TblEntryOk J₂ W₂ env ctx holes0 ctorss inTbl e :=
  let ⟨prog, us, ds, names, holes, c, crest, tyC, sC, ords, nds, idx, hty, resArgs,
    hprog, hfr, hw, he⟩ := h
  ⟨prog, us, ds, names, holes, c, crest, tyC, sC, ords, nds, idx, hty, resArgs,
    hprog.mapJW hH, hfr, hw.mapJW hH, he⟩

theorem TblInv.mapJW (hH : JudgeWHom J₁ W₁ J₂ W₂) {env : Env md} {ctx : NestCtx md}
    {holes0 : List (Expr md)} {ctorss : List (List (ConstantVal md × Nat))}
    {inTbl : NestCtorNf md → Prop} {st : NestState md}
    (h : TblInv J₁ W₁ env ctx holes0 ctorss inTbl st) :
    TblInv J₂ W₂ env ctx holes0 ctorss inTbl st :=
  fun e he => (h e he).mapJW hH

theorem StInv.mapJW (hH : JudgeWHom J₁ W₁ J₂ W₂) {env : Env md} {ctx : NestCtx md}
    {holes0 : List (Expr md)} {ctorss : List (List (ConstantVal md × Nat))} {st : NestState md}
    (h : StInv J₁ W₁ env ctx holes0 ctorss st) : StInv J₂ W₂ env ctx holes0 ctorss st :=
  ⟨h.1.mapJW hH, h.2.mapJW hH⟩

end MapJW

end Ix.Kernel.Semantics
