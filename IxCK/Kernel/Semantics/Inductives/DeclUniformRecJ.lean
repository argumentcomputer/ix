module

public import IxCK.Kernel.Semantics.Inductives.DeclUniformJ
public import IxCK.Kernel.Semantics.Inductives.WrapRel

@[expose] public section

/-!
# The uniform installer's recursor stage over a judgement package (`DeclUniformRecJ`)

Base-layer (model-free) restatement of what the three recursor-stage checks of
the uniform inductive installer (`IxCK/Kernel/Inductives/BlockTail.lean`)
establish, over ANY judgement package `J : Judgements md`:

* `ClassesRunJ`: `checkBlockClasses` (Gates G3/G7): the class read, the class
  majors (`TargetMajorR` + `TargetPinsJ`), Lean's auxiliary list `A_L`
  (`AuxClassesR`) and its match, one recursor per class in motive order.
* `GenRecRunJ`: `genRecCheck` (Gates G4/G5): recursor pins, stream recursor
  types, the two-way elimination gate, the class normal forms (`ClassMatchJ`),
  the class constructors (`ClassCtorJ`: unique minor slot `MinorSlotR`, field
  kinds `FieldKindR`, K.53′ agreement `FieldsAgreeJ`/`K53J`), the former types
  (`ClassFormerTyR`), the prefix, the generated recursor types (`RecTyJ`) and
  the generated rules (`GenRuleJ`) annotated in the bare recursor environment
  `genRecEnvR`.
* `StreamRecsRunJ`: `streamRecsCheck` (Gates G1/G6, `#645`): rule shape, K
  flags and rule agreement (`RuleAgreeJ`) in the bare recursor environment.
* `UniformRecsRunJ`: the three bundled at the installer's environments
  (`checkBlockClasses` at `env₁`, `genRecCheck` at
  `consBlockCtors nP ctorsAs env₁`, `streamRecsCheck` at the bare
  `genRecEnvR`).

Pure checks are stated as the `Bool`/`Option` equalities the checker runs;
calls into the checker operations are stated as `J`-facts. Every record has a
covariant `mapJW` along `JudgeWHom`.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Mode Env Expr Key Level LevelParam BinderMeta ConstantInfo ConstantVal RecRule
  BlockShape RecShape TargetMajor ClassRead ClassKey ClassSlot AuxClassEntry ClassCtor
  ClassField ClassGen NestCtorNf mkFEnv consBlockCtors consBlockRecsBare blockElimOnlyAtZero
  recKExpected openPisAtFvars instPisWith quotName targetAbs targetHoles targetCanonParams
  targetCtorsOf targetCtorAt targetPiDomsWith classKeyCanon classNPcOf classRead classLeafAt
  classGenRecTy classGenRule classRecOf structElimLevel blockSplit blockRecLpsOk
  blockRecNamesUnreserved auxTargetClassIdx? auxNestedScanList auxNestedWalk exprEqGeran exprEqPW)

private theorem fa2_imp {α β : Type} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {l₁ : List α} {l₂ : List β}, Forall₂ R l₁ l₂ → Forall₂ S l₁ l₂
  | [], [], .nil => .nil
  | _, _, .cons hr hrest => .cons (hRS _ _ hr) (fa2_imp hRS hrest)

/-! ## Class matching (`targetClassMatch`) -/

/-- `targetClassMatch … = true`: levels pairwise `Level.isEquiv`, and parameters
pairwise defeq at `|pfvs| + k` with the members abstracted to their holes. -/
def ClassMatchJ (J : Judgements md) (env : Env md) (p : BlockShape md)
    (formerTys pfvs : List (Expr md)) (lvls₁ : List Level) (ds₁ : List (Expr md))
    (lvls₂ : List Level) (ds₂ : List (Expr md)) : Prop :=
  Forall₂ (fun u v => Level.isEquiv u v = some true) lvls₁ lvls₂ ∧
  Forall₂ (fun x y => J.defeq env (pfvs.length + p.k)
      (targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys pfvs.length) x)
      (targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys pfvs.length) y))
    ds₁ (ds₂.map (targetCanonParams pfvs))

theorem ClassMatchJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop} (hH : JudgeWHom J₁ W₁ J₂ W₂)
    {env : Env md} {p : BlockShape md} {formerTys pfvs : List (Expr md)} {lvls₁ : List Level}
    {ds₁ : List (Expr md)} {lvls₂ : List Level} {ds₂ : List (Expr md)}
    (h : ClassMatchJ J₁ env p formerTys pfvs lvls₁ ds₁ lvls₂ ds₂) :
    ClassMatchJ J₂ env p formerTys pfvs lvls₁ ds₁ lvls₂ ds₂ :=
  ⟨h.1, fa2_imp (fun _ _ hd => hH.defeq hd) h.2⟩

/-! ## Stage `checkBlockClasses` (Gates G3/G7) -/

/-- `classKeyOf … k = .ok k'`: the canonicalized key's parameters are scoped at
`nP` and annotated there. -/
def ClassKeyJ (J : Judgements md) (env : Env md) (nP : Nat) (params : List (Expr md))
    (k k' : ClassKey md) : Prop :=
  (classKeyCanon params k).ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ nP) = true ∧
  Forall₂ (J.annot env nP) (classKeyCanon params k).ds k'.ds ∧
  k'.ind = k.ind ∧ k'.lvls = k.lvls

theorem ClassKeyJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop} (hH : JudgeWHom J₁ W₁ J₂ W₂)
    {env : Env md} {nP : Nat} {params : List (Expr md)} {k k' : ClassKey md}
    (h : ClassKeyJ J₁ env nP params k k') : ClassKeyJ J₂ env nP params k k' :=
  ⟨h.1, fa2_imp (fun _ _ ha => hH.annot ha) h.2.1, h.2.2⟩

/-- `targetOutsideInst (mkFEnv env) I us ds = .ok (nIdx, s)`. -/
def TargetOutsideInstR (env : Env md) (I : Key md) (us : List Level) (ds : List (Expr md))
    (nIdx : Nat) (s : Level) : Prop :=
  ∃ (cvI : ConstantVal md) (caps : Ix.Kernel.IndCaps md) (ty : Expr md),
    env.find? I = some (.indInfo cvI caps) ∧
    us.length = cvI.levelParams.length ∧
    (cvI.type.stripPis ds.length).isSome = true ∧
    instPisWith ds (cvI.type.instantiateLevelParams cvI.levelParams us) = some ty ∧
    ty.piBinders.2 = .sort s ∧
    nIdx = ty.piBinders.1.length

/-- `targetMajorOf (mkFEnv env) p ctorsAs pfvs fvs mty = .ok M`: the major is a
block member at its parameters, or a stored outside inductive (not `Quot`) at an
auxiliary instantiation in the block's universe. -/
def TargetMajorR (env : Env md) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs fvs : List (Expr md))
    (mty : Expr md) (M : TargetMajor md) : Prop :=
  ∃ (I : Key md) (us : List Level), mty.getAppFn = .const I us ∧
    ((∃ (t : Nat) (ms : Ix.Kernel.MemberShape md) (ctorsA : List (ConstantVal md × Nat)),
        p.memberNames.findIdx? (· == I) = some t ∧ p.members[t]? = some ms ∧
        ctorsAs[t]? = some ctorsA ∧
        (us == p.lps.map .param && mty.getAppArgs.take p.nP == fvs.take p.nP) = true ∧
        M = { ind := I, lvls := us, ds := fvs.take p.nP, nPc := p.nP, nIdx := ms.nIdx,
              ctors := ctorsA, member := some t, pfvs := pfvs }) ∨
     (p.memberNames.findIdx? (· == I) = none ∧ (I == quotName) = false ∧
      ∃ (nPc : Nat) (ctors : List (ConstantVal md × Nat)) (nIdx : Nat) (sI : Level),
        targetCtorsOf (mkFEnv env) I = some (nPc, ctors) ∧
        ((mty.getAppArgs.take nPc).length == nPc &&
          (mty.getAppArgs.take nPc).all (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP)) = true ∧
        (mty.getAppArgs.take nPc).any (fun x => x.nestOccMemo p.memberNames 0 0) = true ∧
        TargetOutsideInstR env I us (mty.getAppArgs.take nPc) nIdx sI ∧
        Level.isEquiv sI p.resSort = some true ∧
        M = { ind := I, lvls := us, ds := mty.getAppArgs.take nPc, nPc := nPc, nIdx := nIdx,
              ctors := ctors, member := none, pfvs := pfvs }))

/-- `targetMajorPins ops env rP M = .ok ()`: an outside major's parameters and
full instantiation are typed at depth `rP`. -/
def TargetPinsJ (J : Judgements md) (env : Env md) (rP : Nat) (M : TargetMajor md) : Prop :=
  M.member.isNone = true →
    (∀ x ∈ M.ds, ∃ t, J.infer env rP x t) ∧
    ∃ t, J.infer env rP (Expr.mkAppN (.const M.ind M.lvls) M.ds) t

theorem TargetPinsJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop} (hH : JudgeWHom J₁ W₁ J₂ W₂)
    {env : Env md} {rP : Nat} {M : TargetMajor md}
    (h : TargetPinsJ J₁ env rP M) : TargetPinsJ J₂ env rP M := fun hn =>
  let ⟨h1, t, h2⟩ := h hn
  ⟨fun x hx => let ⟨t', ht⟩ := h1 x hx; ⟨t', hH.infer ht⟩, t, hH.infer h2⟩

/-- `computeAuxClasses env.find? p.memberNames p.nP params p.allCtors p.recs.length = .ok A_L`. -/
def AuxClassesR (env : Env md) (p : BlockShape md) (params : List (Expr md))
    (auxList : List (AuxClassEntry md)) : Prop :=
  params.length = p.nP ∧
  ∃ (bodies : List (Expr md)) (seed : List (AuxClassEntry md)),
    p.allCtors.mapM (fun c => instPisWith params c.1.type) = some bodies ∧
    auxNestedScanList env.find? p.memberNames bodies (some []) = some seed ∧
    auxNestedWalk env.find? p.memberNames (p.recs.length + 1) 0 seed = some auxList

/-- **Stage `checkBlockClasses`** (Gates G3/G7) at `env₁` with
`checkBlockClasses ops (mkFEnv env₁) env₁ p params ctorsAs = .ok (rd, Ms, auxList)`. -/
structure ClassesRunJ (J : Judgements md) (env₁ : Env md) (p : BlockShape md)
    (params : List (Expr md)) (ctorsAs : List (List (ConstantVal md × Nat)))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) (auxList : List (AuxClassEntry md)) :
    Prop where
  read_ok : classRead p.nP (classNPcOf p (mkFEnv env₁)) p.recs = some rd
  majors_len : Ms.length = rd.classes.length
  majors_ok : ∀ (c : Nat) (key : ClassKey md) (M : TargetMajor md),
    rd.classes[c]? = some key → Ms[c]? = some M →
    ∃ key' : ClassKey md, ClassKeyJ J env₁ p.nP params key key' ∧
      TargetMajorR env₁ p ctorsAs params params (Expr.mkAppN (.const key'.ind key'.lvls) key'.ds) M ∧
      TargetPinsJ J env₁ p.nP M
  members_ok : ((Ms.take p.k).map (·.member) == (List.range p.k).map some) = true
  aux_none : (Ms.drop p.k).all (·.member.isNone) = true
  aux_ok : AuxClassesR env₁ p params auxList
  aux_match :
    (((Ms.drop p.k).map fun M => (⟨M.ind, M.lvls, M.ds⟩ : AuxClassEntry md)).length ==
        auxList.length &&
      (auxList.zip ((Ms.drop p.k).map fun M => (⟨M.ind, M.lvls, M.ds⟩ : AuxClassEntry md))).all
        (fun q => AuxClassEntry.equiv q.1 q.2)) = true
  aux_mates_agree : ∀ (i j : Nat) (a a' : AuxClassEntry md) (Mi Mj : TargetMajor md),
    auxList[i]? = some a → auxList[j]? = some a' →
    (Ms.drop p.k)[i]? = some Mi → (Ms.drop p.k)[j]? = some Mj →
    a.lvls = a'.lvls → a.ds = a'.ds → Mi.lvls = Mj.lvls ∧ Mi.ds = Mj.ds
  recs_one : (p.recs.length == Ms.length && rd.recCls == List.range Ms.length) = true

theorem ClassesRunJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop} (hH : JudgeWHom J₁ W₁ J₂ W₂)
    {env₁ : Env md} {p : BlockShape md} {params : List (Expr md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {auxList : List (AuxClassEntry md)}
    (h : ClassesRunJ J₁ env₁ p params ctorsAs rd Ms auxList) :
    ClassesRunJ J₂ env₁ p params ctorsAs rd Ms auxList where
  read_ok := h.read_ok
  majors_len := h.majors_len
  majors_ok := fun c key M hk hM =>
    let ⟨key', hkj, htm, hpin⟩ := h.majors_ok c key M hk hM
    ⟨key', hkj.mapJW hH, htm, hpin.mapJW hH⟩
  members_ok := h.members_ok
  aux_none := h.aux_none
  aux_ok := h.aux_ok
  aux_match := h.aux_match
  aux_mates_agree := h.aux_mates_agree
  recs_one := h.recs_one

/-! ## Stage `genRecCheck` (Gates G4/G5) -/

/-- Whether a field kind is recursive. -/
def ClassField.isRec : ClassField → Bool
  | .recursive .. => true
  | .ordinary => false

/-- `classMinorSlot rd c C = .ok (s, ihs)`: slot `s` is the unique minor premise
of constructor `C` of class `c`. -/
def MinorSlotR (rd : ClassRead md) (c : Nat) (C : Key md) (s : Nat) (ihs : List (Nat × Nat)) :
    Prop :=
  rd.slots[s]? = some (.minor c C ihs) ∧
  ∀ (s' c' : Nat) (C' : Key md) (ihs' : List (Nat × Nat)),
    rd.slots[s']? = some (.minor c' C' ihs') → c' = c → C' = C → s' = s

/-- One field's kind as `classFieldsOf` reads it (Gate G4): a non-recursive field
has no induction hypothesis; a recursive one targets exactly the class Lean's
auxiliary list assigns it, matching the stream minor premise's IH. -/
def FieldKindR (p : BlockShape md) (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (ihs : List (Nat × Nat)) (i : Nat) (fv : Expr md) (k : ClassField) : Prop :=
  (fv.fvarTypeD.nestOccMemo p.memberNames 0 0 = false ∧
    (ihs.filter (·.1 == i)).isEmpty = true ∧ k = .ordinary) ∨
  (fv.fvarTypeD.nestOccMemo p.memberNames 0 0 = true ∧
    ∃ (I : Key md) (us : List Level) (t : Nat),
      fv.fvarTypeD.piBinders.2.getAppFn = .const I us ∧
      auxTargetClassIdx? p.memberNames (p.lps.map .param) p.nP params auxList I us
        fv.fvarTypeD.piBinders.2.getAppArgs = some t ∧
      (ihs.filter (·.1 == i) == [(i, t)]) = true ∧
      k = .recursive t fv.fvarTypeD.piBinders.1.length)

/-- `targetK53 ops env p formerTys Mc tele majDom f = .ok true` (K.53′ node agreement),
together with table-completeness across every class `M' ∈ Ms` sharing `(pfvs, lvls, ds)`
with `Mc`. -/
def K53J (J : Judgements md) (env : Env md) (p : BlockShape md) (formerTys : List (Expr md))
    (tbl : List (NestCtorNf md)) (Ms : List (TargetMajor md)) (Mc : TargetMajor md)
    (tele : List (Expr md × BinderMeta)) (majDom f : Expr md) : Prop :=
  ∃ (teleW : List (Expr md × BinderMeta)) (leafW : Expr md) (I' : Key md) (us' : List Level)
    (I : Key md) (us : List Level),
    f.stripPis tele.length = some (teleW, leafW) ∧
    (teleW.map (fun b => (b.1.eraseFvarTypes, b.2)) !=
      tele.map (fun b => (b.1.eraseFvarTypes, b.2))) = false ∧
    leafW.getAppFn = .const I' us' ∧ majDom.getAppFn = .const I us ∧
    (I' == I && leafW.getAppArgs.length == majDom.getAppArgs.length &&
      (leafW.getAppArgs.drop Mc.nPc).map Expr.eraseFvarTypes
        == (majDom.getAppArgs.drop Mc.nPc).map Expr.eraseFvarTypes &&
      (Expr.mkAppN (.const I' us') (leafW.getAppArgs.take Mc.nPc)).nestOccMemo
        p.memberNames 0 0) = true ∧
    ClassMatchJ J env p formerTys Mc.pfvs Mc.lvls Mc.ds us' (leafW.getAppArgs.take Mc.nPc) ∧
    (∀ M' ∈ Ms, M'.pfvs = Mc.pfvs → M'.lvls = Mc.lvls → M'.ds = Mc.ds →
      ∀ e' ∈ tbl, M'.ctors.any (·.1.name == e'.ctor) = true →
        e'.lvls = us' → e'.ds = leafW.getAppArgs.take Mc.nPc → e' ∈ M'.nfs)

theorem K53J.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop} (hH : JudgeWHom J₁ W₁ J₂ W₂)
    {env : Env md} {p : BlockShape md} {formerTys : List (Expr md)} {tbl : List (NestCtorNf md)}
    {Ms : List (TargetMajor md)} {Mc : TargetMajor md} {tele : List (Expr md × BinderMeta)}
    {majDom f : Expr md}
    (h : K53J J₁ env p formerTys tbl Ms Mc tele majDom f) :
    K53J J₂ env p formerTys tbl Ms Mc tele majDom f :=
  let ⟨tw, lw, I', us', I, us, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨tw, lw, I', us', I, us, h1, h2, h3, h4, h5, h6.mapJW hH, h7⟩

/-- `classFieldsAgree … E 0 kinds = .ok ()`: every recursive field ends in its
IH's class, and K.53′ holds against every table entry of `E`. -/
def FieldsAgreeJ (J : Judgements md) (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (tbl : List (NestCtorNf md)) (Ms : List (TargetMajor md))
    (fvs : List (Expr md)) (E : List (NestCtorNf md)) (kinds : List ClassField) : Prop :=
  ∀ (i t tl : Nat), kinds[i]? = some (.recursive t tl) →
    classLeafAt (Ms.getD t default) (fvs.getD i default).fvarTypeD.piBinders.2 = true ∧
    ∀ e ∈ E, ∃ ws : List (Expr md), targetPiDomsWith fvs e.ty = some ws ∧
      K53J J env p formerTys tbl Ms (Ms.getD t default) (fvs.getD i default).fvarTypeD.piBinders.1
        (fvs.getD i default).fvarTypeD.piBinders.2 (ws.getD i default)

theorem FieldsAgreeJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop} (hH : JudgeWHom J₁ W₁ J₂ W₂)
    {env : Env md} {p : BlockShape md} {formerTys : List (Expr md)} {tbl : List (NestCtorNf md)}
    {Ms : List (TargetMajor md)} {fvs : List (Expr md)} {E : List (NestCtorNf md)}
    {kinds : List ClassField}
    (h : FieldsAgreeJ J₁ env p formerTys tbl Ms fvs E kinds) :
    FieldsAgreeJ J₂ env p formerTys tbl Ms fvs E kinds := fun i t tl hk =>
  let ⟨hl, hE⟩ := h i t tl hk
  ⟨hl, fun e he => let ⟨ws, hws, hk53⟩ := hE e he; ⟨ws, hws, hk53.mapJW hH⟩⟩

/-- `classCtorOf ops env p params auxList formerTys rd Ms c cA = .ok x`: constructor
`cA` of class `c` (whose class list, normal forms included, is `Ms`). -/
def ClassCtorJ (J : Judgements md) (env : Env md) (p : BlockShape md) (params : List (Expr md))
    (auxList : List (AuxClassEntry md)) (formerTys : List (Expr md)) (tbl : List (NestCtorNf md))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) (c : Nat) (cA : ConstantVal md × Nat)
    (x : ClassCtor md) : Prop :=
  ∃ (s : Nat) (ihs : List (Nat × Nat)) (e0 : NestCtorNf md) (rest : List (NestCtorNf md))
    (fvs : List (Expr md)) (body : Expr md),
    MinorSlotR rd c cA.1.name s ihs ∧
    (Ms.getD c default).nfs.filter (·.ctor == cA.1.name) = e0 :: rest ∧
    openPisAtFvars cA.2 e0.ty (p.nP + p.k) = some (fvs, body) ∧
    x.kinds.length = fvs.length ∧
    (∀ (i : Nat) (fv : Expr md) (k : ClassField), fvs[i]? = some fv → x.kinds[i]? = some k →
      FieldKindR p params auxList ihs i fv k) ∧
    ihs.length = (x.kinds.filter ClassField.isRec).length ∧
    FieldsAgreeJ J env p formerTys tbl Ms fvs (e0 :: rest) x.kinds ∧
    instPisWith (Ms.getD c default).ds (targetCtorAt (Ms.getD c default) cA.1) = some x.tyD ∧
    x.cv = cA.1 ∧ x.nF = cA.2 ∧ x.tyN = e0.ty

theorem ClassCtorJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop} (hH : JudgeWHom J₁ W₁ J₂ W₂)
    {env : Env md} {p : BlockShape md} {params : List (Expr md)}
    {auxList : List (AuxClassEntry md)} {formerTys : List (Expr md)} {tbl : List (NestCtorNf md)}
    {rd : ClassRead md} {Ms : List (TargetMajor md)} {c : Nat} {cA : ConstantVal md × Nat}
    {x : ClassCtor md}
    (h : ClassCtorJ J₁ env p params auxList formerTys tbl rd Ms c cA x) :
    ClassCtorJ J₂ env p params auxList formerTys tbl rd Ms c cA x :=
  let ⟨s, ihs, e0, rest, fvs, body, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  ⟨s, ihs, e0, rest, fvs, body, h1, h2, h3, h4, h5, h6, h7.mapJW hH, h8, h9⟩

/-- `classFormerTy (mkFEnv env) cvTas M = .ok fT`. -/
def ClassFormerTyR (env : Env md) (cvTas : List (ConstantVal md)) (M : TargetMajor md)
    (fT : Expr md) : Prop :=
  (∃ t, M.member = some t ∧ fT = (cvTas.getD t default).type) ∨
  (M.member = none ∧ ∃ (cv : ConstantVal md) (caps : Ix.Kernel.IndCaps md),
    env.find? M.ind = some (.indInfo cv caps) ∧
    fT = cv.type.instantiateLevelParams cv.levelParams M.lvls)

/-- `classRecTyOk ops (mkFEnv env) g k rc cvRi c = .ok cvG`: the stream record is
the class's, at the generated prefix and major index; the generated type passes
`checkConstantVal` and the stream's checked type is defeq to it. -/
def RecTyJ (J : Judgements md) (env : Env md) (g : ClassGen md) (k : Nat) (rc : RecShape md)
    (cvRi : ConstantVal md) (c : Nat) (cvG : ConstantVal md) : Prop :=
  (rc.tgt == (g.cls.getD c default).member.getD k) = true ∧
  rc.rP = g.nP + g.slots.length ∧
  rc.mI = rc.rP + (g.cls.getD c default).nIdx ∧
  ∃ gty, classGenRecTy g c = some gty ∧
    ConstantValCheckJ J env { rc.cvR with type := gty } cvG ∧
    cvG.type.hasFvar = false ∧
    (cvG.type = gty ∨ exprEqPW gty cvG.type = true) ∧
    J.defeq env 0 cvRi.type cvG.type

theorem RecTyJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop} (hH : JudgeWHom J₁ W₁ J₂ W₂)
    {env : Env md} {g : ClassGen md} {k : Nat} {rc : RecShape md} {cvRi : ConstantVal md}
    {c : Nat} {cvG : ConstantVal md}
    (h : RecTyJ J₁ env g k rc cvRi c cvG) : RecTyJ J₂ env g k rc cvRi c cvG :=
  let ⟨h1, h2, h3, gty, h4, h5, h6, h7, h8⟩ := h
  ⟨h1, h2, h3, gty, h4, h5.mapJW hH, h6, h7, hH.defeq h8⟩

/-- `classRuleOk ops .plain (mkFEnv env) (mkFEnv envR) cvG pw n gen = .ok rhs` for
the generated rule `gen` of constructor `x` of class `c`. -/
def GenRuleJ (J : Judgements md) (env envR : Env md) (g : ClassGen md)
    (recOf : Nat → Option (Key md)) (cvG : ConstantVal md) (c : Nat) (x : ClassCtor md)
    (rhs : Expr md) : Prop :=
  ∃ gen, classGenRule g recOf (cvG.levelParams.map .param) c x = some gen ∧
    gen.looseBVarsBounded 0 = true ∧ gen.hasFvar = false ∧
    J.annot envR 0 gen rhs ∧
    rhs.hasFvar = false ∧
    rhs.allLevelParamsDefined cvG.levelParams = true ∧
    rhs.constsResolve envR = true ∧
    (∃ ty, J.infer envR 0 rhs ty) ∧
    (∃ (rbs : List (Expr md × BinderMeta)) (rbody : Expr md),
      rhs.stripLams (g.nP + g.slots.length + x.nF) = some (rbs, rbody) ∧
      (∀ b ∈ rbs, b.1.constsResolve env = true) ∧
      (∀ b ∈ rbs, (b.2.pw == Level.zeronessOf g.elim) = true)) ∧
    (rhs = gen ∨ exprEqPW gen rhs = true)

theorem GenRuleJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop} (hH : JudgeWHom J₁ W₁ J₂ W₂)
    {env envR : Env md} {g : ClassGen md} {recOf : Nat → Option (Key md)}
    {cvG : ConstantVal md} {c : Nat} {x : ClassCtor md} {rhs : Expr md}
    (h : GenRuleJ J₁ env envR g recOf cvG c x rhs) : GenRuleJ J₂ env envR g recOf cvG c x rhs :=
  let ⟨gen, h1, h2, h3, h4, h5, h6, h7, ⟨ty, h8⟩, h9, h10⟩ := h
  ⟨gen, h1, h2, h3, hH.annot h4, h5, h6, h7, ⟨ty, hH.infer h8⟩, h9, h10⟩

/-- The bare (rule-less) recursor environment `genRecCheck` checks rules in
(`classFeR`'s environment). -/
def genRecEnvR (p : BlockShape md) (Ms : List (TargetMajor md)) (cvGs : List (ConstantVal md))
    (recCls : List Nat) (env : Env md) : Env md :=
  consBlockRecsBare p 0 ((cvGs.zip recCls).map fun q => (q.1, (Ms.getD q.2 default).nIdx)) env

/-- **Stage `genRecCheck`** at `env` (the installer's `consBlockCtors nP ctorsAs env₁`)
with `genRecCheck (ShadowOps.ofOps ops) (mkFEnv env) p nestedBit sub params tbl rd Ms
auxList cvTas block = .ok (out, feR, cvRis)`; `g` is the generated `ClassGen` (its
`cls` are `Ms` with their table normal forms) and `cvGs` the checked generated
recursor headers. -/
structure GenRecRunJ (J : Judgements md) (env : Env md) (p : BlockShape md)
    (nestedBit sub : Bool) (params : List (Expr md)) (tbl : List (NestCtorNf md))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) (auxList : List (AuxClassEntry md))
    (cvTas : List (ConstantVal md)) (block : List (ConstantInfo md)) (g : ClassGen md)
    (cvGs cvRis : List (ConstantVal md))
    (out : List (ConstantVal md × TargetMajor md × List (Expr md))) : Prop where
  /- `targetRecPins` -/
  lps_ok : blockRecLpsOk p = true
  names_unreserved : blockRecNamesUnreserved p = true
  names_nodup : (p.recs.map (·.cvR.name)).Nodup
  split_ok : ∃ (cvTs : List (ConstantVal md)) (cs : List (ConstantVal md × Nat × Nat))
      (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))),
    blockSplit block = some (cvTs, cs, rs) ∧
    (cvTs.length == p.k && rs.length == p.recs.length &&
      p.allCtors.map (·.1.name) == cs.map (·.1.name)) = true
  /- `classStreamRecs` -/
  cvRis_len : cvRis.length = p.recs.length
  cvRis_ok : ∀ (i : Nat) (rc : RecShape md) (cvRi : ConstantVal md),
    p.recs[i]? = some rc → cvRis[i]? = some cvRi → ConstantValCheckJ J env rc.cvR cvRi
  k_pos : 0 < p.k
  /- Gate G5 -/
  elim_gate :
    (p.large == !blockElimOnlyAtZero p auxList.length (nestedBit || !auxList.isEmpty) sub) = true
  /- `classesNfs` -/
  cls_len : g.cls.length = Ms.length
  cls_ok : ∀ (c : Nat) (M M' : TargetMajor md), Ms[c]? = some M → g.cls[c]? = some M' →
    M' = { M with nfs := M'.nfs } ∧
    (∀ e ∈ M'.nfs, e ∈ tbl ∧ M.ctors.any (·.1.name == e.ctor) = true ∧
      ClassMatchJ J env p (cvTas.map (·.type)) M.pfvs M.lvls M.ds e.lvls e.ds) ∧
    (∀ e ∈ tbl, M.ctors.any (·.1.name == e.ctor) = true →
      e.lvls = M.lvls →
      M.ds.map (targetAbsMemo p.memberNames (p.lps.map .param)
          (targetHoles (cvTas.map (·.type)) M.pfvs.length)) =
        (e.ds.map (targetCanonParams M.pfvs)).map (targetAbsMemo p.memberNames (p.lps.map .param)
          (targetHoles (cvTas.map (·.type)) M.pfvs.length)) →
      e ∈ M'.nfs)
  /- `classesCtors` -/
  ctors_len : g.ctors.length = g.cls.length
  ctors_ok : ∀ (c : Nat) (M : TargetMajor md) (xs : List (ClassCtor md)),
    g.cls[c]? = some M → g.ctors[c]? = some xs →
    xs.length = M.ctors.length ∧
    ∀ (j : Nat) (cA : ConstantVal md × Nat) (x : ClassCtor md),
      M.ctors[j]? = some cA → xs[j]? = some x →
      ClassCtorJ J env p params auxList (cvTas.map (·.type)) tbl rd g.cls c cA x
  minors_count : (rd.slots.filter Ix.Kernel.ClassSlot.isMinor).length = (g.ctors.map List.length).sum
  /- `classFormerTy` -/
  formerTys_len : g.formerTys.length = g.cls.length
  formerTys_ok : ∀ (c : Nat) (M : TargetMajor md) (fT : Expr md),
    g.cls[c]? = some M → g.formerTys[c]? = some fT → ClassFormerTyR env cvTas M fT
  /- the generator -/
  g_nP : g.nP = p.nP
  g_params : g.params = params
  g_slots : g.slots = rd.slots
  g_elim : g.elim = structElimLevel p.elim p.large
  pre_ok : g.prefixBinders = some g.pre
  /- `classRecTysOk` -/
  cvGs_len : cvGs.length = p.recs.length
  recCls_len : rd.recCls.length = p.recs.length
  recTys_ok : ∀ (i : Nat) (rc : RecShape md) (cvRi : ConstantVal md) (c : Nat)
      (cvG : ConstantVal md),
    p.recs[i]? = some rc → cvRis[i]? = some cvRi → rd.recCls[i]? = some c → cvGs[i]? = some cvG →
    RecTyJ J env g p.k rc cvRi c cvG
  /- `classRecsRulesOk` in the bare recursor environment -/
  out_len : out.length = p.recs.length
  out_ok : ∀ (i : Nat) (cvG : ConstantVal md) (c : Nat)
      (entry : ConstantVal md × TargetMajor md × List (Expr md)),
    cvGs[i]? = some cvG → rd.recCls[i]? = some c → out[i]? = some entry →
    entry.1 = cvG ∧ entry.2.1 = g.cls.getD c default ∧
    entry.2.2.length = (g.ctors.getD c []).length ∧
    ∀ (j : Nat) (x : ClassCtor md) (rhs : Expr md),
      (g.ctors.getD c [])[j]? = some x → entry.2.2[j]? = some rhs →
      GenRuleJ J env (genRecEnvR p g.cls cvGs rd.recCls env) g (classRecOf rd.recCls cvGs)
        cvG c x rhs

theorem GenRecRunJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop} (hH : JudgeWHom J₁ W₁ J₂ W₂)
    {env : Env md} {p : BlockShape md} {nestedBit sub : Bool} {params : List (Expr md)}
    {tbl : List (NestCtorNf md)} {rd : ClassRead md} {Ms : List (TargetMajor md)}
    {auxList : List (AuxClassEntry md)} {cvTas : List (ConstantVal md)}
    {block : List (ConstantInfo md)} {g : ClassGen md} {cvGs cvRis : List (ConstantVal md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : GenRecRunJ J₁ env p nestedBit sub params tbl rd Ms auxList cvTas block g cvGs cvRis out) :
    GenRecRunJ J₂ env p nestedBit sub params tbl rd Ms auxList cvTas block g cvGs cvRis out where
  lps_ok := h.lps_ok
  names_unreserved := h.names_unreserved
  names_nodup := h.names_nodup
  split_ok := h.split_ok
  cvRis_len := h.cvRis_len
  cvRis_ok := fun i rc cvRi h1 h2 => (h.cvRis_ok i rc cvRi h1 h2).mapJW hH
  k_pos := h.k_pos
  elim_gate := h.elim_gate
  cls_len := h.cls_len
  cls_ok := fun c M M' h1 h2 =>
    let ⟨heq, hall, hseed⟩ := h.cls_ok c M M' h1 h2
    ⟨heq, (fun e he => let ⟨a, b, cm⟩ := hall e he; ⟨a, b, cm.mapJW hH⟩), hseed⟩
  ctors_len := h.ctors_len
  ctors_ok := fun c M xs h1 h2 =>
    let ⟨hl, hall⟩ := h.ctors_ok c M xs h1 h2
    ⟨hl, fun j cA x h3 h4 => (hall j cA x h3 h4).mapJW hH⟩
  minors_count := h.minors_count
  formerTys_len := h.formerTys_len
  formerTys_ok := h.formerTys_ok
  g_nP := h.g_nP
  g_params := h.g_params
  g_slots := h.g_slots
  g_elim := h.g_elim
  pre_ok := h.pre_ok
  cvGs_len := h.cvGs_len
  recCls_len := h.recCls_len
  recTys_ok := fun i rc cvRi c cvG h1 h2 h3 h4 => (h.recTys_ok i rc cvRi c cvG h1 h2 h3 h4).mapJW hH
  out_len := h.out_len
  out_ok := fun i cvG c entry h1 h2 h3 =>
    let ⟨e1, e2, e3, hall⟩ := h.out_ok i cvG c entry h1 h2 h3
    ⟨e1, e2, e3, fun j x rhs h4 h5 => (hall j x rhs h4 h5).mapJW hH⟩

/-! ## Stage `streamRecsCheck` (Gates G1/G6, `#645`) -/

/-- `streamRuleAgree ops (mkFEnv envR) _ _ lps s gen = .ok ()`: syntactically equal
modulo Géran, or annotated, typed and defeq to the generated rule in `envR`. -/
def RuleAgreeJ (J : Judgements md) (envR : Env md) (lps : List LevelParam) (s gen : Expr md) :
    Prop :=
  exprEqGeran s gen = true ∨
  (s.looseBVarsBounded 0 = true ∧ s.hasFvar = false ∧ s.allLevelParamsDefined lps = true ∧
    ∃ sA st gt : Expr md, J.annot envR 0 s sA ∧ sA.allLevelParamsDefined lps = true ∧
      sA.constsResolve envR = true ∧ J.infer envR 0 sA st ∧ J.infer envR 0 gen gt ∧
      J.defeq envR 0 st gt ∧ J.defeq envR 0 sA gen)

theorem RuleAgreeJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop} (hH : JudgeWHom J₁ W₁ J₂ W₂)
    {envR : Env md} {lps : List LevelParam} {s gen : Expr md}
    (h : RuleAgreeJ J₁ envR lps s gen) : RuleAgreeJ J₂ envR lps s gen := by
  rcases h with h | ⟨h1, h2, h3, sA, st, gt, h4, h5, h6, h7, h8, h9, h10⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3, sA, st, gt, hH.annot h4, h5, h6, hH.infer h7, hH.infer h8,
      hH.defeq h9, hH.defeq h10⟩

/-- **Stage `streamRecsCheck`** with
`streamRecsCheck ops (mkFEnv envR) p auxCount recs out = .ok ()`. -/
structure StreamRecsRunJ (J : Judgements md) (envR : Env md) (p : BlockShape md)
    (auxCount : Nat) (recs : List (RecShape md))
    (out : List (ConstantVal md × TargetMajor md × List (Expr md))) : Prop where
  len_eq : recs.length = out.length
  recs_ok : ∀ (i : Nat) (rc : RecShape md) (entry : ConstantVal md × TargetMajor md × List (Expr md)),
    recs[i]? = some rc → out[i]? = some entry →
    rc.rules.length = entry.2.1.ctors.length ∧
    rc.rules.length = entry.2.2.length ∧
    (∀ rl ∈ rc.rules, (rl.k && !recKExpected p auxCount entry.2.1.member) = false) ∧
    ∀ (j : Nat) (rl : RecRule md) (cA : ConstantVal md × Nat) (gen : Expr md),
      rc.rules[j]? = some rl → entry.2.1.ctors[j]? = some cA → entry.2.2[j]? = some gen →
      (rl.ctor == cA.1.name && rl.nfields == cA.2) = true ∧
      (rl.rhs.stripLams (rc.rP + rl.nfields)).isSome = true ∧
      RuleAgreeJ J envR entry.1.levelParams rl.rhs gen

theorem StreamRecsRunJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop} (hH : JudgeWHom J₁ W₁ J₂ W₂)
    {envR : Env md} {p : BlockShape md} {auxCount : Nat} {recs : List (RecShape md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : StreamRecsRunJ J₁ envR p auxCount recs out) : StreamRecsRunJ J₂ envR p auxCount recs out where
  len_eq := h.len_eq
  recs_ok := fun i rc entry h1 h2 =>
    let ⟨l1, l2, hk, hall⟩ := h.recs_ok i rc entry h1 h2
    ⟨l1, l2, hk, fun j rl cA gen h3 h4 h5 =>
      let ⟨a, b, c⟩ := hall j rl cA gen h3 h4 h5
      ⟨a, b, c.mapJW hH⟩⟩

/-! ## The bundled recursor stage -/

/-- **The uniform installer's recursor stage** at the pass environment `env₁`:
classes at `env₁`, the generated family at `consBlockCtors nP ctorsAs env₁`, the
stream recursors at the bare recursor environment. -/
structure UniformRecsRunJ (J : Judgements md) (env₁ : Env md) (p : BlockShape md)
    (nestedBit sub : Bool) (params : List (Expr md))
    (ctorsAs : List (List (ConstantVal md × Nat))) (tbl : List (NestCtorNf md))
    (cvTas : List (ConstantVal md)) (block : List (ConstantInfo md)) (rd : ClassRead md)
    (Ms : List (TargetMajor md)) (auxList : List (AuxClassEntry md)) (g : ClassGen md)
    (cvGs cvRis : List (ConstantVal md))
    (out : List (ConstantVal md × TargetMajor md × List (Expr md))) : Prop where
  classes : ClassesRunJ J env₁ p params ctorsAs rd Ms auxList
  gen : GenRecRunJ J (consBlockCtors p.nP ctorsAs env₁) p nestedBit sub params tbl rd Ms auxList
    cvTas block g cvGs cvRis out
  stream : StreamRecsRunJ J (genRecEnvR p g.cls cvGs rd.recCls (consBlockCtors p.nP ctorsAs env₁))
    p auxList.length p.recs out

theorem UniformRecsRunJ.mapJW {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop} (hH : JudgeWHom J₁ W₁ J₂ W₂)
    {env₁ : Env md} {p : BlockShape md} {nestedBit sub : Bool} {params : List (Expr md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {tbl : List (NestCtorNf md)}
    {cvTas : List (ConstantVal md)} {block : List (ConstantInfo md)} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {auxList : List (AuxClassEntry md)} {g : ClassGen md}
    {cvGs cvRis : List (ConstantVal md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : UniformRecsRunJ J₁ env₁ p nestedBit sub params ctorsAs tbl cvTas block rd Ms auxList g
      cvGs cvRis out) :
    UniformRecsRunJ J₂ env₁ p nestedBit sub params ctorsAs tbl cvTas block rd Ms auxList g
      cvGs cvRis out where
  classes := h.classes.mapJW hH
  gen := h.gen.mapJW hH
  stream := h.stream.mapJW hH

end Ix.Kernel.Semantics
