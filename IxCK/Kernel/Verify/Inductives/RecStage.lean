module

public import IxCK.Kernel.Verify.Inductives.BlockRecRun
import IxCK.Kernel.Verify.ProjSlots
import IxCK.Kernel.Verify.CheckerF
public import IxCK.Kernel.Rules.Rel
public import IxCK.Kernel.Verify.Inductives.BlockWF
import IxCK.Kernel.Verify.Inductives.NestedRuleSyn
import IxCK.Kernel.Verify.Inductives.DirectGen

public section

/-!
# The recursor stage's KIND-FREE facts

The recursor stage is the generated one (`genRecCheck` at the
constructors' index, `recStage_of_gen`, `Model/Inductives/GenRecStage.lean`).
Every proof about the stage reads ONE record of what the stage
guarantees about the family it stores — `RecStage` — and never unfolds
it:

* the records' pins (the level parameters, the reserved names, the
  name set);
* per recursor, stage (b)'s entry (`RecTyEntry`, the type checked
  against its MAJOR member: the former's parameters, the major at the
  index binders, the conclusion's sort), and the family's agreements
  (`RecFamFacts`: the counting guard, the elimination-level pin, the
  index domains, the shared rule prefix);
* the stored family's shape (lengths, the bridge from the checked
  constants to the stored ones, each recursor's constructors);
* per rule, the rule's λ-TOWER (`RuleTower`: annotated, resolved,
  typed at the rule-less recursors' environment, its binders the
  recursor's prefix and the constructor's fields, binder by binder).

Nothing here names a field kind or an `ih` frame: those belong to the
check's own records (`TargetRuleRun`), which the model reads for the
rule contract.  The record is produced from the target check's run
(`recStage_of_targetG`).
-/

namespace Ix.Kernel

variable {md : Mode}


/-- The rule-less recursors' index at the pure index is the pure one. -/
theorem consBlockRecsBareF_mkFEnv (p : (BlockShape md)) :
    ∀ (m : Nat) (cvRas : List ((ConstantVal md) × Nat)) (env : (Env md)),
      consBlockRecsBareF p m cvRas (mkFEnv env) = mkFEnv (consBlockRecsBare p m cvRas env)
  | _, [], _ => rfl
  | m, (cvRa, nIdx) :: rest, env => by
    simp only [consBlockRecsBareF, consBlockRecsBare, push_mkFEnv]
    exact consBlockRecsBareF_mkFEnv p (m + 1) rest _

/-! ## The records -/

/-- **One rule's λ-tower, as checked**: the stream's right-hand side
`rhs` annotated into `out` (the STORED rule) at the rule-less recursors'
environment `envR`, typed there, its λ-tower compared binder by binder
with the recursor type's prefix and the constructor's fields at the
constructors' environment `envT`. -/
structure RuleTower (ops : CheckerOps md (CheckM md)) (envR envT : (Env md)) (p : (BlockShape md))
    (recTys : List (Expr md)) (ri : Nat) (cvR : (ConstantVal md)) (cA : (ConstantVal md) × Nat)
    (rhs out : (Expr md)) : Type where
  recTy : (Expr md)
  tyR : (Expr md)
  rbs : List ((Expr md) × BinderMeta)
  body : (Expr md)
  fvsPref : List (Expr md)
  oPref : (Expr md)
  cpref : List (Expr md)
  crest : (Expr md)
  fvsF : List (Expr md)
  cbody : (Expr md)
  ldoms : List (Expr md)
  lrest : (Expr md)
  concl : (Expr md)
  hrecTy : recTys[ri]? = some recTy
  hbv : rhs.looseBVarsBounded 0 = true
  hfv : rhs.hasFvar = false
  hann : ops.annotate envR 0 rhs = .ok out
  hlp : out.allLevelParamsDefined cvR.levelParams = true
  hres : out.constsResolve envR = true
  htyR : ops.inferType envR 0 out = .ok tyR
  hstrip : Expr.stripLams (p.rulePrefixAt ri + cA.2) out = some (rbs, body)
  hpw : ∀ b ∈ rbs, b.2.pw = Level.zeronessOf (structElimLevel p.elim p.large)
  hpref : openPisAtFvars (p.rulePrefixAt ri) recTy 0 = some (fvsPref, oPref)
  hcpar : Expr.instPisAt (fvsPref.take p.nP) cA.1.type = some (cpref, crest)
  hfld : openPisAtFvars cA.2 crest (p.rulePrefixAt ri) = some (fvsF, cbody)
  hlams : Expr.instLamsAt (fvsPref ++ fvsF) out = some (ldoms, lrest)
  /-- the λ-domains resolve at the constructors' environment -/
  hldomsRes : ∀ t ∈ ldoms, t.constsResolve envT = true
  hG2len : ((fvsPref ++ fvsF).map Expr.fvarTypeD).length = ldoms.length
  hG2 : ∀ l, l < ((fvsPref ++ fvsF).map Expr.fvarTypeD).length →
    ops.isDefEq envT (p.rulePrefixAt ri + cA.2)
      (((fvsPref ++ fvsF).map Expr.fvarTypeD).getD l default) (ldoms.getD l default) = .ok true
  /-- the recursor's conclusion at the prefix, the constructor's result
  indices and the constructed element -/
  hconcl : Expr.instPisAtLift
      (fvsPref ++ cbody.getAppArgs.drop p.nP ++
        [Expr.mkAppN (.const cA.1.name (p.lps.map .param)) (fvsPref.take p.nP ++ fvsF)])
      recTy = some concl

/-- **One rule's stored right-hand side, at ANY major**: `out`, stored
at the rule-less recursors' environment `envR` — closed, its level
parameters the recursor's, its constants resolved and its type derived
there (`Rules.Infer` at the full grade), and no `.proj` node at an empty
table slot.  The stream's rule
annotated (`RuleOutOk.of_annotate`) or a generated rule stored as
generated. -/
structure RuleOutOk (ops : CheckerOps md (CheckM md)) (envR : (Env md)) (cvR : (ConstantVal md))
    (out : (Expr md)) : Prop where
  hbv : out.looseBVarsBounded 0 = true
  hfv : out.hasFvar = false
  hlp : out.allLevelParamsDefined cvR.levelParams = true
  hres : out.constsResolve envR = true
  htyR : ∃ tyR, Rules.Infer envR .full 0 out tyR
  hnoProj : ∀ (T : Key md) (i : Nat), envR.findProj? T i = none → Expr.NoProjAt T i out

namespace RuleOutOk

variable {ops : CheckerOps md (CheckM md)} {envR : (Env md)} {cvR : (ConstantVal md)} {rhs out : (Expr md)}

end RuleOutOk

/-- **The recursor records' pins at a block with auxiliary recursors**:
the name set is pinned at the MEMBER-targeting records
(`rc.tgt < k`) only — what `targetRecPins` checks at every block. -/
structure RecPinsF (p : (BlockShape md)) : Prop where
  lps : blockRecLpsOk p = true
  unreserved : blockRecNamesUnreserved p = true
  nameSet : blockRecNameSetOk { p with recs := p.recs.filter fun rc => rc.tgt < p.k } = true
  /-- the member recursors eliminate the members one each, in member order -/
  ownOrder : (p.recs.filter fun rc => rc.tgt < p.k).map (·.tgt) = List.range p.k
  /-- where keys are names (Source mode), every recursor is named as Lean names it -/
  leanKeys : blockRecLeanKeysOk p = true
  /-- the family's keys are distinct -/
  nodup : (p.recs.map (·.cvR.name)).Nodup

/-- **The family's rule prefix, shared SYNTACTICALLY** (a generated
family): every recursor type, opened at the first recursor's rule
prefix, has the first recursor's opened binder domains, and every
recursor's prefix has that length. -/
@[expose] def RecPrefixSame (p : (BlockShape md)) (cvRs : List (ConstantVal md)) : Prop :=
  ∀ cv0, cvRs[0]? = some cv0 → ∃ (fvs0 : List (Expr md)) (o0 : (Expr md)),
    openPisAtFvars (p.rulePrefixAt 0) cv0.type 0 = some (fvs0, o0) ∧
    ∀ (i : Nat) (cv : (ConstantVal md)), cvRs[i]? = some cv →
      p.rulePrefixAt i = p.rulePrefixAt 0 ∧
      ∃ (fvs : List (Expr md)) (o : (Expr md)),
        openPisAtFvars (p.rulePrefixAt 0) cv.type 0 = some (fvs, o) ∧
        fvs.map Expr.fvarTypeD = fvs0.map Expr.fvarTypeD

/-- **The family's agreements**, over stage (b)'s list: the counting
half of the elimination guard, the elimination-level PIN, the index
binder domains (each recursor's against its major member's index
telescope) and the shared rule prefix. -/
structure RecFamFacts (ops : CheckerOps md (CheckM md)) (env : (Env md)) (p : (BlockShape md))
    (cvTas : List (ConstantVal md)) (cvRus : List ((ConstantVal md) × Nat × Level))
    (mem : Nat → Prop) : Prop where
  /-- the block declares a family -/
  k_pos : 0 < p.k
  /-- the counting half of the elimination guard -/
  small : blockLargeElimAllowed p false = true ∨
    ∀ u ∈ cvRus.map (·.2.2), Level.isEquiv u Level.zero = some true
  /-- the elimination-level PIN -/
  pin : ∀ u ∈ cvRus.map (·.2.2),
    Level.isEquiv u (structElimLevel p.elim p.large) = some true
  /-- the index binder domains -/
  idxDoms : ∀ i, i < cvRus.length → mem i → ∃ (cvR : (ConstantVal md)) (nIdx : Nat) (u : Level)
      (cvTa : (ConstantVal md)) (fvs tfvs : List (Expr md)) (concl trest : (Expr md)),
    cvRus[i]? = some (cvR, nIdx, u) ∧
    cvTas[p.recTgtAt i]? = some cvTa ∧
    openPisAtFvars (p.majorIdxAt i + 1) cvR.type 0 = some (fvs, concl) ∧
    openPisParamsIdx p.nP nIdx (p.rulePrefixAt i) cvTa.type = some (tfvs, trest) ∧
    ((tfvs.drop p.nP).map Expr.fvarTypeD).length
      = (((fvs.drop (p.rulePrefixAt i)).take nIdx).map Expr.fvarTypeD).length ∧
    ∀ q, q < ((tfvs.drop p.nP).map Expr.fvarTypeD).length →
      ops.isDefEq env (p.majorIdxAt i)
        (((tfvs.drop p.nP).map Expr.fvarTypeD).getD q default)
        ((((fvs.drop (p.rulePrefixAt i)).take nIdx).map Expr.fvarTypeD).getD q default)
        = .ok true
  /-- the shared rule prefix, shared syntactically (a generated family) -/
  prefixAgree : RecPrefixSame p (cvRus.map (·.1))

/-- **The recursor stage, as checked** — its kind-free facts.  `env` is
the constructors' environment, `rs` the stored family (install format).
`mem` says at which recursors the MAJOR is a member of
the block: the member-shaped facts (`tyEntry`, `ctorsAt`, `ruleTower`,
the index domains) are recorded there only; everything else holds at
every recursor, an auxiliary one (an outside major) included.
`RecStageOk` is the case `mem := fun _ => True`. -/
structure RecStage (ops : CheckerOps md (CheckM md)) (env : (Env md)) (p : (BlockParts md))
    (cvTas : List (ConstantVal md)) (ctorsAs : List (List ((ConstantVal md) × Nat)))
    (rs : List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)))
    (mem : Nat → Prop) : Type where
  /-- stage (b)'s list: the checked constant, its major's index count,
  its conclusion's sort -/
  cvRus : List ((ConstantVal md) × Nat × Level)
  /-- (a) the records' pins -/
  pins : RecPinsF p.toBlockShape
  /-- (b') the family's agreements -/
  fam : RecFamFacts ops env p.toBlockShape cvTas cvRus mem
  lenT : cvRus.length = p.recs.length
  len : rs.length = p.recs.length
  /-- the stored records are stage (b)'s -/
  stored : rs.map (fun r => (r.1, r.2.2.1)) = cvRus.map (fun q => (q.1, q.2.1))
  /-- (b) every recursor's type, at any major -/
  tyGen : ∀ i, i < p.recs.length → ∃ rc cvRi nIdx u, p.recs[i]? = some rc ∧
    cvRus[i]? = some (cvRi, nIdx, u) ∧
    Nonempty (RecTyGen ops env p.toBlockShape false i rc cvRi nIdx u)
  /-- (b) every MEMBER-major recursor's type -/
  tyEntry : ∀ i, i < p.recs.length → mem i → ∃ rc cvRi nIdx u, p.recs[i]? = some rc ∧
    cvRus[i]? = some (cvRi, nIdx, u) ∧
    Nonempty (RecTyEntry ops env p.toBlockShape false cvTas i rc cvRi nIdx u)
  /-- each stored recursor carries its member's constructors -/
  ctorsAt : ∀ (i : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
    mem i → rs[i]? = some r → ∃ ms, p.members[p.toBlockShape.recTgtAt i]? = some ms ∧
    ctorsAs[p.toBlockShape.recTgtAt i]? = some r.2.2.2 ∧ r.2.2.2.length = ms.ctors.length
  /-- one stored rule per constructor -/
  rulesLenAt : ∀ (i : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
    rs[i]? = some r → r.2.1.length = r.2.2.2.length
  /-- (c) every stored rule, annotated at the rule-less recursors -/
  ruleOut : ∀ (c : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)) (i : Nat)
    (rhs : (Expr md)), rs[c]? = some r → r.2.1[i]? = some rhs →
    ∃ rc, p.recs[c]? = some rc ∧
      RuleOutOk ops (consBlockRecsBare p.toBlockShape 0 (rs.map fun r => (r.1, r.2.2.1)) env)
        rc.cvR rhs
  /-- (c) every stored MEMBER-major rule's λ-tower -/
  ruleTower : ∀ (c : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)) (i : Nat)
    (cA : (ConstantVal md) × Nat) (rhs : (Expr md)), mem c →
    rs[c]? = some r → r.2.2.2[i]? = some cA → r.2.1[i]? = some rhs →
    ∃ rc rhs0, p.recs[c]? = some rc ∧ rc.rhss[i]? = some rhs0 ∧
      Nonempty (RuleTower ops
        (consBlockRecsBare p.toBlockShape 0 (rs.map fun r => (r.1, r.2.2.1)) env) env
        p.toBlockShape (rs.map (·.1.type)) c rc.cvR cA rhs0 rhs)

/-- The stage's facts at the member-major recursors `mem`, as a
proposition. -/
@[expose] def RecStageG (ops : CheckerOps md (CheckM md)) (env : (Env md)) (p : (BlockParts md))
    (cvTas : List (ConstantVal md)) (ctorsAs : List (List ((ConstantVal md) × Nat)))
    (rs : List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)))
    (mem : Nat → Prop) : Prop :=
  Nonempty (RecStage ops env p cvTas ctorsAs rs mem)

namespace RecStage

variable {ops : CheckerOps md (CheckM md)} {env : (Env md)} {p : (BlockParts md)} {cvTas : List (ConstantVal md)}
  {ctorsAs : List (List ((ConstantVal md) × Nat))}
  {rs : List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat))} {mem : Nat → Prop}

/-- **The bridge at an index**: stage (b)'s entry at a stored
recursor is its checked constant, with the same index count. -/
theorem stored_at (R : RecStage ops env p cvTas ctorsAs rs mem) {i : Nat}
    {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)} (hr : rs[i]? = some r) :
    ∃ u, R.cvRus[i]? = some (r.1, r.2.2.1, u) := by
  have hil : i < R.cvRus.length := by
    rw [R.lenT, ← R.len]; exact (List.getElem?_eq_some_iff.mp hr).1
  refine ⟨R.cvRus[i].2.2, ?_⟩
  have h := congrArg (·[i]?) R.stored
  simp only [List.getElem?_map, hr, List.getElem?_eq_getElem hil, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at h
  rw [List.getElem?_eq_getElem hil, h.1, h.2]

/-- **Every constructor has its rule.** -/
theorem rulesLen (R : RecStage ops env p cvTas ctorsAs rs mem)
    {c : Nat} {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)}
    (hr : rs[c]? = some r) : r.2.1.length = r.2.2.2.length :=
  R.rulesLenAt c r hr

/-- **Stage (b)'s major-free entry at a STORED recursor** (any major). -/
theorem tyGenAt (R : RecStage ops env p cvTas ctorsAs rs mem) {i : Nat}
    {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)} (hr : rs[i]? = some r) :
    ∃ rc u, p.recs[i]? = some rc ∧ R.cvRus[i]? = some (r.1, r.2.2.1, u) ∧
      Nonempty (RecTyGen ops env p.toBlockShape false i rc r.1 r.2.2.1 u) := by
  obtain ⟨u, hcu⟩ := R.stored_at hr
  have hil : i < p.recs.length := by rw [← R.len]; exact (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨rc, cvRi, nIdx, u', hrc, hcu', ⟨E⟩⟩ := R.tyGen i hil
  rw [hcu] at hcu'
  obtain ⟨rfl, rfl, rfl⟩ : r.1 = cvRi ∧ r.2.2.1 = nIdx ∧ u = u' := by
    simpa using hcu'
  exact ⟨rc, u, hrc, hcu, ⟨E⟩⟩

/-- **A stored rule is annotated at the rule-less recursors** (any major). -/
theorem ruleOutOf (R : RecStage ops env p cvTas ctorsAs rs mem)
    {c : Nat} {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)}
    (hr : rs[c]? = some r) {rhs : (Expr md)} (hrhs : rhs ∈ r.2.1) :
    ∃ (i : Nat) (rc : (RecShape md)),
      r.2.1[i]? = some rhs ∧ p.recs[c]? = some rc ∧
      RuleOutOk ops (consBlockRecsBare p.toBlockShape 0 (rs.map fun r => (r.1, r.2.2.1)) env)
        rc.cvR rhs := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hrhs
  obtain ⟨rc, hrc, hQ⟩ := R.ruleOut c r i rhs hr hi
  exact ⟨i, rc, hi, hrc, hQ⟩

end RecStage

/-! ## The base inversions, read off the record -/

section Base

variable {ops : CheckerOps md (CheckM md)} {env : (Env md)} {p : (BlockParts md)} {cvTas : List (ConstantVal md)}
  {ctorsAs : List (List ((ConstantVal md) × Nat))}
  {rs : List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat))}


/-- **Stage (b)'s major-free record at a STORED recursor** (any major). -/
theorem recStageG_tyGen {mem : Nat → Prop} (h : RecStageG ops env p cvTas ctorsAs rs mem)
    {i : Nat} {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)}
    (hr : rs[i]? = some r) :
    ∃ rc u, p.recs[i]? = some rc ∧
      Nonempty (RecTyGen ops env p.toBlockShape false i rc r.1 r.2.2.1 u) := by
  obtain ⟨R⟩ := h
  obtain ⟨rc, u, hrc, -, E⟩ := R.tyGenAt hr
  exact ⟨rc, u, hrc, E⟩

/-- **The CHECK's own well-formedness contract**: every stored
recursor type is a CHECKED constant's, and every stored rule is the
ANNOTATED stream right-hand side, scoped at the BARE-`k` environment. -/
theorem recStage_facts {mem : Nat → Prop} (h : RecStageG ops env p cvTas ctorsAs rs mem) :
    ∀ r ∈ rs, r.1.type.hasFvar = false ∧
      r.1.type.allLevelParamsDefined r.1.levelParams = true ∧
      r.1.type.constsResolve env = true ∧
      r.1.type.looseBVarsBounded 0 = true ∧
      ∀ rhs ∈ r.2.1, rhs.hasFvar = false ∧
        rhs.allLevelParamsDefined r.1.levelParams = true ∧
        rhs.constsResolve
          (consBlockRecsBare p.toBlockShape 0 (rs.map fun r => (r.1, r.2.2.1)) env) = true ∧
        rhs.looseBVarsBounded 0 = true := by
  obtain ⟨R⟩ := h
  intro r hr
  obtain ⟨c, hc⟩ := List.getElem?_of_mem hr
  obtain ⟨rc, u, hrc, -, ⟨E⟩⟩ := R.tyGenAt hc
  refine ⟨E.hcv.noFvar, E.hcv.lpsDef, E.hcv.resolves, E.hcv.bounded, fun rhs hrhs => ?_⟩
  obtain ⟨i, rc', -, hrc', Q⟩ := R.ruleOutOf hc hrhs
  obtain rfl := Option.some.inj (hrc.symm.trans hrc')
  exact ⟨Q.hfv, by rw [E.lps_eq]; exact Q.hlp, Q.hres, Q.hbv⟩

/-- **The CHECK's stored recursors take no guarded name.** -/
theorem recStage_reserved {mem : Nat → Prop} (h : RecStageG ops env p cvTas ctorsAs rs mem) :
    ∀ r ∈ rs, reservedRecName r.1.name = false := by
  obtain ⟨R⟩ := h
  intro r hr
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
  obtain ⟨rc, u, hrc, -, ⟨E⟩⟩ := R.tyGenAt hi
  rw [E.name_eq]
  have := List.all_eq_true.mp R.pins.unreserved rc (List.mem_of_getElem? hrc)
  exact eq_of_beq (by simpa using this)


/-- The stage's recursor names: the pins at the member-targeting
records. -/
theorem recStageG_recNames {mem : Nat → Prop} (h : RecStageG ops env p cvTas ctorsAs rs mem) :
    RecPinsF p.toBlockShape ∧ rs.length = p.recs.length ∧
    ∀ i, i < p.recs.length → ∃ rc r, p.recs[i]? = some rc ∧ rs[i]? = some r ∧
      r.1.name = rc.cvR.name ∧
      (∃ cv0, cv0.name = rc.cvR.name ∧ cv0.levelParams = rc.cvR.levelParams ∧
        ConstChecked ops env cv0 r.1) ∧
      p.nP ≤ p.toBlockShape.rulePrefixAt i ∧
      ∃ nIdx, p.toBlockShape.majorIdxAt i = p.toBlockShape.rulePrefixAt i + nIdx := by
  obtain ⟨R⟩ := h
  refine ⟨R.pins, R.len, fun i hil => ?_⟩
  have hi' : i < rs.length := by rw [R.len]; exact hil
  have hr : rs[i]? = some rs[i] := List.getElem?_eq_getElem hi'
  obtain ⟨rc, u, hrc, -, ⟨E⟩⟩ := R.tyGenAt hr
  exact ⟨rc, _, hrc, hr, E.name_eq, ⟨E.cv0, E.hcv0.1, E.hcv0.2, E.hcv⟩, E.nP_le, _, E.mI_eq⟩

/-- **The stored recursors' name facts and `hnoTy`**, from the
per-recursor check (`ConstChecked`): freshness at the constructors'
environment, the two name guards, and no `.proj` node of the stored type
at an empty table slot. -/
theorem recStage_cvFacts {mem : Nat → Prop} (h : RecStageG ops env p cvTas ctorsAs rs mem) :
    ∀ r ∈ rs,
      env.find? r.1.name = none ∧
      reservedBasisNames.contains r.1.name = false ∧
      r.1.name.isProjFnShape = false ∧
      ∀ (T : Key md) (i : Nat), env.findProj? T i = none → Expr.NoProjAt T i r.1.type := by
  obtain ⟨-, hlenR, hall⟩ := recStageG_recNames h
  intro r hr
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
  have hil : i < p.recs.length := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    omega
  obtain ⟨rc, r', hrc, hr', hname, ⟨cv0, hn0, -, hcv⟩, -, -⟩ := hall i hil
  obtain rfl := Option.some.inj (hi.symm.trans hr')
  have hname' : r.1.name = cv0.name := by rw [hname, hn0]
  refine ⟨by rw [hname']; exact hcv.fresh, by rw [hname']; exact hcv.unreserved,
    by rw [hname']; exact hcv.notProjShape, fun T i hslot => hcv.noProj T i hslot⟩

end Base

/-! ## The producer: the target check's run -/

section Producer

variable {ops : CheckerOps md (CheckM md)} {env : (Env md)} {p : (BlockParts md)} {block : List (ConstantInfo md)}
  {cvTas : List (ConstantVal md)} {ctorsAs : List (List ((ConstantVal md) × Nat))}
  {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}

/-- `targetRecPins`, inverted. -/
theorem targetRecPins_inv {q : (BlockShape md)}
    (h : targetRecPins (m := CheckM md) q block = .ok ()) : RecPinsF q := by
  unfold targetRecPins at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  by_cases h1 : blockRecLpsOk q = true
  case neg => simp only [h1] at h; exact nomatch h
  by_cases h2 : blockRecNamesUnreserved q = true
  case neg => simp only [h1, h2] at h; exact nomatch h
  by_cases h3 : blockRecNameSetOk { q with recs := q.recs.filter fun rc => rc.tgt < q.k } = true
  case neg => simp only [h1, h2, h3] at h; exact nomatch h
  by_cases h4 : ((q.recs.filter fun rc => rc.tgt < q.k).map (·.tgt) == List.range q.k) = true
  case neg => simp only [h1, h2, h3, h4] at h; exact nomatch h
  by_cases h5 : blockRecLeanKeysOk q = true
  case neg => simp only [h1, h2, h3, h4, h5] at h; exact nomatch h
  by_cases h6 : (q.recs.map (·.cvR.name)).Nodup
  case neg => simp only [h1, h2, h3, h4, h5, h6] at h; exact nomatch h
  exact ⟨h1, h2, h3, eq_of_beq h4, h5, h6⟩

/-- `targetRecPins`, inverted at the stream's split: as many formers as
members, one record per recursor, and the constructors in the stream's order
the members' in block order. -/
theorem targetRecPins_split {q : (BlockShape md)}
    (h : targetRecPins (m := CheckM md) q block = .ok ()) :
    ∃ cvTs cs rs, blockSplit block = some (cvTs, cs, rs) ∧ cvTs.length = q.k ∧
      rs.length = q.recs.length ∧ q.allCtors.map (·.1.name) = cs.map (·.1.name) := by
  unfold targetRecPins at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  by_cases h1 : blockRecLpsOk q = true
  case neg => simp only [h1] at h; exact nomatch h
  by_cases h2 : blockRecNamesUnreserved q = true
  case neg => simp only [h1, h2] at h; exact nomatch h
  by_cases h3 : blockRecNameSetOk { q with recs := q.recs.filter fun rc => rc.tgt < q.k } = true
  case neg => simp only [h1, h2, h3] at h; exact nomatch h
  by_cases h4 : ((q.recs.filter fun rc => rc.tgt < q.k).map (·.tgt) == List.range q.k) = true
  case neg => simp only [h1, h2, h3, h4] at h; exact nomatch h
  by_cases h5 : blockRecLeanKeysOk q = true
  case neg => simp only [h1, h2, h3, h4, h5] at h; exact nomatch h
  by_cases h6 : (q.recs.map (·.cvR.name)).Nodup
  case neg => simp only [h1, h2, h3, h4, h5, h6] at h; exact nomatch h
  simp only [h1, h2, h3, h4, h5, h6] at h
  cases hsp : blockSplit block with
  | none => simp only [hsp] at h; exact nomatch h
  | some sp =>
    obtain ⟨cvTs, cs, rs⟩ := sp
    simp only [hsp] at h
    by_cases h7 : (cvTs.length == q.k && rs.length == q.recs.length &&
        q.allCtors.map (·.1.name) == cs.map (·.1.name)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at h7
      exact ⟨cvTs, cs, rs, rfl, h7.1.1, h7.1.2, h7.2⟩
    · simp only [h7] at h; exact nomatch h

/-- Recursor `i`'s record readings. -/
theorem recShape_at {q : (BlockShape md)} {i : Nat} {rc : (RecShape md)} (hrc : q.recs[i]? = some rc) :
    q.recTgtAt i = rc.tgt ∧ q.majorIdxAt i = rc.mI ∧ q.rulePrefixAt i = rc.rP := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [BlockShape.recTgtAt, BlockShape.majorIdxAt, BlockShape.rulePrefixAt,
      List.getD_eq_getElem?_getD, hrc, Option.getD_some]

/-- The large-elimination guard at a nested block implies the plain one. -/
theorem blockLargeElimAllowed_plain {q : (BlockShape md)} {nested : Bool}
    (h : blockLargeElimAllowed q nested = true) : blockLargeElimAllowed q false = true := by
  cases nested
  · exact h
  · simp only [blockLargeElimAllowed, Bool.or_eq_true, Bool.and_eq_true, Bool.not_true,
      Bool.false_eq_true, and_false, false_and, or_false] at h
    simp [blockLargeElimAllowed, h]

end Producer

/-! ## The cons at the majors, generic in the rules

`consBlockRecsT` is the generic cons `consBlockRecsR` (`BlockWF.lean`) at
`tgtRulesR`: each recursor's rules at ITS major, read off the absolute
position. -/

/-- The install's rules function: each recursor's stored rules
at its major `Ms m` (`tgtStoredRules`). -/
@[expose] def tgtRulesR (find? : Key md → Option (ConstantInfo md)) (resolves : (Expr md) → Bool)
    (q : (BlockShape md)) (Ms : Nat → (TargetMajor md)) :
    Nat → (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat) → List (RecRule md) :=
  fun m r => tgtStoredRules find? resolves r.1 (q.majorIdxAt m) (q.rulePrefixAt m) (Ms m) r.2.1

/-- The checked majors by absolute position. -/
@[expose] def tgtMajorsOf (out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) :
    Nat → (TargetMajor md) :=
  fun m => (out.getD m default).2.1

/-- `consBlockRecsT` is the generic cons at `tgtRulesR`, from any start. -/
theorem consBlockRecsT_eq_R_gen (find? : Key md → Option (ConstantInfo md)) (resolves : (Expr md) → Bool)
    (q : (BlockShape md)) (Ms : Nat → (TargetMajor md)) :
    ∀ (m : Nat) (out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) (env : (Env md)),
      (∀ (i : Nat) (t : (ConstantVal md) × (TargetMajor md) × List (Expr md)), out[i]? = some t →
        Ms (m + i) = t.2.1) →
      consBlockRecsT find? resolves q m out env
        = consBlockRecsR (tgtRulesR find? resolves q Ms) q m (tgtRs out) env
  | _, [], _, _ => rfl
  | m, (cv, M, rhss) :: rest, env, hMs => by
    have h0 : Ms m = M := by simpa using hMs 0 _ rfl
    simp only [consBlockRecsT, tgtRs, List.map_cons, consBlockRecsR, tgtRulesR, h0]
    exact consBlockRecsT_eq_R_gen find? resolves q Ms (m + 1) rest _
      (fun i t ht => by
        have := hMs (i + 1) t (by simpa using ht)
        rwa [show m + (i + 1) = m + 1 + i by omega] at this)

/-- **`consBlockRecsT` is the generic cons at `tgtRulesR`.** -/
theorem consBlockRecsT_eq_R (find? : Key md → Option (ConstantInfo md)) (resolves : (Expr md) → Bool)
    (q : (BlockShape md)) (out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) (env : (Env md)) :
    consBlockRecsT find? resolves q 0 out env
      = consBlockRecsR (tgtRulesR find? resolves q (tgtMajorsOf out)) q 0 (tgtRs out) env :=
  consBlockRecsT_eq_R_gen find? resolves q _ 0 out env fun i t ht => by
    simp [tgtMajorsOf, List.getD_eq_getElem?_getD, ht]

/-- The install's firing at position `j`, constructor `cA`: `.nested` (or
`.inert`) as `auxRuleFireR` reads it at an OUTSIDE major, `sumRules`'
test (at the constructor's level parameters) at a member one. -/
@[expose] def tgtFireOf (resolves : (Expr md) → Bool) (q : (BlockShape md)) (Ms : Nat → (TargetMajor md))
    (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat))
    (cA : (ConstantVal md) × Nat) : (RecRuleFire md) :=
  match (Ms j).member with
  | none => auxRuleFireR resolves r.1 (q.majorIdxAt j) (q.rulePrefixAt j) (Ms j).nPc
  | some _ => if Expr.recRulePlain r.1.type (q.majorIdxAt j) (q.rulePrefixAt j) (Ms j).nPc
      cA.1.levelParams then .plain else .inert

/-- **A `.nested` firing is an outside major's reading**, with its
guards (`nestedRuleSyn_inv`): `EnvWF`'s clause at `resolves`. -/
theorem tgtFireOf_nested {resolves : (Expr md) → Bool} {q : (BlockShape md)} {Ms : Nat → (TargetMajor md)}
    {j : Nat} {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)}
    {cA : (ConstantVal md) × Nat} {lvls : List Level} {pins : List (Expr md)}
    (h : tgtFireOf resolves q Ms j r cA = .nested lvls pins) :
    q.rulePrefixAt j ≤ q.majorIdxAt j ∧
    (∀ l ∈ lvls, l.allParamsDefined r.1.levelParams = true) ∧
    (∀ pin ∈ pins, pin.hasFvar = false ∧
      pin.allLevelParamsDefined r.1.levelParams = true ∧
      resolves pin = true ∧
      pin.looseBVarsBounded (q.rulePrefixAt j) = true) ∧
    ∃ pre dom body bm D,
      r.1.type.stripPis (q.majorIdxAt j) = some (pre, .forallE dom body bm) ∧
      dom.getAppFn = .const D lvls ∧
      dom.getAppArgs =
        pins.map (Expr.liftLooseBVars (q.majorIdxAt j - q.rulePrefixAt j) 0) ++
          (List.range (q.majorIdxAt j - q.rulePrefixAt j)).map
            (fun i => Expr.bvar (q.majorIdxAt j - q.rulePrefixAt j - 1 - i)) := by
  unfold tgtFireOf at h
  split at h
  · simp only [auxRuleFireR] at h
    split at h
    · rename_i lvls' pins' hsyn
      injection h with h1 h2
      subst h1 h2
      obtain ⟨h1, h2, h3, pre, dom, body, bm, D, hs, hfn, hargs, -⟩ := nestedRuleSyn_inv hsyn
      exact ⟨h1, h2, h3, pre, dom, body, bm, D, hs, hfn, hargs⟩
    · exact nomatch h
  · split at h <;> exact nomatch h

/-- **At an outside major the stored rules carry no K bit.** -/
theorem tgtStoredRules_k_of_outside {find? : Key md → Option (ConstantInfo md)}
    {resolves : (Expr md) → Bool} {cv : ConstantVal md} {mI rP : Nat} {M : TargetMajor md}
    {rhss : List (Expr md)} (hM : M.member = none) {rl : RecRule md}
    (hrl : rl ∈ tgtStoredRules find? resolves cv mI rP M rhss) : rl.k = false := by
  simp only [tgtStoredRules, hM, List.mem_map] at hrl
  obtain ⟨_, -, rfl⟩ := hrl
  rfl

/-- At a member major the stored rules are `sumRules`' own. -/
theorem tgtStoredRules_of_member {find? : Key md → Option (ConstantInfo md)}
    {resolves : (Expr md) → Bool} {cv : ConstantVal md} {mI rP : Nat} {M : TargetMajor md}
    {rhss : List (Expr md)} {m : Nat} (hM : M.member = some m) :
    tgtStoredRules find? resolves cv mI rP M rhss
      = sumRules find? cv.name M.nPc mI rP cv.type M.ctors rhss := by
  simp only [tgtStoredRules, hM]

/-- **A rule of the shape at a masked position has no K bit.** -/
theorem RecRulesShape.k_eq_false {find? : Key md → Option (ConstantInfo md)}
    {R : Nat → (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat) → List (RecRule md)}
    {rs : List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat))}
    {nPc : Nat → Nat}
    {fireOf : Nat → (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat) →
      (ConstantVal md) × Nat → (RecRuleFire md)}
    {kOff : Nat → Bool} (h : RecRulesShape find? R rs nPc fireOf kOff)
    {j : Nat} {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)}
    (hr : rs[j]? = some r) {rl : RecRule md} (hrl : rl ∈ R j r) (hk : kOff j = true) :
    rl.k = false := by
  obtain ⟨i, cA, rhs, -, -, rfl⟩ := h j r hr rl hrl
  simp [hk]

/-- **A set K bit of a rule of the shape is the lookup's verdict.** -/
theorem RecRulesShape.k_true {find? : Key md → Option (ConstantInfo md)}
    {R : Nat → (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat) → List (RecRule md)}
    {rs : List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat))}
    {nPc : Nat → Nat}
    {fireOf : Nat → (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat) →
      (ConstantVal md) × Nat → (RecRuleFire md)}
    {kOff : Nat → Bool} (h : RecRulesShape find? R rs nPc fireOf kOff)
    {j : Nat} {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)}
    (hr : rs[j]? = some r) {rl : RecRule md} (hrl : rl ∈ R j r) (hk : rl.k = true) :
    recRuleKOf find? rl.ctor = true := by
  obtain ⟨i, cA, rhs, -, -, rfl⟩ := h j r hr rl hrl
  have hk' : (!kOff j && recRuleKOf find? cA.1.name) = true := hk
  rw [Bool.and_eq_true] at hk'
  exact hk'.2

/-- **The install's rules have the shape**, at each major's
parameter count and `tgtFireOf`, with the K bit cleared at the outside
majors. -/
theorem recRulesShape_tgt (find? : Key md → Option (ConstantInfo md)) (resolves : (Expr md) → Bool)
    (q : (BlockShape md)) (out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) :
    RecRulesShape find? (tgtRulesR find? resolves q (tgtMajorsOf out)) (tgtRs out)
      (fun j => (tgtMajorsOf out j).nPc) (tgtFireOf resolves q (tgtMajorsOf out))
      (fun j => (tgtMajorsOf out j).member.isNone) := by
  intro j r hr rl hrl
  obtain ⟨t, ht, rfl⟩ : ∃ t, out[j]? = some t ∧ r = (t.1, t.2.2, t.2.1.nIdx, t.2.1.ctors) := by
    simp only [tgtRs, List.getElem?_map] at hr
    cases ho : out[j]? with
    | none => rw [ho] at hr; exact nomatch hr
    | some t => rw [ho] at hr; exact ⟨t, rfl, (Option.some.inj hr).symm⟩
  have hM : tgtMajorsOf out j = t.2.1 := by
    simp [tgtMajorsOf, List.getD_eq_getElem?_getD, ht]
  simp only [tgtRulesR, tgtStoredRules, hM] at hrl
  simp only [tgtFireOf, hM]
  cases hm : t.2.1.member with
  | some _ =>
    rw [hm] at hrl
    exact sumRules_getElem? hrl
  | none =>
    rw [hm] at hrl
    simp only [List.mem_map] at hrl
    obtain ⟨rl0, hrl0, rfl⟩ := hrl
    obtain ⟨i, cA, rhs, hcA, hrhs, rfl⟩ := sumRules_getElem? hrl0
    exact ⟨i, cA, rhs, hcA, hrhs, rfl⟩

end Ix.Kernel
