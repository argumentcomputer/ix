module

public import IxCK.Kernel.Model.Inductives.Uniform.PosDerivJ
public import IxCK.Kernel.Model.Inductives.Uniform.Tower
public import IxCK.Kernel.Model.Inductives.NativeJudge
import IxCK.Kernel.Semantics.DeclWeaken

@[expose] public section

/-!
# Restated rules-tier uniform block record (`UniformBlockRecord`)

100% strictly additive specification and rules-tier acceptance record for an
arbitrary `k`-member uniform inductive block over ANY `J : JudgementsW md`
(`rulesJW`, `rulesJNDW`, `runJW`):

* `UniformCtorSpec` / `UniformMemberSpec` / `UniformRecSpec` / `UniformBlockSpec`:
  syntax-level specification of the block's formers, constructors (with their
  carried normal-form table `domNfs`, `ords`, `resArgs` per `D13 §1.3`),
  recursors, and optional projection tables.
* `consUniformFormers` / `consUniformCtors` / `consUniformRecs` / `consUniformTables` /
  `consUniformBlock`: exact deterministic environment-extension spine.
* `UniformBlockRecord J env spec env₂`: the restated rules-tier block record
  carrying `ConstantValRunJ` checks, executed `exprMemberFree` scans, carried
  `PosTeleD J` derivations, recursor rule & rescue-bit checks, and table checks.
* `UniformBlockRecord.mapJ` (covariant transport along `JudgementsWHom`, e.g.
  `rulesJNDW → rulesJW` and `runJW → rulesJW`) and `UniformBlockRecord.weaken`
  (transport along `JudgementsWWeaken` + `EnvExt`).

Wave W9-2 (`w9-k3b-installer` and `w9-k3c-ixvma`) produces a `UniformBlockRecord`
from the kernel / IxVM-A uniform installer and feeds it directly into
`DeclBlockStep.declUniformBlockJ` / `declUniformBlock_rulesJW` /
`declUniformBlock_rulesJNDW`.
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam ConstantInfo ConstantVal
  IndCaps RecRule ProjEntry ProjTable EnvExt openPisAtFvars)

/-! ## Block specification (`UniformBlockSpec`) -/

/-- Specification of one constructor of a uniform inductive block, carrying its
single-run normal-form table (`ords`, `domNfs`, `resArgs`, per `D13 §1.3`). -/
structure UniformCtorSpec (md : Mode) where
  /-- Constructor header (`cv.type` is the annotated constructor type). -/
  cv : ConstantVal md
  /-- Raw (pre-annotation) constructor type for `ConstantValRunJ`. -/
  rawType : Expr md
  /-- Number of constructor fields. -/
  nF : Nat
  /-- Ordinary-field flags (length `nF`; U4 forbids non-ordinary fields from later use). -/
  ords : List Bool
  /-- Carried normal-form field domains (length `nF`, member-free). -/
  domNfs : List (Expr md)
  /-- Carried result index arguments (length `nIdx` of owning member, member-free & hole-free). -/
  resArgs : List (Expr md)
  /-- Opened constructor telescope at depth `ctx.hi = nP + k` (with params `0..nP-1`
  and member holes `nP..nP+k-1`). -/
  openedCur : Expr md
  deriving Inhabited

/-- Specification of one member inductive of a uniform block. -/
structure UniformMemberSpec (md : Mode) where
  /-- Member former header (`cv.type` is the annotated former type). -/
  cv : ConstantVal md
  /-- Raw (pre-annotation) former type for `ConstantValRunJ`. -/
  rawType : Expr md
  /-- Capability flags for this member (`eta`, `unit`, etc.). -/
  caps : IndCaps md
  /-- Number of indices of this member. -/
  nIdx : Nat
  /-- Universe bound for this member's index tuple. -/
  idxSort : Level
  /-- Constructors belonging to this member. -/
  ctors : List (UniformCtorSpec md)
  deriving Inhabited

/-- Specification of one recursor (member or auxiliary/nested class) of a uniform block. -/
structure UniformRecSpec (md : Mode) where
  /-- Recursor header (`cv.type` is the annotated recursor type). -/
  cv : ConstantVal md
  /-- Raw (pre-annotation) recursor type for `ConstantValRunJ`. -/
  rawType : Expr md
  /-- Major premise index. -/
  majorIdx : Nat
  /-- Number of recursor prefix parameters (`nP + numMotives + numMinors + nIdx`). -/
  numRecParams : Nat
  /-- Stored ι-rules. -/
  rules : List (RecRule md)
  deriving Inhabited

/-- Complete syntactic specification of a `k`-member uniform inductive block. -/
structure UniformBlockSpec (md : Mode) where
  /-- Shared level parameters of the block's members and constructors. -/
  lps : List LevelParam
  /-- Number of shared parameters `nP`. -/
  nP : Nat
  /-- Shared result sort level of the block's members. -/
  resSort : Level
  /-- Whether the block targets `Prop` (`Sort 0`). -/
  isProp : Bool
  /-- Whether subsingleton large elimination is enabled. -/
  largeElim : Bool
  /-- The `k` member formers and their constructors. -/
  members : List (UniformMemberSpec md)
  /-- The block's recursors (member recursors and any nested/auxiliary class recursors). -/
  recs : List (UniformRecSpec md)
  /-- Optional tower-backed projection tables for 1-constructor, 0-index structure members. -/
  tables : List (ProjTable md)

namespace UniformBlockSpec

/-- Number of members `k` in the block. -/
def k (spec : UniformBlockSpec md) : Nat := spec.members.length

/-- List of member former keys. -/
def memberNames (spec : UniformBlockSpec md) : List (Key md) :=
  spec.members.map (·.cv.name)

/-- List of member index counts. -/
def memberNIdxs (spec : UniformBlockSpec md) : List Nat :=
  spec.members.map (·.nIdx)

/-- Positivity context `PosCtx` derived from the block specification (root holes only). -/
def posCtx (spec : UniformBlockSpec md) : PosCtx md where
  names := spec.memberNames
  nP := spec.nP
  nIdxs := spec.memberNIdxs
  sort := some spec.resSort

/-- Positivity context `PosCtx` extended with flattened auxiliary container index arities. -/
def posCtxWith (spec : UniformBlockSpec md) (auxNIdxs : List Nat) : PosCtx md where
  names := spec.memberNames
  nP := spec.nP
  nIdxs := spec.memberNIdxs
  extraArs := auxNIdxs
  sort := some spec.resSort

/-- Flattened list of `(memberIndex, ctorIndex, ctorSpec)` entries in cons order. -/
def flatCtors (spec : UniformBlockSpec md) : List (Nat × Nat × UniformCtorSpec md) :=
  (spec.members.mapIdx fun m mem => mem.ctors.mapIdx fun j c => (m, j, c)).flatten

/-- Convert a member spec to its `.indInfo` `ConstantInfo`. -/
def memberInfo (mem : UniformMemberSpec md) : ConstantInfo md :=
  .indInfo mem.cv mem.caps

/-- Convert a constructor spec to its `.ctorInfo` `ConstantInfo`. -/
def ctorInfo (nP : Nat) (c : UniformCtorSpec md) : ConstantInfo md :=
  .ctorInfo c.cv nP c.nF

/-- Convert a recursor spec to its `.recInfo` `ConstantInfo`. -/
def recInfo (r : UniformRecSpec md) : ConstantInfo md :=
  .recInfo r.cv r.majorIdx r.numRecParams r.rules

/-- Convert a recursor spec to its bare (rule-less) `.recInfo` `ConstantInfo`
(for bare-recursor sibling resolution and rule checking). -/
def recInfoBare (r : UniformRecSpec md) : ConstantInfo md :=
  .recInfo r.cv r.majorIdx r.numRecParams []

end UniformBlockSpec

/-! ## Deterministic environment cons spine -/

/-- Cons a list of `ConstantInfo`s onto `env` (first element consed first, last element at head). -/
def consInfos (env : Env md) : List (ConstantInfo md) → Env md
  | [] => env
  | c :: cs => consInfos ⟨c :: env.consts⟩ cs

theorem consInfos_nil (env : Env md) : consInfos env [] = env := rfl

theorem consInfos_cons (env : Env md) (c : ConstantInfo md) (cs : List (ConstantInfo md)) :
    consInfos env (c :: cs) = consInfos ⟨c :: env.consts⟩ cs := rfl

theorem consInfos_append (env : Env md) (cs₁ cs₂ : List (ConstantInfo md)) :
    consInfos env (cs₁ ++ cs₂) = consInfos (consInfos env cs₁) cs₂ := by
  induction cs₁ generalizing env with
  | nil => rfl
  | cons c cs₁ ih => exact ih ⟨c :: env.consts⟩

/-- Cons bare (rule-less) recursors onto an arbitrary `env`. -/
def consRecsBare (recs : List (UniformRecSpec md)) (env : Env md) : Env md :=
  consInfos env (recs.map UniformBlockSpec.recInfoBare)

/-- Cons full recursors (with rules) onto an arbitrary `env`. -/
def consRecs (recs : List (UniformRecSpec md)) (env : Env md) : Env md :=
  consInfos env (recs.map UniformBlockSpec.recInfo)

/-- Stage 1 environment: all `k` member formers consed onto `env`. -/
def envAfterFormers (spec : UniformBlockSpec md) (env : Env md) : Env md :=
  consInfos env (spec.members.map UniformBlockSpec.memberInfo)

/-- Stage 2 environment: all constructors consed onto `envAfterFormers`. -/
def envAfterCtors (spec : UniformBlockSpec md) (env : Env md) : Env md :=
  consInfos (envAfterFormers spec env)
    (spec.flatCtors.map fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2)

/-- Stage 3a (bare) environment: all recursors consed with `rules := []` onto `envAfterCtors`. -/
def envAfterRecsBare (spec : UniformBlockSpec md) (env : Env md) : Env md :=
  consRecsBare spec.recs (envAfterCtors spec env)

/-- Stage 3 environment: all recursors consed onto `envAfterCtors`. -/
def envAfterRecs (spec : UniformBlockSpec md) (env : Env md) : Env md :=
  consRecs spec.recs (envAfterCtors spec env)

/-- Stage 4 environment (final): all projection tables consed onto `envAfterRecs`. -/
def envAfterTables (spec : UniformBlockSpec md) (env : Env md) : Env md :=
  consInfos (envAfterRecs spec env) (spec.tables.map ConstantInfo.projInfo)

/-- All constants introduced by the block, in exact cons order. -/
def blockInfos (spec : UniformBlockSpec md) : List (ConstantInfo md) :=
  spec.members.map UniformBlockSpec.memberInfo ++
  spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2) ++
  spec.recs.map UniformBlockSpec.recInfo ++
  spec.tables.map ConstantInfo.projInfo

theorem envAfterTables_eq_consInfos (spec : UniformBlockSpec md) (env : Env md) :
    envAfterTables spec env = consInfos env (blockInfos spec) := by
  unfold envAfterTables envAfterRecs consRecs envAfterCtors envAfterFormers blockInfos
  simp [consInfos_append]

theorem consInfos_eq_append (env : Env md) (cs : List (ConstantInfo md)) :
    consInfos env cs = ⟨cs.reverse ++ env.consts⟩ := by
  induction cs generalizing env with
  | nil => rfl
  | cons c cs ih =>
    simp [consInfos, ih ⟨c :: env.consts⟩, List.reverse_cons, List.append_assoc]

/-- Every key absent from `env` and not colliding with any stored structure's
projection table extends `env` via `EnvExt`. -/
theorem consInfos_envExt (env : Env md) (cs : List (ConstantInfo md))
    (hfr : ∀ c ∈ cs, env.find? c.name = none)
    (hnt : ∀ c ∈ cs, ∀ {T : Key md} {cv : ConstantVal md} {caps : IndCaps md},
      env.find? T = some (.indInfo cv caps) → c.name ≠ Ix.Kernel.projTableName T) :
    EnvExt env (consInfos env cs) := by
  rw [consInfos_eq_append]
  exact EnvExt.append
    (fun c hc => hfr c (List.mem_reverse.mp hc))
    (fun c hc => hnt c (List.mem_reverse.mp hc))

/-- Lookup of a constant added by `consInfos` when all added names are distinct. -/
theorem consInfos_find?_mem (env : Env md) :
    ∀ (cs : List (ConstantInfo md)),
      (cs.map ConstantInfo.name).Nodup →
      ∀ c ∈ cs, (consInfos env cs).find? c.name = some c
  | [], _, _, h => nomatch h
  | c₀ :: cs, hnd, c, hc => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hc with rfl | hc'
    · rw [consInfos_cons, consInfos_eq_append]
      have hne : ∀ c' ∈ cs.reverse, c'.name ≠ c.name := fun c' hc' heq =>
        hnd.1 (heq ▸ List.mem_map_of_mem (List.mem_reverse.mp hc'))
      rw [EnvExt.find?_append_of_fresh hne]
      exact Ix.Kernel.Env.find?_cons_self c env
    · exact consInfos_find?_mem ⟨c₀ :: env.consts⟩ cs hnd.2 c hc'

/-- A key absent from `env` and from `cs` remains absent in `consInfos env cs`. -/
theorem consInfos_find?_fresh (env : Env md) (cs : List (ConstantInfo md)) (k : Key md)
    (hfr : env.find? k = none) (hcs : ∀ c ∈ cs, c.name ≠ k) :
    (consInfos env cs).find? k = none := by
  rw [consInfos_eq_append, EnvExt.find?_append_of_fresh (fun c hc => hcs c (List.mem_reverse.mp hc))]
  exact hfr

/-! ## Rules-tier block record (`UniformBlockRecord`) -/

/-- **Restated rules-tier acceptance record** for a `k`-member uniform inductive block
over ANY judgement package `J : JudgementsW md` (`rulesJW`, `rulesJNDW`, `runJW`).

Carries:
1. Distinctness, freshness, and non-reservedness across all introduced declarations.
2. `ConstantValRunJ` checks for every member former (at `env`), every constructor
   (at `envAfterFormers`), and every recursor (at `envAfterCtors`).
3. **Executed member-freeness scan** (`exprMemberFree = true`) and **carried
   `PosTeleD J` positivity derivation** at `envAfterFormers` for every constructor
   (`D13 §1.3`).
4. Recursor rule constructor-storage and rescue-bit checks (`RuleCtorOk`,
   `recRuleKOf`, `recRuleEtaOf`).
5. Optional projection-table `TowerHead` and `TowerO5` checks.
6. Exact `env₂ = envAfterTables spec env` spine equation. -/
structure UniformBlockRecord (J : JudgementsW md) (env : Env md)
    (spec : UniformBlockSpec md) (env₂ : Env md) : Prop where
  /-- At least one member inductive. -/
  k_pos : 0 < spec.members.length
  /-- All keys introduced by the block are pairwise distinct. -/
  names_nodup : ((blockInfos spec).map ConstantInfo.name).Nodup
  /-- Every key introduced by the block is fresh in `env`. -/
  names_fresh : ∀ c ∈ blockInfos spec, env.find? c.name = none
  /-- Every key introduced by the block is non-reserved. -/
  names_notReserved : ∀ c ∈ blockInfos spec,
    Ix.Kernel.reservedBasisNames.contains c.name = false
  /-- No introduced constant collides with the projection table key of an already-stored inductive. -/
  names_noOldTables : ∀ c ∈ blockInfos spec,
    ∀ {T : Key md} {cv : ConstantVal md} {caps : IndCaps md},
      env.find? T = some (.indInfo cv caps) → c.name ≠ Ix.Kernel.projTableName T
  /-- All members share `spec.lps`. -/
  member_lps : ∀ mem ∈ spec.members, mem.cv.levelParams = spec.lps
  /-- All members satisfy `IndCapsWF`. -/
  members_capsWF : ∀ mem ∈ spec.members, Ix.Kernel.IndCapsWF (.indInfo mem.cv mem.caps)
  /-- All constructors share `spec.lps`. -/
  ctor_lps : ∀ e ∈ spec.flatCtors, e.2.2.cv.levelParams = spec.lps
  /-- Stage 1 (`ConstantValRunJ`): every member former checks at `env`. -/
  formers_check : ∀ mem ∈ spec.members,
    ConstantValRunJ J.toJudgements env ⟨mem.cv.name, mem.cv.levelParams, mem.rawType⟩ mem.cv.type
  /-- Stage 2 (`ConstantValRunJ`): every constructor checks at `envAfterFormers`. -/
  ctors_check : ∀ e ∈ spec.flatCtors,
    ConstantValRunJ J.toJudgements (envAfterFormers spec env)
      ⟨e.2.2.cv.name, e.2.2.cv.levelParams, e.2.2.rawType⟩ e.2.2.cv.type
  /-- Stage 2 (`D13 §1.3` carried normal-form table + executed member-freeness scan):
  every constructor carries a `PosTeleD J` derivation at `envAfterFormers` whose
  normal-form domains and result indices pass the executed `exprMemberFree` scan. -/
  ctors_pos : ∀ e ∈ spec.flatCtors,
    PosTeleD J (envAfterFormers spec env) spec.posCtx spec.posCtx.hi
      e.2.2.nF 0 e.2.2.openedCur e.2.2.ords e.2.2.domNfs e.1 e.2.2.resArgs ∧
    (e.2.2.domNfs.all (exprMemberFree spec.memberNames) &&
     e.2.2.resArgs.all (exprMemberFree spec.memberNames)) = true
  /-- Stage 3 (`ConstantValRunJ`): every recursor checks at `envAfterCtors`. -/
  recs_check : ∀ r ∈ spec.recs,
    ConstantValRunJ J.toJudgements (envAfterCtors spec env)
      ⟨r.cv.name, r.cv.levelParams, r.rawType⟩ r.cv.type
  /-- Stage 3 (recursor syntactic rule well-formedness: RHS resolves in `envAfterRecs`
  so sibling recursors can refer to each other; nested pins resolve in `envAfterCtors`). -/
  recs_wf : ∀ r ∈ spec.recs, ∀ rl ∈ r.rules,
    (Ix.Kernel.RecRule.rhs rl).hasFvar = false ∧
    (Ix.Kernel.RecRule.rhs rl).allLevelParamsDefined r.cv.levelParams = true ∧
    (Ix.Kernel.RecRule.rhs rl).constsResolve (envAfterRecs spec env) = true ∧
    (Ix.Kernel.RecRule.rhs rl).looseBVarsBounded 0 = true ∧
    ∀ lvls pins, Ix.Kernel.RecRule.fire rl = .nested lvls pins →
      r.numRecParams ≤ r.majorIdx ∧
      (∀ l ∈ lvls, l.allParamsDefined r.cv.levelParams = true) ∧
      (∀ pin ∈ pins, pin.hasFvar = false ∧
        pin.allLevelParamsDefined r.cv.levelParams = true ∧
        pin.constsResolve (envAfterCtors spec env) = true ∧
        pin.looseBVarsBounded r.numRecParams = true) ∧
      ∃ pre dom body bm D,
        r.cv.type.stripPis r.majorIdx = some (pre, .forallE dom body bm) ∧
        dom.getAppFn = .const D lvls ∧
        dom.getAppArgs =
          pins.map (Expr.liftLooseBVars (r.majorIdx - r.numRecParams) 0) ++
            (List.range (r.majorIdx - r.numRecParams)).map
              (fun i => Expr.bvar (r.majorIdx - r.numRecParams - 1 - i))
  /-- Stage 3 (recursor rule hygiene): every rule's constructor is stored in
  `envAfterCtors` and its K/η rescue bits match the store's verdict. -/
  recs_rules_ok : ∀ r ∈ spec.recs, ∀ rule ∈ r.rules,
    Ix.Kernel.RuleCtorOk (envAfterCtors spec env).find? r.cv r.majorIdx r.numRecParams rule ∧
    (rule.k = true → Ix.Kernel.recRuleKOf (envAfterCtors spec env).find? rule.ctor = true) ∧
    (rule.eta = true → Ix.Kernel.recRuleEtaOf (envAfterCtors spec env).find? r.cv.name rule.ctor = true)
  /-- Stage 4 (optional projection tables): every table belongs to a structure fresh in `env`,
  is syntactically well-formed at `envAfterRecs`, and has valid `TowerHead` and `TowerO5`. -/
  tables_ok : ∀ tbl ∈ spec.tables,
    env.find? tbl.structName = none ∧
    tbl.bodies.size = tbl.numFields ∧
    (∀ (i : Nat) (b : Expr md), tbl.bodies[i]? = some b →
      b.hasFvar = false ∧
      b.allLevelParamsDefined tbl.levelParams = true ∧
      b.constsResolve (envAfterRecs spec env) = true ∧
      b.looseBVarsBounded (tbl.numParams + 1) = true) ∧
    (∀ i, i < tbl.numFields →
      Ix.Kernel.TowerHead (envAfterRecs spec env) (tbl.entry i) ∧
      TowerO5 (tbl.entry i))
  /-- Exact environment spine equation. -/
  env_eq : env₂ = envAfterTables spec env

namespace UniformBlockRecord

/-- Helper: covariant transport of `ConstantValRunJ` along any `JudgementsWHom`. -/
theorem constantValRunJ_mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env : Env md} {cv : ConstantVal md} {ty : Expr md}
    (h : ConstantValRunJ J₁.toJudgements env cv ty) :
    ConstantValRunJ J₂.toJudgements env cv ty := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, st, u, hi, hs⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, hH.annot h7, h8, h9, st, u, hH.infer hi, hH.sort hs⟩

/-- **Covariant transport** of `UniformBlockRecord` along any `JudgementsWHom`
(immediately gives `rulesJNDW → rulesJW` and `runJW .verified F → rulesJW`). -/
theorem mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (h : UniformBlockRecord J₁ env spec env₂) :
    UniformBlockRecord J₂ env spec env₂ where
  k_pos := h.k_pos
  names_nodup := h.names_nodup
  names_fresh := h.names_fresh
  names_notReserved := h.names_notReserved
  names_noOldTables := h.names_noOldTables
  member_lps := h.member_lps
  members_capsWF := h.members_capsWF
  ctor_lps := h.ctor_lps
  formers_check := fun mem hmem => constantValRunJ_mapJ hH (h.formers_check mem hmem)
  ctors_check := fun e he => constantValRunJ_mapJ hH (h.ctors_check e he)
  ctors_pos := fun e he =>
    ⟨(h.ctors_pos e he).1.mapJ hH, (h.ctors_pos e he).2⟩
  recs_check := fun r hr => constantValRunJ_mapJ hH (h.recs_check r hr)
  recs_wf := h.recs_wf
  recs_rules_ok := h.recs_rules_ok
  tables_ok := h.tables_ok
  env_eq := h.env_eq

/-- Every `rulesJNDW` (theorem-blind) uniform block record embeds into `rulesJW`. -/
theorem of_rulesJNDW {env env₂ : Env md} {spec : UniformBlockSpec md}
    (h : UniformBlockRecord (rulesJNDW (md := md)) env spec env₂) :
    UniformBlockRecord (rulesJW (md := md)) env spec env₂ :=
  h.mapJ rulesJNDW_to_rulesJW

/-- Every `runJW .verified F` uniform block record embeds into `rulesJW`. -/
theorem of_runJW {F : Nat} {env env₂ : Env md} {spec : UniformBlockSpec md}
    (h : UniformBlockRecord (runJW (md := md) .verified F) env spec env₂) :
    UniformBlockRecord (rulesJW (md := md)) env spec env₂ :=
  h.mapJ (runJW_to_rulesJW F)

/-- The block's final environment is an `EnvExt` of the starting environment. -/
theorem envExt {J : JudgementsW md} {env env₂ : Env md} {spec : UniformBlockSpec md}
    (h : UniformBlockRecord J env spec env₂) : EnvExt env env₂ := by
  rw [h.env_eq, envAfterTables_eq_consInfos]
  exact consInfos_envExt env (blockInfos spec) h.names_fresh h.names_noOldTables

end UniformBlockRecord

end Ix.Kernel.Model.Uniform
