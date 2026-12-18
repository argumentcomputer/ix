module

public import IxCK.Kernel.Model.Annot.Laws
public import IxCK.Kernel.Model.Annot.EnvModelL
import IxCK.Kernel.Model.Annot.BitLevels
import IxCK.Kernel.Model.Annot.BitClosed
public import IxCK.Kernel.Semantics.EnvFacts
import IxCK.Kernel.Verify.Denote
import IxCK.Kernel.Verify.Denote.VClosed

public section

/-!
# `EnvModelM` — the P-tier environment invariant (task #161, P4)

The install tier's target: the
denoteAnnot-free environment carrier (`EnvModel`) *contained*, plus the
fields the P bundles read.  (`EnvModelM` contains `EnvModel` rather than
`EnvModelUM` because the P fold stores `denoteMeta`-numeraled leaves and
so never uses the `denoteAnnot`-currency fields.)

**The laws the fields are stated over live in `Model/Annot/Laws.lean`**
— `NatOps`, `DivMod`, `EqLaw`, the caps kit, the iota kit and the tower
kit live there so that the rules tier's inputs can name them without
importing the establishment surface below.  This file keeps the structure,
its namespace, the empty model, and the `Nat`-op guard law the literal
tier reads.

The deltas against the canonical fields, each a payoff of the fuel-free
reading:

* **existence, not uniqueness** — `defn_reads` is `AcvalDefnInst`:
  a stored definition's or theorem's value *reads*, to the
  constant's own leaf.  The canonical `acval_defn` retreated to a
  uniqueness form because all-fuel existence is refutable
  (`envS2_defn_lam_refuted` — `denoteAnnot` fails on binders at small
  fuel); `denoteMeta` has no fuel, and a checked value is never out of
  fragment.
* **the stored types read, are graded, and are inhabited** —
  `type_reads`/`type_wellDenotedV`/`mem_type`, at the *uninstantiated* type
  over every ground assignment; `denotePInstLevels` (an equality)
  delivers every instantiated form, so no arity or fuel bookkeeping
  appears anywhere.
* **the leaves are bit-valid** — `acval_validV`, `acval_wellDenoted`'s
  `AnnotValid` companion; establishment at install is the P2 front
  door's own validation, transported by the claims.

The bundle-supplying layer below (`constTypeP_of` the worked example;
its siblings follow the same three-field read) is what the quarter
induction (`checkSoundP_of_inputs`) consumes — the structure exists so
that a `Nonempty (EnvModelM …)` carried through the declaration fold
makes the induction's hypotheses *facts*.
-/

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel

open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (CheckMode Env Expr Key Level ConstantInfo ConstantVal
  IndCaps projFnName RecRule)

universe w

variable (V : Type w) [SetTheory V]

/-- **The P-tier environment invariant, at one mode** (see the module
docstring). -/
structure EnvModelM (μ : CheckMode) (env : Env md) where
  /-- the denoteAnnot-free environment carrier, contained (the
  P fold stores `denoteMeta`-numeraled leaves, so it does not carry the
  `denoteAnnot`-currency fields) -/
  base2 : EnvModel V env
  /-- every leaf is bit-valid (`acval_wellDenoted`'s `AnnotValid` half) -/
  acval_validV : ∀ (n : Key md) (ψ : LevelParam → Nat) (ρ : Nat → V),
    AnnotValid V ρ (base2.acval n ψ)
  /-- every stored type reads, at every ground assignment -/
  type_reads : ∀ c ∈ env.consts, ∀ ψ : LevelParam → Nat,
    ∃ ta : AnnotTerm,
      denoteMeta base2.acval env ψ 0 c.toConstantVal.type = some ta
  /-- the stored types' readings are graded -/
  type_wellDenotedV : ∀ c ∈ env.consts, ∀ (ψ : LevelParam → Nat) (ta : AnnotTerm),
    denoteMeta base2.acval env ψ 0 c.toConstantVal.type = some ta →
    ∀ ρ : Nat → V, WellDenotedV V ρ ta
  /-- stored constants inhabit their types' readings (a projection
  table's constant type is the closed dummy `Sort 1`
  and its leaf is `Sort 0`, so the row holds of tables too — that a
  table is not a term is enforced by
  `inferTypeCore`'s own rejection of a `.const` naming one) -/
  mem_type : ∀ c ∈ env.consts,
    ∀ (ψ : LevelParam → Nat) (ta : AnnotTerm),
    denoteMeta base2.acval env ψ 0 c.toConstantVal.type = some ta →
    ∀ ρ : Nat → V,
      interp V ρ (base2.acval c.name ψ) ∈ˢ interp V ρ ta
  /-- stored definition and theorem values read, to the constant's own
  leaf (existence — the fuel-free upgrade of `acval_defn`) -/
  defn_reads : AcvalDefnInst base2
  /-- the two `Nat`-literal head facts, at every assignment -/
  nat_heads : ∀ φ : LevelParam → Nat, NatHeads base2 φ
  /-- the structural-`Nat` recurrence laws at every assignment (the
  literal tier's supplier; established at the operations' own installs
  from the recorded runs — `Interp/NatEqsP.lean`) -/
  nat_ops : ∀ φ : LevelParam → Nat, NatOps base2 φ
  /-- the pin-certified WF operations' guarded clauses at every
  assignment (the literal tier's other supplier; established at the
  operations' own installs from the recorded certificate runs —
  `Interp/DivModCertP.lean`) -/
  div_mod : ∀ φ : LevelParam → Nat, DivMod base2 φ
  /-- the pinned `Eq` spine's value and grading (an *environment law*,
  as `EnvS.eq_lawV` is: the `Eq` leaf is fixed by the basis install and
  by nothing else, so the supplier is the P basis install —
  `BasisStepPB`, routed.  Consumed by the WF operations' certificate
  frame) -/
  eq_law : EqLaw base2
  /-- the stored families' fired capability laws (`CapsOkV`'s mirror;
  an *environment law* for the same reason `eq_law` is — an
  η-capable family's leaf value is fixed by the inductive install and
  by nothing else, so the supplier is `IndStepPB`).  Consumed by the
  structure-η and unit-like rules' soundness
  (`Model/Rules/DefEqSound.lean`, through `RulesInputs.caps_ok`) -/
  caps_ok : CapsOk base2
  /-- the stored recursors' fired modeled-iota contracts (`RecRulesV`'s
  mirror; an *environment law* for the same reason `caps_ok` is — a
  recursor's rules are fixed by the inductive install and by nothing
  else, so the supplier is `IndStepPB`).  Consumed by the ι rule's
  soundness (`Model/Rules/IotaSound.lean`, through
  `RulesInputs.rec_rules`) -/
  rec_rules : ∀ φ : LevelParam → Nat, RecRules base2 φ
  /-- the stored tower-backed projection entries' typing and iota
  laws (an *environment law* for the same reason
  `rec_rules` is — a direct structure's entries are fixed by its
  install and by nothing else, so the supplier is the direct install
  step.  Consumed by the `.proj` rows' tower branches) -/
  tower_ok : ∀ φ : LevelParam → Nat, TowerOk base2 φ
  /-- the recorded blocks: the inductive blocks installed by the uniform block
  install, each recorded at its constructors' environment and copied by every
  other extension (ghost state, not a function of `env`) -/
  lfpBlocks : List (LfpDatum md V)
  /-- **the lfp clause of every recorded block** (`Annot/BlockLfp.lean`): its
  members' denotations are the least fixed point of its operator, whose fibres
  are the constructors' injections; its members and constructors are stored,
  and their types read as the clause's telescopes (`Annot/EnvModelL.lean`) -/
  lfp_ok : ∀ D ∈ lfpBlocks, LfpClause base2.acval D ∧ LfpStored env D ∧
    LfpReads base2.acval env D ∧ LfpCtorReads base2.acval env D

namespace EnvModelM

variable {V}
variable {μ : CheckMode} {env : Env md} {φ : LevelParam → Nat}

/-- The leaf bit-validity residue, read off the field. -/
theorem acvalValid (m : EnvModelM V μ env) : AcvalValid m.base2 :=
  m.acval_validV

/-- **The `const` residue, derived — the worked example of the
bundle-supplying layer.**  The three type fields at the composed
assignment `Level.substFn φ ks us`, carried to the instantiated form
by `denotePInstLevels` (an equality: no arity premise, no fuel). -/
theorem constType (m : EnvModelM V μ env) : ConstType m.base2 φ := by
  intro d n ci us hf _hnt hlen
  have hmem := Ix.Kernel.Semantics.Env.find?_mem hf
  have hname := Ix.Kernel.Semantics.Env.find?_name hf
  obtain ⟨ta, hta⟩ :=
    m.type_reads ci hmem (Level.substFn φ ci.toConstantVal.levelParams us)
  have hwf := m.base2.wf ci hmem
  -- the reading is closed, hence depth-free
  have hcl : ∀ k : Nat, ta.liftN 1 k = ta := fun k =>
    denoteMeta_closed m.base2.acval_erase m.base2.cval_closed
      hwf.1 hwf.2.2.2.1 hta 1 k
  have hdepth :
      denoteMeta m.base2.acval env
          (Level.substFn φ ci.toConstantVal.levelParams us) d
          ci.toConstantVal.type = some ta :=
    denoteMeta_depth_of_closed m.base2.acval_closed hwf.1 hcl hta d
  -- the instantiated type's reading, by the crossing
  have hcross :
      denoteMeta m.base2.acval env φ d
          (ci.toConstantVal.type.instantiateLevelParams
            ci.toConstantVal.levelParams us)
        = denoteMeta m.base2.acval env
            (Level.substFn φ ci.toConstantVal.levelParams us) d
            ci.toConstantVal.type :=
    denotePInstLevels m.base2 φ ci.toConstantVal.levelParams us d
      ci.toConstantVal.type
  refine ⟨ta, ?_, m.type_wellDenotedV ci hmem _ ta hta, ?_⟩
  · rw [hcross]; exact hdepth
  · have := m.mem_type ci hmem _ ta hta
    rwa [hname] at this

/-- **The bridge invariant, from the P invariant** (task #161 S7,
Wall C step (e)) — `EnvS.toEnvFacts`'s P-side twin, and the last thing
`EnvModelM.base` was for.  Every field is a projection:

| `EnvFacts` field | source |
|---|---|
| `cval`, `cval_closed`, `wf`, `proj_ok` | `base2`'s own |
| `val_params` | `acval_params`, erased |
| `ty_denotes` | `type_reads` through `denoteMeta_erase` |
| `defn_eq` | `defn_reads` through `denoteMeta_erase` (definitions only: a theorem is opaque to reduction, and the invariant keeps no equation for its value) |
| `rec_rhs_denotes`, `rec_params_le` | `rec_rules`' `RecRuleLaw`, whose first two components are exactly those two facts |
| `nat_op_guard` | `nat_ops`/`div_mod` through `natOpStored_inv` |

Nothing of the collapsed model is consulted, and the P lane's
`checkDeclR_ofEnvRE` runs on this. -/
def toEnvFacts {V : Type w} [SetTheory V] {μ : CheckMode}
    {env : Env md} (m : EnvModelM V μ env) : Ix.Kernel.Semantics.EnvFacts env where
  cval := m.base2.cvalE
  cval_closed := m.base2.cval_closed
  wf := m.base2.wf
  val_params := fun n ci hf φ₁ φ₂ hp =>
    congrArg AnnotTerm.erase (m.base2.acval_params n ci hf φ₁ φ₂ hp)
  ty_denotes := fun c hc ψ => by
    obtain ⟨ta, hta⟩ := m.type_reads c hc ψ
    exact ⟨ta.erase,
      denoteMeta_erase m.base2.acval_erase 0 c.toConstantVal.type hta⟩
  defn_eq := fun cv value hint hmem ψ =>
    denoteMeta_erase m.base2.acval_erase 0 value
      (m.defn_reads ψ cv value ⟨hint, hmem⟩)
  rec_rhs_denotes := fun n cv mI rP rules hf r hr hfire us ψ hlen => by
    obtain ⟨-, hus⟩ := m.rec_rules ψ n cv mI rP rules hf r hr hfire
    obtain ⟨Ra, hRa, -, -⟩ := hus us hlen
    exact ⟨Ra.erase, denoteMeta_erase m.base2.acval_erase 0 _ hRa⟩
  rec_params_le := fun n cv mI rP rules hf r hr hfire =>
    (m.rec_rules (fun _ => 0) n cv mI rP rules hf r hr hfire).1
  proj_ok := m.base2.proj_ok
  nat_op_guard := fun c hmem hst => by
    obtain ⟨cv, v, hh, hf⟩ := Ix.Kernel.natOpStored_inv hst
    rcases hmem with hm | hm
    · exact (m.nat_ops (fun _ => 0) c hm cv v hh hf).1
    · exact (m.div_mod (fun _ => 0) c hm cv v hh hf).1

end EnvModelM

/-- The empty environment carries the P invariant (the fold's base
case): the core is the mode-indexed empty's projection, and every P
field is vacuous — no constants, no recorded block, guards false, and the empty leaf
`.const .empty [0]` is bit-valid because a constant leaf carries no
binder. -/
@[expose] noncomputable def EnvModelM.empty (V : Type w) [SetTheory V]
    (μ : CheckMode) : EnvModelM (md := md) V μ Env.empty where
  base2 := EnvModel.empty
  acval_validV := fun _ _ _ => by
    show AnnotValid V _ (.const .empty [0])
    simp
  type_reads := fun c hc => nomatch hc
  type_wellDenotedV := fun c hc => nomatch hc
  mem_type := fun c hc => nomatch hc
  defn_reads := fun ψ cv value hmem => by
    obtain ⟨hint, hdt⟩ := hmem
    exact nomatch hdt
  nat_heads := fun φ hg => by
    rw [show Ix.Kernel.natLitSupported Env.empty = false from rfl] at hg
    exact nomatch hg
  nat_ops := fun φ c _ cv v hint hf => by
    rw [show Env.empty.find? c = none from rfl] at hf
    exact nomatch hf
  div_mod := fun φ c _ cv v hint hf => by
    rw [show Env.empty.find? c = none from rfl] at hf
    exact nomatch hf
  eq_law := fun hf => by
    rw [show Env.empty.find? eqName = none from rfl] at hf
    exact nomatch hf
  caps_ok := by
    refine ⟨fun T cvT caps hf => ?_, fun T cvT caps hf => ?_⟩ <;>
      · rw [show Env.empty.find? T = none from rfl] at hf
        exact nomatch hf
  rec_rules := fun _ n _ _ _ _ hf => by
    rw [show Env.empty.find? n = none from rfl] at hf
    exact nomatch hf
  tower_ok := fun _ T i entry hf => by
    have : Env.empty.findProj? T i = none := rfl
    rw [this] at hf
    exact nomatch hf
  lfpBlocks := []
  lfp_ok := fun _ hD => nomatch hD

/-! ## The recorded blocks -/

namespace EnvModelM

variable {V : Type w} [SetTheory V] {μ : CheckMode} {env : Env md}

/-- **Record a block's lfp clause**: the block install's production step,
at the constructors' environment.  Everything but the recorded list is
unchanged, so `(mp.addLfp …).base2 = mp.base2` definitionally. -/
@[expose] def addLfp (mp : EnvModelM V μ env) (D : LfpDatum md V)
    (hL : LfpClause mp.base2.acval D) (hst : LfpStored env D)
    (hrd : LfpReads mp.base2.acval env D) (hrdC : LfpCtorReads mp.base2.acval env D) :
    EnvModelM V μ env :=
  { mp with
    lfpBlocks := D :: mp.lfpBlocks
    lfp_ok := fun D' hD' => by
      rcases List.mem_cons.mp hD' with rfl | h
      · exact ⟨hL, hst, hrd, hrdC⟩
      · exact mp.lfp_ok D' h }

theorem mem_addLfp (mp : EnvModelM V μ env) (D : LfpDatum md V) (hL) (hst) (hrd) (hrdC) :
    D ∈ (mp.addLfp D hL hst hrd hrdC).lfpBlocks := List.mem_cons_self

@[simp] theorem addLfp_lfpBlocks (mp : EnvModelM V μ env) (D : LfpDatum md V) (hL) (hst) (hrd)
    (hrdC) : (mp.addLfp D hL hst hrd hrdC).lfpBlocks = D :: mp.lfpBlocks := rfl

@[simp] theorem addLfp_base2 (mp : EnvModelM V μ env) (D : LfpDatum md V) (hL) (hst)
    (hrd) (hrdC) : (mp.addLfp D hL hst hrd hrdC).base2 = mp.base2 := rfl

/-- A block recorded before `addLfp` stays recorded. -/
theorem mem_addLfp_of_mem (mp : EnvModelM V μ env) (D : LfpDatum md V) (hL) (hst) (hrd) (hrdC)
    {D' : LfpDatum md V} (h : D' ∈ mp.lfpBlocks) :
    D' ∈ (mp.addLfp D hL hst hrd hrdC).lfpBlocks := List.mem_cons_of_mem _ h

/-- A recorded block's clause, read off the carrier. -/
theorem lfpClause_of_mem (mp : EnvModelM V μ env) {D : LfpDatum md V}
    (hD : D ∈ mp.lfpBlocks) : LfpClause mp.base2.acval D :=
  (mp.lfp_ok D hD).1

/-- **The recorded clauses cross an environment extension** that keeps every
stored non-recursor constant and its leaf, and every successful reading of a
stored former's or constructor's type and of a canonical form of a stored
type: the transport every construction site of the invariant instantiates. -/
theorem lfp_ok_transport (mp : EnvModelM V μ env) {env' : Env md}
    {acval' : Key md → (LevelParam → Nat) → AnnotTerm}
    (hfind : ∀ n ci, env.find? n = some ci → (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
      env'.find? n = some ci)
    (hag : ∀ n ci, env.find? n = some ci → (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
      acval' n = mp.base2.acval n)
    (hread : ∀ n cv caps, env.find? n = some (.indInfo cv caps) → ∀ (ψ : LevelParam → Nat)
      (ta : AnnotTerm), denoteMeta mp.base2.acval env ψ 0 cv.type = some ta →
      denoteMeta acval' env' ψ 0 cv.type = some ta)
    (hreadT : ∀ n cv nPc nF, env.find? n = some (.ctorInfo cv nPc nF) →
      ∀ (ψ : LevelParam → Nat) (ta : AnnotTerm),
      denoteMeta mp.base2.acval env ψ 0 cv.type = some ta →
      denoteMeta acval' env' ψ 0 cv.type = some ta)
    (hreadC : ∀ n ci, env.find? n = some ci → (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
      ∀ A, CanonOf ci.toConstantVal.type A →
      ∀ (ψ : LevelParam → Nat) (d : Nat) (ta : AnnotTerm),
      denoteMeta mp.base2.acval env ψ d A = some ta →
      denoteMeta acval' env' ψ d A = some ta) :
    ∀ D ∈ mp.lfpBlocks, LfpClause acval' D ∧ LfpStored env' D ∧ LfpReads acval' env' D ∧
      LfpCtorReads acval' env' D := by
  intro D hD
  obtain ⟨hL, ⟨hst, hstC⟩, hrd, hnk, hrdC⟩ := mp.lfp_ok D hD
  refine ⟨hL.congr (fun mm hmm => ?_) (fun c hc j hj => ?_),
    ⟨fun mm hmm => ?_, fun c hc j hj => ?_⟩, fun mm hmm => ?_, hnk, fun c hc j hj => ?_⟩
  · obtain ⟨cv, caps, hf⟩ := hst mm hmm
    exact hag _ _ hf fun _ _ _ _ h => (nomatch h)
  · obtain ⟨cv, a, b, hf⟩ := hstC c hc j hj
    exact hag _ _ hf fun _ _ _ _ h => (nomatch h)
  · obtain ⟨cv, caps, hf⟩ := hst mm hmm
    exact ⟨cv, caps, hfind _ _ hf fun _ _ _ _ h => (nomatch h)⟩
  · obtain ⟨cv, a, b, hf⟩ := hstC c hc j hj
    exact ⟨cv, a, b, hfind _ _ hf fun _ _ _ _ h => (nomatch h)⟩
  · obtain ⟨cv, caps, hf, hab⟩ := hrd mm hmm
    refine ⟨cv, caps, hfind _ _ hf fun _ _ _ _ h => (nomatch h), fun ψ => ?_⟩
    obtain ⟨ab, hta, h1, h2⟩ := hab ψ
    exact ⟨ab, hread _ _ _ hf ψ _ hta, h1, h2⟩
  · obtain ⟨cv, nPc, nF, hf, hcf, hlps, hpars, A, hA, hocc, hrdA⟩ := hrdC c hc j hj
    refine ⟨cv, nPc, nF, hfind _ _ hf fun _ _ _ _ h => (nomatch h), hcf,
      fun mm hmm => ?_, fun ψ dsC bodyC hrd' hle => ?_, A, hA, hocc, fun ψ => ?_⟩
    · obtain ⟨cvm, caps, hfm, hl⟩ := hlps mm hmm
      exact ⟨cvm, caps, hfind _ _ hfm fun _ _ _ _ h => (nomatch h), hl⟩
    · -- the new reading is the old one: the old one exists, and crosses
      obtain ⟨ta, hta⟩ := mp.type_reads _ (List.mem_of_find?_eq_some hf) ψ
      change denoteMeta mp.base2.acval env ψ 0 cv.type = some ta at hta
      have hta' := hreadT _ _ _ _ hf ψ _ hta
      rw [hrd'] at hta'
      obtain rfl := Option.some.inj hta'
      exact hpars ψ dsC bodyC hta hle
    · obtain ⟨h1, h2, ab, Tys, hta, hlab, hlT, hTys, hab⟩ := hrdA ψ
      refine ⟨h1, h2, ab, Tys, hreadC _ _ hf (fun _ _ _ _ h => (nomatch h)) A
        (.inl ⟨_, _, _, hA⟩) ψ _ _ hta, hlab, hlT, fun mm hmm => ?_, hab⟩
      obtain ⟨cvm, caps, ty, hfm, hty, hr⟩ := hTys mm hmm
      exact ⟨cvm, caps, ty, hfind _ _ hfm fun _ _ _ _ h => (nomatch h), hty,
        hreadC _ _ hfm (fun _ _ _ _ h => (nomatch h)) ty (.inr ⟨_, hty⟩) ψ _ _ hr⟩

/-- **The recorded list, over a new base**: `mp'` with `mp`'s recorded blocks,
given their records at `mp'`'s leaf valuation. -/
@[expose] def withBase (mp : EnvModelM V μ env) {env' : Env md} (mp' : EnvModelM V μ env')
    (hok : ∀ D ∈ mp.lfpBlocks, LfpClause mp'.base2.acval D ∧ LfpStored env' D ∧
      LfpReads mp'.base2.acval env' D ∧ LfpCtorReads mp'.base2.acval env' D) :
    EnvModelM V μ env' :=
  { mp' with
    lfpBlocks := mp.lfpBlocks
    lfp_ok := hok }

@[simp] theorem withBase_base2 (mp : EnvModelM V μ env) {env' : Env md}
    (mp' : EnvModelM V μ env') (hok) : (mp.withBase mp' hok).base2 = mp'.base2 := rfl

@[simp] theorem withBase_lfpBlocks (mp : EnvModelM V μ env) {env' : Env md}
    (mp' : EnvModelM V μ env') (hok) : (mp.withBase mp' hok).lfpBlocks = mp.lfpBlocks := rfl

/-- **Transport along an environment extension**: `mp`'s recorded blocks
over the base `mp'` at the extended environment, under
`lfp_ok_transport`'s premises at `mp'`'s leaf valuation. -/
@[expose] def transport (mp : EnvModelM V μ env) {env' : Env md} (mp' : EnvModelM V μ env')
    (hfind : ∀ n ci, env.find? n = some ci → (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
      env'.find? n = some ci)
    (hag : ∀ n ci, env.find? n = some ci → (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
      mp'.base2.acval n = mp.base2.acval n)
    (hread : ∀ n cv caps, env.find? n = some (.indInfo cv caps) → ∀ (ψ : LevelParam → Nat)
      (ta : AnnotTerm), denoteMeta mp.base2.acval env ψ 0 cv.type = some ta →
      denoteMeta mp'.base2.acval env' ψ 0 cv.type = some ta)
    (hreadT : ∀ n cv nPc nF, env.find? n = some (.ctorInfo cv nPc nF) →
      ∀ (ψ : LevelParam → Nat) (ta : AnnotTerm),
      denoteMeta mp.base2.acval env ψ 0 cv.type = some ta →
      denoteMeta mp'.base2.acval env' ψ 0 cv.type = some ta)
    (hreadC : ∀ n ci, env.find? n = some ci → (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
      ∀ A, CanonOf ci.toConstantVal.type A →
      ∀ (ψ : LevelParam → Nat) (d : Nat) (ta : AnnotTerm),
      denoteMeta mp.base2.acval env ψ d A = some ta →
      denoteMeta mp'.base2.acval env' ψ d A = some ta) :
    EnvModelM V μ env' :=
  mp.withBase mp' (mp.lfp_ok_transport hfind hag hread hreadT hreadC)

@[simp] theorem transport_base2 (mp : EnvModelM V μ env) {env' : Env md}
    (mp' : EnvModelM V μ env') (hfind hag hread hreadT hreadC) :
    (mp.transport mp' hfind hag hread hreadT hreadC).base2 = mp'.base2 := rfl

@[simp] theorem transport_lfpBlocks (mp : EnvModelM V μ env) {env' : Env md}
    (mp' : EnvModelM V μ env') (hfind hag hread hreadT hreadC) :
    (mp.transport mp' hfind hag hread hreadT hreadC).lfpBlocks = mp.lfpBlocks := rfl

end EnvModelM

/-! ## The `Nat`-op guard law -/

section
variable {V : Type w} [SetTheory V] {μ : CheckMode} {env : Env md}

/-- **The install fold's `Nat`-op invariant, in the form the literal
tier reads it** (task #161 de-gating item B3, harvest site 37 / list
entry P7).  `reduceNat` tests `natOpStored` — one `Env.find?` — where
it used to re-derive `natOpGuard` per literal hit; the guard is what
the leaf analysis below needs (`natLitSupported` for the numeral
shapes, the two `Bool` constructors for the comparison shapes), and it
is carried by `NatOps`/`DivMod`, whose statement is exactly "stored
as a `defnInfo` → guard ∧ the recurrences".  So the tier reads the
guard off the environment, and nothing about the shapes changes.
(from `Model/Steps/Nat.lean`, task #305 closing) -/
@[expose] def NatOpGuardLaw (env : Env md) : Prop :=
  ∀ c, (c ∈ Ix.Kernel.natOpNames ∨ c ∈ Ix.Kernel.natDivModNames) →
    Ix.Kernel.natOpStored env c = true → Ix.Kernel.natOpGuard env c = true

/-- `EnvModelM` supplies it, from `nat_ops` and `div_mod`.
(from `Model/Steps/Nat.lean`, task #305 closing) -/
theorem natOpGuardLaw_of (mp : EnvModelM V μ env) : NatOpGuardLaw env := by
  intro c hmem hst
  obtain ⟨cv, v, hh, hf⟩ := Ix.Kernel.natOpStored_inv hst
  rcases hmem with hm | hm
  · exact (mp.nat_ops (fun _ => 0) c hm cv v hh hf).1
  · exact (mp.div_mod (fun _ => 0) c hm cv v hh hf).1

end

end Ix.Kernel.Model
