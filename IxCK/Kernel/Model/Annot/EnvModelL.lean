module

public import IxCK.Kernel.Model.Annot.EnvModelM
public import IxCK.Kernel.Model.Annot.BlockLfp
public import IxCK.Kernel.Semantics.Inductives.FieldsEqOn
public import IxCK.Kernel.Inductives.PosDefs

public section

/-!
# `EnvModelL`: the environment model with its recorded lfp clauses

`EnvModelM` (`Model/Annot/EnvModelM.lean`) extended with the least-fixed-point
records of the inductive blocks installed by the uniform block install: a
ghost list `lfpBlocks` of block data (`LfpDatum`, `Model/Annot/BlockLfp.lean`)
and, for each, its lfp clause (`LfpClause`) together with the three facts that
let every later extension carry the clause:

* `LfpStored`: the block's members are stored inductive formers and its
  constructors stored constructors;
* `LfpReads`: each member's stored type reads as the Π-tower over its own
  parameters and indices, ending in the block's sort;
* `LfpCtorReads`: each constructor's canonical abstraction (every whole member
  application abstracted, at the canonical parameters) reads as a Π-tower
  over the clause's fields with holes, ending in its member's hole.

Every extension of the environment that keeps the stored formers and
constructors, their leaves and the readings of their types keeps the
records (`EnvModelL.lfp_ok_transport`, packaged as `EnvModelL.transport`);
the block install adds one (`EnvModelL.addLfp`).  A model with no recorded
block is any `EnvModelM` (`EnvModelL.ofM`).
-/

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel

open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (CheckMode Env Expr Key Level ConstantInfo ConstantVal IndCaps)

universe w

variable {md : Mode}

/-- **A recorded block is stored**: its members are stored inductive formers
and its constructors stored constructors.  This is what lets every extension
transport the clause, whose `leaf` and `ctor` read the leaf valuation at
those keys (an extension never re-reads a stored key). -/
@[expose] def LfpStored {V : Type w} [SetTheory V] (env : Env md) (D : LfpDatum md V) : Prop :=
  (∀ mm, mm < D.k → ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps)) ∧
  ∀ c, c < D.N → ∀ j, j < D.nctors c →
    ∃ cv nP nF, env.find? (D.ctorName c j) = some (.ctorInfo cv nP nF)

/-- **A recorded block's formers read as its hole telescopes**: member `mm`'s
stored type reads, at every level assignment, as the Π-tower over its own
parameters and indices (the binders of its hole value, `LfpDatum.holeVal`)
ending in the block's sort, every binder in the graph regime.  This makes a
container's frame hole (the hole value at the container's instantiation)
inhabit the container's type, and a group-mate's former agree with its hole
value applied to the frame's parameters. -/
@[expose] def LfpReads {V : Type w} [SetTheory V]
    (acval : Key md → (LevelParam → Nat) → AnnotTerm) (env : Env md) (D : LfpDatum md V) :
    Prop :=
  ∀ mm, mm < D.k → ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) ∧
    ∀ ψ : LevelParam → Nat, ∃ ab : List (Nat × Nat × AnnotTerm),
      denoteMeta acval env ψ 0 cv.type = some (mkPisAV ab (.sort (D.w ψ))) ∧
      ab.map (·.2.2) = D.pars mm ψ ++ D.ids mm ψ ∧ ∀ d ∈ ab, d.2.1 ≠ 0

/-! ### The recorded constructor readings

A container frame (`nestCtors`) walks a stored constructor type with its
group's whole applications replaced by the frame's holes before its
parameters are instantiated: the canonical abstraction (`nestCanonCrest`:
parameter `i` the variable `i`, member `m`'s whole application the variable
`nP + m`, every annotation `Sort 0`), then the key's parameters and the
frame's holes put in.  The record reads the canonical abstraction at the
block's own levels as the Π-tower over the clause's fields with holes; the
container substitution law turns that reading into the frame's. -/

/-- The canonical parameter variables `0 ..< nP` (the walk's `nestPhs`). -/
@[expose] def canonParams (nP : Nat) : List (Expr md) := Ix.Kernel.nestPhs nP

/-- **A term the records read off a stored type**: its canonical abstraction
(`nestCanonCrest`), or its instantiation at the canonical parameters (a
member hole's type). -/
@[expose] def CanonOf (ty A : Expr md) : Prop :=
  (∃ names us n, Ix.Kernel.nestCanonCrest names us n ty = some A) ∨
    ∃ n, Ix.Kernel.instPisWith (canonParams n) ty = some A

/-- **A recorded block's constructors read as their hole telescopes**:
member `c`'s constructor `j` is stored, closed, at the members' level
parameters; its canonical abstraction (every whole member application
abstracted, at the canonical parameters) mentions no member constant, and
reads, at depth `nP + k` and every level assignment, as a Π-tower ending in
member `c`'s hole applied to the result index readings, whose fields read
like the clause's fields with holes at every frame satisfying the hole
context (the parameters, then each member's hole type: its former at the
canonical parameters, `Tys`).  The stored type is the declared one; the
fields with holes are the positivity walk's normal form's, which reads like
it there.

**The constructor's parameters are the block's.**  The stored type reads, at
every level assignment, as a Π-tower whose first `nPc` binders are satisfied
wherever the block's parameter telescope is.  This is the install's
constructor check (the constructor's parameter domains are definitionally the
former's), as it is the official kernel's (`check_constructors`,
`inductive.cpp`).  An outside class's rule certificates read it: the
instantiated constructor's field domains are graded because the parameters'
readings fit the constructor's own parameter binders. -/
@[expose] def LfpCtorReads {V : Type w} [SetTheory V]
    (acval : Key md → (LevelParam → Nat) → AnnotTerm) (env : Env md) (D : LfpDatum md V) :
    Prop :=
  D.names.length = D.k ∧
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∃ cv nPc nF,
    env.find? (D.ctorName c j) = some (.ctorInfo cv nPc nF) ∧
    cv.type.hasFvar = false ∧
    (∀ mm, mm < D.k → ∃ cvm caps, env.find? (D.member mm) = some (.indInfo cvm caps) ∧
      cvm.levelParams = cv.levelParams) ∧
    (∀ (ψ : LevelParam → Nat) (dsC : List (Nat × Nat × AnnotTerm)) (bodyC : AnnotTerm),
      denoteMeta acval env ψ 0 cv.type = some (mkPisAV dsC bodyC) → nPc ≤ dsC.length →
      ∀ ρ : Nat → V, Sat V (D.params ψ).reverse ρ →
        Sat V ((dsC.take nPc).map (·.2.2)).reverse ρ) ∧
    ∃ A, Ix.Kernel.nestCanonCrest D.names (cv.levelParams.map .param) nPc cv.type = some A ∧
      A.nestOcc D.names 0 0 = false ∧
      ∀ ψ : LevelParam → Nat, (D.params ψ).length = nPc ∧ (D.fields ψ c j).length = nF ∧
        ∃ (ab : List (Nat × Nat × AnnotTerm)) (Tys : List AnnotTerm),
          denoteMeta acval env ψ (nPc + D.k) A
            = some (mkPisAV ab (AnnotTerm.mkAppN (.bvar (nF + (D.k - 1 - c)))
                (D.resIdx ψ c j))) ∧
          ab.length = nF ∧ Tys.length = D.k ∧
          (∀ mm, mm < D.k → ∃ cvm caps ty, env.find? (D.member mm) = some (.indInfo cvm caps) ∧
            Ix.Kernel.instPisWith (canonParams nPc) cvm.type = some ty ∧
            denoteMeta acval env ψ (nPc + mm) ty = some (Tys.getD mm default)) ∧
          FieldsEqOn V (D.params ψ ++ Tys).reverse (ab.map (·.2.2)) (D.fields ψ c j)

variable (V : Type w) [SetTheory V]

/-- **The environment model extended with the least-fixed-point records of
installed blocks**: an `EnvModelM`, a ghost list of recorded blocks
(`lfpBlocks`, filled by the uniform block install at its constructors'
environment and copied by every other extension), and each recorded block's
lfp clause with the facts that transport it (`lfp_ok`). -/
structure EnvModelL (μ : CheckMode) (env : Env md) extends EnvModelM V μ env where
  /-- the recorded blocks -/
  lfpBlocks : List (LfpDatum md V)
  /-- **the lfp clause of every recorded block** (`Annot/BlockLfp.lean`): its
  members' denotations are the least fixed point of its operator, whose fibres
  are the constructors' injections; its members and constructors are stored,
  and their types read as the clause's telescopes -/
  lfp_ok : ∀ D ∈ lfpBlocks, LfpClause base2.acval D ∧ LfpStored env D ∧
    LfpReads base2.acval env D ∧ LfpCtorReads base2.acval env D

namespace EnvModelL

variable {V}
variable {μ : CheckMode} {env : Env md}

instance : CoeOut (EnvModelL V μ env) (EnvModelM V μ env) := ⟨EnvModelL.toEnvModelM⟩

/-- An `EnvModelM` with no recorded block. -/
@[expose] def ofM (mp : EnvModelM V μ env) : EnvModelL V μ env :=
  { mp with
    lfpBlocks := []
    lfp_ok := fun _ hD => nomatch hD }

@[simp] theorem ofM_toEnvModelM (mp : EnvModelM V μ env) : (ofM mp).toEnvModelM = mp := rfl

@[simp] theorem ofM_lfpBlocks (mp : EnvModelM V μ env) : (ofM mp).lfpBlocks = [] := rfl

/-- The empty environment's model, with no recorded block. -/
@[expose] noncomputable def empty (V : Type w) [SetTheory V] (μ : CheckMode) :
    EnvModelL (md := md) V μ Env.empty :=
  ofM (EnvModelM.empty V μ)

/-- **Record a block's lfp clause**: the block install's production step,
at the constructors' environment.  Everything but the recorded list is
unchanged, so `(mp.addLfp …).toEnvModelM = mp.toEnvModelM` definitionally. -/
@[expose] def addLfp (mp : EnvModelL V μ env) (D : LfpDatum md V)
    (hL : LfpClause mp.base2.acval D) (hst : LfpStored env D)
    (hrd : LfpReads mp.base2.acval env D) (hrdC : LfpCtorReads mp.base2.acval env D) :
    EnvModelL V μ env :=
  { mp with
    lfpBlocks := D :: mp.lfpBlocks
    lfp_ok := fun D' hD' => by
      rcases List.mem_cons.mp hD' with rfl | h
      · exact ⟨hL, hst, hrd, hrdC⟩
      · exact mp.lfp_ok D' h }

theorem mem_addLfp (mp : EnvModelL V μ env) (D : LfpDatum md V) (hL) (hst) (hrd) (hrdC) :
    D ∈ (mp.addLfp D hL hst hrd hrdC).lfpBlocks := List.mem_cons_self

@[simp] theorem addLfp_lfpBlocks (mp : EnvModelL V μ env) (D : LfpDatum md V) (hL) (hst) (hrd)
    (hrdC) : (mp.addLfp D hL hst hrd hrdC).lfpBlocks = D :: mp.lfpBlocks := rfl

@[simp] theorem addLfp_toEnvModelM (mp : EnvModelL V μ env) (D : LfpDatum md V) (hL) (hst)
    (hrd) (hrdC) : (mp.addLfp D hL hst hrd hrdC).toEnvModelM = mp.toEnvModelM := rfl

/-- A block recorded before `addLfp` stays recorded. -/
theorem mem_addLfp_of_mem (mp : EnvModelL V μ env) (D : LfpDatum md V) (hL) (hst) (hrd) (hrdC)
    {D' : LfpDatum md V} (h : D' ∈ mp.lfpBlocks) :
    D' ∈ (mp.addLfp D hL hst hrd hrdC).lfpBlocks := List.mem_cons_of_mem _ h

/-- A recorded block's clause, read off the carrier. -/
theorem lfpClause_of_mem (mp : EnvModelL V μ env) {D : LfpDatum md V}
    (hD : D ∈ mp.lfpBlocks) : LfpClause mp.base2.acval D :=
  (mp.lfp_ok D hD).1

/-- **The recorded clauses cross an environment extension** that keeps every
stored non-recursor constant and its leaf, and every successful reading of a
stored former's or constructor's type and of a canonical form of a stored
type: the transport every construction site of the invariant instantiates. -/
theorem lfp_ok_transport (mp : EnvModelL V μ env) {env' : Env md}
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

/-- **The recorded list, over a new base**: an `EnvModelM` at `env'` carrying
`mp`'s recorded blocks, given their records at its leaf valuation. -/
@[expose] def withBase (mp : EnvModelL V μ env) {env' : Env md} (mp' : EnvModelM V μ env')
    (hok : ∀ D ∈ mp.lfpBlocks, LfpClause mp'.base2.acval D ∧ LfpStored env' D ∧
      LfpReads mp'.base2.acval env' D ∧ LfpCtorReads mp'.base2.acval env' D) :
    EnvModelL V μ env' :=
  { mp' with
    lfpBlocks := mp.lfpBlocks
    lfp_ok := hok }

@[simp] theorem withBase_toEnvModelM (mp : EnvModelL V μ env) {env' : Env md}
    (mp' : EnvModelM V μ env') (hok) : (mp.withBase mp' hok).toEnvModelM = mp' := rfl

@[simp] theorem withBase_lfpBlocks (mp : EnvModelL V μ env) {env' : Env md}
    (mp' : EnvModelM V μ env') (hok) : (mp.withBase mp' hok).lfpBlocks = mp.lfpBlocks := rfl

/-- **Transport along an environment extension**: `mp`'s recorded blocks
over the base `mp'` at the extended environment, under
`lfp_ok_transport`'s premises at `mp'`'s leaf valuation. -/
@[expose] def transport (mp : EnvModelL V μ env) {env' : Env md} (mp' : EnvModelM V μ env')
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
    EnvModelL V μ env' :=
  mp.withBase mp' (mp.lfp_ok_transport hfind hag hread hreadT hreadC)

@[simp] theorem transport_toEnvModelM (mp : EnvModelL V μ env) {env' : Env md}
    (mp' : EnvModelM V μ env') (hfind hag hread hreadT hreadC) :
    (mp.transport mp' hfind hag hread hreadT hreadC).toEnvModelM = mp' := rfl

@[simp] theorem transport_lfpBlocks (mp : EnvModelL V μ env) {env' : Env md}
    (mp' : EnvModelM V μ env') (hfind hag hread hreadT hreadC) :
    (mp.transport mp' hfind hag hread hreadT hreadC).lfpBlocks = mp.lfpBlocks := rfl

end EnvModelL

end Ix.Kernel.Model
