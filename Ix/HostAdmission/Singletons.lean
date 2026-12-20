import Ix.HostAdmission.Fidelity
import IxCK.Kernel.Semantics.DeclWeaken
import IxCK.Kernel.Audit.Axioms

/-! # Accepted singleton records

A pin comparison and a fresh installation have different effects. The
checked step identifies which happened to a quotient, an axiom or an
inert compiler declaration. The declared-type conclusion applies to
the names which that step installs itself.
-/

namespace Ix.HostAdmission

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission

variable {artifact : Ixon.Env} {limits : Limits} {statement : Statement}
  {ev : Evidences .anon} {F : Nat} {before after : Env .anon}

def SingletonEffect (before after : Env .anon) : CDecl .anon → Prop
  | .quotDecl kind cv => quotPinHit kind cv = true ∧
      (kind ≠ .type → after = before)
  | .axiomDecl cv =>
      (cv.name = quotSoundName →
        Ix.Kernel.ConstantInfo.canonEq (.axiomInfo cv) (quotBasis.getD 4 (.axiomInfo default)) = true) ∧
      (cv.name = sorryAxName ∨ cv.name = quotSoundName ∨ cv.name.isCompilerTrustAxiom = true →
        after = before)
  | .opaqueDecl cv _ => cv.name.isCompilerTrustOpaque = true → after = before
  | .defnDecl .. | .thmDecl .. => True
  | .indDecl .. | .basisDecl .. => False

private theorem axiom_effect {cv : CVal .anon}
    (step : checkDecl .verified (fueledOps .verified F) ev before (.axiomDecl cv) = .ok after) :
    SingletonEffect before after (.axiomDecl cv) := by
  constructor
  · intro h
    simp only [checkDecl, h, ↓reduceIte] at step
    split at step
    · assumption
    · cases step
  · intro inert
    have run := Semantics.checkDeclRun_ofEnvFactsE step
    simp only [Semantics.DeclRun, Semantics.DeclAxiomRun] at run
    rcases run with ⟨_, eq⟩ | ⟨ty, _, branches⟩
    · exact eq
    rcases branches with ⟨hp, _⟩ | ⟨_, _, _, _, eq⟩
    · have standard : cv.name = propextName ∨ cv.name = choiceName :=
        Semantics.stdAxiomOk_name_eq (cvA := {cv with type := ty}) hp
      rcases standard with h | h <;> rw [h] at inert <;> exact absurd inert (by decide)
    · exact eq

private theorem ordinary {cx : Ctx .anon} {st : State .anon} {addr : Address}
    {c : Ixon.Constant} {decl : CDecl .anon} {stored : Option (BlockRecords .anon)}
    (read : SingletonRead cx st addr c decl)
    (step : checkDeclU .verified (fueledOps .verified F) ev before decl stored = .ok after) :
    checkDecl .verified (fueledOps .verified F) ev before decl = .ok after ∧
    SingletonEffect before after decl := by
  have guard := checkDeclU_anchor step
  simp only [checkDeclU, guard] at step
  cases read with
  | @defn d _ _ _ _ _ _ _ _ shape =>
    generalize d.kind = kind at shape
    cases shape with
    | defn | thm => exact ⟨step, trivial⟩
    | opaq =>
      refine ⟨step, ?_⟩
      intro inert
      have run := Semantics.checkDeclRun_ofEnvFactsE step
      simp only [Semantics.DeclRun, Semantics.DeclOpaqueRun] at run
      rcases run with ⟨_, eq⟩ | other
      · exact eq
      simp only [checkDecl, inert, ↓reduceIte] at step
      repeat' split at step
      all_goals first | cases step | skip
      all_goals
        obtain ⟨_, _, out⟩ := bind_ok step
        exact (Except.ok.inj out).symm
  | axio => exact ⟨step, axiom_effect step⟩
  | quot =>
    refine ⟨step, ?_⟩
    simp only [checkDecl] at step
    split at step
    · rename_i hit
      refine ⟨hit, ?_⟩
      intro notType
      split at step
      · contradiction
      · exact (Except.ok.inj step).symm
    · cases step

/-- Every singleton in the logical partition has a checked declaration
at a specific prefix. An inert record leaves that prefix unchanged. -/
theorem Checked.singletons (V : Type u) [SetTheory V]
    (checked : Checked statement artifact limits) :
    let run := checked.run
    let p := run.prepared
    ∃ cs ev ds, decodeRecords limits p.records = .ok cs ∧
      LogicalFidelity V Address.admissionHash p.table p.pre (run.logicalRecords cs)
        p.blobs p.hints.lookup limits.fold run.logicalEnv ev ds ∧
      let cx := streamContext Address.admissionHash p.table p.pre (run.logicalRecords cs)
        p.blobs p.hints.lookup
      ∀ addr c, (addr, c) ∈ run.logicalRecords cs → isSingleton c.info = true →
      ∃ st decl stored before after F, SingletonRead cx st addr c decl ∧
        (decl, stored) ∈ ds.toList ∧
        checkDeclU .verified (fueledOps .verified F) ev before decl stored = .ok after ∧
        Cached.PushChain Env.empty (mkFEnv before) ∧ Cached.PushChain after (mkFEnv run.logicalEnv) ∧
        decl.anchorMismatch? = none ∧
        Semantics.DeclRun .verified F (Semantics.DeclIndRunDispatch .verified F before)
          before decl after ∧
        SingletonEffect before after decl ∧
        ∀ cv, Cached.Declaration.Declares decl cv →
          ∃ ci, run.logicalEnv.find? cv.name = some ci ∧
            ci.toConstantVal.levelParams = cv.levelParams ∧ AnnotOf cv.type ci.toConstantVal.type := by
  obtain ⟨_, _, _, _, cs, ev, ds, decoded, fidelity, _⟩ := checked.fidelity V
  refine ⟨cs, ev, ds, decoded, fidelity, ?_⟩
  intro cx addr c mem single
  obtain ⟨_, _, _, _, _, _, _, stream, _, hd, _⟩ := readUniform_spec fidelity.read
  obtain ⟨_, rows, _⟩ := readStreamBareWithStored_spec stream
  obtain ⟨st, r, read, all, _⟩ := rows.mem_input mem
  have full : readRecord cx st addr c = .ok r := by
    unfold readRecordBare at read
    cases info : c.info <;> simp only [info] at read <;>
      first | exact read | simp [isSingleton, info] at single
  obtain ⟨decl, source, emitted⟩ := readRecord_singleton single full
  have inFold := Frontend.mem_preparePrelude (pre := checked.run.prepared.pre.ix)
    (all decl (by simp [emitted]))
  rw [← hd] at inFold
  have present := Array.mem_toList_iff.mpr inFold
  rw [Array.toList_map] at present
  obtain ⟨⟨_, stored⟩, paired, eq⟩ := List.mem_map.mp present
  cases eq
  obtain ⟨before, after, fuel, step, prev, post⟩ := fidelity.run.at_entry paired
  obtain ⟨run, effect⟩ := ordinary source step
  exact ⟨st, _, stored, before, after, fuel, source, paired, step, prev, post,
    checkDeclU_anchor step, Semantics.checkDeclRun_ofEnvFactsE run, effect,
    fun _ h => fidelity.run.declares present h⟩

end Ix.HostAdmission

#guard_kernel_axioms Ix.HostAdmission.Checked.singletons [propext, Classical.choice, Quot.sound]
