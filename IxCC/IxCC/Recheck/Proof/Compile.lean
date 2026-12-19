import IxCC.Recheck.Produce
import IxCC.Recheck.Proof.Soundness

/-! The actual compiler returns only artifacts accepted by certificate replay.

These results connect `compileInput` and byte-input `compileHints` (closure bytes and the typed
sidecar `Src.Hints`) to the existing SrcEval-relative object theorem. `compile` is
`compileHints` after `hintsOfJson`, so a successful `compile` is a successful `compileHints` on
the hints that reader returned. The source is the checked program recorded in
the artifact. Authentic input/model adequacy and source safety remain separate
obligations; the driver contract is retained. Because their statements mention
the actual producer and ingress, these theorems expose the existing native
BLAKE3 dependency. They do not change the ordinary recheck theorem's axiom set.
-/

set_option autoImplicit false

namespace IxCC.Recheck

open IxCC.Sem (Obs Lang)
open IxCC.Lam.Erase.Proof (CheckedProgram)

theorem compileInput_parts {cfg : Config} {inp : Input} {cert : Cert} {artifact : Artifact}
    (accepted : compileInput cfg inp = .ok (cert, artifact)) :
    produce (cfg.forInput inp) inp = .ok cert ∧ run (cfg.forInput inp) inp.program cert = .ok artifact := by
  unfold compileInput at accepted
  simp only [bind, Except.bind] at accepted
  cases produced : produce (cfg.forInput inp) inp with
  | error error => simp [produced] at accepted
  | ok candidate =>
    simp only [produced] at accepted
    cases replayed : DefAsserts.runWithReading (cfg.forInput inp) inp.program inp.kernel.rd candidate with
    | error error => simp [replayed] at accepted
    | ok actual =>
      simp only [replayed, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      exact ⟨rfl, (DefAsserts.runWithReading_ok replayed).1⟩

/-- **The producer's file is what was verified.** A successful `compileInput` produced a
certificate file (`produceWith`'s `bytes`) that the verifier's reader (`Cert.ofBytes`, the
reader of `ixcc check-cert` and `compile --cert`) reads as exactly the certificate `run`
accepted, with the artifact returned. -/
theorem compileInput_bytes {cfg : Config} {inp : Input} {cert : Cert} {artifact : Artifact}
    (accepted : compileInput cfg inp = .ok (cert, artifact)) :
    ∃ p, produceWith (cfg.forInput inp) inp = .ok p ∧ p.cert = cert ∧
      Cert.ofBytes p.bytes = .ok cert ∧ run (cfg.forInput inp) inp.program cert = .ok artifact := by
  obtain ⟨produced, replayed⟩ := compileInput_parts accepted
  unfold produce at produced
  cases hp : produceWith (cfg.forInput inp) inp with
  | error e => simp [hp, Functor.map, Except.map] at produced
  | ok p =>
    simp only [hp, Functor.map, Except.map, Except.ok.injEq] at produced
    subst produced
    exact ⟨p, rfl, rfl, p.read, replayed⟩

theorem compileHints_parts {cfg : Config} {bytes : ByteArray} {hints : Src.Hints}
    {roots : List String} {cert : Cert} {artifact : Artifact}
    (accepted : compileHints cfg bytes hints roots = .ok (cert, artifact)) :
    ∃ inp, ingressHints bytes hints roots = .ok inp ∧
      produce (cfg.forInput inp) inp = .ok cert ∧ run (cfg.forInput inp) inp.program cert = .ok artifact := by
  unfold compileHints at accepted
  simp only [bind, Except.bind] at accepted
  cases ingested : ingressHints bytes hints roots with
  | error error => simp [ingested] at accepted
  | ok inp =>
    simp only [ingested] at accepted
    exact ⟨inp, rfl, compileInput_parts accepted⟩

theorem compileInput_object_refines {cfg : Config} {inp : Input} {cert : Cert} {artifact : Artifact}
    (accepted : compileInput cfg inp = .ok (cert, artifact))
    (driver : X86.Driver) (valid : driver.Ok artifact.backend.encoded.text.size) :
    Sem.RefinesOn (artifact.front.Covered cert) artifact.front.source (artifact.linked driver) :=
  object_refines (compileInput_parts accepted).2 driver valid

theorem compileHints_object_refines {cfg : Config} {bytes : ByteArray} {hints : Src.Hints}
    {roots : List String} {cert : Cert} {artifact : Artifact}
    (accepted : compileHints cfg bytes hints roots = .ok (cert, artifact))
    (driver : X86.Driver) (valid : driver.Ok artifact.backend.encoded.text.size) :
    Sem.RefinesOn (artifact.front.Covered cert) artifact.front.source (artifact.linked driver) := by
  obtain ⟨inp, _, _, replayed⟩ := compileHints_parts accepted
  exact object_refines replayed driver valid

theorem compileHints_driver_exists {cfg : Config} {bytes : ByteArray} {hints : Src.Hints}
    {roots : List String} {cert : Cert} {artifact : Artifact}
    (accepted : compileHints cfg bytes hints roots = .ok (cert, artifact)) :
    ∃ driver : X86.Driver, driver.Ok artifact.backend.encoded.text.size := by
  obtain ⟨inp, _, _, replayed⟩ := compileHints_parts accepted
  exact driver_exists replayed

/-- The three existing object guarantees, on every covered input, now follow from
success of the actual byte-input compiler, whose ingress runs the certified kernel's acceptance.
That acceptance does not discharge the end-to-end statements' first premise (the closure of the
seeds under the default table). -/
theorem compileHints_sound {cfg : Config} {bytes : ByteArray} {hints : Src.Hints}
    {roots : List String} {cert : Cert} {artifact : Artifact}
    (accepted : compileHints cfg bytes hints roots = .ok (cert, artifact))
    (driver : X86.Driver) (valid : driver.Ok artifact.backend.encoded.text.size) (input : Nat × List Nat)
    (hi : artifact.front.Covered cert input) :
    (∀ clock output, Lang.run (artifact.linked driver) input clock = .ok output →
      (∃ sourceClock value, Lang.run (⟨artifact.src, artifact.checked⟩ : CheckedProgram) input sourceClock = .ok value ∧
        artifact.front.view input.1 (Lang.obs value) = some output) ∨ artifact.front.GoesWrong input) ∧
    (¬ artifact.front.GoesWrong input → ∀ clock, ¬ (Lang.run (artifact.linked driver) input clock).GoesWrong) ∧
    ((∀ clock, Lang.run (⟨artifact.src, artifact.checked⟩ : CheckedProgram) input clock = .timeout) →
      (∀ clock, Lang.run (artifact.linked driver) input clock = .timeout) ∨
        ∃ clock failure, Lang.run (artifact.linked driver) input clock = .resource failure) := by
  obtain ⟨inp, _, _, replayed⟩ := compileHints_parts accepted
  exact sound replayed driver valid input hi

/-- Emitted bytes are those of the actual rechecked object, including the
certificate and successful ingress/producer/replay that supplied that object. -/
theorem compileHints_bytes {cfg : Config} {bytes : ByteArray} {hints : Src.Hints}
    {roots : List String} {output : List UInt8}
    (accepted : (compileHints cfg bytes hints roots).map (fun result => result.2.bytes) = .ok output) :
    ∃ inp cert artifact, ingressHints bytes hints roots = .ok inp ∧
      produce (cfg.forInput inp) inp = .ok cert ∧ run (cfg.forInput inp) inp.program cert = .ok artifact ∧
      artifact.bytes = output ∧ ∀ driver : X86.Driver, (artifact.linked driver).object.data.toList = output := by
  cases compiled : compileHints cfg bytes hints roots with
  | error error => simp [compiled, Except.map] at accepted
  | ok result =>
    obtain ⟨cert, artifact⟩ := result
    simp only [compiled, Except.map, Except.ok.injEq] at accepted
    obtain ⟨inp, ingested, produced, replayed⟩ := compileHints_parts compiled
    exact ⟨inp, cert, artifact, ingested, produced, replayed, accepted, fun _ => accepted⟩

end IxCC.Recheck
