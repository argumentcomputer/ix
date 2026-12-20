import IxCCAiur.Compression.Refine.EndToEnd.ShippedLinkGate
import IxCCAiur.Translate.Front
import IxCK.Kernel.Audit.Axioms

/-! # Agreement of the translator and shipped-link front ends

The translation manifest check obtains its source program by reading the
embedded schedule. The link gate obtains the schedule before invoking the
front end. Both runs use the same byte array and the same certified options.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.ShippedLinkGate

variable {bytes : ByteArray} {sched : Schedule.CircuitSchedule}
  {guesses : List Src.Proposal} {fr linked : Driver.Front}
  {named : Std.HashMap String IxCC.Ixon.Address}

theorem front_of_translation
    (embedded : IxonSchedule.fromIxeBytesFast bytes = .ok (some (sched, guesses)))
    (translation : Translate.frontDriverAutoCertified bytes "IxCCAiur.IxVM.verify" = .ok (fr, named)) :
    front bytes (Driver.certifiedFrontInputs (some sched)) = .ok fr := by
  unfold Translate.frontDriverAutoCertified at translation
  simp only [embedded, bind, Except.bind, pure, Except.pure, Option.map] at translation
  unfold front roots
  repeat' first | contradiction | split at translation
  cases translation
  assumption

theorem same_front
    (embedded : IxonSchedule.fromIxeBytesFast bytes = .ok (some (sched, guesses)))
    (translation : Translate.frontDriverAutoCertified bytes "IxCCAiur.IxVM.verify" = .ok (fr, named))
    (gate : front bytes (Driver.certifiedFrontInputs (some sched)) = .ok linked) :
    fr = linked :=
  Except.ok.inj ((front_of_translation embedded translation).symm.trans gate)

end IxCC.AiurBackend.ShippedLinkGate

#guard_kernel_axioms IxCC.AiurBackend.ShippedLinkGate.front_of_translation
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCC.AiurBackend.ShippedLinkGate.same_front
  [propext, Classical.choice, Quot.sound]
