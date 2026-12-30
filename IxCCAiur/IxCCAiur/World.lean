import IxCCAiur.WorldCheck
import IxCCAiur.Backward

/-! # World-check bridges to `Backward.LoweredWorld` (`IxCCAiur.World`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.World

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower IxCC.AiurBackend.Gadgets IxCC.AiurBackend.Backward

variable {F : Type} [Field F] [DecidableEq F]

/-- **The world check is sound.** For a program the lowering accepts, a
prepared source that passes `checkWorld` gives the world hypothesis of the
backward simulation, over any field in which natural numbers below `2^57` are
distinct. -/
theorem loweredWorld_of_check (fc : FieldCompatible F) {P : Fir.Program}
    {prog : Aiur.Generic.Program Nat} (hlow : lowerProgram P = .ok prog)
    (s : Generic.Source F) (h : checkWorld s prog = true) : LoweredWorld P prog s.world := by
  simp only [checkWorld, Bool.and_eq_true] at h
  obtain ⟨⟨htables, hlibrary⟩, hfunctions⟩ := h
  have tables := u8TablesMatch_of_check htables
  have hall : ∀ g ∈ prog.functions, checkFunction s g = true := List.all_eq_true.mp hfunctions
  exact LoweredWorld.ofSource hlow s
    (U64Contracts.ofLibraryWorld (u64LibraryWorld_of_check s tables hlibrary) fc)
    fun g hg => checkFunction_sound (hall g hg)


theorem loweredWorld_of_checkTypedWorldBase (fc : FieldCompatible F) {P : Fir.Program}
    {prog : Aiur.Generic.Program Nat} (hlow : lowerProgram P = .ok prog)
    (s : Generic.Source F) (h : checkTypedWorldBase s prog = true) :
    LoweredWorld P prog s.world :=
  loweredWorld_of_check fc hlow s (checkTypedWorldBase_implies_checkWorld h)



section AxiomFences

/-- info: 'IxCC.AiurBackend.World.loweredWorld_of_checkTypedWorldBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredWorld_of_checkTypedWorldBase

end AxiomFences

end IxCC.AiurBackend.World
