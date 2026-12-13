import IxCCAiur.Compression.Refine.EndToEnd.StreamHashChecks
import IxCCAiur.Compression.Refine.EndToEnd.StreamGuarded

/-! Use the checked hash in both the Stage A binding and its Stage B callers.
Only the code and representation evidence for the other functions remains. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC.Fir (Program FunId)
open IxCC.Fir.Shape (ShapeCert)
open Lower (Fn funName)
open TypedLower (LoweredProgram)
open BigNatLower (BigNatPlan)
open WitnessIO (DataByteListDesc)
open StreamElimStageB StreamElimBridge StreamHashWords

variable {F : Type} [Field F] [DecidableEq F]
variable {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {g : FunId}
    {spec : F13StageASpec} {d : DataByteListDesc} {c : Candidate}

def checkedHash (h : StreamHashWords.check P cert plan d spec g c = true) :
    StreamHashCalls.Hash P :=
  ⟨g, c.layout.cn, c.layout.cc, c.layout.cd,
    (checkImplementation_sound (P := P) (g := g) (l := c.layout) (round := c.round)
      (by simp only [StreamHashWords.check, Bool.and_eq_true] at h; exact h.2)).run⟩

private theorem sameHash {x y : StreamHashCalls.Hash P} (i : x.id = y.id)
    (n : x.nil = y.nil) (cs : x.cons = y.cons) (out : x.out = y.out) : x = y := by
  cases x
  cases y
  simp only at i n cs out
  subst_vars
  rfl

theorem implementations_of_checkedHash
    {s : Generic.Source F} {skip : List String} {lp : LoweredProgram} {fns : List Fn}
    {ids : List FunId} {codecs : List StageBSpec} {spec? : Option F13StageASpec}
    (hs : spec? = some spec) (mem : g ∈ ids)
    (h : StreamHashWords.check P cert plan d spec g c = true)
    (codec : ∀ sp ∈ codecs, ∀ id ∈ ids, funName id = sp.fnName → Codec P cert plan F d id sp)
    (core : ∀ id ∈ ids, funName id ≠ spec.fnName → (∀ sp ∈ codecs, funName id ≠ sp.fnName) →
      (∃ f ∈ lp.program.functions, f.name = funName id) ∧
      Core P cert plan (checkedHash h)
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) id) :
    Implementations P cert plan s skip lp fns d ids spec? codecs := by
  obtain ⟨name, b, hn, hc, ho⟩ := check_components (F := F) h
  refine ⟨spec, g, hs, mem, name, b, codec, ?_⟩
  rw [show StreamHashCalls.ofBinding b = checkedHash h from sameHash rfl hn hc ho]
  exact core

theorem guardedImplementations_of_checkedHash
    {s : Generic.Source F} {skip : List String} {lp : LoweredProgram} {fns : List Fn}
    {ids : List FunId} {codecs : List StageBSpec} {spec? : Option F13StageASpec}
    {encoder : FunId} (he : encoder ∈ ids)
    (hs : spec? = some spec) (mem : g ∈ ids)
    (h : StreamHashWords.check P cert plan d spec g c = true)
    (codec : ∀ sp ∈ codecs, ∀ id ∈ ids, funName id = sp.fnName → Codec P cert plan F d id sp)
    (core : ∀ id ∈ ids, funName id ≠ spec.fnName → (∀ sp ∈ codecs, funName id ≠ sp.fnName) →
      (∃ f ∈ lp.program.functions, f.name = funName id) ∧
      (Core P cert plan (checkedHash h)
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) id ∨
      id = encoder ∧ ScalarEncoder P cert plan
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) id)) :
    GuardedImplementations encoder P cert plan s skip lp fns d ids spec? codecs := by
  obtain ⟨name, b, hn, hc, ho⟩ := check_components (F := F) h
  refine ⟨he, spec, g, hs, mem, name, b, codec, ?_⟩
  rw [show StreamHashCalls.ofBinding b = checkedHash h from sameHash rfl hn hc ho]
  exact core

/-- info: 'IxCC.AiurBackend.StreamBindings.implementations_of_checkedHash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implementations_of_checkedHash

/-- info: 'IxCC.AiurBackend.StreamBindings.guardedImplementations_of_checkedHash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedImplementations_of_checkedHash

end IxCC.AiurBackend.StreamBindings
