import Aiur.Generic.LookupFacts
import Aiur.Generic.ProgramLawfulBEq
import IxCCAiur.Compression.Refine.EndToEnd.StreamHashWitness

/-! # Evaluation of the stream fixture's digest comparison

The checked source contains the fixture's `Prog::checkDigest` wrapper and the
library's `BytesPrim::digest_words_eq`. The closed theorem `checkedRun` checks the
guarded FIR output against a literal regression vector and proves the successful
eight-word comparison in the source semantics.

The module selection proof uses the lawful equality for module references.
It checks the dependency and selected entry in the kernel. The interpreter
also runs module preparation. This concerns only the fixture's internal hash.
-/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

namespace Refine.EndToEnd.StreamBindingWitness

open IxCC.AiurBackend
open Aiur.Generic.SourceSemantics

abbrev F := Driver.F

def primitive : Lower.Fn :=
  (BytesPrimSpec.bytesPrimFunctions.find? (·.name == "digest_words_eq")).get (by decide +kernel)

def library : Aiur.Generic.Program F :=
  (Aiur.Generic.Program.map (fun n : Nat => (n : F)) { functions := [primitive] })
def callerProgram : Aiur.Generic.Program F :=
  (Aiur.Generic.Program.map (fun n : Nat => (n : F)) { functions := [byteFn] })

def prim : Aiur.Generic.Function F := { library.functions[0]! with name := "BytesPrim::digest_words_eq" }
def wrapper : Aiur.Generic.Function F := { callerProgram.functions[0]! with name := "Prog::checkDigest" }
def checkedProgram : Aiur.Generic.Program F := { functions := [prim, wrapper] }
def mods : Aiur.Modules.Program F :=
  { modules := [
      { name := "BytesPrim", body := .definitions { program := library } },
      { name := "Prog", body := .definitions { program := callerProgram } }] }

private theorem checkedEq {α : Type} [BEq α] [LawfulBEq α] {e : Except String α} {v : α}
    (h : (e.toOption == some v) = true) : e = .ok v := by
  rw [beq_iff_eq] at h
  cases e <;> simp_all [Except.toOption]

theorem aliases : Aiur.Generic.expandAliases checkedProgram = .ok checkedProgram :=
  checkedEq (by decide +kernel)

def rebind (_ : Aiur.Modules.Access) (path : String) : Except String String :=
  if path == "BytesPrim::digest_words_eq" then .ok path else .error "unresolved global"

theorem rewritePrim :
    Aiur.Modules.rewrite "BytesPrim" rebind library = .ok { functions := [prim] } :=
  checkedEq (by decide +kernel)
theorem rewriteWrapper :
    Aiur.Modules.rewrite "Prog" rebind callerProgram = .ok { functions := [wrapper] } :=
  checkedEq (by decide +kernel)

private theorem checkName {s : String}
    (h1 : s.isEmpty = false) (h2 : decide ('$' ∈ s.toList) = false) :
    Aiur.Generic.checkIdentifier s = .ok () := by
  unfold Aiur.Generic.checkIdentifier
  rw [String.contains_char_eq, h1, h2]
  rfl

theorem elaborated : Aiur.Generic.elaborate checkedProgram = .ok checkedProgram := by
  have hcyc : Aiur.Generic.Consts.checkAcyclic checkedProgram = .ok () := rfl
  have n1 : Aiur.Generic.checkIdentifier prim.name = .ok () := checkName rfl (by decide +kernel)
  have n2 : Aiur.Generic.checkIdentifier wrapper.name = .ok () := checkName rfl (by decide +kernel)
  unfold Aiur.Generic.elaborate
  simp only [bind, Except.bind, pure, Except.pure, hcyc, aliases]
  simp only [show checkedProgram.functions = [prim,wrapper] from rfl,
    show checkedProgram.enums = [] from rfl, show checkedProgram.maps = [] from rfl,
    show checkedProgram.structs = [] from rfl, show checkedProgram.tables = [] from rfl,
    show checkedProgram.consts = [] from rfl, List.map_cons, List.map_nil, List.append_nil,
    List.forIn_nil, List.mapM_cons, List.mapM_nil,
    n1, n2, bind, Except.bind, pure, Except.pure]
  exact checkedEq (by decide +kernel)

def source : Aiur.Generic.Source F :=
  { program := checkedProgram, tables := { functions := [] }, tablesChecked := by rfl }

theorem checked : Aiur.Generic.prepare checkedProgram = .ok source := by
  unfold Aiur.Generic.prepare
  simp only [bind, Except.bind, pure, Except.pure, elaborated]
  have l1 : Aiur.Generic.checkLoadPatterns checkedProgram prim.name prim.body = .ok () :=
    checkedEq (by decide +kernel)
  have l2 : Aiur.Generic.checkLoadPatterns checkedProgram wrapper.name wrapper.body = .ok () :=
    checkedEq (by decide +kernel)
  have templates : Aiur.Generic.prepareTemplates { checkedProgram with functions := [] } =
      .ok { checkedProgram with functions := [] } := checkedEq (by decide +kernel)
  have static : Aiur.Generic.staticProgram { checkedProgram with functions := [] } =
      .ok { functions := [] } := checkedEq (by decide +kernel)
  simp only [show checkedProgram.functions = [prim,wrapper] from rfl,
    List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure, l1, l2, templates, static]
  rfl

private theorem present : (checkedProgram.functions.map (·.name)).Nodup := by
  change ["BytesPrim::digest_words_eq", "Prog::checkDigest"].Nodup
  decide +kernel

theorem isEntry : source.checkEntry "Prog::checkDigest" = .ok () := checkedEq (by decide +kernel)

def digestArg (d : Fin 8 → F) : Aiur.SourceValue F :=
  .tuple [.field (d 0), .field (d 1), .field (d 2), .field (d 3),
          .field (d 4), .field (d 5), .field (d 6), .field (d 7)]

def locals (d : Fin 8 → F) : Aiur.Environment F Nat := [("a", digestArg d), ("b", digestArg d)]

private theorem prepareCall (d : Fin 8 → F) (f : Aiur.Generic.Function F)
    (hf : f ∈ checkedProgram.functions) :
    source.world.prepare f.name [digestArg d, digestArg d] = .ok ([], locals d, f.body) := by
  have hplain : f.name.toList.head? ≠ some '$' := by
    rcases (show f = prim ∨ f = wrapper by simpa [checkedProgram] using hf) with rfl | rfl <;> decide +kernel
  have ht : f.typeParams = [] := by
    rcases (show f = prim ∨ f = wrapper by simpa [checkedProgram] using hf) with rfl | rfl <;> rfl
  have hp : f.params = [("a", .array .field 8), ("b", .array .field 8)] := by
    rcases (show f = prim ∨ f = wrapper by simpa [checkedProgram] using hf) with rfl | rfl <;> rfl
  have lookup := Aiur.Generic.Program.sourceFunction?_of_mem present hf hplain ht
  simp only [source, Aiur.Generic.Source.world, Aiur.Generic.sourceWorld, lookup,
    Aiur.Generic.SourceFunction.prepare, hp, List.map_cons, List.map_nil, digestArg,
    Aiur.Value.type, Aiur.Generic.wellFormed, List.all_cons, List.all_nil, id_eq, Bool.and_true]
  split
  · rfl
  · rename_i h
    exact (h ⟨by decide +kernel, trivial⟩).elim

def eqBody : Nat → Aiur.Generic.Expr F
  | 0 => .literal 1
  | k + 1 =>
    .matchValue (.binary .sub (.index (.var "a") (7-k)) (.index (.var "b") (7-k)))
      [(.literal 0, eqBody k), (.wildcard, .literal 0)]

theorem primBody : prim.body = eqBody 8 := by
  apply eq_of_beq
  decide +kernel

theorem wrapperBody : wrapper.body = .call "BytesPrim::digest_words_eq" (some []) [.var "a", .var "b"] := by
  apply eq_of_beq
  decide +kernel

theorem evalBody (d : Fin 8 → F) (k : Nat) :
    EvalExpr source.world [] (locals d) (eqBody k) [] (.field 1) [] := by
  induction k with
  | zero => exact .literal
  | succ k ih =>
    have hproj : Aiur.projectValue (digestArg d) (7-k) = .ok (.field (d ⟨7-k, by omega⟩)) := by
      have hp : ∀ i (hi : i < 8),
          Aiur.projectValue (digestArg d) i = .ok (.field (d ⟨i, hi⟩)) := by
        intro i hi
        interval_cases i <;> rfl
      exact hp _ (by omega)
    refine EvalExpr.matchValue (input := .field 0) (middle := []) (bindings := []) (body := eqBody k)
      (.binary (.index (.var rfl) hproj) (.index (.var rfl) hproj) ?_) ?_ ih
    · simp [Aiur.evalBinOp]
    · simp [selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]

theorem compareSelf (d : Fin 8 → F) :
    EvalFn source.world "Prog::checkDigest" [digestArg d, digestArg d] [] (.field 1) [] := by
  have primRun : EvalFn source.world "BytesPrim::digest_words_eq"
      [digestArg d, digestArg d] [] (.field 1) [] := by
    refine .intro (prepareCall d prim (by simp [checkedProgram])) ?_
    rw [primBody]
    exact evalBody d 8
  refine .intro (prepareCall d wrapper (by simp [checkedProgram])) ?_
  rw [wrapperBody]
  exact .call (.cons (.var rfl) (.cons (.var rfl) .nil)) primRun

open IxCCAiur.IxVM.Blake3Linear
open IxCCAiur.IxVM.Wire (byteListOfUInt8List)
def vectorA : Blake3.Pure.CV :=
  #v[4199245874, 1305002024, 285548911, 4228828842, 2294772049, 2310686865, 2723843360, 2566522263]

theorem actualA : cvOfDigestWords (blake3LinearByteListWords (byteListOfUInt8List [65])) = vectorA := by
  decide +kernel

def asFields (cv : Blake3.Pure.CV) : Fin 8 → F := fun i => (cv[i].toNat : F)

/-- A concrete evaluation, with a separately supplied expected digest. The byte
list returned by the guarded encoder is exactly the input to the checked hash. -/
theorem checkedRun :
    Nonempty (Aiur.Generic.prepare checkedProgram = .ok source ∧
      source.checkEntry "Prog::checkDigest" = .ok () ∧
      ∃ (v : IxCC.Fir.Val) (cv : Blake3.Pure.CV),
        IxCC.Fir.run linkageProgram 2 10 [.lit (.nat 65), empty] = .ok v ∧
        IxCC.Fir.run linkageProgram (blake3LinearByteListWordsFirDepth (byteListOfUInt8List [65])) 0 [v] =
          .ok (BoundLink.firDigestWords layout.cd cv) ∧
        cv = vectorA ∧
        EvalFn source.world "Prog::checkDigest"
          [digestArg (asFields cv), digestArg (asFields vectorA)] [] (.field 1) []) := by
  refine ⟨checked, isEntry, utf8A, cvOfDigestWords (blake3LinearByteListWords (byteListOfUInt8List [65])),
    runCaller, runOne, actualA, ?_⟩
  rw [actualA]
  exact compareSelf _

/-- info: 'Refine.EndToEnd.StreamBindingWitness.checkedRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkedRun

def refs : List Aiur.Modules.Ref := [.mk "BytesPrim" [], .mk "Prog" []]
private theorem bytePath :
    Aiur.Modules.splitPath "BytesPrim::digest_words_eq" = ["BytesPrim", "digest_words_eq"] := by
  unfold Aiur.Modules.splitPath
  dsimp only [Id.run, ForIn.forIn]
  repeat (rw [Lean.Loop.forIn_eq_of_monadTail]; simp)
  rfl
private theorem entryPath :
    Aiur.Modules.splitPath "Prog::checkDigest" = ["Prog", "checkDigest"] := by
  unfold Aiur.Modules.splitPath
  dsimp only [Id.run, ForIn.forIn]
  repeat (rw [Lean.Loop.forIn_eq_of_monadTail]; simp)
  rfl

/-- Both references required to assemble the fixture are present. -/
theorem referencesPresent :
    refs.contains (.mk "BytesPrim" []) = true ∧ refs.contains (.mk "Prog" []) = true := by
  simp [refs]

-- Executable checks only. Neither supplies a proof to the kernel.
#guard refs.contains (.mk "BytesPrim" []) && refs.contains (.mk "Prog" [])
#guard match Aiur.Modules.prepare mods ["Prog::checkDigest"] with
  | .error _ => false
  | .ok p =>
    p.entries == ["Prog::checkDigest"] &&
    p.environment.source.program.findFunction? "BytesPrim::digest_words_eq" == some prim &&
    p.environment.source.program.findFunction? "Prog::checkDigest" == some wrapper

private def names (owner : Aiur.Modules.Ref) :
    Aiur.Modules.Relocation mods owner [] refs where
  lookup := rebind
  valid := by
    intro access path name ok
    unfold rebind at ok
    split at ok
    · rename_i heq
      obtain rfl := beq_iff_eq.mp heq
      cases ok
      refine ⟨.mk "BytesPrim" [], ?_, referencesPresent.1⟩
      have denotes : Aiur.Modules.NameDenotes mods owner [] "BytesPrim::digest_words_eq"
          (.mk "BytesPrim" []) (Aiur.Modules.rename (Aiur.Modules.Ref.mk "BytesPrim" []).symbol "digest_words_eq") :=
        .qualified (ref := .mk "BytesPrim" []) (member := "digest_words_eq")
          (by simpa [Aiur.Modules.Ref.symbol] using bytePath)
          (.definitions (decl := {name := "BytesPrim", body := .definitions {program := library}})
            (definitions := {program := library}) rfl rfl .nil rfl)
      simpa [Aiur.Modules.Ref.symbol, Aiur.Modules.rename] using denotes
    · contradiction

def assembly : Aiur.Modules.Assembly mods where
  instances := refs
  fragments := {
    values := [
      { key := .mk "BytesPrim" []
        decl := {name := "BytesPrim", body := .definitions {program := library}}
        definitions := {program := library}
        found := rfl
        body := rfl
        arity := rfl
        names := names (.mk "BytesPrim" [])
        program := {functions := [prim]}
        relocated := by simpa [Aiur.Modules.Ref.symbol, names] using rewritePrim },
      { key := .mk "Prog" []
        decl := {name := "Prog", body := .definitions {program := callerProgram}}
        definitions := {program := callerProgram}
        found := rfl
        body := rfl
        arity := rfl
        names := names (.mk "Prog" [])
        program := {functions := [wrapper]}
        relocated := by simpa [Aiur.Modules.Ref.symbol, names] using rewriteWrapper }]
    covers := rfl }
  program := checkedProgram
  assembled := rfl

def selection : Aiur.Modules.Selection mods assembly.instances where
  external := "Prog::checkDigest"
  resolved := {
    target := .mk "Prog" []
    name := "Prog::checkDigest"
    denotes := by
      have found : Aiur.Modules.NameDenotes mods (.mk "" []) [] "Prog::checkDigest"
          (.mk "Prog" []) (Aiur.Modules.rename (Aiur.Modules.Ref.mk "Prog" []).symbol "checkDigest") :=
        .qualified (ref := .mk "Prog" []) (member := "checkDigest")
          (by simpa [Aiur.Modules.Ref.symbol] using entryPath)
          (.definitions (decl := {name := "Prog", body := .definitions {program := callerProgram}})
            (definitions := {program := callerProgram}) rfl rfl .nil rfl)
      simpa [Aiur.Modules.Ref.symbol, Aiur.Modules.rename] using found
    closed := referencesPresent.2 }

def prepared : Aiur.Modules.Prepared mods :=
  ⟨⟨assembly, source, checked⟩, [selection]⟩

theorem selectedLink :
    Nonempty (StreamBindings.Linked (instantiate prepared) ∧
      StreamBindings.GuardedLinked (instantiate prepared) ∧
      prepared.entries = ["Prog::checkDigest"] ∧
      EvalFn prepared.environment.source.world "Prog::checkDigest"
        [digestArg (asFields vectorA), digestArg (asFields vectorA)] [] (.field 1) []) := by
  obtain ⟨linkedProof, guardedProof⟩ := positiveLink prepared
  exact ⟨linkedProof, guardedProof, rfl, compareSelf _⟩

/-- info: 'Refine.EndToEnd.StreamBindingWitness.selectedLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selectedLink

end Refine.EndToEnd.StreamBindingWitness
