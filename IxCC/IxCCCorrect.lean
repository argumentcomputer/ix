import IxCCCorrect.Claim
import IxCCCorrect.Process
import IxCCCorrect.Tiers
import IxCCCorrect.Reading
import IxCCCorrect.AdmitsKernel
import IxCCCorrect.Routes
import IxCCCorrect.Today
import IxCCCorrect.Progress
import IxCCCorrect.Shape
import IxCCCorrect.Shape1
import IxCCCorrect.Shape1Check
import IxCCCorrect.Shape2
import IxCCCorrect.Shape2Check
import IxCCCorrect.Shape2Produce
import IxCCCorrect.ShapeHook
import IxCCCorrect.ShapeTree
import IxCCCorrect.Compile
import IxCCCorrect.CompileCertified
import IxCCCorrect.CompileAdmitted
import IxCCCorrect.GroundRoot
import IxCCCorrect.GroundCheck
import IxCCCorrect.GroundExt
import IxCCCorrect.NatEntryRoot
import IxCCCorrect.GroundExtRes
import IxCCCorrect.Compose
import IxCCCorrect.ComposeExe
import IxCCCorrect.GroundShape
import IxCCCorrect.ComposeExit
import IxCCCorrect.UniqueIota
import IxCCCorrect.UniqueNat
import IxCCCorrect.CanonLaw
import IxCCCorrect.UniqueEnum
import IxCCCorrect.SpineIota
import IxCCCorrect.Unique
import IxCCCorrect.ReadClosure
import IxCCCorrect.VerifySound
import IxCCCorrect.GroundShapeRc
import IxCCCorrect.Fence
import IxCCCorrect.Trailer
import IxCCCorrect.VerifySoundShipped
import IxCCCorrect.CliCompile
import IxCCCorrect.ShapedT
import IxCCCorrect.TrapTiers
import IxCCCorrect.GroundArray
import IxCCCorrect.GroundArrayL
import IxCCCorrect.GroundArrayExt
import IxCCCorrect.GroundStrRes
import IxCCCorrect.StrView
import IxCCCorrect.ExtRead
import IxCCCorrect.ExtShape
import IxCCCorrect.GroundExtDirect
import IxCCCorrect.GroundObject
import IxCCCorrect.GroundObjectT
import IxCCCorrect.GroundArrayLT
import IxCCCorrect.ScalarNoTrap
import IxCCCorrect.TrapFreeB
import IxCCCorrect.OptTiers
import IxCCCorrect.GroundShapeT
import IxCCCorrect.VerifySoundStdin
import IxCCCorrect.VerifySoundStdinA
import IxCCCorrect.Ep1Bridge
import IxCCCorrect.Ep1Bridge.Shipped
import IxCCCorrect.CellsBytesSound
import IxCCCorrect.Ep1Bridge.CellsShipped
import IxCCCorrect.CellsExtDirect
import IxCCCorrect.CellsExtDirectW

/-!
# `IxCCCorrect`: the target statements of IxCC

What a compiled executable's argument has to establish, written as Lean
propositions that elaborate, and what the existing theorems establish today.

* `IxCCCorrect.Claim`: the public claim (`Claim`), its ABI and its binding to a
  shipped file (`Claim.Binds`).
* `IxCCCorrect.Process`: the process of a shipped file over the existing
  processor and system-call specifications (`LoadedFile`, `execImage`), and what a
  trace shows (`stdout`, `exitStatus`, `SysAllowed`, `Kept`, `Ended`).
* `IxCCCorrect.Tiers`: kernel meaning (`Admits`, `Agrees`), the three tiers
  (`Tier1`, `Tier2`, `Tier3`) and `Correct`.
* `IxCCCorrect.Routes`: the certified and the certifying route as statements
  (`CertifiedRoute`, `CertifyingRoute`).
* `IxCCCorrect.Today`: `CorrectToday`, and the proof that today's verifier
  establishes it (`correctToday_of_accepts`).
* `IxCCCorrect.Progress`: source progress in the two strengths the tiers need
  (`NeverStuck`, `NeverWrong`), the targets (`SafetyProgress`,
  `FunctionalProgress`), and the proofs that each strength removes the
  "source goes wrong" disjunct from `Recheck.sound`, `RcReplay.sound` and the plain
  executable theorems.
* `IxCCCorrect.Shape`: the first program class with progress proved (`allOk`,
  `neverWrong_of_shape`), by a syntactic typing of SrcEval's values.
* `IxCCCorrect.Shape1`, `IxCCCorrect.Shape1Check`: the second class, first-order
  `Nat` and enumeration programs with irrelevant positions, `case` and recursors,
  with its decision (`certOk`, `neverWrong_of_cert_nat`).
* `IxCCCorrect.Shape2`, `IxCCCorrect.Shape2Check`: the third class, with data
  (constructors with parameters and fields, `case` at data, projections), its decision,
  and `run_ok_vals`, the unviewed statement at any shaped argument values.
* `IxCCCorrect.Shape2Produce`: an untrusted producer of shape certificates from a
  checked source program (run on the committed closures by `tests-shape`).
* `IxCCCorrect.ShapeHook`: the shape check beside the recheck path (`runShaped`), and
  `Recheck.sound` with no "source goes wrong" case from its acceptance alone
  (`runShaped_sound`); `neverStuck_checked`, the unviewed statement.
* `IxCCCorrect.ShapeTree`: results with fields on the reference-counted path: the
  decision that the tree view reads a result shape (`mapReads`, `reads_val`), and
  `rcRunShaped_sound`, `RcReplay.sound` with no "source goes wrong" case for `Nat` and
  constructor-tree results.
* `IxCCCorrect.Compile`: the certified route as it stands. `CompiledToday`, the
  proposition of `CorrectToday`'s strength about the pure compiler's output
  (`IxCC.Compile.compile`), with the proof that every output meets it
  (`compile_today`, `compile_route`), and `compileWith`, the compiler with the two
  further checks of the route between its stages.
* `IxCCCorrect.CompileCertified`: the certified route's compiler, `compileShaped` (HOOK (a)
  shape enforcement) and `compileCertifiedGrounded` (production `IxCC.Compile.compileCertifiedGrounded`,
  wiring both HOOK (a) shape and HOOK (b) `IxCC.Ground.Pipeline` grounding into `ixcc compile` by
  default), proving `CompiledSound` (`compileShaped_sound`) and full `LayoutIs ∧ Tier1 ∧ Tier2`
  (`compileCertifiedGrounded_sound`) across both zero-RC/immortal and plain-RC executables.
* `IxCCCorrect.GroundRoot`, `IxCCCorrect.GroundCheck`: the grounding root theorem at a
  canonical result in the existence form `SameDenotation` asks for (`Grounded.same`), and
  soundness of production `IxCC.Ground.Pipeline.groundCheck` (`groundCheck_sound`).
* `IxCCCorrect.Compose`, `IxCCCorrect.ComposeExe`: the compiled object, and what the plain
  executable prints, agree with the kernel meaning of the claimed address
  (`recheck_agrees`, `plain_exe_tier1Stdout`), under `NeverWrong` and `ReturnsCanon`.
* `IxCCCorrect.GroundShape`: soundness of production `IxCC.Ground.Pipeline.groundShapeCheck`
  and `tier1Check` (`groundShapeCheck_sound`, `recheck_agrees_shaped`,
  `plain_exe_tier1Stdout_shaped`, `tier1Check_sound`), wired into default `ixcc compile`
  (`IxCC.Compile.compileCertifiedGrounded`, `compileCertifiedGrounded_sound`) and default
  `ixcc verify-exe` (`IxCC.Exe.Cert.verifyExeBytesGrounded`,
  `correctGroundedShipped_of_verifyExeBytesGrounded`).
* `IxCCCorrect.ComposeExit`: the second clause of `Tier1` (a trace that exits with status 0 wrote
  the whole rendering of an agreeing answer), and `tier1Check_sound_core`: `Admits` and both
  clauses for the checked core (`Tier1Core`), all but the shipped-file link of `Tier1`.
* `IxCCCorrect.Unique`: two answers that agree are equal, at a `Nat` result, where a set theory
  exists and the environment stores what separates numerals (`agrees_unique`).
* `IxCCCorrect.UniqueIota`: the same with `Bool.true ≠ Bool.false` from the `Bool` recursor's
  ι-law, so no stored witness theorem is needed (`agrees_unique_iota`).
* `IxCCCorrect.UniqueNat`: the same through `Nat.rec`'s ι-law (zero is no successor, the
  successor is injective), with neither `Nat.beq` nor `Bool` read (`agrees_unique_rec`).
* `IxCCCorrect.CanonLaw`: `ModelsCtorCanon`, the hypothesis recursors with parameters need
  (constructor canonicity in every model), and its transfer to the retyped reading.
* `IxCCCorrect.UniqueEnum`: the answer is unique at an enumeration result, distinct constructors
  separated by the enumeration recursor's ι-law (`agrees_unique_enum`).
* `IxCCCorrect.SpineIota`: ι at a recursor with parameters from the law's own spine, in every
  model (`spineOk_lamTele`, `paramsBlindIota`): no canonicity for parameters.
* `IxCCCorrect.Ep1Bridge`: the EP1 bridge, Route D (`docs/ep1-bridge.md`). A binary
  `verifySound`, `verifySoundStdin`, or `verifySoundStdinA` accepted that prints `#1` and
  exits 0, and a theorem `∀ x, f x = true → P` stored in a second environment, give `P` of
  the input in every model of that environment (`endToEnd_of`, `endToEnd_nat_of`,
  `endToEnd_bytes_of`, `endToEnd_bytes_of_verifySoundStdin`,
  `endToEnd_bytes_of_verifySoundStdinA`, `endToEnd_bytes_of_decided`). The model restriction
  (`Ep1Bridge.SubReading`, with `Ep1Bridge.RestrictLit`) and the deep modus ponens
  (`Ep1Bridge.DeepMP`) are its parts.
* `IxCCCorrect.Fence`: the library's axiom fence, an exact `#print axioms`
  assertion for every theorem above (each within `propext`, `Classical.choice`,
  `Quot.sound`).

The tiers, the routes and the two progress targets are definitions: nothing here
proves them. The library
imports the compiler (`IxCC`), the grounding library (`IxCCGrounding`) and
the kernel's model statement (`IxCK.Kernel.Denotes`), so it is outside the
production import root (`IxCC` must not import the grounding library, the
kernel's model or this library, `IxCC.Tools.BuildGraph`). It is built, with its
fence, by the required check `ixcc-grounding`, beside the grounding library.
-/
