import IxCC.Src.Proof.WordDec
import IxCC.Src.Admit
import IxCC.Src.Pinned
import IxCC.Src.NatMap
import IxCC.Crypto.B2M16
import IxCC.Ixon.V3.Wire
import IxCC.Ixon.Merkle
import IxCC.X86.ELF
import IxCC.X86.Exe.Read
import IxCC.X86.Exe.Cert
import IxCC.Xv.Alloc.State
import IxCC.Backend
import IxCC.Compile
import IxCC.Shape.Src.Check
import IxCC.Shape.Src.SynthT
import IxCC.Shape.Src.Produce

/-! # Self-Hosting Compiler Blockers Regression Suite (`B4`, `B5`, `B6`, `B7`, `B8-part1`, `B10`)

Covers every Track-2 self-hosting blocker closed on Ix 0.6.0 ("Bourbaki"):
- **`B4` (`WordOp.decEq/decLt/decLe`)**: lowered `.eqn` bodies (`decWordBoolRhs`,
  `decWordBody`, `checkDecWord`) and their exact `SrcEval` refinement soundness
  proofs (`IxCC.Src.Proof.WordDec`), fenced to standard Lean axioms only.
- **`B5` (Zero power-of-2 `Nat.mul/div/mod`)**: `Crypto.B2M16`, `Src.NatMap`
  (`0`-axiom pure `setF`/`get?`), `X86.ELF.alignUp{4,8,16}`, `X86.Exe.Read.mul56`,
  and `X86.Exe.Cert.alignUp{8,4096}` equivalence proofs + KAT checks.
- **`B6` (Zero non-allowlisted opaques)**: pure `Xv.Alloc.gprName` / `Backend.Error.toString`
  (no `Std.Format`/`Repr`), structural `Ixon.V3.expandedWithin` / `Ixon.Merkle.rootCanonical`
  (no `repeatM.impl`), and `Src.Pinned.dr4OpaqueByValuePins`.
- **`B7` (`Ixon.V3.exprDepthLimit`)**: raised `256 → 1024`.
- **`B8-part1` (Scaling caps)**: `AdmitConfig.maxConsts = 262144` (`1 <<< 18`) and
  `Compile.maxShapeInsts = 32768`.
- **`B10` (`SrcShape`)**: `Produce.tyEval` `.letE` + `.opaque` `.pi`, `St.gas = 4000000`,
  `isBetaLam` / `Exp.dom` multi-argument beta-redex synthesis, `letShapes` / `letShapesT`
  / `dedupShapes`, and their soundness axiom fences. -/

set_option autoImplicit false

namespace IxCCTests.SelfHostBlockersTests

open IxCC

/-! ## B4: WordOp.decEq / decLt / decLe Lowering & Axiom Fences -/

#guard Src.WordOp.decEq.isDecision == true
#guard Src.WordOp.decLt.isDecision == true
#guard Src.WordOp.decLe.isDecision == true
#guard Src.WordOp.add.isDecision == false

/-- info: 'IxCC.Src.Proof.WordDec.decWordBoolRhs_mentions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Proof.WordDec.decWordBoolRhs_mentions

/-- info: 'IxCC.Src.Proof.WordDec.decWordBoolRhs_no_natPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Proof.WordDec.decWordBoolRhs_no_natPow

/-- info: 'IxCC.Src.Proof.WordDec.eval_decWordBoolRhs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Proof.WordDec.eval_decWordBoolRhs_eq

/-- info: 'IxCC.Src.Proof.WordDec.eval_decWordBody_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Proof.WordDec.eval_decWordBody_eq

/-- info: 'IxCC.Src.Proof.WordDec.run_decWord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Proof.WordDec.run_decWord_eq

/-- info: 'IxCC.Src.Proof.WordDec.checkDecWord_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Proof.WordDec.checkDecWord_sound

/-! ## B5: Power-of-2 Shift/Add/Mask Replacements (Zero `Nat.mul/div/mod`) -/

example : X86.ELF.alignUp4 0 = 0 ∧ X86.ELF.alignUp4 1 = 4 ∧ X86.ELF.alignUp4 4 = 4 ∧
    X86.ELF.alignUp8 9 = 16 ∧ X86.ELF.alignUp16 17 = 32 := by decide

example : X86.Exe.Read.mul56 0 = 0 ∧ X86.Exe.Read.mul56 1 = 56 ∧
    X86.Exe.Read.mul56 16 = 896 := by decide

example : X86.Exe.Cert.alignUp8 0 = 0 ∧ X86.Exe.Cert.alignUp8 7 = 8 ∧
    X86.Exe.Cert.alignUp4096 0 = 0 ∧ X86.Exe.Cert.alignUp4096 1 = 4096 ∧
    X86.Exe.Cert.alignUp4096 4096 = 4096 ∧ X86.Exe.Cert.alignUp4096 4097 = 8192 := by decide

#guard Crypto.B2M16.hash ByteArray.empty == Crypto.B2M16.katDigestEmpty
#guard Crypto.B2M16.hash Crypto.B2M16.katBytesAbc == Crypto.B2M16.katDigestAbc
#guard Crypto.B2M16.root ByteArray.empty != Crypto.B2M16.Digest64.zero
#guard Crypto.B2M16.root Crypto.B2M16.katBytesAbc != Crypto.B2M16.root ByteArray.empty

/-- info: 'IxCC.X86.ELF.alignUp4_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.ELF.alignUp4_eq

/-- info: 'IxCC.X86.ELF.alignUp8_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.ELF.alignUp8_eq

/-- info: 'IxCC.X86.ELF.alignUp16_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.ELF.alignUp16_eq

/-- info: 'IxCC.X86.Exe.Read.mul56_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Read.mul56_eq

/-- info: 'IxCC.X86.Exe.Cert.alignUp4096_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.alignUp4096_eq

/-- info: 'IxCC.X86.Exe.Cert.alignUp8_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Cert.alignUp8_eq

/-- info: 'IxCC.Src.NatMap.setF_succ' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.NatMap.setF_succ

/-! ## B6: Zero Non-Allowlisted Opaques (Pure Error Renderers, Structural Loops, Pinned Opaques) -/

#guard Xv.Alloc.gprName .rax == "rax"
#guard Xv.Alloc.gprName .r15 == "r15"
#guard (Backend.Error.check .malformedControl).toString == "x86 validation: malformedControl"
#guard (Backend.Error.symbols "main").toString == "stacking: two exports share the symbol main"
#guard Src.Pinned.dr4OpaqueByValuePins.length >= 15
#guard Ixon.V3.expandedWithin #[] 16 #[.sort 0] == true
#guard Ixon.Merkle.rootCanonical #[] == Ixon.Merkle.zeroAddress

/-! ## B7 & B8-part1: Depth and Scaling Caps -/

example : Ixon.V3.exprDepthLimit = 1024 := rfl

private def nestedApps (n : Nat) : Ixon.V3.Expr :=
  (List.range n).foldl (fun e _ => .app e (.var 0)) (.var 0)

-- The starting variable contributes one level. Depth 257 exercises the
-- constructor and field fixtures that previously failed at ingress.
#guard (nestedApps 256).withinBudget
#guard (nestedApps 1023).withinBudget
#guard !(nestedApps 1024).withinBudget
#guard (Ixon.V3.decodeExpr (Ixon.V3.exprBytes (nestedApps 1023))).isOk
#guard (Ixon.V3.decodeExpr (Ixon.V3.exprBytes (nestedApps 1024))).toOption.isNone
example : ({} : Src.AdmitConfig).maxConsts = 262144 := rfl
example : Compile.maxShapeInsts = 32768 := rfl

/-! ## B10: SrcShape Producer Gas, Multi-Arg Beta-Redex Synthesis & Soundness Fences -/

example : ({} : SrcShape.Produce.St).gas = 4000000 := rfl

private def twoArgBetaTerm : Src.Term :=
  let lam2 : Src.Term := .lam {} (.sort .zero) (.lam {} (.sort .zero) (.var 0))
  .app (.app lam2 (.natLit 1) .strict .rel) (.natLit 2) .strict .rel

#guard SrcShape.isBetaLam (.lam {} (.sort .zero) (.var 0)) == true
#guard SrcShape.isBetaLam (.app (.lam {} (.sort .zero) (.var 0)) (.natLit 1) .strict .rel) == true
#guard SrcShape.isBetaLam (.const 0 []) == false
#guard Shape.Shape.nat ∈ SrcShape.synth [] [] [] none [] [] twoArgBetaTerm (.full .nat)
#guard Shape.Shape.nat ∈ SrcShape.synthT [] [] [] [] none [] [] [] twoArgBetaTerm (.full .nat)

/-- info: 'IxCC.SrcShape.mem_of_mem_dedupShapes' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.SrcShape.mem_of_mem_dedupShapes

/-- info: 'IxCC.SrcShape.mem_letShapes' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.mem_letShapes

/-- info: 'IxCC.SrcShape.mem_letShapesT' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.mem_letShapesT

/-- info: 'IxCC.SrcShape.synth_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.synth_sound

/-- info: 'IxCC.SrcShape.synthT_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.synthT_sound

end IxCCTests.SelfHostBlockersTests
