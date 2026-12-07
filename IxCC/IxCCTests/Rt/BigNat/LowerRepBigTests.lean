import IxCC.Rt.BigNat.LowerRepBigProof

/-! # `lowerRepBig` Refinement Axiom Fences & Regression Tests

Verifies:
1. Every layer of the `IxCC.Rt.BigNat.lowerRepBig` refinement proof tower depends strictly
   on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`
   and zero custom axioms.
2. Concrete regression checks on representation compatibility (`RetCompat`), word-only
   compaction guards (`noCompactionFun_of_all_word`), rodata-free literal context invariants
   (`buildLiteralContexts_rodataAddrs_nil`), and top-level `lowerRepBig_sound` /
   `lowerRepBig_eval_ne_natOverflow` theorem signatures. -/

set_option autoImplicit false

namespace IxCCTests.Rt.BigNat.LowerRepBigTests

open IxCC IxCC.Rt IxCC.Rt.BigNat

/-! ## Axiom fences across the `lowerRepBig` refinement tower -/

/-- info: 'IxCC.Rt.BigNat.promoteRaw64ToNatVal_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.promoteRaw64ToNatVal_full_sim

/-- info: 'IxCC.Rt.BigNat.box64_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.box64_full_sim

/-- info: 'IxCC.Rt.BigNat.finishRaw64Big_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.finishRaw64Big_full_sim

/-- info: 'IxCC.Rt.BigNat.natValLow64_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.natValLow64_full_sim

/-- info: 'IxCC.Rt.BigNat.unbox64OrBigNat_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.unbox64OrBigNat_full_sim

/-- info: 'IxCC.Rt.BigNat.objToNatVal_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.objToNatVal_full_sim

/-- info: 'IxCC.Rt.BigNat.operandAtRepBig_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.operandAtRepBig_full_sim

/-- info: 'IxCC.Rt.BigNat.primitiveBig_safe_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.primitiveBig_safe_sim

/-- info: 'IxCC.Rt.BigNat.primitiveRepBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.primitiveRepBig_sim

/-- info: 'IxCC.Rt.BigNat.allocRepBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.allocRepBig_sim

/-- info: 'IxCC.Rt.BigNat.projRepBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.projRepBig_sim

/-- info: 'IxCC.Rt.BigNat.emitLimbPairBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.emitLimbPairBig_sim

/-- info: 'IxCC.Rt.BigNat.instrRepBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.instrRepBig_sim

/-- info: 'IxCC.Rt.BigNat.edgeRepBig_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.edgeRepBig_complete

/-- info: 'IxCC.Rt.BigNat.switchRepBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.switchRepBig_sim

/-- info: 'IxCC.Rt.BigNat.fusedSwitchRepBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.fusedSwitchRepBig_sim

/-- info: 'IxCC.Rt.BigNat.functionRawRepBig_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.functionRawRepBig_lowered

/-- info: 'IxCC.Rt.BigNat.BigNatRuntimeEnv.transport_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.BigNatRuntimeEnv.transport_above

/-- info: 'IxCC.Rt.BigNat.entry_rel_repBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.entry_rel_repBig

/-- info: 'IxCC.Rt.BigNat.step_enter_repBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.step_enter_repBig

/-- info: 'IxCC.Rt.BigNat.step_return_repBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.step_return_repBig

/-- info: 'IxCC.Rt.BigNat.final_return_repBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.final_return_repBig

/-- info: 'IxCC.Rt.BigNat.step_instr_repBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.step_instr_repBig

/-- info: 'IxCC.Rt.BigNat.step_call_instr_repBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.step_call_instr_repBig

/-- info: 'IxCC.Rt.BigNat.step_term_repBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.step_term_repBig

/-- info: 'IxCC.Rt.BigNat.diagram_repBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.diagram_repBig

/-- info: 'IxCC.Rt.BigNat.lowerRepBig_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.lowerRepBig_sound

/-- info: 'IxCC.Rt.BigNat.lowerRepBig_eval_ne_natOverflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.lowerRepBig_eval_ne_natOverflow

/-! ## Concrete regression checks -/

example : RetCompat .tobj .obj := Or.inr (Or.inr ⟨rfl, rfl⟩)
example : RetCompat .tobj .erased := Or.inr (Or.inl rfl)
example : RetCompat .word .word := .refl .word
example : RetCompat .erased .erased := .refl .erased

example (r₁ r₂ r₃ : Fir.Rep) (h₁ : RetCompat r₁ r₂) (h₂ : RetCompat r₂ r₃) :
    RetCompat r₁ r₃ :=
  h₁.trans h₂

/-- A concrete word-only entry block satisfies `NoCompactionFun` for any `procs` and `raw`. -/
private def sampleWordBlock (s : Own.PSig) : Cfg.Block :=
  { params := [(0, s)], body := [], term := .ret (.var 0) }

private def sampleWordCert : Fir.Rep.FunCert :=
  { params := [.word]
    ret := .word
    vars := Src.NatMap.ofDense [.word] }

example (s : Own.PSig) (procs : BigNatProcs) (f : Fir.FunId)
    (params : List Lir.VReg) (raw : List Lir.Block) :
    NoCompactionFun procs sampleWordCert f (sampleWordBlock s) params raw := by
  apply noCompactionFun_of_all_word
  intro p hp
  simp only [sampleWordBlock, List.mem_singleton] at hp
  subst hp
  rfl

example (strs : List String) (nats : List Nat) (litBase : Fir.FunId) :
    (buildLiteralContexts ({ rodataBase := none } : Rt.Config) strs nats litBase).2.1.rodataAddrs = [] :=
  buildLiteralContexts_rodataAddrs_nil rfl

/-- Signature stability check for `lowerRepBig_eval_ne_natOverflow`. -/
example {cfg : Rt.Config} {lib : CompiledBigNatLib} {cert : Fir.Rep.Cert}
    {P : Cfg.Program} {lo : Rt.Lowered}
    (h : lowerRepBig cfg lib cert P = .ok lo)
    (hlib : ∀ f ∈ lib.funcs, LirFuncNoOvf f)
    (g k : Nat) (ws : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word) :
    Lir.eval { lo.program with main := g } k ws mem ctx ≠ .resource .natOverflow :=
  lowerRepBig_eval_ne_natOverflow h hlib g k ws mem ctx

end IxCCTests.Rt.BigNat.LowerRepBigTests
