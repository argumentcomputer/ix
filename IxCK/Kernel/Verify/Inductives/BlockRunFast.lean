module

public import IxCK.Kernel.Verify.Inductives.BlockRun
public import IxCK.Kernel.Verify.UniformFast
public import IxCK.Kernel.Verify.InductivesFast

@[expose] public section

/-!
# The first-order uniform installer is sound (`BlockRunFast`)

Instantiates the generic installer soundness `checkBlock_sound` (`BlockRun`) at
the first-order `CoreFast` checker operations `fastOpsSilentNat` over `SilentM`,
with env invariant `StoreClosed`, and transfers it to the first-order twin
`checkBlockFast` / `blockParts?FO` through their exact equalities
(`checkBlockFast_eq`, `blockParts?FO_eq`, `Verify/UniformFast.lean`):
* `opsPackW_fastNat_rulesJ`: for any `RulesPack J`, weak-head reduction into
  `Rules.Red`;
* `checkBlockFast_rulesJ`: every block the twin accepts is a `DeclUniformRunJ`
  record and `StoreClosed` is preserved.

The theorem-blind instance (`Semantics.rulesJND`, `Rules.RedND`) lives in
`Verify/CoreFastThmBlind.lean`, next to `fastOpsPackNat_rulesJND`.
-/

namespace Ix.Kernel.BlockRun

open Ix.Kernel
open Ix.Kernel.Semantics

/-- Reflexivity guard for `isDefEqFastP`: `isDefEqFastP` never returns `.ok false` on identical terms. -/
theorem isDefEqFastP_refl_ne_false (prim : PrimEnable) (fuel : Nat) (final : FinalTrie md)
    (limit d : Nat) (e : Expr md) :
    isDefEqFastP prim fuel final limit d e e ≠ .ok false := by
  cases fuel with
  | zero => intro h; exact nomatch h
  | succ f =>
    unfold isDefEqFastP defeqFastP
    rw [exprEqFO_eq, beq_self_eq_true, if_pos rfl]
    intro h; exact nomatch h

/-- The first-order checker operations are sound for any `RulesPack J`, with
weak-head reduction into `Rules.Red`. -/
theorem opsPackW_fastNat_rulesJ {J : Judgements md} (hJ : RulesPack J) (natOps : Bool)
    (fuel : Nat) (pre : Bool) :
    OpsPackW excObsSilent (fastOpsSilentNat (md := md) natOps fuel pre) J Rules.Red StoreClosed :=
  let hF := fastOpsPackNat_of_rulesPack natOps hJ fuel pre
  { pred := blockEnvPred_storeClosed
    annot := hF.annot
    annotClosed := hF.annotClosed
    infer := hF.infer
    defeq := hF.defeq
    defeqRefl := fun env d e _ => isDefEqFastP_refl_ne_false { natOps } fuel (mkTrieOfEnv env) 0 d e
    sort := hF.sort
    leq := hF.leq
    whnf := fun env _ _ _ hSC h =>
      whnfFast_soundP (mkTrieOfEnv_agree env) hSC (by simp [PrimEnableValid]) h }

/-- **The first-order uniform installer is sound** for any `RulesPack J`. -/
theorem checkBlockFast_rulesJ {J : Judgements md} (hJ : RulesPack J) {natOps : Bool}
    {env env₂ : Env md} (hSC : StoreClosed env) {block : List (ConstantInfo md)} {nP : Nat}
    {p₀ : BlockParts md} (hparts : blockParts?FO nP block = some p₀)
    (h : checkBlockFast env block p₀ natOps = .ok env₂) :
    DeclUniformRunJ J Rules.Red env block nP env₂ ∧ StoreClosed env₂ := by
  rw [blockParts?FO_eq] at hparts
  rw [checkBlockFast_eq env block p₀ natOps] at h
  exact checkBlock_sound (opsPackW_fastNat_rulesJ hJ natOps fastCheckFuel false) hSC hparts h

end Ix.Kernel.BlockRun

/-- info: 'Ix.Kernel.BlockRun.checkBlockFast_rulesJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.BlockRun.checkBlockFast_rulesJ
