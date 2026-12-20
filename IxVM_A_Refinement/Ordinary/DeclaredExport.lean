import IxVM_A_Refinement.Ordinary.WireBlock

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (ixAddr)
open IxVM.Refinement.Claim

set_option autoImplicit false

/-- The locator may vary across calls. The two records, constructor and
rule slots, reader, and gate conclusion are for the same invocation. -/
def DeclaredTop (calls : List (Call F)) (b : _root_.Address) (t : Ix.Kernel.RoleTable)
    (seeds : List _root_.Address) (env : Ixon.Env) (lim : Option Nat)
    (Top : _root_.Address → Prop) (rank : _root_.Address → Nat) : Prop :=
  GatedTop calls b t seeds env lim Top rank ∧
  ∀ rc block h, RCLimRep t b lim h rc →
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
    ∃ locator mid recAddr owner,
      Observed "KernelModeled::family_locator" [block] h locator mid ∧
      AddressRef mid recAddr locator ∧ AddressRef h owner block ∧
      WireGateAt calls block h owner recAddr locator mid ∧
      Declared.BlockAt calls t env owner recAddr block ∧
      ∀ x, Typing.UsedRef env (ixAddr recAddr) x →
        RefAllowedIn calls t b lim x ∧ ¬ InertAt t x ∧
        (Typing.Covered t x ∨ Typing.NeedOk env x) ∧
        ∃ child, recordOf env x = some child ∧
          (LocalMember child (ixAddr owner) ∨ Typing.Covered t x ∨ Top x)

theorem GatedTop.declared {calls : List (Call F)} {b : _root_.Address} {t : Ix.Kernel.RoleTable}
    {seeds : List _root_.Address} {env : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    (walk : GatedTop calls b t seeds env lim Top rank) :
    DeclaredTop calls b t seeds env lim Top rank := by
  refine ⟨walk, ?_⟩
  intro rc block h role member
  obtain ⟨locator, mid, recAddr, owner, hint, loc, address, gate, stored, ⟨_, checked⟩, deps⟩ :=
    walk.2.2 rc block h role member
  exact ⟨locator, mid, recAddr, owner, hint, loc, address, gate,
    Declared.blockAt walk.1.1.check_ok walk.1.1.runStore stored checked, deps⟩

def DeclaredExport (calls : List (Call F)) (d : Digest) : Prop :=
  Typing.ClaimExport (fun t seeds env lim top rank =>
    ∃ b, DeclaredTop calls b t seeds env lim top rank) calls d

theorem declaredExport_source : SourceSoundBounded DeclaredExport := by
  intro d value heap calls run bound bytes c parsed digest scope V seeds seed ctx hctx tb t admitted
  rcases gateWalk_source d value heap calls run bound bytes c parsed digest scope V seeds
      seed ctx hctx tb t admitted with collision | ⟨lim, top, rank, gated⟩
  · exact .inl collision
  · exact .inr ⟨_, lim, top, rank, gated.1.1.runStore, ctx.binding, gated.declared⟩

theorem declaredExport_circuit : CircuitSound DeclaredExport :=
  circuitSound_of_bounded circuitToSource declaredExport_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.declaredExport_circuit [propext, Classical.choice, Quot.sound]
