import IxVM_A_Refinement.Ordinary.ElimDeclared

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (ixAddr)
open IxVM.Refinement.Claim

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 120000

/-- The G1 declaration evidence and the two elimination tests are for
one owner and the same selected recursor, also for an assumed-context walk. -/
def EliminationTop (calls : List (Call F)) (b : _root_.Address) (t : Ix.Kernel.RoleTable)
    (seeds : List _root_.Address) (env : Ixon.Env) (lim : Option Nat)
    (Top : _root_.Address → Prop) (rank : _root_.Address → Nat) : Prop :=
  DeclaredTop calls b t seeds env lim Top rank ∧
  ∀ rc block h, RCLimRep t b lim h rc →
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
    ∃ locator mid recAddr owner,
      Observed "KernelModeled::family_locator" [block] h locator mid ∧
      AddressRef mid recAddr locator ∧ AddressRef h owner block ∧
      WireGateAt calls block h owner recAddr locator mid ∧
      Declared.BlockAt calls t env owner recAddr block ∧
      (∀ data es, Declared.ReadsBlock calls t env owner recAddr block data es →
        DeclaredElimination data es) ∧
      ∀ x, Typing.UsedRef env (ixAddr recAddr) x →
        RefAllowedIn calls t b lim x ∧ ¬ InertAt t x ∧
        (Typing.Covered t x ∨ Typing.NeedOk env x) ∧
        ∃ child, recordOf env x = some child ∧
          (LocalMember child (ixAddr owner) ∨ Typing.Covered t x ∨ Top x)

theorem DeclaredTop.eliminates {calls : List (Call F)} {b : _root_.Address} {t : Ix.Kernel.RoleTable}
    {seeds : List _root_.Address} {env : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat} {d : Digest}
    (walk : DeclaredTop calls b t seeds env lim Top rank) (bounded : Bounded calls)
    (records : CheckedBlocks calls d) : EliminationTop calls b t seeds env lim Top rank := by
  refine ⟨walk, ?_⟩
  intro rc block h role member
  obtain ⟨loc, mid, rb, owner, hint, ptr, base, gate, declarations, refs⟩ :=
    walk.2 rc block h role member
  have core := walk.1.1.1
  have unique : ¬ HashConflict calls := by
    rintro ⟨_, _, hx, hy, ne, same⟩
    exact ne (core.runStore.hashed_inj hx hy same)
  have originals := records.2.resolve_left unique rc block h owner base member
  exact ⟨loc, mid, rb, owner, hint, ptr, base, gate, declarations,
    fun _ _ input => gate.declaredElimination core.check_ok core.runStore bounded originals input,
    refs⟩

def EliminationExport (calls : List (Call F)) (d : Digest) : Prop :=
  Typing.ClaimExport (fun t seeds env lim top rank =>
    ∃ b, EliminationTop calls b t seeds env lim top rank) calls d

theorem eliminationExport_source : SourceSoundBounded EliminationExport := by
  intro d value heap calls run bound bytes c parsed digest scope V seeds seed ctx hctx tb t admitted
  rcases declaredExport_source d value heap calls run bound bytes c parsed digest scope V seeds
      seed ctx hctx tb t admitted with collision | ⟨env, lim, top, rank, store, b, declared⟩
  · exact .inl collision
  · exact .inr ⟨env, lim, top, rank, store, b,
      declared.eliminates bound (checkedBlocks_source d value heap calls run bound)⟩

theorem eliminationExport_circuit : CircuitSound EliminationExport :=
  circuitSound_of_bounded circuitToSource eliminationExport_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.eliminationExport_circuit [propext, Classical.choice, Quot.sound]
