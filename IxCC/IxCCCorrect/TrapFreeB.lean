import IxCC.Exe.CertTrapFree
import IxCCCorrect.GroundArrayLT
import IxCCCorrect.GroundShape

/-!
# A grounded executable never traps (`IxCCCorrect.TrapFreeB`)

The grounded level's hooks on the array routes run the trap-free check on a second kernel `k'` (in
production: the acceptance of the closure with the in-range record added, `trapFreeKernel`) next
to the array grounding on the claim's kernel `k`. Both checks read the same source program,
certificate and target, so the root is the same: the first root of the source, at the target.
`groundShapeCheckSrcATB_sound` and `groundShapeCheckStdinATB_sound` give the claim's array
grounding on `k` unchanged, and that root never traps; every hypothesis of the never-trap theorems
is discharged from `k'` alone, and the statements hold for every `k'`, so nothing about how `k'`
was built is assumed.

`NeverTraps limits bytes v` is the shipped file's statement: the core image the trailer carries
is the build of an artifact a certificate replays from the program ingested from the claim's
environment, and the first root of the artifact's source, the claim's target, never traps at any
clock, on `Nat` literals of its arity (a plain executable) or on the `ByteArray` value of any byte
string (a standard-input executable). Each grounded verifier establishes it:
`neverTraps_of_verifyExeBytesGrounded` (the scalar route, whose shape check already excludes a
trap), `neverTraps_of_verifyExeBytesGroundedAT` (the array route) and
`neverTraps_of_verifyExeBytesGroundedBytes` (standard input).
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Src (Value Program CId)

universe u

/-! ## The two-kernel checks -/

/-- **Soundness of the two-kernel trap-free check.** -/
theorem groundShapeCheckSrcATB_sound {k k' : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {sc : SrcShape.Cert} {thm : Ixon.Address} {target : Ixon.Address}
    {abi : Abi}
    (h : groundShapeCheckSrcATB k k' src checked ann view sc thm target = .ok abi)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    groundShapeCheckSrcA k src checked ann view sc target = .ok abi ∧
    ∃ root, src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = arityOf src root →
        ∀ fuel, IxCC.Src.run src fuel root (ns.map Value.lit) ≠ .trap := by
  unfold groundShapeCheckSrcATB at h
  cases hA : groundShapeCheckSrcA k src checked ann view sc target with
  | error e => rw [hA] at h; cases h
  | ok abi' =>
    rw [hA] at h
    dsimp only at h
    cases hT : groundShapeCheckSrcAT k' src checked ann view sc (ltKeysOf src thm) target with
    | error e => rw [hT] at h; cases h
    | ok abiT =>
      rw [hT] at h
      cases h
      exact ⟨rfl, groundShapeCheckSrcAT_noTrap hT V⟩

/-- **Soundness of the two-kernel trap-free check on a standard-input root.** -/
theorem groundShapeCheckStdinATB_sound {k k' : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {ids : Exe.ByteArrayIds} {sc : SrcShape.Cert} {thm : Ixon.Address} {target : Ixon.Address}
    {abi : Abi}
    (h : groundShapeCheckStdinATB k k' src checked ann view ids sc thm target = .ok abi)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    groundShapeCheckStdinA k src checked ann view ids sc target = .ok abi ∧
    ∃ root, src.roots.head? = some (target, root) ∧
      ∀ (bs : List UInt8) (vBa : Value),
        Recheck.srcByteArray? src ids (.val (.irr (some (.const ids.u8Ind [])) [] []))
          (.val (.irr (some (.const ids.u8Ind [])) [] [])) bs = some vBa →
        ∀ fuel, IxCC.Src.run src fuel root [vBa] ≠ .trap := by
  unfold groundShapeCheckStdinATB at h
  cases hA : groundShapeCheckStdinA k src checked ann view ids sc target with
  | error e => rw [hA] at h; cases h
  | ok abi' =>
    rw [hA] at h
    dsimp only at h
    cases hT : groundShapeCheckStdinAT k' src checked ann view ids sc (ltKeysOf src thm)
        target with
    | error e => rw [hT] at h; cases h
    | ok abiT =>
      rw [hT] at h
      cases h
      exact ⟨rfl, groundShapeCheckStdinAT_noTrap hT V⟩

/-- The first root of `src` is `target`, and on `Nat` literals of its arity it never traps at any
clock. -/
def RootNoTrap (src : Program) (target : Ixon.Address) : Prop :=
  ∃ root, src.roots.head? = some (target, root) ∧
    ∀ ns : List Nat, ns.length = arityOf src root →
      ∀ fuel, IxCC.Src.run src fuel root (ns.map Value.lit) ≠ .trap

/-- **Soundness of the two-kernel trap-free `Nat` library check.** -/
theorem groundNatEntriesTB_sound {k k' : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {E : List (Lam.Prim × CId × CId)} {thm : Ixon.Address}
    (h : groundNatEntriesTB k k' src ann E thm = .ok ())
    (V : Type u) [Ix.Kernel.SetTheory V] :
    groundNatEntries k src ann E = .ok () ∧
    ∀ op e thmE, (op, e, thmE) ∈ E →
      ∀ ns : List Nat, ns.length = op.arity →
        ∀ fuel, IxCC.Src.run src fuel e (ns.map Value.lit) ≠ .trap := by
  obtain ⟨h1, h2⟩ := groundNatEntriesTB_natEntries h
  exact ⟨h1, groundNatEntriesT_noTrap h2 V⟩

end IxCC.Correct
