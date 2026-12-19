import IxCC.Compile.Proof

/-!
# The scalar shape route never traps (`IxCCCorrect.ScalarNoTrap`)

The scalar shape check (`Compile.checkShapeZero`, `Compile.checkShapeRc`, behind
`Compile.checkShape`) gives `¬ Front.GoesWrong` at root 0, and `GoesWrong` counts a trap
(`Sem.Simulation.GoesWrong`). So a root the scalar route accepts never traps on `Nat` literals of
its arity, at any clock, with no check beyond the shape check: the trap-free conjuncts of the array
route (`groundShapeCheckSrcAT`) are not needed here.
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Lam.Erase.Proof (CheckedProgram)

/-- A checked program's run at root 0 that does not go wrong is not a trap of SrcEval. -/
theorem srcRun_ne_trap {s : CheckedProgram} {ns : List Nat} {k : Nat} {addr : Ixon.Address}
    {root : Src.CId} (hr : s.p.roots.head? = some (addr, root))
    (h : ¬ (Sem.Lang.run s (0, ns) k).GoesWrong) :
    Src.run s.p k root (ns.map Src.Value.lit) ≠ .trap := by
  intro ht
  apply h
  have h0 : s.p.roots[0]? = some (addr, root) := by
    rw [← List.head?_eq_getElem?]; exact hr
  show (Lam.Erase.Proof.srcRun s (0, ns) k).GoesWrong
  simp only [Lam.Erase.Proof.srcRun, h0, ht, Sem.Result.map, Sem.Result.bind]
  trivial

/-- **The scalar shape route never traps** (zero-RC-format path): when `checkShapeZero` accepts at
`n` parameters, root 0 on `Nat` literals of arity `n` never traps at any clock. -/
theorem checkShapeZero_noTrap {a : Recheck.Artifact} {n : Nat} {sc : SrcShape.Cert}
    (h : Compile.checkShapeZero a n = .ok sc) {addr : Ixon.Address} {root : Src.CId}
    (hr : a.front.src.roots.head? = some (addr, root)) (ns : List Nat) (hns : ns.length = n)
    (k : Nat) : Src.run a.front.src k root (ns.map Src.Value.lit) ≠ .trap :=
  srcRun_ne_trap (s := ⟨a.front.src, a.front.checked⟩) hr fun hw =>
    Compile.checkShapeZero_notWrong h ns hns ⟨k, .inl hw⟩

/-- **The scalar shape route never traps** (plain-RC path): when `checkShapeRc` accepts at `n`
parameters, root 0 on `Nat` literals of arity `n` never traps at any clock. -/
theorem checkShapeRc_noTrap {a : Recheck.RcReplay.Artifact} {n : Nat} {sc : SrcShape.Cert}
    (h : Compile.checkShapeRc a n = .ok sc) {addr : Ixon.Address} {root : Src.CId}
    (hr : a.front.src.roots.head? = some (addr, root)) (ns : List Nat) (hns : ns.length = n)
    (k : Nat) : Src.run a.front.src k root (ns.map Src.Value.lit) ≠ .trap :=
  srcRun_ne_trap (s := ⟨a.front.src, a.front.checked⟩) hr fun hw =>
    Compile.checkShapeRc_notWrong h ns hns ⟨k, .inl hw⟩

end IxCC.Correct
