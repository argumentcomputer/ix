import IxMP.Spec.Limbs
import IxCC.Nat.Rep
import IxCC.BigNat.Basic

/-!
# The x86 side's limb readings are IxMP's (`IxMP.Bridge.X86`)

Two readings of a limb sequence exist on the x86 side, and both are IxMP's:

* `IxCC.NatRep` (the compiler's two representation primitives `toLimbs`/`ofLimbs`, specified over
  lists of naturals): `natOfLimbs_eq_natRep`, `canonical_iff_natRep`, `limbsOf_eq_natRep`,
  `toLimbs_toList`, `ofLimbs_eq_natOfLimbs`;
* `IxCC.BigNat` (the library over `Array UInt64`): `toNat_eq_natOfLimbs`,
  `toNatPrefix_eq_natOfWindow`, `wf_iff_canonical`, `getLimb_eq_limbAt`.

So every theorem of the existing library about `BigNat.toNat` is a theorem about
`IxMP.Spec.natOfLimbs`, by rewriting. The import goes from IxMP to the compiler, never back.
-/

set_option autoImplicit false

namespace IxMP.Bridge

open IxMP.Spec

/-! ## `IxCC.NatRep` -/

/-- IxMP's value of a limb list is `NatRep`'s on the limbs read as naturals. -/
theorem natOfLimbs_eq_natRep : ∀ (ls : List UInt64),
    natOfLimbs ls = IxCC.NatRep.natOfLimbs (ls.map UInt64.toNat)
  | [] => rfl
  | l :: ls => congrArg (fun t => l.toNat + 2 ^ 64 * t) (natOfLimbs_eq_natRep ls)

/-- IxMP's canonical form is `NatRep`'s. -/
theorem canonical_iff_natRep (ls : List UInt64) :
    Canonical ls ↔ IxCC.NatRep.CanonicalLimbs (ls.map UInt64.toNat) := by
  unfold Canonical IxCC.NatRep.CanonicalLimbs
  rw [List.getLast?_map]
  constructor
  · intro h
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨x, _, hx⟩ := List.mem_map.mp hl
      rw [← hx]
      exact UInt64.toNat_lt x
    · intro hc
      apply h
      cases hx : ls.getLast? with
      | none =>
        rw [hx] at hc
        cases hc
      | some x =>
        rw [hx] at hc
        have h0 : x.toNat = 0 := Option.some.inj hc
        rw [UInt64.toNat_inj.mp (h0.trans UInt64.toNat_zero.symm)]
  · intro h hc
    apply h.2
    exact congrArg (Option.map UInt64.toNat) hc

/-- IxMP's canonical limbs are `NatRep`'s. -/
theorem limbsOf_eq_natRep (n : Nat) : (limbsOf n).map UInt64.toNat = IxCC.NatRep.limbsOf n := by
  have hc := (canonical_iff_natRep _).mp (canonical_limbsOf n)
  have h := IxCC.NatRep.limbsOf_natOfLimbs hc
  rw [← natOfLimbs_eq_natRep, natOfLimbs_limbsOf] at h
  exact h.symm

/-- **The compiler's `toLimbs` returns IxMP's canonical limbs.** -/
theorem toLimbs_toList (n : Nat) : (IxCC.NatRep.toLimbs n).toList = limbsOf n := by
  rw [IxCC.NatRep.toList_toLimbs, ← limbsOf_eq_natRep, IxCC.NatRep.map_ofNat_map_toNat]

/-- **The compiler's `ofLimbs` is IxMP's value.** -/
theorem ofLimbs_eq_natOfLimbs (a : Array UInt64) :
    IxCC.NatRep.ofLimbs a = natOfLimbs a.toList := by
  rw [IxCC.NatRep.ofLimbs_spec, natOfLimbs_eq_natRep]

/-! ## `IxCC.BigNat` -/

/-- The library's limb read is IxMP's. -/
theorem getLimb_eq_limbAt (a : Array UInt64) (i : Nat) : IxCC.BigNat.getLimb a i = limbAt a i :=
  rfl

/-- The library's prefix value is IxMP's window from `0`. -/
theorem toNatPrefix_eq_natOfWindow (a : Array UInt64) :
    ∀ k : Nat, IxCC.BigNat.toNatPrefix a k = natOfWindow a 0 k
  | 0 => rfl
  | k + 1 => by
    show IxCC.BigNat.toNatPrefix a k + (IxCC.BigNat.getLimb a k).toNat * (2 ^ 64) ^ k = _
    rw [toNatPrefix_eq_natOfWindow a k, natOfWindow_succ_high, Nat.zero_add, getLimb_eq_limbAt,
      Nat.mul_comm ((limbAt a k).toNat)]

/-- **The library's `toNat` is IxMP's value.** -/
theorem toNat_eq_natOfLimbs (a : Array UInt64) : IxCC.BigNat.toNat a = natOfLimbs a.toList := by
  rw [natOfLimbs_toList]
  exact toNatPrefix_eq_natOfWindow a a.size

/-- **The library's normal form `WF` is IxMP's canonical form.** -/
theorem wf_iff_canonical (a : Array UInt64) : IxCC.BigNat.WF a ↔ Canonical a.toList := by
  rw [canonical_toList_iff]
  exact Iff.rfl

end IxMP.Bridge
