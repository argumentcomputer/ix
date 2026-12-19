import IxCCGrounding.BigNatBridge
import IxCC.Nat.Rep

/-!
# The representation primitives in a model (`IxCCGrounding.NatRepModel`)

`IxCC.NatRep.toLimbs : Nat → Array UInt64` and `IxCC.NatRep.ofLimbs : Array UInt64 → Nat` are
fixed in every model of an environment by their canonical equations (`IxCC.NatRep.toLimbs_zero_eqn`,
`toLimbs_succ_eqn`, `ofLimbs_nil_eqn`, `ofLimbs_cons_eqn`), read at the model level
(`ToLimbsModel`, `OfLimbsModel`, combined as `NatRepModel`): on a literal `n`, `toLimbs` is the
array of the words of `NatRep.limbsOf n` (`toLimbs_model`, by strong induction on `n`:
`n / 2^64 < n` for `n ≠ 0`); on the array of the words of a limb list `ls`, `ofLimbs` is the
literal `NatRep.natOfLimbs ls` (`ofLimbs_model`, by induction on `ls`). The words are the
`UInt64` tower's elements (`towV`), the arrays `arraySet` over `UInt64`'s set.
-/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel

universe w

section

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- `Array.toList.{0} A x`. -/
noncomputable def toListV (M : Model V env) (ak : ArrayKeys) (A x : V) : V :=
  app (app (M.cval ak.toList (fun _ => 0)) A) x

/-- The words of a limb list, as the `UInt64` tower's elements. -/
noncomputable def limbWords (M : Model V env) (tk : TowKeys) (φ : LevelParam → Nat)
    (ls : List Nat) : List V :=
  ls.map (towV M tk 64 size64 φ)

/-- **The canonical equations of `toLimbs` (key `kTo`) in `M`**, over `UInt64`'s set
`U := M.cval tk.ty φ`, and `toLimbs`'s results in `Array.{0} U`. -/
structure ToLimbsModel (M : Model V env) (tk : TowKeys) (ak : ArrayKeys) (kTo : KKey)
    (φ : LevelParam → Nat) : Prop where
  toMem : ∀ n, app (M.cval kTo φ) (litSet M φ n) ∈ˢ
    app (M.cval ak.array (fun _ => 0)) (M.cval tk.ty φ)
  toZero : toListV M ak (M.cval tk.ty φ) (app (M.cval kTo φ) (litSet M φ 0)) =
    listSet M (M.cval tk.ty φ) []
  toSucc : ∀ n, toListV M ak (M.cval tk.ty φ) (app (M.cval kTo φ) (litSet M φ (n + 1))) =
    app (app (app (M.cval listConsName (fun _ => 0)) (M.cval tk.ty φ))
      (towV M tk 64 size64 φ ((n + 1) % size64)))
      (toListV M ak (M.cval tk.ty φ) (app (M.cval kTo φ) (litSet M φ ((n + 1) / size64))))

/-- **The canonical equations of `ofLimbs` (key `kOf`) in `M`**, over `UInt64`'s set
`U := M.cval tk.ty φ`. -/
structure OfLimbsModel (M : Model V env) (tk : TowKeys) (ak : ArrayKeys) (kOf : KKey)
    (φ : LevelParam → Nat) : Prop where
  ofNil : app (M.cval kOf φ) (arraySet M ak (M.cval tk.ty φ) []) = litSet M φ 0
  ofCons : ∀ (x : Nat) (Xs : List V), (∀ X ∈ Xs, X ∈ˢ M.cval tk.ty φ) →
    app (M.cval kOf φ) (arraySet M ak (M.cval tk.ty φ) (towV M tk 64 size64 φ (x % size64) :: Xs)) =
      app (app (M.cval (primKey .add) φ) (litSet M φ (x % size64)))
        (app (app (M.cval (primKey .mul) φ) (litSet M φ size64))
          (app (M.cval kOf φ) (arraySet M ak (M.cval tk.ty φ) Xs)))

/-- **The canonical equations of `toLimbs` (key `kTo`) and `ofLimbs` (key `kOf`) in `M`**, over
`UInt64`'s set `U := M.cval tk.ty φ`, and `toLimbs`'s results in `Array.{0} U`. -/
structure NatRepModel (M : Model V env) (tk : TowKeys) (ak : ArrayKeys) (kTo kOf : KKey)
    (φ : LevelParam → Nat) : Prop where
  toLimbs : ToLimbsModel M tk ak kTo φ
  ofLimbs : OfLimbsModel M tk ak kOf φ

theorem limbBase_eq_size64 : IxCC.NatRep.limbBase = size64 := rfl

theorem limbsOf_lt_size64 (n : Nat) : ∀ l ∈ IxCC.NatRep.limbsOf n, l < size64 :=
  (IxCC.NatRep.canonical_limbsOf n).1

/-- **`toLimbs` on a literal in `M`**: the array of the words of the canonical limbs. -/
theorem toLimbs_model {M : Model V env} (hcv : CvalParams M) (hL : ListBasis env)
    {tk : TowKeys} {ak : ArrayKeys} {kTo : KKey} {φ : LevelParam → Nat}
    (hA : ArrayBasis env ak) (hU1 : M.cval tk.ty φ ∈ˢ (univ 1 : V))
    (hW : ∀ l, l < size64 → towV M tk 64 size64 φ l ∈ˢ M.cval tk.ty φ)
    (hR : ToLimbsModel M tk ak kTo φ) (n : Nat) :
    app (M.cval kTo φ) (litSet M φ n) =
      arraySet M ak (M.cval tk.ty φ) (limbWords M tk φ (IxCC.NatRep.limbsOf n)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hmem : ∀ m, ∀ X ∈ limbWords M tk φ (IxCC.NatRep.limbsOf m), X ∈ˢ M.cval tk.ty φ := by
      intro m X hX
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hX
      exact hW l (limbsOf_lt_size64 m l hl)
    have hlist : toListV M ak (M.cval tk.ty φ) (app (M.cval kTo φ) (litSet M φ n)) =
        listSet M (M.cval tk.ty φ) (limbWords M tk φ (IxCC.NatRep.limbsOf n)) := by
      cases n with
      | zero => exact hR.toZero
      | succ m =>
        have hlt : (m + 1) / size64 < m + 1 :=
          Nat.div_lt_self (Nat.succ_pos m) (by decide)
        rw [hR.toSucc m, ih _ hlt]
        unfold toListV
        rw [toList_arraySet M hcv hL hA hU1 (hmem _),
          IxCC.NatRep.limbsOf_of_ne (Nat.succ_ne_zero m)]
        rfl
    rw [array_eta M hcv hA hU1 (hR.toMem n)]
    unfold toListV at hlist
    rw [hlist]
    rfl

/-- **`ofLimbs` on the array of the words of a limb list in `M`**: the literal the limbs denote. -/
theorem ofLimbs_model {M : Model V env} (hacc : NatAccel M) (hN : NatBasis env)
    {tk : TowKeys} {ak : ArrayKeys} {kOf : KKey} {φ : LevelParam → Nat}
    {ciAdd ciMul : ConstantInfo .anon}
    (hfAdd : env.find? (primKey .add) = some ciAdd) (hlAdd : ciAdd.toConstantVal.levelParams = [])
    (hfMul : env.find? (primKey .mul) = some ciMul) (hlMul : ciMul.toConstantVal.levelParams = [])
    (hW : ∀ l, l < size64 → towV M tk 64 size64 φ l ∈ˢ M.cval tk.ty φ)
    (hR : OfLimbsModel M tk ak kOf φ) :
    ∀ (ls : List Nat), (∀ l ∈ ls, l < size64) →
      app (M.cval kOf φ) (arraySet M ak (M.cval tk.ty φ) (limbWords M tk φ ls)) =
        litSet M φ (IxCC.NatRep.natOfLimbs ls)
  | [], _ => hR.ofNil
  | l :: ls, hls => by
    have hl : l < size64 := hls l (List.mem_cons_self ..)
    have hrest : ∀ l' ∈ ls, l' < size64 := fun l' h => hls l' (List.mem_cons_of_mem _ h)
    have hmem : ∀ X ∈ limbWords M tk φ ls, X ∈ˢ M.cval tk.ty φ := by
      intro X hX
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hX
      exact hW l' (hrest l' hl')
    have hc := hR.ofCons l (limbWords M tk φ ls) hmem
    rw [Nat.mod_eq_of_lt hl] at hc
    have hcons : limbWords M tk φ (l :: ls) = towV M tk 64 size64 φ l :: limbWords M tk φ ls := rfl
    rw [hcons, hc, ofLimbs_model hacc hN hfAdd hlAdd hfMul hlMul hW hR ls hrest,
      natPrimBin_accel M hacc hN (op := .mul) rfl hfMul hlMul φ
        (a := size64) (b := IxCC.NatRep.natOfLimbs ls) rfl,
      natPrimBin_accel M hacc hN (op := .add) rfl hfAdd hlAdd φ
        (a := l) (b := size64 * IxCC.NatRep.natOfLimbs ls) rfl]
    rfl

end

end IxCC.Grounding
