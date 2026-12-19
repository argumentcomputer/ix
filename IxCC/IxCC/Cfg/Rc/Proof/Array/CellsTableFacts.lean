import IxCC.Cfg.Rc.Proof.Array.CellsAdmissionFacts
import IxCC.Src.Proof.NatMapInv

/-! # Table facts of a cells compile from the map checks (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Facts about the tables of a cells compile that hold under two checks of the maps the lowering
reads, stated here as hypotheses in the vocabulary of those checks:

* `invB F.funs` and `invNestedB (cellsArrL F).vars`: the function map and the raw-register maps
  are tries `insert` built (`NatMap.Inv`), so every listed entry is the value `get?` returns;
* the layout keys: every raw register of a function of `F` is below the function's variable
  supply.

From them: `NatMap.Inv F.funs`; the raw registers of `cellsL F P` are raw registers of
`cellsArrL F` at the same width (`cellsL_varWidth_sub`); and no register at or above `funcFirst`
(an RC marker's dummy destination) is raw (`cells_dummyTagged`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Src (NatMap)

/-- **`NatMap.Inv F.funs`** from the map check. -/
theorem funs_inv_of_invB {F : Fir.Program} (h : Src.NatMap.invB F.funs = true) :
    Src.NatMap.Inv F.funs :=
  Src.NatMap.invB_sound h

/-- **A raw register of `cellsLayout W L` is a raw register of `L`** at the same width, on a
layout whose register maps are tries `insert` built. -/
theorem cellsLayout_varWidth_sub {W : WordDefs.WordDefs} {L : Raw.ArrLayout} {f y : Nat}
    {w : Src.Width} (hinv : Src.NatMap.Inv L.vars)
    (hinvf : ∀ g m, L.vars.get? g = some m → Src.NatMap.Inv m)
    (h : (NatCells.cellsLayout W L).varWidth f y = some w) : L.varWidth f y = some w := by
  simp only [Raw.ArrLayout.varWidth, NatCells.cellsLayout, Src.NatMap.getD] at h ⊢
  cases hf : (NatMap.ofList (L.vars.toList.map fun (f, m) =>
      (f, NatMap.ofList (m.toList.filter fun (x, w) =>
        NatCells.keepsRaw w ((L.cert.fn f).var x) (W.mem f x))))).get? f with
  | none =>
    rw [hf] at h
    simp [Src.NatMap.get?] at h
  | some m' =>
    rw [hf] at h
    simp only [Option.getD_some] at h
    have hm := ofList_get?_mem hf
    simp only [List.mem_map] at hm
    obtain ⟨⟨f0, m⟩, hmem, he⟩ := hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hy := ofList_get?_mem h
    simp only [List.mem_filter] at hy
    have hg := Src.NatMap.get?_of_mem_toList hinv hmem
    rw [hg]
    exact Src.NatMap.get?_of_mem_toList (hinvf _ _ hg) hy.1

/-- `cellsLayout_varWidth_sub` on a layout whose register maps pass `invNestedB`. -/
theorem cellsLayout_varWidth_subB {W : WordDefs.WordDefs} {L : Raw.ArrLayout} {f y : Nat}
    {w : Src.Width} (hinv : Src.NatMap.invNestedB L.vars = true)
    (h : (NatCells.cellsLayout W L).varWidth f y = some w) : L.varWidth f y = some w :=
  cellsLayout_varWidth_sub (Src.NatMap.invNestedB_sound hinv).1
    (Src.NatMap.invNestedB_sound hinv).2 h

/-- **The raw registers of `cellsL F P` are raw registers of `cellsArrL F`** at the same width. -/
theorem cellsL_varWidth_sub {F : Fir.Program} {P : Program}
    (hinv : Src.NatMap.invNestedB (cellsArrL F).vars = true) {f x : Nat} {w : Src.Width}
    (h : (cellsL F P).varWidth f x = some w) : (cellsArrL F).varWidth f x = some w :=
  cellsLayout_varWidth_subB (W := cellsW F P) (L := cellsArrL F) hinv h

/-- **No register at or above `funcFirst` is raw** in the cells layout: a raw register is a raw
register of `cellsArrL F`, which the layout-key check bounds by the source function's supply. -/
theorem cells_dummyTagged {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    (hinv : Src.NatMap.invNestedB (cellsArrL F).vars = true)
    (hkeys : ∀ f fd, (f, fd) ∈ F.funs.toList → ∀ x w,
      (x, w) ∈ ((cellsArrL F).vars.getD f .leaf).toList → x < fd.vars) :
    ∀ (f : Nat) (sfd : Fir.Fun) (d : Nat), F.fun? f = some sfd →
      funcFirst bodies f sfd ≤ d → (cellsL F P).varWidth f d = none := by
  intro f sfd d hsfd hd
  cases hw : (cellsL F P).varWidth f d with
  | none => rfl
  | some w =>
    have hsub := cellsL_varWidth_sub hinv hw
    have hlt := hkeys f sfd (Src.NatMap.mem_toList hsfd) d w (Src.NatMap.mem_toList hsub)
    have hge : sfd.vars ≤ funcFirst bodies f sfd := by
      unfold funcFirst
      omega
    omega

/-- **`RegBoundOk`** from the register-bound check: every listed register shape of a function
that is below `2^64` has a certified shape below `2^64`. A register `below64` marks has a shape
in the map (`.any` is not below `2^64`), and every entry `get?` returns is listed. -/
theorem cells_regBoundOk {F : Fir.Program}
    (hreg : ∀ f fd, (f, fd) ∈ F.funs.toList → ∀ y σ,
      (y, σ) ∈ (NatCells.regShapes (cellsArrL F) f fd).toList →
      σ.le (.natLt (2 ^ 64)) = true →
      (((cellsArrL F).cert.fn f).var y).le (.natLt (2 ^ 64)) = true)
    (f : Fir.FunId) (y : Fir.Var) : RegBoundOk F f y := by
  unfold RegBoundOk
  intro fd hmem hb
  cases hS : (NatCells.regShapes (cellsArrL F) f fd).get? y with
  | none =>
    simp [NatCells.below64, Src.NatMap.getD, hS, Shape.Shape.le] at hb
  | some σ =>
    simp only [NatCells.below64, Src.NatMap.getD, hS, Option.getD_some] at hb
    exact hreg f fd hmem y σ (Src.NatMap.mem_toList hS) hb

end IxCC.Cfg.Rc.Proof.Array.Cells
