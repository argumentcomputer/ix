import IxCC.Cfg.Rc.Proof.Array.CellsFastLeafDiv
import IxCC.Cfg.Rc.Proof.Array.CellsFastLeafDec

/-! # Which fast leaf `primCells` hands to `guarded` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`Rt.NatCells.primCells` on a `Nat` primitive other than `natPow` with an entry is `guarded` with
a fast leaf chosen by the operation. These lemmas name that leaf for each primitive with the
arity its semantics needs, and give its `FastLeaf` (natural result) or `FastLeafDec` (decision)
instance:

* `primCells_value`: the twelve primitives with a natural result whose fast path is a leaf, each
  with the precondition `fun _ => True`;
* `primCells_dec`: `natBeq` (precondition `BeqArgs`) and `natBle`, `natBlt` (precondition
  `ImmArgs` of the operands). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-- The `Nat` primitives with a natural result whose `primCells` code is a tag-tested fast leaf. -/
def valueLeafPrims : List Lam.Prim :=
  [.natAdd, .natSub, .natMul, .natDiv, .natMod, .natGcd, .natLand, .natLor, .natXor, .natShl,
   .natShr]

/-- The comparison primitives, whose `primCells` code decides a `Bool`. -/
def decLeafPrims : List Lam.Prim := [.natBeq, .natBle, .natBlt]

/-- **Every library entry of a `Nat` primitive has its contract**: each entry `g` of `Sl` for an
op of `Rt.NatCells.natPrims` satisfies `EntryDecOk` for the comparisons and `EntryOk` for the
primitives with a natural result; and the increment and uniqueness procedures the slow edge calls
exist. Which entries exist is a fact of the lowering's gate (the entry sites), not of this
cover. -/
structure EntriesCover (Sl : Rt.NatCells.NatSlow) (lp : Lir.Program) (T : Own.Tables)
    (ok : Own.Body → Prop) : Prop where
  entry : ∀ op ∈ Rt.NatCells.natPrims, ∀ g, Sl.entry op = some g →
    (op ∈ decLeafPrims → EntryDecOk lp g op T ok) ∧ (op ∉ decLeafPrims → EntryOk lp g op ok)
  inc : Sl.inc.isSome = true
  unique : Sl.unique.isSome = true

/-- The entry of `op` with its contract, when `op` has one. -/
theorem EntriesCover.get {Sl : Rt.NatCells.NatSlow} {lp : Lir.Program} {T : Own.Tables}
    {ok : Own.Body → Prop} (h : EntriesCover Sl lp T ok) {op : Lam.Prim}
    (hop : op ∈ Rt.NatCells.natPrims) (hentry : (Sl.entry op).isSome = true) :
    ∃ g, Sl.entry op = some g ∧
      (op ∈ decLeafPrims → EntryDecOk lp g op T ok) ∧ (op ∉ decLeafPrims → EntryOk lp g op ok) := by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hentry
  exact ⟨g, hg, h.entry op hop g hg⟩

/-- **The fast leaf of a binary primitive with a natural result.** -/
theorem primCells_value {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} (hgcd : lp.funcs[T.natGcd]? = some Procs.natGcd)
    (S : Rt.NatCells.NatSlow) (bad : M Nat) (x : VReg) {op : Lam.Prim}
    (hop : op ∈ valueLeafPrims) (a b : Lir.Arg) (known : List Bool) :
    ∃ fast, Rt.NatCells.primCells f T S bad x op [a, b] known =
        Rt.NatCells.guarded S bad op [a, b] (Rt.NatCells.untested op [a, b] known) x fast ∧
      FastLeaf lp ctx fn off C op [a, b] (fun _ => True) fast := by
  simp only [valueLeafPrims, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, primCells_natAdd f T S bad x a b known, fastLeaf_natAdd hF hH fun _ _ => rfl⟩
  · exact ⟨_, by simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim]; rfl,
      fastLeaf_natSub hF hH (fast := fun slow? r => match slow? with
        | some slow => Rt.NatCells.overflowTo slow (primitive f T r .natSub [a, b])
        | none => primitive f T r .natSub [a, b]) fun _ _ => rfl⟩
  · exact ⟨_, primCells_natMul f T S bad x a b known, fastLeaf_natMul hF hH fun _ _ => rfl⟩
  · exact ⟨_, by simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim]; rfl,
      fastLeaf_natDiv hF hH (fast := fun slow? r => match slow? with
        | some slow => Rt.NatCells.overflowTo slow (primitive f T r .natDiv [a, b])
        | none => primitive f T r .natDiv [a, b]) fun _ _ => rfl⟩
  · exact ⟨_, by simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim]; rfl,
      fastLeaf_natMod hF hH (fast := fun slow? r => match slow? with
        | some slow => Rt.NatCells.overflowTo slow (primitive f T r .natMod [a, b])
        | none => primitive f T r .natMod [a, b]) fun _ _ => rfl⟩
  · exact ⟨_, by simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim]; rfl,
      fastLeaf_natGcd hF hH hgcd (fast := fun slow? r => match slow? with
        | some slow => Rt.NatCells.overflowTo slow (primitive f T r .natGcd [a, b])
        | none => primitive f T r .natGcd [a, b]) fun _ _ => rfl⟩
  · exact ⟨_, by simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim]; rfl,
      fastLeaf_natLand hF hH (fast := fun slow? r => match slow? with
        | some slow => Rt.NatCells.overflowTo slow (primitive f T r .natLand [a, b])
        | none => primitive f T r .natLand [a, b]) fun _ _ => rfl⟩
  · exact ⟨_, by simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim]; rfl,
      fastLeaf_natLor hF hH (fast := fun slow? r => match slow? with
        | some slow => Rt.NatCells.overflowTo slow (primitive f T r .natLor [a, b])
        | none => primitive f T r .natLor [a, b]) fun _ _ => rfl⟩
  · exact ⟨_, by simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim]; rfl,
      fastLeaf_natXor hF hH (fast := fun slow? r => match slow? with
        | some slow => Rt.NatCells.overflowTo slow (primitive f T r .natXor [a, b])
        | none => primitive f T r .natXor [a, b]) fun _ _ => rfl⟩
  · exact ⟨_, by simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim]; rfl,
      fastLeaf_natShl hF hH (fast := fun slow? r => match slow? with
        | some slow => Rt.NatCells.overflowTo slow (primitive f T r .natShl [a, b])
        | none => primitive f T r .natShl [a, b]) fun _ _ => rfl⟩
  · exact ⟨_, by simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim]; rfl,
      fastLeaf_natShr hF hH (fast := fun slow? r => match slow? with
        | some slow => Rt.NatCells.overflowTo slow (primitive f T r .natShr [a, b])
        | none => primitive f T r .natShr [a, b]) fun _ _ => rfl⟩

/-- **The fast leaf of `natPred`.** -/
theorem primCells_pred {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (T : Tables) (S : Rt.NatCells.NatSlow) (bad : M Nat) (x : VReg) (a : Lir.Arg)
    (known : List Bool) :
    ∃ fast, Rt.NatCells.primCells f T S bad x .natPred [a] known =
        Rt.NatCells.guarded S bad .natPred [a] (Rt.NatCells.untested .natPred [a] known) x fast ∧
      FastLeaf lp ctx fn off C .natPred [a] (fun _ => True) fast :=
  ⟨_, by simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim]; rfl,
    fastLeaf_natPred hF hH (fast := fun slow? r => match slow? with
      | some slow => Rt.NatCells.overflowTo slow (primitive f T r .natPred [a])
      | none => primitive f T r .natPred [a]) fun _ _ => rfl⟩

/-- **The fast leaf of a comparison**, with its precondition: `BeqArgs` for `natBeq`, the
operands' immediates otherwise. -/
theorem primCells_dec {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} {t e : Word} (hbools : T.bools = some (t, e))
    (S : Rt.NatCells.NatSlow) (bad : M Nat) (x : VReg) {op : Lam.Prim}
    (hop : op ∈ decLeafPrims) (a b : Lir.Arg) (known : List Bool) :
    ∃ fast pre, Rt.NatCells.primCells f T S bad x op [a, b] known =
        Rt.NatCells.guarded S bad op [a, b] (Rt.NatCells.untested op [a, b] known) x fast ∧
      FastLeafDec lp ctx fn off C op [a, b] t e pre fast ∧
      ((op = .natBeq ∧ pre = BeqArgs [a, b]) ∨
        (op ≠ .natBeq ∧ pre = fun ρ _ ns => ImmArgs ρ [a, b] ns)) := by
  simp only [decLeafPrims, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl
  · exact ⟨_, _, by simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim]; rfl,
      fastLeafDec_natBeq hF hH hbools (fast := fun slow? r => match slow? with
        | some slow => Rt.NatCells.overflowTo slow (primitive f T r .natBeq [a, b])
        | none => primitive f T r .natBeq [a, b]) fun _ _ => rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, _, by simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim]; rfl,
      fastLeafDec_cmp hF hH hbools rfl (fast := fun slow? r => match slow? with
        | some slow => Rt.NatCells.overflowTo slow (primitive f T r .natBle [a, b])
        | none => primitive f T r .natBle [a, b]) fun _ _ => rfl,
      .inr ⟨by decide, rfl⟩⟩
  · exact ⟨_, _, by simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim]; rfl,
      fastLeafDec_cmp hF hH hbools rfl (fast := fun slow? r => match slow? with
        | some slow => Rt.NatCells.overflowTo slow (primitive f T r .natBlt [a, b])
        | none => primitive f T r .natBlt [a, b]) fun _ _ => rfl,
      .inr ⟨by decide, rfl⟩⟩

end IxCC.Cfg.Rc.Proof.Array.Cells
