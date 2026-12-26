import IxCC.Rt.Rc.Array.Proof.UnifiedHeap

/-! # Static-Kind Predicates for Live Array Cells (`IxCC.Rt.Rc.Array.Proof.ArrKinds`)

`LiveArrKind` and `ArrKindsPreserved` factored out of `UnifiedOpsHelpers` above
`UnifiedHeap` so `Cfg.Rc.Proof.Array.RawLower` does not depend on the entire
`Ops*` / `UnifiedBasic` / `UnifiedOpsHelpers` proof chain. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

variable {nc : Bool}

open IxCC.Lir (Word loadWord)
open IxCC.Own (Heap)
open IxCC.Rt.Rc.Procs (AddressMap)
open IxCC.X86 (Memory)

/-- Physical `ElemKind` of live array cell `l` in `(addresses, mem)`, read directly from its
16-bit header tag at `addr + 2`. Uniquely determines the `k` of `UnifiedLiveCell.arr`! -/
def LiveArrKind (addresses : AddressMap) (mem : Memory) (l : Nat) (k : ElemKind) : Prop :=
  ∃ addr, addresses l = some addr ∧ loadWord mem .w16 .zero (addr + 2) = some (UInt64.ofNat k.tag)

theorem LiveArrKind.of_arrCell {addresses : AddressMap} {mem : Memory} {l refs cls cap : Nat}
    {k : ElemKind} {xs : List Word} {addr : Word}
    (ha : addresses l = some addr) (hc : ArrCell mem addr refs cls cap k xs) :
    LiveArrKind addresses mem l k :=
  ⟨addr, ha, arrShell_tag_load hc.shell⟩

theorem LiveArrKind.eq_of_arrCell {addresses : AddressMap} {mem : Memory} {l refs cls cap : Nat}
    {k k' : ElemKind} {xs : List Word} {addr : Word}
    (ha : addresses l = some addr) (hc : ArrCell mem addr refs cls cap k' xs)
    (hk : LiveArrKind addresses mem l k) : k' = k := by
  obtain ⟨addr', ha', ht⟩ := hk
  rw [ha] at ha'; cases ha'
  have ht' := arrShell_tag_load hc.shell
  rw [ht] at ht'
  have hu : (UInt64.ofNat k'.tag).toNat = (UInt64.ofNat k.tag).toNat :=
    congrArg UInt64.toNat (Option.some.inj ht'.symm)
  have hlt1 := k'.tag_lt
  have hlt2 := k.tag_lt
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hu
  cases k' with
  | boxed =>
    cases k with
    | boxed => rfl
    | packed w => cases w <;> cases hu
  | packed w' =>
    cases k with
    | boxed => cases w' <;> cases hu
    | packed w => cases w' <;> cases w <;> first | rfl | cases hu

/-- Static-kind preservation on all surviving live array cells `< H.size` across an array step. -/
def ArrKindsPreserved (H H' : Heap nc) (addresses addresses' : AddressMap) (mem mem' : Memory) : Prop :=
  ∀ l refs mode body k, l < H.size →
    H'.cell? l = some (.live refs mode body) →
    LiveArrKind addresses mem l k → LiveArrKind addresses' mem' l k

theorem ArrKindsPreserved.refl (H : Heap nc) (addresses : AddressMap) (mem : Memory) :
    ArrKindsPreserved H H addresses addresses mem mem :=
  fun _ _ _ _ _ _ _ h => h

/-- Helper: bind environment matching `bindParams {} params [a]`. -/
def env1 (a : Word) : Lir.Env := ({} : Lir.Env).insert 0 a

end IxCC.Rt.Rc.Array
