import IxVM_A_Refinement.Ordinary.TargetParent
import IxVM_A_Refinement.Lib.Bytes

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Ingress (digestV bv proj_digestV proj_getElem)
open IxVM.Refinement.Lib (addrCell find_here find_skip BindsOnto)
open IxVM.Refinement.Obs (W)

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 100000

def Width32 (h : Heap F) (p : SV) : Prop :=
  ∃ xs : List SV, loadValue h p = .ok (.tuple xs) ∧ xs.length = 32

private theorem tuple_eq {xs : List SV} (count : xs.length = 32) {d : ByteAddr}
    (pins : ∀ i, (hi : i < 32) → projectValue (.tuple xs : SV) i = .ok (bv d[i])) :
    (.tuple xs : SV) = digestV d := by
  rw [digestV]
  apply congrArg Value.tuple
  apply List.ext_getElem
  · simp [count]
  intro i hi hj
  have inRange := count ▸ hi
  have e := (pins i inRange).trans (proj_digestV d i inRange).symm
  rw [digestV, proj_getElem _ _ hi, proj_getElem _ _ hj] at e
  exact Except.ok.inj e

theorem Width32.base {h m : Heap F} {p : SV} {raw : ByteArray}
    (ext : Heap.Extends h m) (width : Width32 h p) (digest : DigestAt m p raw) :
    ∃ a, AddressRef h a p ∧ _root_.Address.blake3Pure raw = Core.ixAddr a := by
  obtain ⟨xs, loaded, count⟩ := width
  obtain ⟨v, bytes, exactBytes, input, pins⟩ := digest
  have same := Except.ok.inj (input.symm.trans (Generic.Refinement.Stream.loadValue_extend ext loaded))
  subst v
  have eq := tuple_eq count pins
  rw [eq] at loaded
  rw [exactBytes]
  exact ⟨_, Ingress.repAddressRef_of_load_digestV loaded, Ingress.blake3Pure_eq _⟩

theorem DigestAt.mono {h m : Heap F} {p : SV} {raw : ByteArray}
    (ext : Heap.Extends h m) (digest : DigestAt h p raw) : DigestAt m p raw := by
  obtain ⟨_, _, rfl, load, pins⟩ := digest
  exact ⟨_, _, rfl, Generic.Refinement.Stream.loadValue_extend ext load, pins⟩

theorem tailLeft {x y r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Bytes::address_eq_tail" [x, y] h r h' cs) : Width32 h x := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Bytes.address_eq_tail.lookup
    (by simp [IxVM_A.Bytes.address_eq_tail, ControlLower.hasControl]) ev
  simp only [IxVM_A.Bytes.address_eq_tail, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, _, _, _, _, dv, mt, _, _⟩ := d0.letValue_inv
  obtain ⟨_, dq, ld⟩ := dv.load_inv
  obtain ⟨lq, rfl, _⟩ := dq.var_inv
  simp at lq
  subst lq
  obtain ⟨xs, rfl, size, _⟩ := matchPattern_array_inv mt
  exact ⟨xs, ld, size.symm⟩

private theorem second {h : Heap F} {locals env : List (String × SV)} {p q : String} {x y : SV}
    {pats pats' : List (Generic.Pattern F)} {xs : List SV} {rest : Generic.Expr F}
    {r : SV} {h' : Heap F} {cs : List (Call F)}
    (hx : locals.find? (·.1 == p) = some (p, x))
    (hl : ∀ v, loadValue h x = .ok v → v = .tuple xs)
    (hb : BindsOnto locals pats xs env)
    (hy : env.find? (·.1 == q) = some (q, y)) (size : pats'.length = 32)
    (d : ObsExpr W [] locals (.letValue (.array pats) (.load (.var p))
      (.letValue (.array pats') (.load (.var q)) rest)) h r h' cs) :
    Width32 h y := by
  obtain ⟨_, _, _, _, _, dv, mt, db, _⟩ := d.letValue_inv
  obtain ⟨_, dq, ld⟩ := dv.load_inv
  obtain ⟨lq, rfl, _⟩ := dq.var_inv
  have eq := (Prod.mk.inj (Option.some.inj (lq.symm.trans hx))).2
  subst eq
  have same := hl _ ld
  subst same
  have bind := hb.sound (matchPattern_array_tuple_inv mt)
  rw [bind] at db
  obtain ⟨_, _, _, _, _, dv2, mt2, _, _⟩ := db.letValue_inv
  obtain ⟨_, dq2, ld2⟩ := dv2.load_inv
  obtain ⟨lq2, rfl, _⟩ := dq2.var_inv
  have eq2 := (Prod.mk.inj (Option.some.inj (lq2.symm.trans hy))).2
  subst eq2
  obtain ⟨ys, rfl, len, _⟩ := matchPattern_array_inv mt2
  exact ⟨ys, ld2, len.symm.trans size⟩

theorem tailRight {x y r : SV} {h h' : Heap F} {cs : List (Call F)} {a : ByteAddr}
    (base : AddressRef h a x) (ev : ObsFn W "Bytes::address_eq_tail" [x, y] h r h' cs) :
    Width32 h y := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Bytes.address_eq_tail.lookup
    (by simp [IxVM_A.Bytes.address_eq_tail, ControlLower.hasControl]) ev
  simp only [IxVM_A.Bytes.address_eq_tail, List.map, List.zip, List.zipWith] at d0
  have lhs := Lib.load_addr base
  unfold addrCell at lhs
  exact second (by exact find_here) lhs (by repeat constructor)
    (by repeat (first | exact find_here | refine find_skip (by decide) ?_)) (by rfl) d0

theorem comparedTail {x y : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Bytes::address_eq" [x, y] h (.field 1) h' cs) :
    ∃ sub, ObsFn W "Bytes::address_eq_tail" [x, y] h (.field 1) h' sub := by
  rcases Obs.«Bytes::address_eq».obs ev with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, read1, _, read2, _, tail, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, no, _⟩
  · obtain ⟨_, rfl, _⟩ := Obs.«UInt8::to_field».obs read1
    obtain ⟨_, rfl, _⟩ := Obs.«UInt8::to_field».obs read2
    exact ⟨_, tail⟩
  · exact absurd (Value.field.inj no) one_ne_zero

theorem compared {x y : SV} {h h' m : Heap F} {cs : List (Call F)} {raw other : ByteArray}
    (ev : ObsFn W "Bytes::address_eq" [x, y] h (.field 1) h' cs)
    (earlier : Heap.Extends h m) (hx : DigestAt h x raw) (hy : DigestAt m y other) :
    _root_.Address.blake3Pure raw = _root_.Address.blake3Pure other := by
  obtain ⟨_, tail⟩ := comparedTail ev
  obtain ⟨a, repA, ha⟩ := (tailLeft tail).base (Heap.Extends.refl _) hx
  obtain ⟨b, repB, hb⟩ := (tailRight repA tail).base earlier hy
  obtain ⟨equal, _⟩ := Lib.address_eq_spec ev repA repB
  have eq : a = b := by
    by_contra ne
    rw [ite_eq_right ne] at equal
    exact one_ne_zero (Value.field.inj equal)
  exact ha.trans ((congrArg Core.ixAddr eq).trans hb.symm)

end IxVM_A.Ordinary
