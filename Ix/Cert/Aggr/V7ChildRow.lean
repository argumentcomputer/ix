import Ix.Cert.Aggr.V7ChildSource
import Ix.Cert.IxVMBridge.ClaimsBytes

/-! # The v7 claim list in the Aiur heap

Each Goldilocks value occupies eight little-endian bytes. The traversal lemmas use the
actual generic list operations in the selected source. The `Lists::length` result is a
field element. Recovering a natural-number length requires a separate no-wrap argument.
-/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Obs

abbrev Val := SourceValue F
abbrev Calls := List (Call F)
abbrev wordTy : Generic.Ty := .array .field 8
abbrev wordNode := (Instance.mk "Lists::Node" [wordTy]).symbol

def octet (x : F) (i : Nat) : Nat := x.val / 256^i % 256
def byteV (x : F) (i : Nat) : Val := .field (octet x i : F)

/-- Canonical eight-byte encoding used by a `Lists::List<UInt64::U64>` claim. -/
def wordV (x : F) : Val :=
  .tuple [byteV x 0, byteV x 1, byteV x 2, byteV x 3,
          byteV x 4, byteV x 5, byteV x 6, byteV x 7]

/-- A pointer to an exact claim row in the heap, including the terminating Nil. -/
inductive Row (h : Heap F) : List F → Val → Prop
  | nil {v} (ld : loadValue h v = .ok (.construct wordNode "Nil" [])) : Row h [] v
  | cons {v w x xs} (ld : loadValue h v = .ok (.construct wordNode "Cons" [wordV x, w]))
      (tail : Row h xs w) : Row h (x :: xs) v

variable {s : Checked} {h h' : Heap F} {xs : List F} {v r : Val} {cs : Calls}

theorem Row.cons_inv {w tail : Val} (rep : Row h xs v)
    (ld : loadValue h v = .ok (.construct wordNode "Cons" [w, tail])) :
    ∃ x ys, xs = x :: ys ∧ w = wordV x ∧ Row h ys tail := by
  cases rep with
  | nil hl => rw [hl] at ld; simp at ld
  | cons hl ht =>
    rw [hl] at ld
    cases ld
    exact ⟨_, _, rfl, rfl, ht⟩

theorem rowLength (rep : Row h xs v)
    (ob : ObsFn (W s) Names.«Lists::length<[Field; 8]>» [v] h r h' cs) :
    h' = h ∧ r = .field (xs.length : F) := by
  rw [← Names.«Lists::length<[Field; 8]>».symbol] at ob
  induction rep generalizing r h' cs with
  | nil ld =>
    rcases «Lists::length».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, bad, _⟩
    · exact ⟨rfl, by simp⟩
    · rw [ld] at bad; simp at bad
  | cons ld _ ih =>
    rcases «Lists::length».obs ob with
      ⟨bad, _⟩ | ⟨_, _, _, _, _, hd, recCall, rfl, add, _⟩
    · rw [ld] at bad; simp at bad
    · rw [ld] at hd
      cases hd
      obtain ⟨rfl, rfl⟩ := ih recCall
      simp only [evalBinOp, Except.ok.injEq] at add
      exact ⟨rfl, by simpa using add.symm⟩

def natV (i : Nat) : Val := .field (i : F)

theorem rowDrop (i : Nat) (small : i ≤ 34) (rep : Row h xs v)
    (ob : ObsFn (W s) (Instance.mk "Lists::drop" [wordTy]).symbol [v, natV i] h r h' cs) :
    h' = h ∧ Row h (xs.drop i) r := by
  induction i generalizing r h' cs with
  | zero =>
    rcases «Lists::drop».obs ob with ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, ne, _⟩
    · exact ⟨rfl, rep⟩
    · exact (ne (by simp [natV])).elim
  | succ i ih =>
    rcases «Lists::drop».obs ob with
      ⟨zero, _⟩ | ⟨_, _, _, _, _, _, _, sub, call, ld, rfl, rfl, _⟩
    · have eq := congrArg ZMod.val (Value.field.inj zero)
      have hlt : i + 1 < _root_.MultiStark.modulus := lt_of_le_of_lt small (by decide)
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at eq
      omega
    · simp only [natV, evalBinOp, Except.ok.injEq, Nat.cast_succ, add_sub_cancel_right] at sub
      subst sub
      obtain ⟨rfl, tail⟩ := ih (by omega) call
      obtain ⟨x, ys, hy, _, ht⟩ := tail.cons_inv ld
      refine ⟨rfl, ?_⟩
      rw [← List.drop_drop, hy]
      exact ht

theorem rowLookup {i : Nat} (small : i ≤ 34) (rep : Row h xs v)
    (ob : ObsFn (W s) Names.«Lists::lookup<[Field; 8]>» [v, natV i] h r h' cs) :
    h' = h ∧ r = wordV (xs.getD i 0) := by
  rw [← Names.«Lists::lookup<[Field; 8]>».symbol] at ob
  obtain ⟨_, _, _, _, _, drop, ld, rfl, rfl, _⟩ := «Lists::lookup».obs ob
  obtain ⟨rfl, tail⟩ := rowDrop i small rep drop
  obtain ⟨x, ys, eq, rfl, _⟩ := tail.cons_inv ld
  have hi := congrArg List.head? eq
  rw [List.head?_drop, List.head?_cons] at hi
  exact ⟨rfl, by simp [List.getD_eq_getElem?_getD, hi]⟩

end Ix.Cert.Aggr.V7Child
