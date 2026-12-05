import IxCCAiur.Compression.Refine.StarkVerifier.BatchLeaves

/-! # Basic facts for the batch refinement (`Refine.StarkVerifier.BatchBasic`)

Loading a node of a represented list, the list enums against the instance names of the path
lemmas, the mirror's list lengths, and field arithmetic on canonical naturals. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Refine.ProofDes (headersL proofsL messagesL roundL extssL extsL countBound)

/-! ## Loading list nodes -/

theorem load_cell {h : Heap F} {addr : Nat} {name ctor : String} {args : List (SourceValue F)}
    (cell : h[addr]? = some (.construct name ctor args)) :
    loadValue h (.ptr (.enum name) addr) = .ok (.construct name ctor args) := by
  simp [loadValue, cell, bind, Except.bind, pure, Except.pure]

/-- The node a represented list's pointer loads: `Nil` for the empty list, `Cons` of the
head's value and the tail's pointer otherwise. -/
theorem repList_load {α : Type} {ename : String} {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {p v : SourceValue F}
    (hs : Aiur.Library.List.RepList ename R h xs p) (hl : loadValue h p = .ok v) :
    (xs = [] ∧ v = .construct ename "Nil" []) ∨
      (∃ x xs' hv tp, xs = x :: xs' ∧ v = .construct ename "Cons" [hv, tp] ∧ R h x hv ∧
        Aiur.Library.List.RepList ename R h xs' tp) := by
  cases hs with
  | nil cell =>
    rw [load_cell cell] at hl
    cases hl
    exact .inl ⟨rfl, rfl⟩
  | cons cell hr tr =>
    rw [load_cell cell] at hl
    cases hl
    exact .inr ⟨_, _, _, _, rfl, rfl, hr, tr⟩

/-- A represented list whose pointer loads `Nil` is empty. -/
theorem repList_nil {α : Type} {ename : String} {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {p : SourceValue F} {args : List (SourceValue F)}
    (hs : Aiur.Library.List.RepList ename R h xs p)
    (hl : loadValue h p = .ok (.construct ename "Nil" args)) : xs = [] := by
  rcases repList_load hs hl with ⟨rfl, -⟩ | ⟨x, xs', hv, tp, -, he, -, -⟩
  · rfl
  · simp at he

/-- A represented list whose pointer loads `Cons` has the loaded head and tail. -/
theorem repList_cons {α : Type} {ename : String} {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {p hv tp : SourceValue F}
    (hs : Aiur.Library.List.RepList ename R h xs p)
    (hl : loadValue h p = .ok (.construct ename "Cons" [hv, tp])) :
    ∃ x xs', xs = x :: xs' ∧ R h x hv ∧ Aiur.Library.List.RepList ename R h xs' tp := by
  rcases repList_load hs hl with ⟨-, he⟩ | ⟨x, xs', hv', tp', rfl, he, hx, ht⟩
  · simp at he
  · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨x, xs', rfl, hx, ht⟩

/-! ## Instance names -/

open MultiStarkSource.Aggregate.Obs.Names

theorem headerNodeEnum_eq :
    headerNodeEnum = «Lists::Node<ProofDeserialize::ShardHeader>» := by decide +kernel
theorem proofNodeEnum_eq : proofNodeEnum = «Lists::Node<ProofDeserialize::Proof>» := by
  decide +kernel
theorem roundNodeEnum_eq :
    roundNodeEnum = «Lists::Node<&Lists::Node<&Lists::Node<[Field; 3]>>>» := by decide +kernel
theorem extListNodeEnum_eq : extListNodeEnum = «Lists::Node<&Lists::Node<[Field; 3]>>» := by
  decide +kernel
theorem extNodeEnum_eq : extNodeEnum = «Lists::Node<[Field; 3]>» := by decide +kernel
theorem circuitNodeEnum_eq :
    circuitNodeEnum = «Lists::Node<SystemDeserialize::SysCircuit>» := by decide +kernel
theorem optIdxNodeEnum_eq : optIdxNodeEnum = «Lists::Node<SystemDeserialize::OptIdx>» := by
  decide +kernel
theorem fieldNodeEnum_eq : fieldNodeEnum = «Lists::Node<Field>» := by decide +kernel
theorem u64ListNodeEnum_eq : u64ListNodeEnum = «Lists::Node<&Lists::Node<[Field; 8]>>» := by
  decide +kernel

/-! ## Mirror list lengths -/

theorem shardHeaderListLen_eq : ∀ H : ShardHeaderList, shardHeaderListLen H = (headersL H).length
  | .nil => rfl
  | .cons _ rest => by
    rw [shardHeaderListLen, shardHeaderListLen_eq rest]
    simp [headersL]
    omega

theorem shardProofListLen_eq : ∀ P : ShardProofList, shardProofListLen P = (proofsL P).length
  | .nil => rfl
  | .cons _ rest => by
    rw [shardProofListLen, shardProofListLen_eq rest]
    simp [proofsL]
    omega

theorem u64ListListAppend_toL :
    ∀ xs ys : U64ListList, (u64ListListAppend xs ys).toL = xs.toL ++ ys.toL
  | .nil, _ => rfl
  | .cons x rest, ys => by
    rw [u64ListListAppend]
    simp [U64ListList.toL, u64ListListAppend_toL rest ys]

theorem headers_eq_nil {H : ShardHeaderList} (e : headersL H = []) : H = .nil := by
  cases H with
  | nil => rfl
  | cons _ _ => simp [headersL] at e

theorem headers_eq_cons {H : ShardHeaderList} {x : ShardHeader} {xs : List ShardHeader}
    (e : headersL H = x :: xs) : ∃ Hr, H = .cons x Hr ∧ headersL Hr = xs := by
  cases H with
  | nil => simp [headersL] at e
  | cons y Hr =>
    simp only [headersL, List.cons.injEq] at e
    exact ⟨Hr, by rw [e.1], e.2⟩

theorem proofs_eq_nil {P : ShardProofList} (e : proofsL P = []) : P = .nil := by
  cases P with
  | nil => rfl
  | cons _ _ => simp [proofsL] at e

theorem proofs_eq_cons {P : ShardProofList} {x : ShardProof} {xs : List ShardProof}
    (e : proofsL P = x :: xs) : ∃ Pr, P = .cons x Pr ∧ proofsL Pr = xs := by
  cases P with
  | nil => simp [proofsL] at e
  | cons y Pr =>
    simp only [proofsL, List.cons.injEq] at e
    exact ⟨Pr, by rw [e.1], e.2⟩

theorem round_eq_nil {N : OpenedRound} (e : roundL N = []) : N = .nil := by
  cases N with
  | nil => rfl
  | cons _ _ => simp [roundL] at e

theorem round_eq_cons {N : OpenedRound} {x : ExtGlListList} {xs : List ExtGlListList}
    (e : roundL N = x :: xs) : ∃ Nr, N = .cons x Nr ∧ roundL Nr = xs := by
  cases N with
  | nil => simp [roundL] at e
  | cons y Nr =>
    simp only [roundL, List.cons.injEq] at e
    exact ⟨Nr, by rw [e.1], e.2⟩

/-! ## Canonical naturals in the field -/

theorem val_natCast {n : Nat} (hn : n < p) : ((n : F)).val = n :=
  ZMod.val_cast_of_lt hn

theorem natV_zero : (natV 0 : SourceValue F) = .field 0 := by simp [natV]

theorem extV_extZero : extV extZero = (.tuple [.field 0, .field 0, .field 0] : SourceValue F) := by
  simp [extV, extZero, natV]

theorem extOk_zero : ExtOk extZero := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [extZero, Canon, p]

theorem natV_add_one {n : Nat} {v : SourceValue F}
    (e : evalBinOp BinOp.add (natV n) (.field 1) = .ok v) : v = natV (n + 1) := by
  simp only [evalBinOp] at e
  cases e
  simp [natV]

end Refine.StarkVerifier
