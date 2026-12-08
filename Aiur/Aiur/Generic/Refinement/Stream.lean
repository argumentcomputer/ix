import Aiur.Generic.SourceSemantics
import Aiur.Library.Bytes.Correctness
import Aiur.Library.U32.Goldilocks

/-! # Generic heap-cell, evaluation-step, and byte-stream refinement helpers

Field-polymorphic source-semantics helpers shared across Aiur refinement proofs
(`load_cell`, `loadValue_snoc`, `cell_extend`, `loadValue_extend`, `ok_inj`,
`binop_{add,sub,mul,div}`, `proj_getElem`, `proj_inv`, and `Stream` over
`Bytes::Stream = &Lists::Node<Field>`), factored out of `IxVMRefinement` so neutral
refinement suites need not import `IxVM*` or `IxVMRefinement*`. -/

set_option autoImplicit false

namespace Aiur.Generic.Refinement.Stream

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics

section HeapCells
variable {F : Type}

@[simp] theorem type_construct (name ctor : String) (args : List (SourceValue F)) :
    (Value.construct name ctor args : SourceValue F).type = .enum name := by
  rw [Value.type]

theorem load_cell {h : Heap F} {addr : Nat} {name ctor : String} {args : List (SourceValue F)}
    (cell : h[addr]? = some (.construct name ctor args)) :
    loadValue h (.ptr (.enum name) addr) = .ok (.construct name ctor args) := by
  simp [loadValue, cell, type_construct, bind, Except.bind, pure, Except.pure]

theorem loadValue_snoc (h : Heap F) (v : SourceValue F) :
    loadValue (h ++ [v]) (.ptr v.type h.length) = .ok v := by
  simp [loadValue, List.getElem?_concat_length, bind, Except.bind, pure, Except.pure]

theorem cell_extend {h h' : Heap F} (ext : Heap.Extends h h') {a : Nat} {v : SourceValue F}
    (cell : h[a]? = some v) : h'[a]? = some v := by
  obtain ⟨s, rfl⟩ := ext
  have ha : a < h.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at cell
    cases cell
  rw [List.getElem?_append_left ha, cell]

theorem loadValue_extend {h h' : Heap F} (ext : Heap.Extends h h') {p v : SourceValue F}
    (hl : loadValue h p = .ok v) : loadValue h' p = .ok v := by
  cases p with
  | ptr t a =>
    cases hc : h[a]? with
    | none =>
      simp only [loadValue, hc] at hl
      cases hl
    | some w =>
      have hw' := cell_extend ext hc
      simp only [loadValue, hc] at hl
      simp only [loadValue, hw']
      exact hl
  | _ => simp [loadValue] at hl

theorem ok_inj {x y : SourceValue F}
    (h : (Except.ok x : Except EvalError (SourceValue F)) = .ok y) : x = y :=
  Except.ok.inj h

theorem proj_getElem (items : List (SourceValue F)) (i : Nat) (hi : i < items.length) :
    projectValue (.tuple items) i = .ok items[i] := by
  simp [projectValue, List.getElem?_eq_getElem hi]

theorem proj_inv {items : List (SourceValue F)} {i : Nat} {v : SourceValue F}
    (hi : i < items.length) (h : projectValue (.tuple items) i = .ok v) : v = items[i] :=
  (ok_inj ((proj_getElem items i hi).symm.trans h)).symm

end HeapCells

section BinOps
variable {F : Type} [Field F] [DecidableEq F]

theorem binop_add {x y : F} {r : SourceValue F}
    (h : evalBinOp .add (.field x : SourceValue F) (.field y) = .ok r) : r = .field (x + y) :=
  (Except.ok.inj h).symm

theorem binop_sub {x y : F} {r : SourceValue F}
    (h : evalBinOp .sub (.field x : SourceValue F) (.field y) = .ok r) : r = .field (x - y) :=
  (Except.ok.inj h).symm

theorem binop_mul {x y : F} {r : SourceValue F}
    (h : evalBinOp .mul (.field x : SourceValue F) (.field y) = .ok r) : r = .field (x * y) :=
  (Except.ok.inj h).symm

theorem binop_div {x y : F} {r : SourceValue F} (hy : y ≠ 0)
    (h : evalBinOp .div (.field x : SourceValue F) (.field y) = .ok r) : r = .field (x / y) := by
  simp only [evalBinOp, hy, ↓reduceIte, Except.ok.injEq] at h
  exact h.symm

end BinOps

section ByteStream
variable {F : Type} [NatCast F]

/-- The nominal enum symbol of `Lists::Node<Field>` (`Bytes::Stream`). -/
def byteStreamEnum : String := "${\"name\":\"Lists::Node\",\"types\":[\"field\"]}"

/-- **A byte stream** (`Bytes::Stream = &Lists::Node<UInt8::U8>`) holding `bytes` in `h`. -/
abbrev ByteStream (h : Heap F) (bytes : List UInt8) (ptr : SourceValue F) : Prop :=
  Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes ptr

theorem ByteStream.mono {h h' : Heap F} (ext : Heap.Extends h h') {bytes : List UInt8}
    {ptr : SourceValue F} (hs : ByteStream h bytes ptr) : ByteStream h' bytes ptr :=
  Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext hs

theorem stream_inv {h : Heap F} {bytes : List UInt8} {ptr v : SourceValue F}
    (hs : ByteStream h bytes ptr) (hl : loadValue h ptr = .ok v) :
    (bytes = [] ∧ v = .construct byteStreamEnum "Nil" []) ∨
    (∃ x xs tail, bytes = x :: xs ∧ v = .construct byteStreamEnum "Cons" [.field (x.toNat : F), tail] ∧
      ByteStream h xs tail) := by
  cases hs with
  | nil cell =>
    rw [load_cell cell] at hl
    cases hl
    exact .inl ⟨rfl, rfl⟩
  | cons cell headRep tailRep =>
    rw [load_cell cell] at hl
    cases hl
    refine .inr ⟨_, _, _, rfl, ?_, tailRep⟩
    rw [headRep]

theorem stream_nil_snoc (h : Heap F) :
    ByteStream (h ++ [.construct byteStreamEnum "Nil" []]) [] (.ptr (.enum byteStreamEnum) h.length) :=
  .nil (by simp [List.getElem?_concat_length])

theorem stream_cons_snoc {h : Heap F} {x : UInt8} {xs : List UInt8} {tail : SourceValue F}
    (hs : ByteStream h xs tail) :
    ByteStream (h ++ [.construct byteStreamEnum "Cons" [.field (x.toNat : F), tail]]) (x :: xs)
      (.ptr (.enum byteStreamEnum) h.length) :=
  .cons (by simp [List.getElem?_concat_length]) rfl (hs.mono (Heap.Extends.snoc h _))

end ByteStream

end Aiur.Generic.Refinement.Stream
