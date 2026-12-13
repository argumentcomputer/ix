import IxCCAiur.Compression.WireBridge.Prim
import Ix.Cert.MultiStarkSource.ByteStream
import Ix.Cert.ProgramBridge.Retained

/-! # Representation of the mirror's data in the deployed programs' heaps (`Refine.Core`)

The deployed Aiur verifier and aggregator (`MultiStark/MultiStark/Modules/*.lean`) compute on
source values (`Aiur.SourceValue F`, `F` the Goldilocks field) in an append-only heap; the pure
mirror (`StarkWire`, `CompressWrapPure`, `AggregatePure`) computes on natural numbers and
monomorphic inductive types. A refinement lemma relates a derivation of a deployed function to a
mirror function through representation relations, one per pair of types:

* scalars are encoded by functions into values: `natV n` (a field element, `n` below the
  Goldilocks order, `Canon n`), `u64V x` (eight checked bytes, `U64Ok x`), `extV e` (three
  field elements), `digestV d` (four words);
* pointer-carrying types are relations `Rep… h x v` in a heap `h`: a byte stream (`RepBytes`) and
  the lists of the mirror (`RepU64List`, `RepNatList`, …), all through the library's
  `Aiur.Library.List.RepList`; each is monotone in the heap (`…_mono`), so a value represented
  before a call is represented after it.

The world of every lemma is the aggregator's source world `MultiStarkSource.Aggregate.W`, which
contains every function of the recursive verifier; `MultiStarkSource.Transfer.EvalFn.transfer`
moves a derivation of the recursive verifier's world into it. -/

set_option autoImplicit false

namespace Refine

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire
open MultiStark (F)

/-! ## The execution bound

The circuit is a memo table: one row per distinct call, repeated calls carried by multiplicity. So
an accepted execution bounds the number of DISTINCT calls, not the number of calls or heap cells.
Two calls of one function with different field elements at one argument position are different
claims, so they occupy different rows. `FieldArgsBounded cs N` states the consequence the
refinement lemmas use: for every function compiled to a circuit of its own (`retainedNames`) and
argument position, the calls `cs` pass at most `N`
distinct field elements there. A loop over a counter `n, n - 1, …, 1` therefore runs at most `N`
times. -/

/-- The field elements the calls `cs` of `name` pass at argument position `j`. -/
def fieldArgsAt (name : String) (j : Nat) (cs : List (Call F)) : List F :=
  cs.filterMap fun c =>
    if c.name = name then
      match (c.args[j]? : Option (SourceValue F)) with
      | some (.field x) => some x
      | _ => none
    else none

/-- The functions compiled to circuits of their own in BOTH deployed programs: the names of the
aggregator's retained functions (`Ix.Cert.ProgramBridge.retainedNamesAggr`, the functions of its
certified compilation that are not inlined) that are also retained in the recursive verifier
(`retainedNamesRec`). Only calls of retained functions are claims of the memo table; an inlined
call is evaluated inside its caller's row. Generic functions appear under their instance
symbols, the names calls are recorded with. -/
def retainedNames : List String :=
  Ix.Cert.ProgramBridge.retainedNamesAggr.filter (· ∈ Ix.Cert.ProgramBridge.retainedNamesRec)

/-- **The execution bound of an aggregator execution**: as `FieldArgsBounded`, over every function
retained in the aggregator. -/
def FieldArgsBoundedAggr (cs : List (Call F)) (N : Nat) : Prop :=
  ∀ name, name ∈ Ix.Cert.ProgramBridge.retainedNamesAggr → ∀ j,
    (fieldArgsAt name j cs).dedup.length ≤ N

/-- **The execution bound**: at most `N` distinct field elements at every argument position of
every function of `retainedNames`. -/
def FieldArgsBounded (cs : List (Call F)) (N : Nat) : Prop :=
  ∀ name, name ∈ retainedNames → ∀ j, (fieldArgsAt name j cs).dedup.length ≤ N

theorem FieldArgsBounded.at {cs : List (Call F)} {N : Nat} (h : FieldArgsBounded cs N)
    {name : String} (hn : name ∈ retainedNames) (j : Nat) :
    (fieldArgsAt name j cs).dedup.length ≤ N :=
  h name hn j

/-- The row bound of a batch (`MAX_BATCH_ROWS`), which bounds the distinct calls of an accepted
execution. -/
abbrev callBound : Nat := 2 ^ 39

theorem FieldArgsBounded.mono {cs cs' : List (Call F)} {N : Nat} (sub : cs ⊆ cs')
    (h : FieldArgsBounded cs' N) : FieldArgsBounded cs N := by
  intro name hn j
  refine le_trans (List.Subperm.length_le ?_) (h name hn j)
  refine (List.nodup_dedup _).subperm fun x hx => ?_
  rw [List.mem_dedup] at hx ⊢
  simp only [fieldArgsAt, List.mem_filterMap] at hx ⊢
  obtain ⟨c, hc, hx⟩ := hx
  exact ⟨c, sub hc, hx⟩
/-- An aggregator execution bound restricts to the functions retained in both programs. -/
theorem FieldArgsBoundedAggr.toShared {cs : List (Call F)} {N : Nat}
    (h : FieldArgsBoundedAggr cs N) : FieldArgsBounded cs N :=
  fun name hn j => h name (List.mem_of_mem_filter hn) j


/-! ## Scalars -/

/-- The Goldilocks order. -/
abbrev p : Nat := Aiur.Library.U32.Goldilocks.modulus

/-- A mirror natural that is a canonical field element. -/
def Canon (n : Nat) : Prop := n < p

/-- A mirror natural as a field element. -/
abbrev natV (n : Nat) : SourceValue F := .field (n : F)

/-- The cast of canonical naturals into the field is injective. -/
theorem natCast_inj {a b : Nat} (ha : Canon a) (hb : Canon b) (h : (a : F) = (b : F)) :
    a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b p).1 h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- Every field element is the cast of its canonical natural. -/
theorem natV_val (x : F) : natV x.val = .field x := by
  simp

theorem canon_val (x : F) : Canon x.val := ZMod.val_lt x

/-- A mirror word whose eight entries are bytes. -/
def U64Ok (x : U64Bytes) : Prop :=
  x.b0 < 256 ∧ x.b1 < 256 ∧ x.b2 < 256 ∧ x.b3 < 256 ∧
    x.b4 < 256 ∧ x.b5 < 256 ∧ x.b6 < 256 ∧ x.b7 < 256

/-- A mirror word as the deployed `UInt64::U64`: its eight bytes as field elements. -/
def u64V (x : U64Bytes) : SourceValue F :=
  .tuple [natV x.b0, natV x.b1, natV x.b2, natV x.b3, natV x.b4, natV x.b5, natV x.b6,
    natV x.b7]

/-- The mirror word of eight checked bytes. -/
def u64OfBytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : U64Bytes :=
  { b0 := b0.toNat, b1 := b1.toNat, b2 := b2.toNat, b3 := b3.toNat
    b4 := b4.toNat, b5 := b5.toNat, b6 := b6.toNat, b7 := b7.toNat }

theorem u64Ok_ofBytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    U64Ok (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7) := by
  simp only [U64Ok, u64OfBytes]
  exact ⟨b0.toNat_lt, b1.toNat_lt, b2.toNat_lt, b3.toNat_lt, b4.toNat_lt, b5.toNat_lt,
    b6.toNat_lt, b7.toNat_lt⟩

theorem u64V_ofBytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    u64V (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7) =
      .tuple [MultiStarkSource.Aggregate.Leaf.byteV b0, .field (b1.toNat : F),
        .field (b2.toNat : F), .field (b3.toNat : F), .field (b4.toNat : F),
        .field (b5.toNat : F), .field (b6.toNat : F), .field (b7.toNat : F)] := rfl

/-- A mirror extension element whose coordinates are canonical. -/
def ExtOk (e : ExtGl) : Prop := Canon e.c0 ∧ Canon e.c1 ∧ Canon e.c2

/-- A mirror extension element as the deployed `Goldilocks::ExtGoldilocks`. -/
def extV (e : ExtGl) : SourceValue F := .tuple [natV e.c0, natV e.c1, natV e.c2]

/-- A mirror digest as the deployed `ProofDeserialize::Digest = [U64; 4]`. -/
def digestV (d : DigestBytes) : SourceValue F :=
  .tuple [u64V d.d0, u64V d.d1, u64V d.d2, u64V d.d3]

def DigestOk (d : DigestBytes) : Prop := U64Ok d.d0 ∧ U64Ok d.d1 ∧ U64Ok d.d2 ∧ U64Ok d.d3

/-! ## Byte streams -/

/-- **A byte stream** holding the mirror bytes `bs` in `h`: `bs` is the `ByteList` of a list of
checked bytes the deployed stream `ptr` holds. -/
def RepBytes (h : Heap F) (bs : ByteList) (ptr : SourceValue F) : Prop :=
  ∃ l : List UInt8, bs = WireBridge.ofBytes l ∧ MultiStarkSource.Aggregate.Leaf.Stream h l ptr

theorem RepBytes.mono {h₁ h₂ : Heap F} {bs : ByteList} {ptr : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (r : RepBytes h₁ bs ptr) : RepBytes h₂ bs ptr := by
  obtain ⟨l, rfl, s⟩ := r
  exact ⟨l, rfl, Aiur.Library.Bytes.repByteStream_heapMono₂ _ ext s⟩

/-! ## Lists -/

/-- The elements of a mirror word list. -/
def _root_.StarkWire.U64List.toL : U64List → List U64Bytes
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The elements of a mirror list of word lists. -/
def _root_.StarkWire.U64ListList.toL : U64ListList → List U64List
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The elements of a mirror list of naturals. -/
def _root_.StarkWire.NatList.toL : NatList → List Nat
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- A word as an element of a deployed list: its value, its entries bytes. -/
def RepU64 (_h : Heap F) (x : U64Bytes) (v : SourceValue F) : Prop := v = u64V x ∧ U64Ok x

/-- A canonical natural as an element of a deployed list of field elements. -/
def RepNat (_h : Heap F) (n : Nat) (v : SourceValue F) : Prop := v = natV n ∧ Canon n

/-- The enum of the deployed `Lists::List<UInt64::U64>` nodes. -/
def u64NodeEnum : String :=
  Aiur.Library.List.nodeEnumName (.array .field 8)

/-- The enum of the deployed `Lists::List<Field>` nodes. -/
def fieldNodeEnum : String := Aiur.Library.List.nodeEnumName .field

/-- The enum of the deployed `Lists::List<Lists::List<UInt64::U64>>` nodes. -/
def u64ListNodeEnum : String :=
  Aiur.Library.List.nodeEnumName (.ptr (.named "Lists::Node" [.array .field 8]))

/-- **A deployed `Lists::List<UInt64::U64>`** holding the mirror word list `xs`. -/
def RepU64List (h : Heap F) (xs : U64List) (ptr : SourceValue F) : Prop :=
  Aiur.Library.List.RepList u64NodeEnum RepU64 h xs.toL ptr

/-- **A deployed `Lists::List<Field>`** holding the canonical mirror naturals `xs`. -/
def RepNatList (h : Heap F) (xs : NatList) (ptr : SourceValue F) : Prop :=
  Aiur.Library.List.RepList fieldNodeEnum RepNat h xs.toL ptr

/-- **A deployed `Lists::List<Lists::List<UInt64::U64>>`** holding the mirror rows `xss`. -/
def RepU64ListList (h : Heap F) (xss : U64ListList) (ptr : SourceValue F) : Prop :=
  Aiur.Library.List.RepList u64ListNodeEnum RepU64List h xss.toL ptr

theorem repU64_mono : Aiur.HeapMono₂ (RepU64) := fun _ _ _ _ _ r => r

theorem repNat_mono : Aiur.HeapMono₂ (RepNat) := fun _ _ _ _ _ r => r

theorem repU64List_mono : Aiur.HeapMono₂ (RepU64List) :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ u64NodeEnum repU64_mono ext r

theorem repNatList_mono : Aiur.HeapMono₂ (RepNatList) :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ fieldNodeEnum repNat_mono ext r

theorem repU64ListList_mono : Aiur.HeapMono₂ (RepU64ListList) :=
  fun _ _ _ _ ext r =>
    Aiur.Library.List.repList_heapMono₂ u64ListNodeEnum repU64List_mono ext r

end Refine
