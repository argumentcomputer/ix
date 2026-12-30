import IxCCAiur.Compression.Refine.Core
import IxCCAiur.Compression.WireBridge.MmcsOpening
import Ix.Cert.MultiStarkSource.LeafHash

/-! # Representations of the MMCS verifier's data (`Refine.Mmcs.Rep`)

The batched MMCS verifier (`Mmcs::mmcs_verify_multi` and the `Pcs` leaf helpers) works on
digests behind pointers (`ProofDeserialize::DigestP`), bit lists (`Lists::List<Field>`), rows
(`Lists::List<Lists::List<UInt64::U64>>`), their lists per query, lists of digests and lists of
frontier nodes (`Pcs::FrontierNode`). This file fixes their representation relations against
the mirror's types (`StarkWire`, `CompressWrapPure`) and relates them to the relations of the
source-level contracts (`MultiStarkSource.Aggregate.Rows.RowList`, `FriFold.FList`,
`Mmcs.digV`):

* `RepDigestP h d v`: `v` points to the digest `digestV d`, whose bytes are below `256`; the
  stored value is then the contract's `digV` of the CertiFRI digest `digestBytesToP3 d`
  (`digestV_eq_digV`), and `d = digestBytesOf (digestBytesToP3 d)`.
* `RepU64ListList h q v` (Core) gives `RowList h (rowsU q) v` (`rowList_of_rep`), the rows'
  words read as machine words (`wordU`).
* `RepNatList h l v` (Core) gives `FList h (fieldsF l) v` (`fList_of_rep`).
* `RepBitList`, `RepBitListList`, `RepU64List3`, `RepDigestList`, `RepNode`, `RepFrontier`:
  the remaining lists, all through `Aiur.Library.List.RepList`, all monotone in the heap. -/

set_option autoImplicit false

namespace Refine.Mmcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Aiur.Library.List (RepList nodeEnumName)

/-! ## The mirror's lists as lists -/

def bitsL : BitList → List Nat
  | .nil => []
  | .cons b bs => b :: bitsL bs

def bitssL : BitListList → List BitList
  | .nil => []
  | .cons b bs => b :: bitssL bs

def rows3L : U64List3 → List U64ListList
  | .nil => []
  | .cons r rs => r :: rows3L rs

def digsL : DigestBytesList → List DigestBytes
  | .nil => []
  | .cons d ds => d :: digsL ds

def nodesL : FrontierList → List FrontierNode
  | .nil => []
  | .cons n ns => n :: nodesL ns

/-! ## Digests -/

/-- **A digest pointer** (`ProofDeserialize::DigestP`) to the mirror digest `d`, whose bytes are
below `256`. -/
def RepDigestP (h : Heap F) (d : DigestBytes) (v : SourceValue F) : Prop :=
  loadValue h v = .ok (digestV d) ∧ DigestOk d

theorem repDigestP_mono : HeapMono₂ RepDigestP :=
  fun _ _ _ _ ext r => ⟨Heap.Extends.loadValue_eq ext r.1, r.2⟩

theorem u32OfBytes_toNat {b0 b1 b2 b3 : Nat} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256)
    (h3 : b3 < 256) :
    (u32OfBytes b0 b1 b2 b3).toNat = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 := by
  simp only [u32OfBytes, u32OfNatMod_eq, UInt32.toNat_ofNat']
  omega

/-- A byte of a word, as the contract's `bv` lays it out. -/
theorem bv_wordBytes (w : UInt32) (i : Nat) (hi : i < 4) :
    (IxVM.Refinement.Ingress.bv ((Blake3.Pure.wordBytes w)[i]'hi) : SourceValue F) =
      .field (((w.toNat / 256 ^ i) % 256 : Nat) : F) := by
  simp [IxVM.Refinement.Ingress.bv, Blake3.Pure.wordBytes]

/-- A word of eight bytes is the contract's `u64w` of its two halves. -/
theorem u64V_eq_u64w {x : U64Bytes} (hx : U64Ok x) :
    u64V x = MultiStarkSource.Aggregate.Mmcs.u64w (u64LoU32 x) (u64HiU32 x) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  have lo : (u64LoU32 x).toNat = x.b0 + 256 * x.b1 + 65536 * x.b2 + 16777216 * x.b3 :=
    u32OfBytes_toNat h0 h1 h2 h3
  have hi : (u64HiU32 x).toNat = x.b4 + 256 * x.b5 + 65536 * x.b6 + 16777216 * x.b7 :=
    u32OfBytes_toNat h4 h5 h6 h7
  simp only [u64V, natV, MultiStarkSource.Aggregate.Mmcs.u64w, bv_wordBytes, lo, hi,
    Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> congr 1 <;> norm_num <;> omega

/-- The stored digest is the contract's `digV` of its CertiFRI digest. -/
theorem digestV_eq_digV {d : DigestBytes} (hd : DigestOk d) :
    digestV d = MultiStarkSource.Aggregate.Mmcs.digV
      (Ix.Cert.MultiStark.digestToCV (CompressWrapSpec.digestBytesToP3 d)) := by
  obtain ⟨h0, h1, h2, h3⟩ := hd
  simp only [digestV, MultiStarkSource.Aggregate.Mmcs.digV, u64V_eq_u64w h0, u64V_eq_u64w h1,
    u64V_eq_u64w h2, u64V_eq_u64w h3]
  rfl

theorem digestOk_valid {d : DigestBytes} (hd : DigestOk d) : CompressWrapSpec.ValidDigestBytes d :=
  hd

theorem digestOk_digestBytesOf (D : Cryptix.CertiFRI.P3.Digest) : DigestOk (WireBridge.digestBytesOf D) :=
  WireBridge.validDigestBytes_digestBytesOf D

/-- A digest pointer as the contract reads it. -/
theorem RepDigestP.load {h : Heap F} {d : DigestBytes} {v : SourceValue F} (r : RepDigestP h d v) :
    loadValue h v = .ok (MultiStarkSource.Aggregate.Mmcs.digV
      (Ix.Cert.MultiStark.digestToCV (CompressWrapSpec.digestBytesToP3 d))) := by
  rw [r.1, digestV_eq_digV r.2]

/-- A pointer to the contract's digest of `D` represents `digestBytesOf D`. -/
theorem repDigestP_of_load {h : Heap F} {D : Cryptix.CertiFRI.P3.Digest} {v : SourceValue F}
    (hl : loadValue h v = .ok (MultiStarkSource.Aggregate.Mmcs.digV
      (Ix.Cert.MultiStark.digestToCV D))) :
    RepDigestP h (WireBridge.digestBytesOf D) v := by
  have ok := digestOk_digestBytesOf D
  refine ⟨?_, ok⟩
  rw [digestV_eq_digV ok, WireBridge.digestBytesToP3_digestBytesOf]
  exact hl

/-! ## Words and rows as the contracts read them -/

/-- A mirror word as a machine word. -/
def wordU (x : U64Bytes) : UInt64 := UInt64.ofNat (WireBridge.u64Val x)

/-- A mirror row as machine words. -/
def rowU (r : U64List) : List UInt64 := r.toL.map wordU

/-- Mirror rows as rows of machine words. -/
def rowsU (q : U64ListList) : List (List UInt64) := q.toL.map rowU

/-- **The leaf hash contract's size condition** on rows: fewer than `2^61` words, so that their
bytes stay within BLAKE3's 64-bit length. -/
def LeafNative (q : U64ListList) : Prop := 8 * (rowsU q).flatten.length < 2 ^ 64

theorem u64Val_lt {x : U64Bytes} (hx : U64Ok x) : WireBridge.u64Val x < 2 ^ 64 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  simp only [WireBridge.u64Val]
  omega

theorem wordU_toNat {x : U64Bytes} (hx : U64Ok x) : (wordU x).toNat = WireBridge.u64Val x := by
  simp only [wordU, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (u64Val_lt hx)

/-- A word of eight checked bytes is the contract's `u64v` of its machine word. -/
theorem u64V_eq_u64v {x : U64Bytes} (hx : U64Ok x) :
    u64V x = IxVM.Refinement.Ingress.u64v (wordU x) := by
  have ht := wordU_toNat hx
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  simp only [u64V, natV, IxVM.Refinement.Ingress.u64v, List.ofFn_succ, List.ofFn_zero,
    IxVM.Refinement.Ingress.bv, IxVM.Refinement.Ingress.u64b_toNat, ht, WireBridge.u64Val]
  simp only [Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> congr 1 <;> norm_num <;> omega

theorem elemNode_eq : u64NodeEnum = MultiStarkSource.Aggregate.Rows.elemNode := by
  decide +kernel

theorem rowNode_eq : u64ListNodeEnum = MultiStarkSource.Aggregate.Rows.rowNode := by
  decide +kernel

theorem fieldNode_eq : fieldNodeEnum = MultiStarkSource.Aggregate.FriFold.fieldNode := by
  decide +kernel

theorem elemList_of_rep {h : Heap F} :
    ∀ {xs : List U64Bytes} {v : SourceValue F},
      RepList u64NodeEnum RepU64 h xs v →
        MultiStarkSource.Aggregate.Rows.ElemList h (xs.map wordU) v
  | _, _, .nil cell => by
    rw [elemNode_eq] at cell ⊢
    exact .nil cell
  | _, _, .cons cell ⟨hv, hx⟩ rest => by
    subst hv
    have ih := elemList_of_rep rest
    rw [elemNode_eq, u64V_eq_u64v hx] at cell
    rw [elemNode_eq]
    exact .cons cell ih

theorem rowList_of_rep' {h : Heap F} :
    ∀ {xs : List U64List} {v : SourceValue F},
      RepList u64ListNodeEnum RepU64List h xs v →
        MultiStarkSource.Aggregate.Rows.RowList h (xs.map rowU) v
  | _, _, .nil cell => by
    rw [rowNode_eq] at cell ⊢
    exact .nil cell
  | _, _, .cons cell hr rest => by
    have ih := rowList_of_rep' rest
    have hr' := elemList_of_rep hr
    rw [rowNode_eq] at cell ⊢
    exact .cons cell hr' ih

/-- Rows represented in the mirror's sense are rows of the contracts. -/
theorem rowList_of_rep {h : Heap F} {q : U64ListList} {v : SourceValue F}
    (r : RepU64ListList h q v) : MultiStarkSource.Aggregate.Rows.RowList h (rowsU q) v :=
  rowList_of_rep' r

/-- The mirror's naturals as field elements. -/
def fieldsF (l : NatList) : List F := List.map (Nat.cast : Nat → F) l.toL

theorem fList_of_rep' {h : Heap F} :
    ∀ {xs : List Nat} {v : SourceValue F},
      RepList fieldNodeEnum RepNat h xs v →
        MultiStarkSource.Aggregate.FriFold.FList h (List.map (Nat.cast : Nat → F) xs) v
  | _, _, .nil cell => by
    rw [fieldNode_eq] at cell ⊢
    exact .nil cell
  | _, _, .cons cell ⟨hv, _⟩ rest => by
    subst hv
    have ih := fList_of_rep' rest
    rw [fieldNode_eq] at cell ⊢
    exact .cons cell ih

theorem fList_of_rep {h : Heap F} {l : NatList} {v : SourceValue F}
    (r : RepNatList h l v) : MultiStarkSource.Aggregate.FriFold.FList h (fieldsF l) v :=
  fList_of_rep' r

/-! ## Bits, queries, digests and frontier nodes -/

/-- The enum of `Lists::List<Lists::List<Field>>` nodes. -/
abbrev bitsNodeEnum : String := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<Field>>»

/-- The enum of `Lists::List<Lists::List<Lists::List<UInt64::U64>>>` nodes. -/
abbrev rows3NodeEnum : String :=
  MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>»

/-- The enum of `Lists::List<ProofDeserialize::DigestP>` nodes. -/
abbrev digestNodeEnum : String := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&[[Field; 8]; 4]>»

/-- The enum of `Lists::List<Pcs::FrontierNode>` nodes. -/
abbrev frontierNodeEnum : String :=
  MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::FrontierNode>»

theorem bitsNodeEnum_eq : bitsNodeEnum = nodeEnumName (.ptr (.named "Lists::Node" [.field])) := by
  decide +kernel

theorem rows3NodeEnum_eq : rows3NodeEnum =
    nodeEnumName (.ptr (.named "Lists::Node" [.ptr (.named "Lists::Node" [.array .field 8])])) := by
  decide +kernel

theorem digestNodeEnum_eq : digestNodeEnum = nodeEnumName (.ptr (.array (.array .field 8) 4)) := by
  decide +kernel

theorem frontierNodeEnum_eq : frontierNodeEnum = nodeEnumName (.named "Pcs::FrontierNode" []) := by
  decide +kernel

/-- **A bit list** (`Lists::List<Field>`) holding the canonical naturals of `bs`. -/
def RepBitList (h : Heap F) (bs : BitList) (v : SourceValue F) : Prop :=
  RepList MultiStarkSource.Aggregate.FriFold.fieldNode RepNat h (bitsL bs) v

/-- **A list of query indices** (`Lists::List<Lists::List<Field>>`). -/
def RepBitListList (h : Heap F) (bss : BitListList) (v : SourceValue F) : Prop :=
  RepList bitsNodeEnum RepBitList h (bitssL bss) v

/-- **Rows per query** (`Lists::List<Lists::List<Lists::List<UInt64::U64>>>`). -/
def RepU64List3 (h : Heap F) (q : U64List3) (v : SourceValue F) : Prop :=
  RepList rows3NodeEnum RepU64ListList h (rows3L q) v

/-- **A list of digest pointers** (`Lists::List<ProofDeserialize::DigestP>`: a Merkle cap or a
list of siblings). -/
def RepDigestList (h : Heap F) (ds : DigestBytesList) (v : SourceValue F) : Prop :=
  RepList digestNodeEnum RepDigestP h (digsL ds) v

/-- **A frontier node** `Pcs::FrontierNode::Mk(idx, bits, rows, digest)`: the index canonical,
the bits canonical and below `2` and fewer than `64` (so that every suffix's value is
canonical), the rows represented and within the leaf hash contract's size (`LeafNative`), the
digest represented. -/
def RepNode (h : Heap F) (n : FrontierNode) (v : SourceValue F) : Prop :=
  ∃ bp rp dp, v = .construct "Pcs::FrontierNode" "Mk" [natV n.idx, bp, rp, dp] ∧
    Canon n.idx ∧ RepBitList h n.bits bp ∧ CompressWrapSpec.ValidBits n.bits ∧
    bitListLen n.bits < 64 ∧ RepU64ListList h n.rows rp ∧ LeafNative n.rows ∧
    RepDigestP h n.digest dp

/-- **A list of frontier nodes** (`Lists::List<Pcs::FrontierNode>`). -/
def RepFrontier (h : Heap F) (ns : FrontierList) (v : SourceValue F) : Prop :=
  RepList frontierNodeEnum RepNode h (nodesL ns) v

theorem repBitList_mono : HeapMono₂ RepBitList :=
  fun _ _ _ _ ext r =>
    Aiur.Library.List.repList_heapMono₂ MultiStarkSource.Aggregate.FriFold.fieldNode repNat_mono ext r

theorem repBitListList_mono : HeapMono₂ RepBitListList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ bitsNodeEnum repBitList_mono ext r

theorem repU64List3_mono : HeapMono₂ RepU64List3 :=
  fun _ _ _ _ ext r =>
    Aiur.Library.List.repList_heapMono₂ rows3NodeEnum repU64ListList_mono ext r

theorem repDigestList_mono : HeapMono₂ RepDigestList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ digestNodeEnum repDigestP_mono ext r

theorem repNode_mono : HeapMono₂ RepNode := by
  rintro _ _ _ _ ext ⟨bp, rp, dp, rfl, hi, hb, hv, hl, hr, hn, hd⟩
  exact ⟨bp, rp, dp, rfl, hi, repBitList_mono ext hb, hv, hl, repU64ListList_mono ext hr, hn,
    repDigestP_mono ext hd⟩

theorem repFrontier_mono : HeapMono₂ RepFrontier :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ frontierNodeEnum repNode_mono ext r

/-! ## Reading and building lists -/

/-- What a represented list's pointer loads: its `Nil` node, or a `Cons` node of a represented
head and a represented tail. -/
theorem repList_inv {α : Type} {E : String} {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {p w : SourceValue F} (hr : RepList E R h xs p)
    (hl : loadValue h p = .ok w) :
    (xs = [] ∧ w = .construct E "Nil" []) ∨
      ∃ x xs' hv tp, xs = x :: xs' ∧ w = .construct E "Cons" [hv, tp] ∧ R h x hv ∧
        RepList E R h xs' tp := by
  cases hr with
  | nil cell =>
    rw [IxVM.Refinement.Ingress.load_cell cell] at hl
    cases hl
    exact .inl ⟨rfl, rfl⟩
  | cons cell hx rest =>
    rw [IxVM.Refinement.Ingress.load_cell cell] at hl
    cases hl
    exact .inr ⟨_, _, _, _, rfl, rfl, hx, rest⟩

theorem cons_inj {E E' : String} {a b c d : SourceValue F}
    (e : (Value.construct E "Cons" [a, b] : SourceValue F) = .construct E' "Cons" [c, d]) :
    a = c ∧ b = d := by
  cases e
  exact ⟨rfl, rfl⟩

theorem nil_ne_cons {E E' : String} {c d : SourceValue F} :
    (Value.construct E "Nil" [] : SourceValue F) ≠ .construct E' "Cons" [c, d] := by
  intro e
  injection e with _ _ e3
  cases e3

theorem cons_ne_nil {E E' : String} {c d : SourceValue F} :
    (Value.construct E "Cons" [c, d] : SourceValue F) ≠ .construct E' "Nil" [] :=
  fun e => nil_ne_cons e.symm

/-- Closes a goal from an equation between a `Nil` node and a `Cons` node. -/
macro "ctor_absurd " e:term : tactic =>
  `(tactic| first
    | exact absurd $e Refine.Mmcs.nil_ne_cons
    | exact absurd $e Refine.Mmcs.cons_ne_nil
    | exact absurd ($e).symm Refine.Mmcs.nil_ne_cons
    | exact absurd ($e).symm Refine.Mmcs.cons_ne_nil)

/-- A new `Nil` node holds the empty list. -/
theorem repList_snoc_nil {α : Type} {E : String} {R : Heap F → α → SourceValue F → Prop}
    (h : Heap F) : RepList E R (h ++ [.construct E "Nil" []]) [] (.ptr (.enum E) h.length) :=
  .nil (by simp)

/-- A new `Cons` node of a represented head and tail holds their list. -/
theorem repList_snoc_cons {α : Type} {E : String} {R : Heap F → α → SourceValue F → Prop}
    (hR : HeapMono₂ R) {h : Heap F} {x : α} {xs : List α} {hv tp : SourceValue F}
    (hx : R h x hv) (ht : RepList E R h xs tp) :
    RepList E R (h ++ [.construct E "Cons" [hv, tp]]) (x :: xs) (.ptr (.enum E) h.length) :=
  .cons (by simp) (hR (Heap.Extends.snoc _ _) hx)
    (Aiur.Library.List.repList_heapMono₂ E hR (Heap.Extends.snoc _ _) ht)

/-- The fields of a represented frontier node. -/
theorem RepNode.mk_inv {h : Heap F} {n : FrontierNode} {a b c d : SourceValue F}
    (hn : RepNode h n (.construct "Pcs::FrontierNode" "Mk" [a, b, c, d])) :
    a = natV n.idx ∧ Canon n.idx ∧ RepBitList h n.bits b ∧ CompressWrapSpec.ValidBits n.bits ∧
      bitListLen n.bits < 64 ∧ RepU64ListList h n.rows c ∧ LeafNative n.rows ∧
      RepDigestP h n.digest d := by
  obtain ⟨bp, rp, dp, he, rest⟩ := hn
  cases he
  exact ⟨rfl, rest⟩

theorem RepNode.mk {h : Heap F} {n : FrontierNode} {b c d : SourceValue F} (hi : Canon n.idx)
    (hb : RepBitList h n.bits b) (hv : CompressWrapSpec.ValidBits n.bits)
    (hl : bitListLen n.bits < 64) (hc : RepU64ListList h n.rows c) (hn : LeafNative n.rows)
    (hd : RepDigestP h n.digest d) :
    RepNode h n (.construct "Pcs::FrontierNode" "Mk" [natV n.idx, b, c, d]) :=
  ⟨b, c, d, rfl, hi, hb, hv, hl, hc, hn, hd⟩

end Refine.Mmcs
