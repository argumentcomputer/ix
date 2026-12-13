import IxCCAiur.KernelPrimSpec
import Aiur.Library.Option
import Aiur.Generic.SymbolFacts

/-! # Standalone Operational `EvalFn` Contracts for Verified Container Primitives (`IxCCAiur.ContainerPrimSpec`)

Certified zero-TCB compiler-intrinsic contracts for pure immutable container chips directly over
`Aiur.Generic.SourceSemantics.EvalFn`, reusing only existing `UInt8` fixed lookup tables
(`UInt8::range_pair` and `UInt8::raw_bit_decomposition`) and `Aiur.Library.{Option,List,Bytes}`
with zero new fixed lookup tables and zero dependency on `IxVM` or `IxCK`.

This module provides:
1. **Pure mathematical models, invariants & heap-monotone representation predicates**:
   - Memoized indexed list tables (`Aiur.Library.List.RepList` + `Aiur.Library.RepOption`),
   - 16-way (4×4) path-compressed static radix index tables (`Idx16Tree`, `Idx16Tree.Wf`,
     `Idx16Tree.get`, `RepIdx16Tree`) for `0 ≤ idx < 65536`,
   - 16-way (4×4) path-compressed address-keyed radix maps (`RadixMap`, `RadixMap.Wf`,
     `RadixMap.find`, `RepRadixMap`, `RepAddrBucket`) keyed by exact 32-byte
     `Aiur.Library.Bytes.Address` with collision-bucket fallback at depth 4 (`65,536` buckets).
2. **Standalone Formal Aiur module `ContainerPrim` (`containerPrimModule : Aiur.Modules.Program Nat`)**:
   - Generic nominal enums `Idx16Node<V>`, `AddrBucket<V>`, `RadixNode<V>` parameterized by
     any concrete monomorphic value type `V` (1-column `Field` or `&D<v>` pointer).
   - 31 strictly plain (`Lower.isPlainExpr = true`), low-width (`W1 ≤ 42`), low-degree (`≤ 3`)
     functions (27 chips + 4 mandatory-inline radix selectors) covering:
     - Shared 4×4 radix & byte/u16/address helpers: `pick4`, `set4`, `branch_pick`, `branch_set`
       (inline), `nibble_bits`, `split_u16`, `addr_head2`, `word32_to_bytes4`, `addr_of_words8`.
     - Memoized `IdxTable`: `idx_nil`, `idx_cons`, `idx_drop`, `idx_lookup`,
       `idx_lookup_or_default` (`O(N)` amortized rows via Formal Aiur global call memoization).
     - 16-way static radix `Idx16Table`: `idx16_empty`, `idx16_get_go`, `idx16_get`,
       `idx16_mk_branch`, `idx16_split_leaf`, `idx16_set_go`, `idx16_set`.
     - 16-way `FlatRadixMap`: `bucket_find`, `bucket_insert`, `addr_empty`, `addr_find_go`,
       `addr_find`, `addr_find_or_default`, `addr_mk_branch`, `addr_split_leaf`,
       `addr_insert_go`, `addr_insert`.
3. **Decidably checkable world verification (`checkContainerPrimWorld`)**:
   - Checks base `UInt8` tables (`range_pair`, `raw_bit_decomposition`), base `UInt8` + `Bytes`
     functions (`UInt8::{to_field,from_fields,bit_decomposition}`,
     `Bytes::{address_eq_tail,address_eq}`), and all 31 elaborated `ContainerPrim::*` functions
     (including 1-parameter generic functions via `WorldHasGenericFn`), over ANY prime field
     `[Field F] [DecidableEq F]` satisfying `Gadgets.FieldCompatible F`.
4. **Complete operational `EvalFn` contracts (`ContainerPrimContracts`)**:
   - Discharged directly from `checkContainerPrimWorld` (`ContainerPrimContracts.ofCheck`,
     `ofCheckGoldilocks`, `ofCheckBN254`, `ofCheckBLS12381`), verified by Goldilocks elaboration
     smoke test (`#guard smokeCheckContainerPrimElab () == "ok"`) and kernel-checked axiom fences
     (`[propext, Classical.choice, Quot.sound]` only).

Strictly pure Lean 4, total (zero `partial`), zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.ContainerPrimSpec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit vE litE letE seqE matchE callE addE subE assertion
   isPlainExpr isPlainList isPlainArms isPlainExpr_map)
open IxCC.AiurBackend.Gadgets
  (FieldCompatible goldilocks_fieldCompatible
   WorldHasFn no_evalExit_of_plain evalFn_plain_inv
   evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv evalExpr_index_inv
   evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_tuple2_inv evalExpr_let_wildcard_inv evalExpr_let_bind_inv
   evalExpr_let_tuple2_inv evalExpr_assertEq_inv evalExpr_hint_inv)
open IxCC.AiurBackend.World
  (checkNoFunction checkMap checkTable
   checkNoFunction_sound checkMap_sound checkTable_sound worldHasFn_of_check)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv
   evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
   evalExprN_let_wildcard_inv evalExprN_call_inv evalExprN_store_inv
   evalExprN_load_inv evalExprN_binary_inv)
open IxCC.AiurBackend.Blake3Spec
  (bv digestV proj_digestV byte_lt toNat_ofNat_lt bv_ofNat
   evalExpr_var_eq evalExpr_match_inv selectArm_nil_inv selectArm_cons_inv
   binop_add binop_sub binop_mul)
open IxCC.AiurBackend.WitnessIO (u8Ty)
open IxCC.AiurBackend.KernelPrimSpec
  (evalExprN_var_eq evalExprN_index_inv evalExprN_tuple2_inv evalExprN_array4_inv
   evalExprN_assertEq_inv evalExprN_let_tuple2_inv
   fieldCompatible_bn254 fieldCompatible_bls12381)

/-! ## Section 1: Pure Mathematical Models, Invariants & Heap Representation Predicates -/

/-- Source-level Formal Aiur type alias for 32-byte address pointers (`Bytes::AddressRef`). -/
def addrRefTy : Lower.Ty := .named "Bytes::AddressRef" []

/-- Core `Aiur.Ty` of a 32-byte address array (`[UInt8::U8; 32]`). -/
def addrCoreTy : Aiur.Ty := .tuple (List.replicate 32 .field)

/-- Core `Aiur.Ty` of a 4-element array `[T; 4]` where `T` lowers to `elemCoreTy`. -/
def quadCoreTy (elemCoreTy : Aiur.Ty) : Aiur.Ty := .tuple (List.replicate 4 elemCoreTy)

/-- Core `Aiur.Ty` of a pointer to a 4-element array `&[T; 4]`. -/
def quadPtrCoreTy (elemCoreTy : Aiur.Ty) : Aiur.Ty := .ptr (quadCoreTy elemCoreTy)

/-- Monomorphized nominal enum symbol for `ContainerPrim::Idx16Node<V>`. -/
def idx16NodeEnum (valTy : Aiur.Generic.Ty) : String :=
  (Aiur.Generic.Instance.mk "ContainerPrim::Idx16Node" [valTy]).symbol

/-- Monomorphized nominal enum symbol for `ContainerPrim::AddrBucket<V>`. -/
def addrBucketEnum (valTy : Aiur.Generic.Ty) : String :=
  (Aiur.Generic.Instance.mk "ContainerPrim::AddrBucket" [valTy]).symbol

/-- Monomorphized nominal enum symbol for `ContainerPrim::RadixNode<V>`. -/
def radixNodeEnum (valTy : Aiur.Generic.Ty) : String :=
  (Aiur.Generic.Instance.mk "ContainerPrim::RadixNode" [valTy]).symbol

/-- Monomorphized symbol of a 1-parameter generic `ContainerPrim` function. -/
def genericFnSym (fnName : String) (valTy : Aiur.Generic.Ty) : String :=
  (Aiur.Generic.Instance.mk fnName [valTy]).symbol

/-! ### Pure Nibble, List, `Idx16Tree`, and `RadixMap` Lemmas -/

/-- Extract the `depth`-th 4-bit nibble (`0..15`) from a 2-byte pair `(b0, b1)`:
`0 ↦ b0 % 16`, `1 ↦ b0 / 16`, `2 ↦ b1 % 16`, `3 ↦ b1 / 16`. -/
def nibble2 (b0 b1 : UInt8) (depth : Nat) : Nat :=
  match depth with
  | 0 => b0.toNat % 16
  | 1 => b0.toNat / 16
  | 2 => b1.toNat % 16
  | _ => b1.toNat / 16

theorem nibble2_lt16 (b0 b1 : UInt8) (depth : Nat) : nibble2 b0 b1 depth < 16 := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  rcases depth with _ | _ | _ | _ <;> simp only [nibble2] <;> omega

/-- Extract the `depth`-th 4-bit nibble (`0..15`) of a 16-bit natural `n < 65536`. -/
def nibbleU16 (n : Nat) (depth : Nat) : Nat :=
  nibble2 (UInt8.ofNat (n % 256)) (UInt8.ofNat ((n / 256) % 256)) depth

theorem nibbleU16_lt16 (n depth : Nat) : nibbleU16 n depth < 16 :=
  nibble2_lt16 _ _ depth

theorem eq_of_nibbleU16_eq {a b : Nat} (ha : a < 65536) (hb : b < 65536)
    (h0 : nibbleU16 a 0 = nibbleU16 b 0)
    (h1 : nibbleU16 a 1 = nibbleU16 b 1)
    (h2 : nibbleU16 a 2 = nibbleU16 b 2)
    (h3 : nibbleU16 a 3 = nibbleU16 b 3) : a = b := by
  simp only [nibbleU16, nibble2] at h0 h1 h2 h3
  have ha0 : (UInt8.ofNat (a % 256)).toNat = a % 256 := toNat_ofNat_lt (by omega)
  have hb0 : (UInt8.ofNat (b % 256)).toNat = b % 256 := toNat_ofNat_lt (by omega)
  have ha1 : (UInt8.ofNat ((a / 256) % 256)).toNat = (a / 256) % 256 := toNat_ofNat_lt (by omega)
  have hb1 : (UInt8.ofNat ((b / 256) % 256)).toNat = (b / 256) % 256 := toNat_ofNat_lt (by omega)
  rw [ha0, hb0] at h0 h1
  rw [ha1, hb1] at h2 h3
  omega

theorem bits_lo_nibble (b : Nat) :
    (b / 2 ^ 0) % 2 + 2 * ((b / 2 ^ 1) % 2) + 4 * ((b / 2 ^ 2) % 2) + 8 * ((b / 2 ^ 3) % 2) =
      b % 16 := by
  omega

theorem bits_hi_nibble {b : Nat} (hb : b < 256) :
    (b / 2 ^ 4) % 2 + 2 * ((b / 2 ^ 5) % 2) + 4 * ((b / 2 ^ 6) % 2) + 8 * ((b / 2 ^ 7) % 2) =
      b / 16 := by
  omega

theorem list_drop_match_getElem? {α : Type*} :
    ∀ (xs : List α) (n : Nat),
      (match xs.drop n with | [] => none | v :: _ => some v) = xs[n]?
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, n + 1 => list_drop_match_getElem? rest n

theorem list_drop_succ_eq {α : Type*} (xs : List α) (n : Nat) :
    xs.drop (n + 1) = match xs.drop n with | [] => [] | _ :: rest => rest := by
  induction xs generalizing n with
  | nil => simp
  | cons hd tl ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

/-- Pure mathematical 16-way path-compressed static radix table over `0 ≤ idx < 65536`. -/
inductive Idx16Tree (α : Type*) where
  | empty
  | leaf (k : Nat) (v : α)
  | branch (children : Fin 16 → Idx16Tree α)

/-- Well-formedness invariant of `Idx16Tree α` at `depth ≤ 4` with nibble prefix `pref`. -/
def Idx16Tree.Wf {α : Type*} (pref : Nat → Nat) : Nat → Idx16Tree α → Prop
  | _, .empty => True
  | depth, .leaf k _ => depth ≤ 4 ∧ k < 65536 ∧ ∀ d < depth, nibbleU16 k d = pref d
  | depth, .branch cs => depth < 4 ∧
      ∀ i : Fin 16, Idx16Tree.Wf (fun d => if d = depth then i.1 else pref d) (depth + 1) (cs i)

/-- Pure lookup of key `q` in `Idx16Tree α` starting at `depth`. -/
def Idx16Tree.getGo {α : Type*} (q : Nat) : Nat → Idx16Tree α → Option α
  | _, .empty => none
  | _, .leaf ek ev => if ek = q then some ev else none
  | depth, .branch cs =>
    if _h : depth < 4 then
      Idx16Tree.getGo q (depth + 1) (cs ⟨nibbleU16 q depth, nibbleU16_lt16 q depth⟩)
    else none
termination_by depth _ => 4 - depth

/-- Top-level lookup of key `q` in `Idx16Tree α`. -/
def Idx16Tree.get {α : Type*} (t : Idx16Tree α) (q : Nat) : Option α :=
  t.getGo q 0

theorem Idx16Tree.wf_empty {α : Type*} (pref : Nat → Nat) (depth : Nat) :
    Idx16Tree.Wf pref depth (.empty : Idx16Tree α) := trivial

theorem Idx16Tree.get_empty {α : Type*} (q : Nat) :
    (Idx16Tree.empty : Idx16Tree α).get q = none := by
  simp [Idx16Tree.get, Idx16Tree.getGo]

theorem Idx16Tree.wf_mkBranch {α : Type*} {pref : Nat → Nat} {depth ek : Nat} {ev : α}
    (hd : depth < 4) (hek : ek < 65536) (hpref : ∀ d < depth, nibbleU16 ek d = pref d) :
    Idx16Tree.Wf pref depth
      (.branch fun i : Fin 16 => if i.1 = nibbleU16 ek depth then .leaf ek ev else .empty) := by
  refine ⟨hd, fun i => ?_⟩
  by_cases hi : i.1 = nibbleU16 ek depth
  · simp only [hi, ↓reduceIte, Idx16Tree.Wf]
    refine ⟨by omega, hek, fun d hdl => ?_⟩
    by_cases hdeq : d = depth
    · subst hdeq; simp only [↓reduceIte]
    · simp only [hdeq, ↓reduceIte]; exact hpref d (by omega)
  · simp [hi, Idx16Tree.Wf]

theorem Idx16Tree.getGo_mkBranch {α : Type*} {depth ek q : Nat} {ev : α} (hd : depth < 4) :
    Idx16Tree.getGo q depth
      (.branch fun i : Fin 16 => if i.1 = nibbleU16 ek depth then .leaf ek ev else .empty) =
      if ek = q then some ev else none := by
  rw [Idx16Tree.getGo]
  simp only [hd, ↓reduceDIte]
  by_cases hn : nibbleU16 q depth = nibbleU16 ek depth
  · simp [hn, Idx16Tree.getGo]
  · simp only [hn, ↓reduceIte, Idx16Tree.getGo]
    have hne : ek ≠ q := fun heq => hn (by rw [heq])
    simp [hne]

/-- Extract the `depth`-th 4-bit nibble (`0..15`) of the first 2 bytes of a 32-byte `Address`. -/
def addrNibble (a : Aiur.Library.Bytes.Address) (depth : Nat) : Nat :=
  nibble2 a[0] a[1] depth

theorem addrNibble_lt16 (a : Aiur.Library.Bytes.Address) (depth : Nat) : addrNibble a depth < 16 :=
  nibble2_lt16 _ _ depth

/-- Pure lookup in an address collision bucket (first matching key wins). -/
def bucketFind {α : Type*} (k : Aiur.Library.Bytes.Address) :
    List (Aiur.Library.Bytes.Address × α) → Option α
  | [] => none
  | (ek, ev) :: rest => if ek = k then some ev else bucketFind k rest

/-- Pure update/insert in an address collision bucket. -/
def bucketInsert {α : Type*} (k : Aiur.Library.Bytes.Address) (v : α) :
    List (Aiur.Library.Bytes.Address × α) → List (Aiur.Library.Bytes.Address × α)
  | [] => [(k, v)]
  | (ek, ev) :: rest => if ek = k then (k, v) :: rest else (ek, ev) :: bucketInsert k v rest

theorem bucketFind_bucketInsert {α : Type*} (k : Aiur.Library.Bytes.Address) (v : α)
    (es : List (Aiur.Library.Bytes.Address × α)) (q : Aiur.Library.Bytes.Address) :
    bucketFind q (bucketInsert k v es) = if q = k then some v else bucketFind q es := by
  induction es with
  | nil =>
    by_cases h : q = k
    · subst h; simp [bucketInsert, bucketFind]
    · have h' : k ≠ q := Ne.symm h
      simp [bucketInsert, bucketFind, h, h']
  | cons p rest ih =>
    rcases p with ⟨ek, ev⟩
    by_cases hek : ek = k
    · subst hek
      by_cases hq : q = ek
      · subst hq; simp [bucketInsert, bucketFind]
      · have hq' : ek ≠ q := Ne.symm hq
        simp [bucketInsert, bucketFind, hq, hq']
    · simp only [bucketInsert, hek, ↓reduceIte, bucketFind]
      by_cases hqe : ek = q
      · subst hqe; simp [hek]
      · simp [hqe, ih]

theorem mem_bucketInsert {α : Type*} {k : Aiur.Library.Bytes.Address} {v : α}
    {es : List (Aiur.Library.Bytes.Address × α)} {p : Aiur.Library.Bytes.Address × α}
    (hp : p ∈ bucketInsert k v es) : p = (k, v) ∨ p ∈ es := by
  induction es with
  | nil =>
    simp only [bucketInsert, List.mem_singleton] at hp
    exact .inl hp
  | cons e rest ih =>
    rcases e with ⟨ek, ev⟩
    unfold bucketInsert at hp
    split at hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hrest
      · exact .inl rfl
      · exact .inr (List.mem_cons_of_mem _ hrest)
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hrest
      · exact .inr List.mem_cons_self
      · rcases ih hrest with rfl | hm
        · exact .inl rfl
        · exact .inr (List.mem_cons_of_mem _ hm)

/-- Pure mathematical 16-way path-compressed address-keyed radix map (`65,536` buckets + exact
collision bucket at depth 4). -/
inductive RadixMap (α : Type*) where
  | empty
  | leaf (k : Aiur.Library.Bytes.Address) (v : α)
  | branch (children : Fin 16 → RadixMap α)
  | bucket (entries : List (Aiur.Library.Bytes.Address × α))

/-- Well-formedness invariant of `RadixMap α` at `depth ≤ 4` with nibble prefix `pref`. -/
def RadixMap.Wf {α : Type*} (pref : Nat → Nat) : Nat → RadixMap α → Prop
  | _, .empty => True
  | depth, .leaf k _ => depth ≤ 4 ∧ ∀ d < depth, addrNibble k d = pref d
  | depth, .branch cs => depth < 4 ∧
      ∀ i : Fin 16, RadixMap.Wf (fun d => if d = depth then i.1 else pref d) (depth + 1) (cs i)
  | depth, .bucket es => depth = 4 ∧ ∀ p ∈ es, ∀ d < 4, addrNibble p.1 d = pref d

/-- Pure lookup of 32-byte `Address` `q` in `RadixMap α` starting at `depth`. -/
def RadixMap.findGo {α : Type*} (q : Aiur.Library.Bytes.Address) : Nat → RadixMap α → Option α
  | _, .empty => none
  | _, .leaf ek ev => if ek = q then some ev else none
  | depth, .branch cs =>
    if _h : depth < 4 then
      RadixMap.findGo q (depth + 1) (cs ⟨addrNibble q depth, addrNibble_lt16 q depth⟩)
    else none
  | _, .bucket es => bucketFind q es
termination_by depth _ => 4 - depth

/-- Top-level lookup of 32-byte `Address` `q` in `RadixMap α`. -/
def RadixMap.find {α : Type*} (t : RadixMap α) (q : Aiur.Library.Bytes.Address) : Option α :=
  t.findGo q 0

theorem RadixMap.wf_empty {α : Type*} (pref : Nat → Nat) (depth : Nat) :
    RadixMap.Wf pref depth (.empty : RadixMap α) := trivial

theorem RadixMap.find_empty {α : Type*} (q : Aiur.Library.Bytes.Address) :
    (RadixMap.empty : RadixMap α).find q = none := by
  simp [RadixMap.find, RadixMap.findGo]

theorem RadixMap.wf_mkBranch {α : Type*} {pref : Nat → Nat} {depth : Nat}
    {ek : Aiur.Library.Bytes.Address} {ev : α}
    (hd : depth < 4) (hpref : ∀ d < depth, addrNibble ek d = pref d) :
    RadixMap.Wf pref depth
      (.branch fun i : Fin 16 => if i.1 = addrNibble ek depth then .leaf ek ev else .empty) := by
  refine ⟨hd, fun i => ?_⟩
  by_cases hi : i.1 = addrNibble ek depth
  · simp only [hi, ↓reduceIte, RadixMap.Wf]
    refine ⟨by omega, fun d hdl => ?_⟩
    by_cases hdeq : d = depth
    · subst hdeq; simp only [↓reduceIte]
    · simp only [hdeq, ↓reduceIte]; exact hpref d (by omega)
  · simp [hi, RadixMap.Wf]

theorem RadixMap.findGo_mkBranch {α : Type*} {depth : Nat}
    {ek q : Aiur.Library.Bytes.Address} {ev : α} (hd : depth < 4) :
    RadixMap.findGo q depth
      (.branch fun i : Fin 16 => if i.1 = addrNibble ek depth then .leaf ek ev else .empty) =
      if ek = q then some ev else none := by
  rw [RadixMap.findGo]
  simp only [hd, ↓reduceDIte]
  by_cases hn : addrNibble q depth = addrNibble ek depth
  · simp [hn, RadixMap.findGo]
  · simp only [hn, ↓reduceIte, RadixMap.findGo]
    have hne : ek ≠ q := fun heq => hn (by rw [heq])
    simp [hne]

/-! ### Heap Representation Predicates & `HeapMono` Proofs -/

section HeapRepsQuad

variable {F : Type}

/-- Heap representation of a 4-element array pointer `&[T; 4]` holding `f : Fin 4 → α`. -/
def RepQuad4Ptr {α : Type*} (elemCoreTy : Aiur.Ty)
    (R : Heap F → α → SourceValue F → Prop) (h : Heap F)
    (f : Fin 4 → α) (ptr : SourceValue F) : Prop :=
  ∃ addr v0 v1 v2 v3,
    ptr = .ptr (quadCoreTy elemCoreTy) addr ∧
    h[addr]? = some (.tuple [v0, v1, v2, v3]) ∧
    v0.type = elemCoreTy ∧ v1.type = elemCoreTy ∧
    v2.type = elemCoreTy ∧ v3.type = elemCoreTy ∧
    R h (f 0) v0 ∧ R h (f 1) v1 ∧ R h (f 2) v2 ∧ R h (f 3) v3

theorem RepQuad4Ptr.mono {α : Type*} {elemCoreTy : Aiur.Ty}
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂) {f : Fin 4 → α} {ptr : SourceValue F}
    (hr : RepQuad4Ptr elemCoreTy R h₁ f ptr) :
    RepQuad4Ptr elemCoreTy R h₂ f ptr := by
  obtain ⟨addr, v0, v1, v2, v3, rfl, hcell, t0, t1, t2, t3, r0, r1, r2, r3⟩ := hr
  exact ⟨addr, v0, v1, v2, v3, rfl, ext.getElem?_eq hcell, t0, t1, t2, t3,
    hR ext r0, hR ext r1, hR ext r2, hR ext r3⟩

/-- Heap representation of a 16-child 4×4 branch array `[&[T; 4]; 4]` holding `c : Fin 16 → α`. -/
def RepBranch16 {α : Type*} (elemCoreTy : Aiur.Ty)
    (R : Heap F → α → SourceValue F → Prop) (h : Heap F)
    (c : Fin 16 → α) (v : SourceValue F) : Prop :=
  ∃ q0 q1 q2 q3,
    v = .tuple [q0, q1, q2, q3] ∧
    RepQuad4Ptr elemCoreTy R h (fun j => c ⟨j.1, by omega⟩) q0 ∧
    RepQuad4Ptr elemCoreTy R h (fun j => c ⟨4 + j.1, by omega⟩) q1 ∧
    RepQuad4Ptr elemCoreTy R h (fun j => c ⟨8 + j.1, by omega⟩) q2 ∧
    RepQuad4Ptr elemCoreTy R h (fun j => c ⟨12 + j.1, by omega⟩) q3

theorem RepBranch16.mono {α : Type*} {elemCoreTy : Aiur.Ty}
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂) {c : Fin 16 → α} {v : SourceValue F}
    (hr : RepBranch16 elemCoreTy R h₁ c v) :
    RepBranch16 elemCoreTy R h₂ c v := by
  obtain ⟨q0, q1, q2, q3, rfl, hq0, hq1, hq2, hq3⟩ := hr
  exact ⟨q0, q1, q2, q3, rfl, hq0.mono hR ext, hq1.mono hR ext, hq2.mono hR ext, hq3.mono hR ext⟩

end HeapRepsQuad

section HeapReps

variable {F : Type} [Field F]

/-- Canonical `Bytes::AddressRef` pointer representation on heap `h`. -/
abbrev AddrRefRel (h : Heap F) (a : Aiur.Library.Bytes.Address) (ptr : SourceValue F) : Prop :=
  Aiur.Library.Bytes.RepAddressRef addrCoreTy h a ptr

theorem addrRefRel_mono : HeapMono₂ (AddrRefRel (F := F)) :=
  Aiur.Library.Bytes.repAddressRef_heapMono₂ addrCoreTy

theorem digestV_type (a : Aiur.Library.Bytes.Address) :
    (digestV a : SourceValue F).type = addrCoreTy := by
  simp only [digestV, Value.type, addrCoreTy]
  congr 1
  have hlen : a.toList.length = 32 := by simp
  apply List.ext_getElem (by simp [hlen])
  intro i hi _
  simp only [List.getElem_map, bv, Value.type, List.getElem_replicate]

theorem addrRefRel_load {h : Heap F} {a : Aiur.Library.Bytes.Address} {ptr : SourceValue F}
    (hr : AddrRefRel h a ptr) : loadValue h ptr = .ok (digestV a) := by
  obtain ⟨addr, v, rfl, hcell, hv⟩ := hr
  have hvEq : v = digestV a := hv
  subst hvEq
  simp [loadValue, hcell, digestV_type]

theorem addrRefRel_alloc {h : Heap F} (a : Aiur.Library.Bytes.Address) :
    AddrRefRel (h ++ [digestV a]) a (.ptr addrCoreTy h.length) :=
  ⟨h.length, digestV a, rfl, by simp, rfl⟩

/-- Heap representation of `&ContainerPrim::Idx16Node<V>`. -/
def RepIdx16Tree {α : Type*} (enumName : String)
    (R : Heap F → α → SourceValue F → Prop) (h : Heap F) :
    Idx16Tree α → SourceValue F → Prop
  | .empty, p =>
      ∃ addr, p = .ptr (.enum enumName) addr ∧
        h[addr]? = some (.construct enumName "Empty" [])
  | .leaf k v, p =>
      ∃ addr vv, p = .ptr (.enum enumName) addr ∧
        h[addr]? = some (.construct enumName "Leaf" [.field (k : F), vv]) ∧
        k < 65536 ∧ R h v vv
  | .branch cs, p =>
      ∃ addr qs, p = .ptr (.enum enumName) addr ∧
        h[addr]? = some (.construct enumName "Branch" [qs]) ∧
        ∃ q0 q1 q2 q3, qs = .tuple [q0, q1, q2, q3] ∧
          (∃ a0 v0 v1 v2 v3, q0 = .ptr (quadCoreTy (.ptr (.enum enumName))) a0 ∧
            h[a0]? = some (.tuple [v0, v1, v2, v3]) ∧
            v0.type = .ptr (.enum enumName) ∧ v1.type = .ptr (.enum enumName) ∧
            v2.type = .ptr (.enum enumName) ∧ v3.type = .ptr (.enum enumName) ∧
            RepIdx16Tree enumName R h (cs ⟨0, by omega⟩) v0 ∧
            RepIdx16Tree enumName R h (cs ⟨1, by omega⟩) v1 ∧
            RepIdx16Tree enumName R h (cs ⟨2, by omega⟩) v2 ∧
            RepIdx16Tree enumName R h (cs ⟨3, by omega⟩) v3) ∧
          (∃ a1 v4 v5 v6 v7, q1 = .ptr (quadCoreTy (.ptr (.enum enumName))) a1 ∧
            h[a1]? = some (.tuple [v4, v5, v6, v7]) ∧
            v4.type = .ptr (.enum enumName) ∧ v5.type = .ptr (.enum enumName) ∧
            v6.type = .ptr (.enum enumName) ∧ v7.type = .ptr (.enum enumName) ∧
            RepIdx16Tree enumName R h (cs ⟨4, by omega⟩) v4 ∧
            RepIdx16Tree enumName R h (cs ⟨5, by omega⟩) v5 ∧
            RepIdx16Tree enumName R h (cs ⟨6, by omega⟩) v6 ∧
            RepIdx16Tree enumName R h (cs ⟨7, by omega⟩) v7) ∧
          (∃ a2 v8 v9 v10 v11, q2 = .ptr (quadCoreTy (.ptr (.enum enumName))) a2 ∧
            h[a2]? = some (.tuple [v8, v9, v10, v11]) ∧
            v8.type = .ptr (.enum enumName) ∧ v9.type = .ptr (.enum enumName) ∧
            v10.type = .ptr (.enum enumName) ∧ v11.type = .ptr (.enum enumName) ∧
            RepIdx16Tree enumName R h (cs ⟨8, by omega⟩) v8 ∧
            RepIdx16Tree enumName R h (cs ⟨9, by omega⟩) v9 ∧
            RepIdx16Tree enumName R h (cs ⟨10, by omega⟩) v10 ∧
            RepIdx16Tree enumName R h (cs ⟨11, by omega⟩) v11) ∧
          (∃ a3 v12 v13 v14 v15, q3 = .ptr (quadCoreTy (.ptr (.enum enumName))) a3 ∧
            h[a3]? = some (.tuple [v12, v13, v14, v15]) ∧
            v12.type = .ptr (.enum enumName) ∧ v13.type = .ptr (.enum enumName) ∧
            v14.type = .ptr (.enum enumName) ∧ v15.type = .ptr (.enum enumName) ∧
            RepIdx16Tree enumName R h (cs ⟨12, by omega⟩) v12 ∧
            RepIdx16Tree enumName R h (cs ⟨13, by omega⟩) v13 ∧
            RepIdx16Tree enumName R h (cs ⟨14, by omega⟩) v14 ∧
            RepIdx16Tree enumName R h (cs ⟨15, by omega⟩) v15)

theorem RepIdx16Tree.empty {α : Type*} {enumName : String}
    {R : Heap F → α → SourceValue F → Prop} {h : Heap F} {addr : Nat}
    (cell : h[addr]? = some (.construct enumName "Empty" [])) :
    RepIdx16Tree enumName R h .empty (.ptr (.enum enumName) addr) :=
  ⟨addr, rfl, cell⟩

theorem RepIdx16Tree.leaf {α : Type*} {enumName : String}
    {R : Heap F → α → SourceValue F → Prop} {h : Heap F} {addr k : Nat} {v : α}
    {vv : SourceValue F}
    (cell : h[addr]? = some (.construct enumName "Leaf" [.field (k : F), vv]))
    (hk : k < 65536) (hv : R h v vv) :
    RepIdx16Tree enumName R h (.leaf k v) (.ptr (.enum enumName) addr) :=
  ⟨addr, vv, rfl, cell, hk, hv⟩

theorem RepIdx16Tree.branch {α : Type*} {enumName : String}
    {R : Heap F → α → SourceValue F → Prop} {h : Heap F} {addr : Nat}
    {cs : Fin 16 → Idx16Tree α} {qs : SourceValue F}
    (cell : h[addr]? = some (.construct enumName "Branch" [qs]))
    (children : RepBranch16 (.ptr (.enum enumName)) (RepIdx16Tree enumName R) h cs qs) :
    RepIdx16Tree enumName R h (.branch cs) (.ptr (.enum enumName) addr) :=
  ⟨addr, qs, rfl, cell, children⟩

theorem RepIdx16Tree.type_eq {α : Type*} {enumName : String}
    {R : Heap F → α → SourceValue F → Prop} {h : Heap F} {t : Idx16Tree α} {p : SourceValue F}
    (hr : RepIdx16Tree enumName R h t p) : p.type = .ptr (.enum enumName) := by
  cases t with
  | empty => rcases hr with ⟨_, rfl, _⟩; simp only [Value.type]
  | leaf _ _ => rcases hr with ⟨_, _, rfl, _⟩; simp only [Value.type]
  | branch _ => rcases hr with ⟨_, _, rfl, _⟩; simp only [Value.type]

theorem RepIdx16Tree.mono {α : Type*} {enumName : String}
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂) :
    ∀ {t : Idx16Tree α} {p : SourceValue F},
      RepIdx16Tree enumName R h₁ t p → RepIdx16Tree enumName R h₂ t p := by
  intro t
  induction t with
  | empty =>
    rintro p ⟨addr, rfl, cell⟩
    exact ⟨addr, rfl, ext.getElem?_eq cell⟩
  | leaf k v =>
    rintro p ⟨addr, vv, rfl, cell, hk, hv⟩
    exact ⟨addr, vv, rfl, ext.getElem?_eq cell, hk, hR ext hv⟩
  | branch cs ih =>
    rintro p ⟨addr, qs, rfl, cell, q0, q1, q2, q3, hqs,
      ⟨a0, v0, v1, v2, v3, hq0, hc0, t0, t1, t2, t3, r0, r1, r2, r3⟩,
      ⟨a1, v4, v5, v6, v7, hq1, hc1, t4, t5, t6, t7, r4, r5, r6, r7⟩,
      ⟨a2, v8, v9, v10, v11, hq2, hc2, t8, t9, t10, t11, r8, r9, r10, r11⟩,
      ⟨a3, v12, v13, v14, v15, hq3, hc3, t12, t13, t14, t15, r12, r13, r14, r15⟩⟩
    exact ⟨addr, qs, rfl, ext.getElem?_eq cell, q0, q1, q2, q3, hqs,
      ⟨a0, v0, v1, v2, v3, hq0, ext.getElem?_eq hc0, t0, t1, t2, t3,
        ih _ r0, ih _ r1, ih _ r2, ih _ r3⟩,
      ⟨a1, v4, v5, v6, v7, hq1, ext.getElem?_eq hc1, t4, t5, t6, t7,
        ih _ r4, ih _ r5, ih _ r6, ih _ r7⟩,
      ⟨a2, v8, v9, v10, v11, hq2, ext.getElem?_eq hc2, t8, t9, t10, t11,
        ih _ r8, ih _ r9, ih _ r10, ih _ r11⟩,
      ⟨a3, v12, v13, v14, v15, hq3, ext.getElem?_eq hc3, t12, t13, t14, t15,
        ih _ r12, ih _ r13, ih _ r14, ih _ r15⟩⟩

theorem repIdx16Tree_heapMono₂ {α : Type*} (enumName : String)
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R) :
    HeapMono₂ (RepIdx16Tree enumName R) :=
  fun _ _ _ _ ext hr => hr.mono hR ext

/-- Heap representation of `&ContainerPrim::AddrBucket<V>`. -/
inductive RepAddrBucket {α : Type*} (enumName : String)
    (R : Heap F → α → SourceValue F → Prop) (h : Heap F) :
    List (Aiur.Library.Bytes.Address × α) → SourceValue F → Prop where
  | nil {addr : Nat}
      (cell : h[addr]? = some (.construct enumName "Nil" [])) :
      RepAddrBucket enumName R h [] (.ptr (.enum enumName) addr)
  | cons {addr : Nat} {k : Aiur.Library.Bytes.Address} {v : α}
      {rest : List (Aiur.Library.Bytes.Address × α)} {vk vv vrest : SourceValue F}
      (cell : h[addr]? = some (.construct enumName "Cons" [vk, vv, vrest]))
      (hk : AddrRefRel h k vk) (hv : R h v vv)
      (hrest : RepAddrBucket enumName R h rest vrest) :
      RepAddrBucket enumName R h ((k, v) :: rest) (.ptr (.enum enumName) addr)

theorem RepAddrBucket.mono {α : Type*} {enumName : String}
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂) :
    ∀ {es : List (Aiur.Library.Bytes.Address × α)} {p : SourceValue F},
      RepAddrBucket enumName R h₁ es p → RepAddrBucket enumName R h₂ es p
  | _, _, .nil cell => .nil (ext.getElem?_eq cell)
  | _, _, .cons cell hk hv hr =>
    .cons (ext.getElem?_eq cell) (addrRefRel_mono ext hk) (hR ext hv) (RepAddrBucket.mono hR ext hr)

/-- Heap representation of `&ContainerPrim::RadixNode<V>`. -/
def RepRadixMap {α : Type*} (nodeEnum bucketEnum : String)
    (R : Heap F → α → SourceValue F → Prop) (h : Heap F) :
    RadixMap α → SourceValue F → Prop
  | .empty, p =>
      ∃ addr, p = .ptr (.enum nodeEnum) addr ∧
        h[addr]? = some (.construct nodeEnum "Empty" [])
  | .leaf k v, p =>
      ∃ addr vk vv, p = .ptr (.enum nodeEnum) addr ∧
        h[addr]? = some (.construct nodeEnum "Leaf" [vk, vv]) ∧
        AddrRefRel h k vk ∧ R h v vv
  | .branch cs, p =>
      ∃ addr qs, p = .ptr (.enum nodeEnum) addr ∧
        h[addr]? = some (.construct nodeEnum "Branch" [qs]) ∧
        ∃ q0 q1 q2 q3, qs = .tuple [q0, q1, q2, q3] ∧
          (∃ a0 v0 v1 v2 v3, q0 = .ptr (quadCoreTy (.ptr (.enum nodeEnum))) a0 ∧
            h[a0]? = some (.tuple [v0, v1, v2, v3]) ∧
            v0.type = .ptr (.enum nodeEnum) ∧ v1.type = .ptr (.enum nodeEnum) ∧
            v2.type = .ptr (.enum nodeEnum) ∧ v3.type = .ptr (.enum nodeEnum) ∧
            RepRadixMap nodeEnum bucketEnum R h (cs ⟨0, by omega⟩) v0 ∧
            RepRadixMap nodeEnum bucketEnum R h (cs ⟨1, by omega⟩) v1 ∧
            RepRadixMap nodeEnum bucketEnum R h (cs ⟨2, by omega⟩) v2 ∧
            RepRadixMap nodeEnum bucketEnum R h (cs ⟨3, by omega⟩) v3) ∧
          (∃ a1 v4 v5 v6 v7, q1 = .ptr (quadCoreTy (.ptr (.enum nodeEnum))) a1 ∧
            h[a1]? = some (.tuple [v4, v5, v6, v7]) ∧
            v4.type = .ptr (.enum nodeEnum) ∧ v5.type = .ptr (.enum nodeEnum) ∧
            v6.type = .ptr (.enum nodeEnum) ∧ v7.type = .ptr (.enum nodeEnum) ∧
            RepRadixMap nodeEnum bucketEnum R h (cs ⟨4, by omega⟩) v4 ∧
            RepRadixMap nodeEnum bucketEnum R h (cs ⟨5, by omega⟩) v5 ∧
            RepRadixMap nodeEnum bucketEnum R h (cs ⟨6, by omega⟩) v6 ∧
            RepRadixMap nodeEnum bucketEnum R h (cs ⟨7, by omega⟩) v7) ∧
          (∃ a2 v8 v9 v10 v11, q2 = .ptr (quadCoreTy (.ptr (.enum nodeEnum))) a2 ∧
            h[a2]? = some (.tuple [v8, v9, v10, v11]) ∧
            v8.type = .ptr (.enum nodeEnum) ∧ v9.type = .ptr (.enum nodeEnum) ∧
            v10.type = .ptr (.enum nodeEnum) ∧ v11.type = .ptr (.enum nodeEnum) ∧
            RepRadixMap nodeEnum bucketEnum R h (cs ⟨8, by omega⟩) v8 ∧
            RepRadixMap nodeEnum bucketEnum R h (cs ⟨9, by omega⟩) v9 ∧
            RepRadixMap nodeEnum bucketEnum R h (cs ⟨10, by omega⟩) v10 ∧
            RepRadixMap nodeEnum bucketEnum R h (cs ⟨11, by omega⟩) v11) ∧
          (∃ a3 v12 v13 v14 v15, q3 = .ptr (quadCoreTy (.ptr (.enum nodeEnum))) a3 ∧
            h[a3]? = some (.tuple [v12, v13, v14, v15]) ∧
            v12.type = .ptr (.enum nodeEnum) ∧ v13.type = .ptr (.enum nodeEnum) ∧
            v14.type = .ptr (.enum nodeEnum) ∧ v15.type = .ptr (.enum nodeEnum) ∧
            RepRadixMap nodeEnum bucketEnum R h (cs ⟨12, by omega⟩) v12 ∧
            RepRadixMap nodeEnum bucketEnum R h (cs ⟨13, by omega⟩) v13 ∧
            RepRadixMap nodeEnum bucketEnum R h (cs ⟨14, by omega⟩) v14 ∧
            RepRadixMap nodeEnum bucketEnum R h (cs ⟨15, by omega⟩) v15)
  | .bucket es, p =>
      ∃ addr ves, p = .ptr (.enum nodeEnum) addr ∧
        h[addr]? = some (.construct nodeEnum "Bucket" [ves]) ∧
        RepAddrBucket bucketEnum R h es ves

theorem RepRadixMap.empty {α : Type*} {nodeEnum bucketEnum : String}
    {R : Heap F → α → SourceValue F → Prop} {h : Heap F} {addr : Nat}
    (cell : h[addr]? = some (.construct nodeEnum "Empty" [])) :
    RepRadixMap nodeEnum bucketEnum R h .empty (.ptr (.enum nodeEnum) addr) :=
  ⟨addr, rfl, cell⟩

theorem RepRadixMap.leaf {α : Type*} {nodeEnum bucketEnum : String}
    {R : Heap F → α → SourceValue F → Prop} {h : Heap F} {addr : Nat}
    {k : Aiur.Library.Bytes.Address} {v : α} {vk vv : SourceValue F}
    (cell : h[addr]? = some (.construct nodeEnum "Leaf" [vk, vv]))
    (hk : AddrRefRel h k vk) (hv : R h v vv) :
    RepRadixMap nodeEnum bucketEnum R h (.leaf k v) (.ptr (.enum nodeEnum) addr) :=
  ⟨addr, vk, vv, rfl, cell, hk, hv⟩

theorem RepRadixMap.branch {α : Type*} {nodeEnum bucketEnum : String}
    {R : Heap F → α → SourceValue F → Prop} {h : Heap F} {addr : Nat}
    {cs : Fin 16 → RadixMap α} {qs : SourceValue F}
    (cell : h[addr]? = some (.construct nodeEnum "Branch" [qs]))
    (children : RepBranch16 (.ptr (.enum nodeEnum)) (RepRadixMap nodeEnum bucketEnum R) h cs qs) :
    RepRadixMap nodeEnum bucketEnum R h (.branch cs) (.ptr (.enum nodeEnum) addr) :=
  ⟨addr, qs, rfl, cell, children⟩

theorem RepRadixMap.bucket {α : Type*} {nodeEnum bucketEnum : String}
    {R : Heap F → α → SourceValue F → Prop} {h : Heap F} {addr : Nat}
    {es : List (Aiur.Library.Bytes.Address × α)} {ves : SourceValue F}
    (cell : h[addr]? = some (.construct nodeEnum "Bucket" [ves]))
    (entries : RepAddrBucket bucketEnum R h es ves) :
    RepRadixMap nodeEnum bucketEnum R h (.bucket es) (.ptr (.enum nodeEnum) addr) :=
  ⟨addr, ves, rfl, cell, entries⟩

theorem RepRadixMap.type_eq {α : Type*} {nodeEnum bucketEnum : String}
    {R : Heap F → α → SourceValue F → Prop} {h : Heap F} {t : RadixMap α} {p : SourceValue F}
    (hr : RepRadixMap nodeEnum bucketEnum R h t p) : p.type = .ptr (.enum nodeEnum) := by
  cases t with
  | empty => rcases hr with ⟨_, rfl, _⟩; simp only [Value.type]
  | leaf _ _ => rcases hr with ⟨_, _, _, rfl, _⟩; simp only [Value.type]
  | branch _ => rcases hr with ⟨_, _, rfl, _⟩; simp only [Value.type]
  | bucket _ => rcases hr with ⟨_, _, rfl, _⟩; simp only [Value.type]

theorem RepRadixMap.mono {α : Type*} {nodeEnum bucketEnum : String}
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂) :
    ∀ {t : RadixMap α} {p : SourceValue F},
      RepRadixMap nodeEnum bucketEnum R h₁ t p → RepRadixMap nodeEnum bucketEnum R h₂ t p := by
  intro t
  induction t with
  | empty =>
    rintro p ⟨addr, rfl, cell⟩
    exact ⟨addr, rfl, ext.getElem?_eq cell⟩
  | leaf k v =>
    rintro p ⟨addr, vk, vv, rfl, cell, hk, hv⟩
    exact ⟨addr, vk, vv, rfl, ext.getElem?_eq cell, addrRefRel_mono ext hk, hR ext hv⟩
  | branch cs ih =>
    rintro p ⟨addr, qs, rfl, cell, q0, q1, q2, q3, hqs,
      ⟨a0, v0, v1, v2, v3, hq0, hc0, t0, t1, t2, t3, r0, r1, r2, r3⟩,
      ⟨a1, v4, v5, v6, v7, hq1, hc1, t4, t5, t6, t7, r4, r5, r6, r7⟩,
      ⟨a2, v8, v9, v10, v11, hq2, hc2, t8, t9, t10, t11, r8, r9, r10, r11⟩,
      ⟨a3, v12, v13, v14, v15, hq3, hc3, t12, t13, t14, t15, r12, r13, r14, r15⟩⟩
    exact ⟨addr, qs, rfl, ext.getElem?_eq cell, q0, q1, q2, q3, hqs,
      ⟨a0, v0, v1, v2, v3, hq0, ext.getElem?_eq hc0, t0, t1, t2, t3,
        ih _ r0, ih _ r1, ih _ r2, ih _ r3⟩,
      ⟨a1, v4, v5, v6, v7, hq1, ext.getElem?_eq hc1, t4, t5, t6, t7,
        ih _ r4, ih _ r5, ih _ r6, ih _ r7⟩,
      ⟨a2, v8, v9, v10, v11, hq2, ext.getElem?_eq hc2, t8, t9, t10, t11,
        ih _ r8, ih _ r9, ih _ r10, ih _ r11⟩,
      ⟨a3, v12, v13, v14, v15, hq3, ext.getElem?_eq hc3, t12, t13, t14, t15,
        ih _ r12, ih _ r13, ih _ r14, ih _ r15⟩⟩
  | bucket es =>
    rintro p ⟨addr, ves, rfl, cell, hes⟩
    exact ⟨addr, ves, rfl, ext.getElem?_eq cell, hes.mono hR ext⟩

theorem repRadixMap_heapMono₂ {α : Type*} (nodeEnum bucketEnum : String)
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R) :
    HeapMono₂ (RepRadixMap nodeEnum bucketEnum R) :=
  fun _ _ _ _ ext hr => hr.mono hR ext

end HeapReps

/-! ### Polymorphic-in-`types` `EvalExprN` / `EvalFnN` Inversion Helpers -/

section GenericEvalHelpers

variable {F : Type} [Field F] [DecidableEq F]

/-- `world` binds 1-parameter generic function `name` (`typeParams = [tp]`) to parameters
`paramNames` and body `body`, for every type instantiation `ty : Aiur.Generic.Ty`. -/
def WorldHasGenericFn (world : World F) (name tp : String) (paramNames : List String)
    (body : Aiur.Generic.Expr F) : Prop :=
  ∀ (ty : Aiur.Generic.Ty) args types locals expr,
    world.prepare (Instance.mk name [ty]).symbol args = .ok (types, locals, expr) →
    types = [(tp, ty)] ∧ args.length = paramNames.length ∧
    locals = paramNames.zip args ∧ expr = body

omit [Field F] in
theorem worldHasGenericFn_of_check (s : Generic.Source F) {name tp : String}
    {params : List String} {body : Aiur.Generic.Expr F}
    (h : (match s.program.findFunction? name with
          | some f => (f.typeParams == [tp]) && (f.params.map Prod.fst == params) && (f.body == body)
          | none => false) = true) :
    WorldHasGenericFn s.world name tp params body := by
  cases hf : s.program.findFunction? name with
  | none => rw [hf] at h; simp at h
  | some f =>
    rw [hf] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨htp, hps⟩, hbody⟩ := h
    intro ty args types locals expr hprep
    have hsym : Instance.ofSymbol (Instance.mk name [ty]).symbol = .ok ⟨name, [ty]⟩ :=
      Instance.ofSymbol_symbol_of_ne_nil ⟨name, [ty]⟩ (by simp)
    have hsf : s.program.sourceFunction? (Instance.mk name [ty]).symbol =
        some { types := [(tp, ty)],
               params := f.params.map fun (n, t) => (n, (t.subst [(tp, ty)]).toCore),
               body := f.body } := by
      unfold Program.sourceFunction?
      rw [hsym]
      simp [Except.toOption, hf, htp, arguments, pure, Except.pure, bind, Except.bind]
    simp only [Generic.Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprep
    split at hprep
    · next hcond =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      have hlen : args.length = params.length := by
        have h1 := congrArg List.length hcond.1
        simp only [List.length_map] at h1
        rw [← hps, List.length_map]
        exact h1.symm
      have hnames : (List.map (fun x => (x.1, (x.2.subst [(tp, ty)]).toCore)) f.params).map Prod.fst =
          params := by
        rw [List.map_map]; exact hps
      refine ⟨rfl, hlen, ?_, hbody⟩
      rw [hnames]
    · simp at hprep

theorem evalFnN_generic_plain_inv {world : World F} {d : Nat} {name tp : String}
    {paramNames : List String} {body : Aiur.Generic.Expr F} {ty : Aiur.Generic.Ty}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hfn : WorldHasGenericFn world name tp paramNames body)
    (hplain : isPlainExpr body = true)
    (ev : EvalFnN world d (Instance.mk name [ty]).symbol args h r h') :
    args.length = paramNames.length ∧
    EvalExprN world d [(tp, ty)] (paramNames.zip args) body h r h' := by
  cases ev with
  | intro prep b =>
    obtain ⟨rfl, hlen, rfl, rfl⟩ := hfn ty _ _ _ _ prep
    exact ⟨hlen, b⟩
  | returned prep b =>
    obtain ⟨rfl, _, rfl, rfl⟩ := hfn ty _ _ _ _ prep
    exact False.elim (no_evalExit_of_plain hplain b.toEvalExit)

private theorem evalExprN_gcall_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Aiur.Generic.Ty)}
    {args : List (Aiur.Generic.Expr F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.call name targs args) h r h') :
    ∃ d' vs hm, d' < d ∧
      EvalArgsN world d types locals args h vs hm ∧
      EvalFnN world d' (instanceName types name targs) vs hm r h' := by
  cases ev with
  | call hlt ha hcal => exact ⟨_, _, _, hlt, ha, hcal⟩

private theorem evalExprN_gcall1_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Aiur.Generic.Ty)}
    {e0 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.call name targs [e0]) h r h') :
    ∃ d' v0 hm, d' < d ∧
      EvalExprN world d types locals e0 h v0 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0] hm r h' := by
  obtain ⟨d', vs, hm, hlt, ha, hcal⟩ := evalExprN_gcall_inv ev
  cases ha with | cons h0 t0 => cases t0; exact ⟨d', _, hm, hlt, h0, hcal⟩

private theorem evalExprN_gcall2_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Aiur.Generic.Ty)}
    {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.call name targs [e0, e1]) h r h') :
    ∃ d' v0 v1 h1 hm, d' < d ∧
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0, v1] hm r h' := by
  obtain ⟨d', vs, hm, hlt, ha, hcal⟩ := evalExprN_gcall_inv ev
  cases ha with
  | cons h0 t0 =>
    cases t0 with
    | cons h1 t1 =>
      cases t1
      exact ⟨d', _, _, _, hm, hlt, h0, h1, hcal⟩

private theorem evalExprN_gcall3_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Aiur.Generic.Ty)}
    {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.call name targs [e0, e1, e2]) h r h') :
    ∃ d' v0 v1 v2 h1 h2 hm, d' < d ∧
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 h2 ∧
      EvalExprN world d types locals e2 h2 v2 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0, v1, v2] hm r h' := by
  obtain ⟨d', vs, hm, hlt, ha, hcal⟩ := evalExprN_gcall_inv ev
  cases ha with
  | cons h0 t0 =>
    cases t0 with
    | cons h1 t1 =>
      cases t1 with
      | cons h2 t2 =>
        cases t2
        exact ⟨d', _, _, _, _, _, hm, hlt, h0, h1, h2, hcal⟩

private theorem evalExprN_gcall4_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Aiur.Generic.Ty)}
    {e0 e1 e2 e3 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.call name targs [e0, e1, e2, e3]) h r h') :
    ∃ d' v0 v1 v2 v3 h1 h2 h3 hm, d' < d ∧
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 h2 ∧
      EvalExprN world d types locals e2 h2 v2 h3 ∧
      EvalExprN world d types locals e3 h3 v3 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0, v1, v2, v3] hm r h' := by
  obtain ⟨d', vs, hm, hlt, ha, hcal⟩ := evalExprN_gcall_inv ev
  cases ha with
  | cons h0 t0 =>
    cases t0 with
    | cons h1 t1 =>
      cases t1 with
      | cons h2 t2 =>
        cases t2 with
        | cons h3 t3 =>
          cases t3
          exact ⟨d', _, _, _, _, _, _, _, hm, hlt, h0, h1, h2, h3, hcal⟩

private theorem evalExprN_gcall5_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Aiur.Generic.Ty)}
    {e0 e1 e2 e3 e4 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.call name targs [e0, e1, e2, e3, e4]) h r h') :
    ∃ d' v0 v1 v2 v3 v4 h1 h2 h3 h4 hm, d' < d ∧
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 h2 ∧
      EvalExprN world d types locals e2 h2 v2 h3 ∧
      EvalExprN world d types locals e3 h3 v3 h4 ∧
      EvalExprN world d types locals e4 h4 v4 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0, v1, v2, v3, v4] hm r h' := by
  obtain ⟨d', vs, hm, hlt, ha, hcal⟩ := evalExprN_gcall_inv ev
  cases ha with
  | cons h0 t0 =>
    cases t0 with
    | cons h1 t1 =>
      cases t1 with
      | cons h2 t2 =>
        cases t2 with
        | cons h3 t3 =>
          cases t3 with
          | cons h4 t4 =>
            cases t4
            exact ⟨d', _, _, _, _, _, _, _, _, _, hm, hlt, h0, h1, h2, h3, h4, hcal⟩

private theorem evalExprN_gcall6_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Aiur.Generic.Ty)}
    {e0 e1 e2 e3 e4 e5 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.call name targs [e0, e1, e2, e3, e4, e5]) h r h') :
    ∃ d' v0 v1 v2 v3 v4 v5 h1 h2 h3 h4 h5 hm, d' < d ∧
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 h2 ∧
      EvalExprN world d types locals e2 h2 v2 h3 ∧
      EvalExprN world d types locals e3 h3 v3 h4 ∧
      EvalExprN world d types locals e4 h4 v4 h5 ∧
      EvalExprN world d types locals e5 h5 v5 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0, v1, v2, v3, v4, v5] hm r h' := by
  obtain ⟨d', vs, hm, hlt, ha, hcal⟩ := evalExprN_gcall_inv ev
  cases ha with
  | cons h0 t0 =>
    cases t0 with
    | cons h1 t1 =>
      cases t1 with
      | cons h2 t2 =>
        cases t2 with
        | cons h3 t3 =>
          cases t3 with
          | cons h4 t4 =>
            cases t4 with
            | cons h5 t5 =>
              cases t5
              exact ⟨d', _, _, _, _, _, _, _, _, _, _, _, hm, hlt, h0, h1, h2, h3, h4, h5, hcal⟩

private theorem evalExprN_gcall7_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {name : String} {targs : Option (List Aiur.Generic.Ty)}
    {e0 e1 e2 e3 e4 e5 e6 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.call name targs [e0, e1, e2, e3, e4, e5, e6]) h r h') :
    ∃ d' v0 v1 v2 v3 v4 v5 v6 h1 h2 h3 h4 h5 h6 hm, d' < d ∧
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 h2 ∧
      EvalExprN world d types locals e2 h2 v2 h3 ∧
      EvalExprN world d types locals e3 h3 v3 h4 ∧
      EvalExprN world d types locals e4 h4 v4 h5 ∧
      EvalExprN world d types locals e5 h5 v5 h6 ∧
      EvalExprN world d types locals e6 h6 v6 hm ∧
      EvalFnN world d' (instanceName types name targs) [v0, v1, v2, v3, v4, v5, v6] hm r h' := by
  obtain ⟨d', vs, hm, hlt, ha, hcal⟩ := evalExprN_gcall_inv ev
  cases ha with
  | cons h0 t0 =>
    cases t0 with
    | cons h1 t1 =>
      cases t1 with
      | cons h2 t2 =>
        cases t2 with
        | cons h3 t3 =>
          cases t3 with
          | cons h4 t4 =>
            cases t4 with
            | cons h5 t5 =>
              cases t5 with
              | cons h6 t6 =>
                cases t6
                exact ⟨d', _, _, _, _, _, _, _, _, _, _, _, _, _, hm, hlt, h0, h1, h2, h3, h4, h5, h6, hcal⟩

private theorem evalExprN_tuple4_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e0 e1 e2 e3 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.tuple [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3,
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 h2 ∧
      EvalExprN world d types locals e2 h2 v2 h3 ∧
      EvalExprN world d types locals e3 h3 v3 h' ∧
      r = .tuple [v0, v1, v2, v3] := by
  cases ev with
  | tuple hargs =>
    cases hargs with
    | cons h0 t0 =>
      cases t0 with
      | cons h1 t1 =>
        cases t1 with
        | cons h2 t2 =>
          cases t2 with
          | cons h3 t3 =>
            cases t3
            exact ⟨_, _, _, _, _, _, _, h0, h1, h2, h3, rfl⟩

private theorem evalExprN_let_tuple4_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x0 x1 x2 x3 : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.tuple [.bind x0, .bind x1, .bind x2, .bind x3]) e b) h r h') :
    ∃ v0 v1 v2 v3 hm,
      EvalExprN world d types locals e h (.tuple [v0, v1, v2, v3]) hm ∧
      EvalExprN world d types ((x0, v0) :: (x1, v1) :: (x2, v2) :: (x3, v3) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_match_lit_wild_types_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {scr e0 e1 : Aiur.Generic.Expr F} {k : F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.matchValue scr [(.literal k, e0), (.wildcard, e1)]) h r h') :
    ∃ v hm,
      EvalExprN world d types locals scr h v hm ∧
      ((v = .field k ∧ EvalExprN world d types locals e0 hm r h') ∨
       (v ≠ .field k ∧ EvalExprN world d types locals e1 hm r h')) := by
  cases ev with
  | matchValue evScr hsel evArm =>
    rename_i v hm bs armBody
    rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, hsel2⟩
    · cases v with
      | field x =>
        simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
          pure, Except.pure, Except.ok.injEq] at hm1
        split at hm1
        · next heq =>
          have hxk : x = k := heq.symm
          subst hxk
          injection hm1 with hbs; subst hbs
          exact ⟨.field x, hm, evScr, .inl ⟨rfl, evArm⟩⟩
        · simp at hm1
      | tuple _ | ptr _ _ | construct _ _ _ =>
        simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm1
    · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨_, hsel3⟩
      · simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm2
        subst hm2
        have hne : v ≠ .field k := by
          intro hvk
          subst hvk
          simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
            pure, Except.pure] at hno1
        exact ⟨v, hm, evScr, .inr ⟨hne, evArm⟩⟩
      · exact False.elim (selectArm_nil_inv hsel3)

private theorem evalExprN_construct0_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {nm ctor : String} {targs : Option (List Aiur.Generic.Ty)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.construct nm targs ctor []) h r h') :
    r = .construct (instanceName types nm targs) ctor [] ∧ h' = h := by
  cases ev with
  | construct ea => cases ea; exact ⟨rfl, rfl⟩

private theorem evalExprN_construct1_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {nm ctor : String} {targs : Option (List Aiur.Generic.Ty)}
    {e0 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.construct nm targs ctor [e0]) h r h') :
    ∃ v0, EvalExprN world d types locals e0 h v0 h' ∧
      r = .construct (instanceName types nm targs) ctor [v0] := by
  cases ev with
  | construct ea => cases ea with | cons h0 t0 => cases t0; exact ⟨_, h0, rfl⟩

private theorem evalExprN_construct2_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {nm ctor : String} {targs : Option (List Aiur.Generic.Ty)}
    {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.construct nm targs ctor [e0, e1]) h r h') :
    ∃ v0 v1 h1,
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 h' ∧
      r = .construct (instanceName types nm targs) ctor [v0, v1] := by
  cases ev with
  | construct ea =>
    cases ea with
    | cons h0 t0 =>
      cases t0 with
      | cons h1 t1 =>
        cases t1
        exact ⟨_, _, _, h0, h1, rfl⟩

private theorem evalExprN_construct3_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {nm ctor : String} {targs : Option (List Aiur.Generic.Ty)}
    {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.construct nm targs ctor [e0, e1, e2]) h r h') :
    ∃ v0 v1 v2 h1 h2,
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 h2 ∧
      EvalExprN world d types locals e2 h2 v2 h' ∧
      r = .construct (instanceName types nm targs) ctor [v0, v1, v2] := by
  cases ev with
  | construct ea =>
    cases ea with
    | cons h0 t0 =>
      cases t0 with
      | cons h1 t1 =>
        cases t1 with
        | cons h2 t2 =>
          cases t2
          exact ⟨_, _, _, _, _, h0, h1, h2, rfl⟩

private theorem evalExprN_hint_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {t : Aiur.Generic.Ty} {e : Aiur.Generic.Expr F}
    {ch : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.hint t e ch) h r h') :
    ∃ (k : SourceValue F) (w : Constant F), EvalExprN world d types locals e h k h' ∧
      world.typed (t.subst types).toCore w = true ∧ r = w.toValue := by
  cases ev with
  | hint hk ht => exact ⟨_, _, hk, ht, rfl⟩

omit [Field F] [DecidableEq F] in
private theorem projectValue_tuple_eq {vs : List (SourceValue F)} {i : Nat} {v r : SourceValue F}
    (hget : vs[i]? = some v) (hpr : projectValue (.tuple vs) i = .ok r) : r = v := by
  simp only [projectValue, hget, pure, Except.pure, Except.ok.injEq] at hpr
  exact hpr.symm

omit [Field F] [DecidableEq F] in
theorem loadValue_ptr_eq {h : Heap F} {t : Aiur.Ty} {addr : Nat} {v r : SourceValue F}
    (hcell : h[addr]? = some v) (hty : v.type = t)
    (hld : loadValue h (.ptr t addr) = .ok r) : r = v := by
  simp [loadValue, hcell, hty] at hld
  exact hld.symm

end GenericEvalHelpers

/-! ## Section 2: Standalone Formal Aiur Module `ContainerPrim` -/

section ContainerPrimBodies

private def mulE (a b : Expr) : Expr := .binary .mul a b

private def pV : Lower.Ty := .param "V"
private def pT : Lower.Ty := .param "T"
private def listTyV : Lower.Ty := .named "Lists::List" [pV]
private def optTyV : Lower.Ty := .named "Options::Option" [pV]
private def idx16NodeTy (qual : String → String) : Lower.Ty := .named (qual "Idx16Node") [pV]
private def idx16PtrTy (qual : String → String) : Lower.Ty := .ptr (idx16NodeTy qual)
private def idx16BranchTy (qual : String → String) : Lower.Ty :=
  .array (.ptr (.array (idx16PtrTy qual) 4)) 4
private def addrBucketTy (qual : String → String) : Lower.Ty := .named (qual "AddrBucket") [pV]
private def addrBucketPtrTy (qual : String → String) : Lower.Ty := .ptr (addrBucketTy qual)
private def radixNodeTy (qual : String → String) : Lower.Ty := .named (qual "RadixNode") [pV]
private def radixPtrTy (qual : String → String) : Lower.Ty := .ptr (radixNodeTy qual)
private def radixBranchTy (qual : String → String) : Lower.Ty :=
  .array (.ptr (.array (radixPtrTy qual) 4)) 4
private def quadPtrT : Lower.Ty := .ptr (.array pT 4)

/-- Nominal enum declarations of `ContainerPrim`: `Idx16Node<V>`, `AddrBucket<V>`, `RadixNode<V>`. -/
def containerPrimEnums : List Aiur.Generic.EnumDecl :=
  [ { name := "Idx16Node"
      typeParams := ["V"]
      constructors :=
        [ { name := "Empty", fields := [] }
        , { name := "Leaf", fields := [.field, pV] }
        , { name := "Branch", fields := [idx16BranchTy id] } ] }
  , { name := "AddrBucket"
      typeParams := ["V"]
      constructors :=
        [ { name := "Nil", fields := [] }
        , { name := "Cons", fields := [addrRefTy, pV, addrBucketPtrTy id] } ] }
  , { name := "RadixNode"
      typeParams := ["V"]
      constructors :=
        [ { name := "Empty", fields := [] }
        , { name := "Leaf", fields := [addrRefTy, pV] }
        , { name := "Branch", fields := [radixBranchTy id] }
        , { name := "Bucket", fields := [addrBucketPtrTy id] } ] } ]

/-! ### Shared 4×4 Radix & Byte/U16/Address Chip Bodies -/

/-- `ContainerPrim::pick4<T>(q: [T; 4], b0: Field, b1: Field) -> T`. -/
def cpPick4Body : Expr :=
  .letValue (.tuple [.bind "p0", .bind "p1"])
    (matchE (vE "b0")
      [ (.literal 0, .tuple [.index (vE "q") 0, .index (vE "q") 2])
      , (.wildcard, .tuple [.index (vE "q") 1, .index (vE "q") 3]) ]) <|
  matchE (vE "b1")
    [ (.literal 0, vE "p0")
    , (.wildcard, vE "p1") ]

/-- `ContainerPrim::set4<T>(q: [T; 4], b0: Field, b1: Field, v: T) -> [T; 4]`. -/
def cpSet4Body : Expr :=
  .letValue (.tuple [.bind "a0", .bind "a1", .bind "a2", .bind "a3"])
    (matchE (vE "b0")
      [ (.literal 0, .tuple [vE "v", .index (vE "q") 1, vE "v", .index (vE "q") 3])
      , (.wildcard, .tuple [.index (vE "q") 0, vE "v", .index (vE "q") 2, vE "v"]) ]) <|
  matchE (vE "b1")
    [ (.literal 0, .array [vE "a0", vE "a1", .index (vE "q") 2, .index (vE "q") 3])
    , (.wildcard, .array [.index (vE "q") 0, .index (vE "q") 1, vE "a2", vE "a3"]) ]

/-- `ContainerPrim::branch_pick<T>(qs: [&[T; 4]; 4], nib: [Field; 4]) -> T`. -/
def cpBranchPickBody (qual : String → String) : Expr :=
  letE "qp" (.call (qual "pick4") (some [quadPtrT])
    [vE "qs", .index (vE "nib") 2, .index (vE "nib") 3]) <|
  .call (qual "pick4") (some [pT])
    [.load (vE "qp"), .index (vE "nib") 0, .index (vE "nib") 1]

/-- `ContainerPrim::branch_set<T>(qs: [&[T; 4]; 4], nib: [Field; 4], v: T) -> [&[T; 4]; 4]`. -/
def cpBranchSetBody (qual : String → String) : Expr :=
  letE "qp" (.call (qual "pick4") (some [quadPtrT])
    [vE "qs", .index (vE "nib") 2, .index (vE "nib") 3]) <|
  letE "qn" (.store (.call (qual "set4") (some [pT])
    [.load (vE "qp"), .index (vE "nib") 0, .index (vE "nib") 1, vE "v"])) <|
  .call (qual "set4") (some [quadPtrT])
    [vE "qs", .index (vE "nib") 2, .index (vE "nib") 3, vE "qn"]

/-- `ContainerPrim::nibble_bits(b0: UInt8::U8, b1: UInt8::U8, depth: Field) -> [Field; 4]`. -/
def cpNibbleBitsBody : Expr :=
  .letValue (.tuple [.bind "byte", .bind "hi"])
    (matchE (vE "depth")
      [ (.literal 0, .tuple [vE "b0", litE 0])
      , (.literal 1, .tuple [vE "b0", litE 1])
      , (.literal 2, .tuple [vE "b1", litE 0])
      , (.wildcard, .tuple [vE "b1", litE 1]) ]) <|
  letE "bits" (callE "UInt8::bit_decomposition" [vE "byte"]) <|
  matchE (vE "hi")
    [ (.literal 0, .array [.index (vE "bits") 0, .index (vE "bits") 1,
                           .index (vE "bits") 2, .index (vE "bits") 3])
    , (.wildcard, .array [.index (vE "bits") 4, .index (vE "bits") 5,
                          .index (vE "bits") 6, .index (vE "bits") 7]) ]

/-- `ContainerPrim::split_u16(idx: Field) -> (UInt8::U8, UInt8::U8)`:
checks `idx < 65536` and returns `(idx % 256, idx / 256)` via existing `"bytes_le"` hint
and 1 `UInt8::from_fields` pair lookup. -/
def cpSplitU16Body : Expr :=
  letE "raw" (.hint (.array .field 8) (vE "idx") "bytes_le") <|
  .letValue (.tuple [.bind "lo", .bind "hi"])
    (callE "UInt8::from_fields" [.index (vE "raw") 0, .index (vE "raw") 1]) <|
  seqE (.builtin (.assertEq (assertion "split_u16: recomposition failed"))
    [addE (callE "UInt8::to_field" [vE "lo"])
       (mulE (litE 256) (callE "UInt8::to_field" [vE "hi"])), vE "idx"]) <|
  .tuple [vE "lo", vE "hi"]

/-- `ContainerPrim::addr_head2(key: Bytes::AddressRef) -> (UInt8::U8, UInt8::U8)`. -/
def cpAddrHead2Body : Expr :=
  letE "arr" (.load (vE "key")) <|
  .tuple [.index (vE "arr") 0, .index (vE "arr") 1]

/-- `ContainerPrim::word32_to_bytes4(w: Field) -> [UInt8::U8; 4]`:
checks `w < 2^32` and returns its 4 little-endian checked `UInt8::U8` bytes using
existing `"bytes_le"` hint and 2 `UInt8::from_fields` lookups (zero `UInt32` dependency). -/
def cpWord32ToBytes4Body : Expr :=
  letE "raw" (.hint (.array .field 8) (vE "w") "bytes_le") <|
  .letValue (.tuple [.bind "b0", .bind "b1"])
    (callE "UInt8::from_fields" [.index (vE "raw") 0, .index (vE "raw") 1]) <|
  .letValue (.tuple [.bind "b2", .bind "b3"])
    (callE "UInt8::from_fields" [.index (vE "raw") 2, .index (vE "raw") 3]) <|
  letE "rec"
    (addE
      (addE
        (addE (callE "UInt8::to_field" [vE "b0"])
          (mulE (litE 256) (callE "UInt8::to_field" [vE "b1"])))
        (mulE (litE 65536) (callE "UInt8::to_field" [vE "b2"])))
      (mulE (litE 16777216) (callE "UInt8::to_field" [vE "b3"]))) <|
  seqE (.builtin (.assertEq (assertion "word32_to_bytes4: recomposition failed"))
    [vE "rec", vE "w"]) <|
  .array [vE "b0", vE "b1", vE "b2", vE "b3"]

/-- `ContainerPrim::addr_of_words8(w0..w7: Field) -> Bytes::AddressRef`:
packs 8 little-endian 32-bit `Field` words (`DigestWords`) into a canonical `Bytes::AddressRef`. -/
def cpAddrOfWords8Body (qual : String → String) : Expr :=
  letE "a0" (callE (qual "word32_to_bytes4") [vE "w0"]) <|
  letE "a1" (callE (qual "word32_to_bytes4") [vE "w1"]) <|
  letE "a2" (callE (qual "word32_to_bytes4") [vE "w2"]) <|
  letE "a3" (callE (qual "word32_to_bytes4") [vE "w3"]) <|
  letE "a4" (callE (qual "word32_to_bytes4") [vE "w4"]) <|
  letE "a5" (callE (qual "word32_to_bytes4") [vE "w5"]) <|
  letE "a6" (callE (qual "word32_to_bytes4") [vE "w6"]) <|
  letE "a7" (callE (qual "word32_to_bytes4") [vE "w7"]) <|
  .store (.array
    [ .index (vE "a0") 0, .index (vE "a0") 1, .index (vE "a0") 2, .index (vE "a0") 3
    , .index (vE "a1") 0, .index (vE "a1") 1, .index (vE "a1") 2, .index (vE "a1") 3
    , .index (vE "a2") 0, .index (vE "a2") 1, .index (vE "a2") 2, .index (vE "a2") 3
    , .index (vE "a3") 0, .index (vE "a3") 1, .index (vE "a3") 2, .index (vE "a3") 3
    , .index (vE "a4") 0, .index (vE "a4") 1, .index (vE "a4") 2, .index (vE "a4") 3
    , .index (vE "a5") 0, .index (vE "a5") 1, .index (vE "a5") 2, .index (vE "a5") 3
    , .index (vE "a6") 0, .index (vE "a6") 1, .index (vE "a6") 2, .index (vE "a6") 3
    , .index (vE "a7") 0, .index (vE "a7") 1, .index (vE "a7") 2, .index (vE "a7") 3 ])

/-! ### Memoized `IdxTable` Chip Bodies (`Lists::List<V>`) -/

/-- `ContainerPrim::idx_nil<V>() -> Lists::List<V>`. -/
def cpIdxNilBody : Expr :=
  .store (.construct "Lists::Node" (some [pV]) "Nil" [])

/-- `ContainerPrim::idx_cons<V>(hd: V, tl: Lists::List<V>) -> Lists::List<V>`. -/
def cpIdxConsBody : Expr :=
  .store (.construct "Lists::Node" (some [pV]) "Cons" [vE "hd", vE "tl"])

/-- `ContainerPrim::idx_drop<V>(list: Lists::List<V>, n: Field) -> Lists::List<V>`:
total memoized drop keeping `list` fixed across recursion (`O(N)` rows across `Q` queries). -/
def cpIdxDropBody (qual : String → String) : Expr :=
  matchE (vE "n")
    [ (.literal 0, vE "list")
    , (.wildcard,
       matchE (.load (.call (qual "idx_drop") (some [pV]) [vE "list", subE (vE "n") (litE 1)]))
         [ (.construct (.named "Lists::Node" [pV]) "Nil" [],
            .store (.construct "Lists::Node" (some [pV]) "Nil" []))
         , (.construct (.named "Lists::Node" [pV]) "Cons" [.wildcard, .bind "rest"],
            vE "rest") ]) ]

/-- `ContainerPrim::idx_lookup<V>(list: Lists::List<V>, idx: Field) -> Options::Option<V>`. -/
def cpIdxLookupBody (qual : String → String) : Expr :=
  matchE (.load (.call (qual "idx_drop") (some [pV]) [vE "list", vE "idx"]))
    [ (.construct (.named "Lists::Node" [pV]) "Nil" [],
       .construct "Options::Option" (some [pV]) "None" [])
    , (.construct (.named "Lists::Node" [pV]) "Cons" [.bind "v", .wildcard],
       .construct "Options::Option" (some [pV]) "Some" [vE "v"]) ]

/-- `ContainerPrim::idx_lookup_or_default<V>(list: Lists::List<V>, idx: Field, default: V) -> V`. -/
def cpIdxLookupOrDefaultBody (qual : String → String) : Expr :=
  matchE (.load (.call (qual "idx_drop") (some [pV]) [vE "list", vE "idx"]))
    [ (.construct (.named "Lists::Node" [pV]) "Nil" [], vE "default")
    , (.construct (.named "Lists::Node" [pV]) "Cons" [.bind "v", .wildcard], vE "v") ]

/-! ### 16-Way Static Radix `Idx16Table` Chip Bodies (`&Idx16Node<V>`) -/

/-- `ContainerPrim::idx16_empty<V>() -> &Idx16Node<V>`. -/
def cpIdx16EmptyBody (qual : String → String) : Expr :=
  .store (.construct (qual "Idx16Node") (some [pV]) "Empty" [])

/-- `ContainerPrim::idx16_get_go<V>(node, idx, b0, b1, depth) -> Options::Option<V>`. -/
def cpIdx16GetGoBody (qual : String → String) : Expr :=
  matchE (.load (vE "node"))
    [ (.construct (idx16NodeTy qual) "Empty" [],
       .construct "Options::Option" (some [pV]) "None" [])
    , (.construct (idx16NodeTy qual) "Leaf" [.bind "ek", .bind "ev"],
       matchE (subE (vE "ek") (vE "idx"))
         [ (.literal 0, .construct "Options::Option" (some [pV]) "Some" [vE "ev"])
         , (.wildcard, .construct "Options::Option" (some [pV]) "None" []) ])
    , (.construct (idx16NodeTy qual) "Branch" [.bind "qs"],
       letE "nib" (callE (qual "nibble_bits") [vE "b0", vE "b1", vE "depth"]) <|
       letE "child" (.call (qual "branch_pick") (some [idx16PtrTy qual]) [vE "qs", vE "nib"]) <|
       .call (qual "idx16_get_go") (some [pV])
         [vE "child", vE "idx", vE "b0", vE "b1", addE (vE "depth") (litE 1)]) ]

/-- `ContainerPrim::idx16_get<V>(node: &Idx16Node<V>, idx: Field) -> Options::Option<V>`. -/
def cpIdx16GetBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "b0", .bind "b1"]) (callE (qual "split_u16") [vE "idx"]) <|
  .call (qual "idx16_get_go") (some [pV]) [vE "node", vE "idx", vE "b0", vE "b1", litE 0]

/-- `ContainerPrim::idx16_mk_branch<V>(ek, ev, eb0, eb1, depth) -> [&[&Idx16Node<V>; 4]; 4]`. -/
def cpIdx16MkBranchBody (qual : String → String) : Expr :=
  letE "e" (.store (.construct (qual "Idx16Node") (some [pV]) "Empty" [])) <|
  letE "eq" (.store (.array [vE "e", vE "e", vE "e", vE "e"])) <|
  letE "nib" (callE (qual "nibble_bits") [vE "eb0", vE "eb1", vE "depth"]) <|
  .call (qual "branch_set") (some [idx16PtrTy qual])
    [.array [vE "eq", vE "eq", vE "eq", vE "eq"], vE "nib",
     .store (.construct (qual "Idx16Node") (some [pV]) "Leaf" [vE "ek", vE "ev"])]

/-- `ContainerPrim::idx16_split_leaf<V>(ek, ev, idx, val, b0, b1, depth) -> &Idx16Node<V>`. -/
def cpIdx16SplitLeafBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "eb0", .bind "eb1"]) (callE (qual "split_u16") [vE "ek"]) <|
  letE "qs" (.call (qual "idx16_mk_branch") (some [pV])
    [vE "ek", vE "ev", vE "eb0", vE "eb1", vE "depth"]) <|
  .call (qual "idx16_set_go") (some [pV])
    [.store (.construct (qual "Idx16Node") (some [pV]) "Branch" [vE "qs"]),
     vE "idx", vE "val", vE "b0", vE "b1", vE "depth"]

/-- `ContainerPrim::idx16_set_go<V>(node, idx, val, b0, b1, depth) -> &Idx16Node<V>`. -/
def cpIdx16SetGoBody (qual : String → String) : Expr :=
  matchE (.load (vE "node"))
    [ (.construct (idx16NodeTy qual) "Empty" [],
       .store (.construct (qual "Idx16Node") (some [pV]) "Leaf" [vE "idx", vE "val"]))
    , (.construct (idx16NodeTy qual) "Leaf" [.bind "ek", .bind "ev"],
       matchE (subE (vE "ek") (vE "idx"))
         [ (.literal 0,
            .store (.construct (qual "Idx16Node") (some [pV]) "Leaf" [vE "idx", vE "val"]))
         , (.wildcard,
            .call (qual "idx16_split_leaf") (some [pV])
              [vE "ek", vE "ev", vE "idx", vE "val", vE "b0", vE "b1", vE "depth"]) ])
    , (.construct (idx16NodeTy qual) "Branch" [.bind "qs"],
       letE "nib" (callE (qual "nibble_bits") [vE "b0", vE "b1", vE "depth"]) <|
       letE "old_c" (.call (qual "branch_pick") (some [idx16PtrTy qual]) [vE "qs", vE "nib"]) <|
       letE "new_c" (.call (qual "idx16_set_go") (some [pV])
         [vE "old_c", vE "idx", vE "val", vE "b0", vE "b1", addE (vE "depth") (litE 1)]) <|
       .store (.construct (qual "Idx16Node") (some [pV]) "Branch"
         [.call (qual "branch_set") (some [idx16PtrTy qual]) [vE "qs", vE "nib", vE "new_c"]])) ]

/-- `ContainerPrim::idx16_set<V>(node: &Idx16Node<V>, idx: Field, val: V) -> &Idx16Node<V>`. -/
def cpIdx16SetBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "b0", .bind "b1"]) (callE (qual "split_u16") [vE "idx"]) <|
  .call (qual "idx16_set_go") (some [pV]) [vE "node", vE "idx", vE "val", vE "b0", vE "b1", litE 0]

/-! ### 16-Way `FlatRadixMap` Chip Bodies (`&RadixNode<V>`, `&AddrBucket<V>`) -/

/-- `ContainerPrim::bucket_find<V>(es: &AddrBucket<V>, key: Bytes::AddressRef) -> Options::Option<V>`. -/
def cpBucketFindBody (qual : String → String) : Expr :=
  matchE (.load (vE "es"))
    [ (.construct (addrBucketTy qual) "Nil" [],
       .construct "Options::Option" (some [pV]) "None" [])
    , (.construct (addrBucketTy qual) "Cons" [.bind "ek", .bind "ev", .bind "rest"],
       matchE (callE "Bytes::address_eq" [vE "ek", vE "key"])
         [ (.literal 1, .construct "Options::Option" (some [pV]) "Some" [vE "ev"])
         , (.wildcard, .call (qual "bucket_find") (some [pV]) [vE "rest", vE "key"]) ]) ]

/-- `ContainerPrim::bucket_insert<V>(es: &AddrBucket<V>, key: Bytes::AddressRef, val: V) -> &AddrBucket<V>`. -/
def cpBucketInsertBody (qual : String → String) : Expr :=
  matchE (.load (vE "es"))
    [ (.construct (addrBucketTy qual) "Nil" [],
       .store (.construct (qual "AddrBucket") (some [pV]) "Cons"
         [vE "key", vE "val", .store (.construct (qual "AddrBucket") (some [pV]) "Nil" [])]))
    , (.construct (addrBucketTy qual) "Cons" [.bind "ek", .bind "ev", .bind "rest"],
       matchE (callE "Bytes::address_eq" [vE "ek", vE "key"])
         [ (.literal 1,
            .store (.construct (qual "AddrBucket") (some [pV]) "Cons" [vE "key", vE "val", vE "rest"]))
         , (.wildcard,
            .store (.construct (qual "AddrBucket") (some [pV]) "Cons"
              [vE "ek", vE "ev", .call (qual "bucket_insert") (some [pV]) [vE "rest", vE "key", vE "val"]])) ]) ]

/-- `ContainerPrim::addr_empty<V>() -> &RadixNode<V>`. -/
def cpAddrEmptyBody (qual : String → String) : Expr :=
  .store (.construct (qual "RadixNode") (some [pV]) "Empty" [])

/-- `ContainerPrim::addr_find_go<V>(node, key, b0, b1, depth) -> Options::Option<V>`. -/
def cpAddrFindGoBody (qual : String → String) : Expr :=
  matchE (.load (vE "node"))
    [ (.construct (radixNodeTy qual) "Empty" [],
       .construct "Options::Option" (some [pV]) "None" [])
    , (.construct (radixNodeTy qual) "Leaf" [.bind "ek", .bind "ev"],
       matchE (callE "Bytes::address_eq" [vE "ek", vE "key"])
         [ (.literal 1, .construct "Options::Option" (some [pV]) "Some" [vE "ev"])
         , (.wildcard, .construct "Options::Option" (some [pV]) "None" []) ])
    , (.construct (radixNodeTy qual) "Branch" [.bind "qs"],
       letE "nib" (callE (qual "nibble_bits") [vE "b0", vE "b1", vE "depth"]) <|
       letE "child" (.call (qual "branch_pick") (some [radixPtrTy qual]) [vE "qs", vE "nib"]) <|
       .call (qual "addr_find_go") (some [pV])
         [vE "child", vE "key", vE "b0", vE "b1", addE (vE "depth") (litE 1)])
    , (.construct (radixNodeTy qual) "Bucket" [.bind "es"],
       .call (qual "bucket_find") (some [pV]) [vE "es", vE "key"]) ]

/-- `ContainerPrim::addr_find<V>(node: &RadixNode<V>, key: Bytes::AddressRef) -> Options::Option<V>`. -/
def cpAddrFindBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "b0", .bind "b1"]) (callE (qual "addr_head2") [vE "key"]) <|
  .call (qual "addr_find_go") (some [pV]) [vE "node", vE "key", vE "b0", vE "b1", litE 0]

/-- `ContainerPrim::addr_find_or_default<V>(node, key, default) -> V`. -/
def cpAddrFindOrDefaultBody (qual : String → String) : Expr :=
  matchE (.call (qual "addr_find") (some [pV]) [vE "node", vE "key"])
    [ (.construct (.named "Options::Option" [pV]) "None" [], vE "default")
    , (.construct (.named "Options::Option" [pV]) "Some" [.bind "v"], vE "v") ]

/-- `ContainerPrim::addr_mk_branch<V>(ek, ev, depth) -> [&[&RadixNode<V>; 4]; 4]`. -/
def cpAddrMkBranchBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "eb0", .bind "eb1"]) (callE (qual "addr_head2") [vE "ek"]) <|
  letE "e" (.store (.construct (qual "RadixNode") (some [pV]) "Empty" [])) <|
  letE "eq" (.store (.array [vE "e", vE "e", vE "e", vE "e"])) <|
  letE "nib" (callE (qual "nibble_bits") [vE "eb0", vE "eb1", vE "depth"]) <|
  .call (qual "branch_set") (some [radixPtrTy qual])
    [.array [vE "eq", vE "eq", vE "eq", vE "eq"], vE "nib",
     .store (.construct (qual "RadixNode") (some [pV]) "Leaf" [vE "ek", vE "ev"])]

/-- `ContainerPrim::addr_split_leaf<V>(ek, ev, key, val, b0, b1, depth) -> &RadixNode<V>`. -/
def cpAddrSplitLeafBody (qual : String → String) : Expr :=
  matchE (vE "depth")
    [ (.literal 4,
       .store (.construct (qual "RadixNode") (some [pV]) "Bucket"
         [.store (.construct (qual "AddrBucket") (some [pV]) "Cons"
            [vE "key", vE "val",
             .store (.construct (qual "AddrBucket") (some [pV]) "Cons"
               [vE "ek", vE "ev",
                .store (.construct (qual "AddrBucket") (some [pV]) "Nil" [])])])]))
    , (.wildcard,
       letE "qs" (.call (qual "addr_mk_branch") (some [pV]) [vE "ek", vE "ev", vE "depth"]) <|
       .call (qual "addr_insert_go") (some [pV])
         [.store (.construct (qual "RadixNode") (some [pV]) "Branch" [vE "qs"]),
          vE "key", vE "val", vE "b0", vE "b1", vE "depth"]) ]

/-- `ContainerPrim::addr_insert_go<V>(node, key, val, b0, b1, depth) -> &RadixNode<V>`. -/
def cpAddrInsertGoBody (qual : String → String) : Expr :=
  matchE (.load (vE "node"))
    [ (.construct (radixNodeTy qual) "Empty" [],
       .store (.construct (qual "RadixNode") (some [pV]) "Leaf" [vE "key", vE "val"]))
    , (.construct (radixNodeTy qual) "Leaf" [.bind "ek", .bind "ev"],
       matchE (callE "Bytes::address_eq" [vE "ek", vE "key"])
         [ (.literal 1,
            .store (.construct (qual "RadixNode") (some [pV]) "Leaf" [vE "key", vE "val"]))
         , (.wildcard,
            .call (qual "addr_split_leaf") (some [pV])
              [vE "ek", vE "ev", vE "key", vE "val", vE "b0", vE "b1", vE "depth"]) ])
    , (.construct (radixNodeTy qual) "Branch" [.bind "qs"],
       letE "nib" (callE (qual "nibble_bits") [vE "b0", vE "b1", vE "depth"]) <|
       letE "old_c" (.call (qual "branch_pick") (some [radixPtrTy qual]) [vE "qs", vE "nib"]) <|
       letE "new_c" (.call (qual "addr_insert_go") (some [pV])
         [vE "old_c", vE "key", vE "val", vE "b0", vE "b1", addE (vE "depth") (litE 1)]) <|
       .store (.construct (qual "RadixNode") (some [pV]) "Branch"
         [.call (qual "branch_set") (some [radixPtrTy qual]) [vE "qs", vE "nib", vE "new_c"]]))
    , (.construct (radixNodeTy qual) "Bucket" [.bind "es"],
       .store (.construct (qual "RadixNode") (some [pV]) "Bucket"
         [.call (qual "bucket_insert") (some [pV]) [vE "es", vE "key", vE "val"]])) ]

/-- `ContainerPrim::addr_insert<V>(node: &RadixNode<V>, key: Bytes::AddressRef, val: V) -> &RadixNode<V>`. -/
def cpAddrInsertBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "b0", .bind "b1"]) (callE (qual "addr_head2") [vE "key"]) <|
  .call (qual "addr_insert_go") (some [pV]) [vE "node", vE "key", vE "val", vE "b0", vE "b1", litE 0]

/-! ### Complete `ContainerPrim` Function List & `Aiur.Modules.Program Nat` -/

/-- All 31 functions of the standalone `ContainerPrim` Formal Aiur module. The four 4×4 radix
selectors (`pick4`, `set4`, `branch_pick`, `branch_set`) are mandatory-inline: they are tiny
non-recursive bodies, and inlining them into the radix walks (`idx16_get_go`, `idx16_set_go`,
`idx16_mk_branch`, `addr_find_go`, `addr_insert_go`, `addr_mk_branch`) removes their separate
chip rows. `isInline` only affects circuit compilation, so every `EvalFn` contract below is
unchanged. -/
def containerPrimFunctions : List Fn :=
  [ -- Shared 4×4 radix & byte/u16/address helpers (9)
    { name := "pick4", typeParams := ["T"]
      params := [("q", .array pT 4), ("b0", .field), ("b1", .field)]
      result := pT, isInline := true, body := cpPick4Body }
  , { name := "set4", typeParams := ["T"]
      params := [("q", .array pT 4), ("b0", .field), ("b1", .field), ("v", pT)]
      result := .array pT 4, isInline := true, body := cpSet4Body }
  , { name := "branch_pick", typeParams := ["T"]
      params := [("qs", .array quadPtrT 4), ("nib", .array .field 4)]
      result := pT, isInline := true, body := cpBranchPickBody id }
  , { name := "branch_set", typeParams := ["T"]
      params := [("qs", .array quadPtrT 4), ("nib", .array .field 4), ("v", pT)]
      result := .array quadPtrT 4, isInline := true, body := cpBranchSetBody id }
  , { name := "nibble_bits", typeParams := []
      params := [("b0", u8Ty), ("b1", u8Ty), ("depth", .field)]
      result := .array .field 4, isInline := false, body := cpNibbleBitsBody }
  , { name := "split_u16", typeParams := []
      params := [("idx", .field)]
      result := .tuple [u8Ty, u8Ty], isInline := false, body := cpSplitU16Body }
  , { name := "addr_head2", typeParams := []
      params := [("key", addrRefTy)]
      result := .tuple [u8Ty, u8Ty], isInline := false, body := cpAddrHead2Body }
  , { name := "word32_to_bytes4", typeParams := []
      params := [("w", .field)]
      result := .array u8Ty 4, isInline := false, body := cpWord32ToBytes4Body }
  , { name := "addr_of_words8", typeParams := []
      params := [("w0", .field), ("w1", .field), ("w2", .field), ("w3", .field),
                 ("w4", .field), ("w5", .field), ("w6", .field), ("w7", .field)]
      result := addrRefTy, isInline := false, body := cpAddrOfWords8Body id }
  -- Memoized IdxTable (5)
  , { name := "idx_nil", typeParams := ["V"]
      params := [], result := listTyV, isInline := true, body := cpIdxNilBody }
  , { name := "idx_cons", typeParams := ["V"]
      params := [("hd", pV), ("tl", listTyV)], result := listTyV, isInline := true,
      body := cpIdxConsBody }
  , { name := "idx_drop", typeParams := ["V"]
      params := [("list", listTyV), ("n", .field)], result := listTyV, isInline := false,
      body := cpIdxDropBody id }
  , { name := "idx_lookup", typeParams := ["V"]
      params := [("list", listTyV), ("idx", .field)], result := optTyV, isInline := false,
      body := cpIdxLookupBody id }
  , { name := "idx_lookup_or_default", typeParams := ["V"]
      params := [("list", listTyV), ("idx", .field), ("default", pV)], result := pV,
      isInline := false, body := cpIdxLookupOrDefaultBody id }
  -- 16-way static radix Idx16Table (7)
  , { name := "idx16_empty", typeParams := ["V"]
      params := [], result := idx16PtrTy id, isInline := true, body := cpIdx16EmptyBody id }
  , { name := "idx16_get_go", typeParams := ["V"]
      params := [("node", idx16PtrTy id), ("idx", .field), ("b0", u8Ty), ("b1", u8Ty), ("depth", .field)]
      result := optTyV, isInline := false, body := cpIdx16GetGoBody id }
  , { name := "idx16_get", typeParams := ["V"]
      params := [("node", idx16PtrTy id), ("idx", .field)]
      result := optTyV, isInline := false, body := cpIdx16GetBody id }
  , { name := "idx16_mk_branch", typeParams := ["V"]
      params := [("ek", .field), ("ev", pV), ("eb0", u8Ty), ("eb1", u8Ty), ("depth", .field)]
      result := idx16BranchTy id, isInline := false, body := cpIdx16MkBranchBody id }
  , { name := "idx16_split_leaf", typeParams := ["V"]
      params := [("ek", .field), ("ev", pV), ("idx", .field), ("val", pV),
                 ("b0", u8Ty), ("b1", u8Ty), ("depth", .field)]
      result := idx16PtrTy id, isInline := false, body := cpIdx16SplitLeafBody id }
  , { name := "idx16_set_go", typeParams := ["V"]
      params := [("node", idx16PtrTy id), ("idx", .field), ("val", pV),
                 ("b0", u8Ty), ("b1", u8Ty), ("depth", .field)]
      result := idx16PtrTy id, isInline := false, body := cpIdx16SetGoBody id }
  , { name := "idx16_set", typeParams := ["V"]
      params := [("node", idx16PtrTy id), ("idx", .field), ("val", pV)]
      result := idx16PtrTy id, isInline := false, body := cpIdx16SetBody id }
  -- 16-way FlatRadixMap (10)
  , { name := "bucket_find", typeParams := ["V"]
      params := [("es", addrBucketPtrTy id), ("key", addrRefTy)]
      result := optTyV, isInline := false, body := cpBucketFindBody id }
  , { name := "bucket_insert", typeParams := ["V"]
      params := [("es", addrBucketPtrTy id), ("key", addrRefTy), ("val", pV)]
      result := addrBucketPtrTy id, isInline := false, body := cpBucketInsertBody id }
  , { name := "addr_empty", typeParams := ["V"]
      params := [], result := radixPtrTy id, isInline := true, body := cpAddrEmptyBody id }
  , { name := "addr_find_go", typeParams := ["V"]
      params := [("node", radixPtrTy id), ("key", addrRefTy), ("b0", u8Ty), ("b1", u8Ty), ("depth", .field)]
      result := optTyV, isInline := false, body := cpAddrFindGoBody id }
  , { name := "addr_find", typeParams := ["V"]
      params := [("node", radixPtrTy id), ("key", addrRefTy)]
      result := optTyV, isInline := false, body := cpAddrFindBody id }
  , { name := "addr_find_or_default", typeParams := ["V"]
      params := [("node", radixPtrTy id), ("key", addrRefTy), ("default", pV)]
      result := pV, isInline := false, body := cpAddrFindOrDefaultBody id }
  , { name := "addr_mk_branch", typeParams := ["V"]
      params := [("ek", addrRefTy), ("ev", pV), ("depth", .field)]
      result := radixBranchTy id, isInline := false, body := cpAddrMkBranchBody id }
  , { name := "addr_split_leaf", typeParams := ["V"]
      params := [("ek", addrRefTy), ("ev", pV), ("key", addrRefTy), ("val", pV),
                 ("b0", u8Ty), ("b1", u8Ty), ("depth", .field)]
      result := radixPtrTy id, isInline := false, body := cpAddrSplitLeafBody id }
  , { name := "addr_insert_go", typeParams := ["V"]
      params := [("node", radixPtrTy id), ("key", addrRefTy), ("val", pV),
                 ("b0", u8Ty), ("b1", u8Ty), ("depth", .field)]
      result := radixPtrTy id, isInline := false, body := cpAddrInsertGoBody id }
  , { name := "addr_insert", typeParams := ["V"]
      params := [("node", radixPtrTy id), ("key", addrRefTy), ("val", pV)]
      result := radixPtrTy id, isInline := false, body := cpAddrInsertBody id } ]

/-- Standalone Formal Aiur module `ContainerPrim` exporting all 31 verified container chips
and 3 generic container enums. -/
def containerPrimModule : Aiur.Modules.Program Nat :=
  { modules := [{
      name := "ContainerPrim"
      body := .definitions {
        program := {
          enums := containerPrimEnums
          functions := containerPrimFunctions
        }
      }
    }] }

/-- Every function emitted in `containerPrimModule` is strictly plain (`Lower.isPlainExpr = true`). -/
theorem containerPrimFunctions_plain : ∀ f ∈ containerPrimFunctions, isPlainExpr f.body = true := by
  intro f hf
  simp only [containerPrimFunctions, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end ContainerPrimBodies

/-! ## Section 3: Elaborated Base & `ContainerPrim` ASTs, World Hypotheses & Executable Checkers -/

section WorldAndChecker

variable {F : Type} [Field F] [DecidableEq F]

private def cpQual : String → String
  | "pick4" => "ContainerPrim::pick4"
  | "set4" => "ContainerPrim::set4"
  | "branch_pick" => "ContainerPrim::branch_pick"
  | "branch_set" => "ContainerPrim::branch_set"
  | "nibble_bits" => "ContainerPrim::nibble_bits"
  | "split_u16" => "ContainerPrim::split_u16"
  | "addr_head2" => "ContainerPrim::addr_head2"
  | "word32_to_bytes4" => "ContainerPrim::word32_to_bytes4"
  | "addr_of_words8" => "ContainerPrim::addr_of_words8"
  | "idx_nil" => "ContainerPrim::idx_nil"
  | "idx_cons" => "ContainerPrim::idx_cons"
  | "idx_drop" => "ContainerPrim::idx_drop"
  | "idx_lookup" => "ContainerPrim::idx_lookup"
  | "idx_lookup_or_default" => "ContainerPrim::idx_lookup_or_default"
  | "Idx16Node" => "ContainerPrim::Idx16Node"
  | "idx16_empty" => "ContainerPrim::idx16_empty"
  | "idx16_get_go" => "ContainerPrim::idx16_get_go"
  | "idx16_get" => "ContainerPrim::idx16_get"
  | "idx16_mk_branch" => "ContainerPrim::idx16_mk_branch"
  | "idx16_split_leaf" => "ContainerPrim::idx16_split_leaf"
  | "idx16_set_go" => "ContainerPrim::idx16_set_go"
  | "idx16_set" => "ContainerPrim::idx16_set"
  | "AddrBucket" => "ContainerPrim::AddrBucket"
  | "RadixNode" => "ContainerPrim::RadixNode"
  | "bucket_find" => "ContainerPrim::bucket_find"
  | "bucket_insert" => "ContainerPrim::bucket_insert"
  | "addr_empty" => "ContainerPrim::addr_empty"
  | "addr_find_go" => "ContainerPrim::addr_find_go"
  | "addr_find" => "ContainerPrim::addr_find"
  | "addr_find_or_default" => "ContainerPrim::addr_find_or_default"
  | "addr_mk_branch" => "ContainerPrim::addr_mk_branch"
  | "addr_split_leaf" => "ContainerPrim::addr_split_leaf"
  | "addr_insert_go" => "ContainerPrim::addr_insert_go"
  | "addr_insert" => "ContainerPrim::addr_insert"
  | nm => "ContainerPrim::" ++ nm

private abbrev u8f (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .call "UInt8::to_field" (some []) [e]

private abbrev elabBody (e : Expr) : Aiur.Generic.Expr F :=
  e.map (Nat.cast : Nat → F)

/-- Expected elaborated body of `UInt8::bit_decomposition(x)`. -/
def u8BitDecompBody : Aiur.Generic.Expr F :=
  .call "UInt8::raw_bit_decomposition" (some []) [.var "x"]

private def pack7Expr (pfx : String) (lo : Nat) : Aiur.Generic.Expr F :=
  let f (k : Nat) := u8f (.var (pfx ++ toString (lo + k)))
  let step (acc : Aiur.Generic.Expr F) (k : Nat) :=
    .binary .add (.binary .mul acc (.literal (256 : F))) (f k)
  step (step (step (step (step (step (f 6) 5) 4) 3) 2) 1) 0

private def pack3Expr (pfx : String) (lo : Nat) : Aiur.Generic.Expr F :=
  let f (k : Nat) := u8f (.var (pfx ++ toString (lo + k)))
  let step (acc : Aiur.Generic.Expr F) (k : Nat) :=
    .binary .add (.binary .mul acc (.literal (256 : F))) (f k)
  step (step (f 2) 1) 0

private def tailBindNames (pfx : String) : List String :=
  (List.range 31).map fun i => pfx ++ toString (i + 1)

private def tailArrayPat (pfx : String) : Aiur.Generic.Pattern F :=
  .array (.wildcard :: (tailBindNames pfx).map .bind)

/-- Expected elaborated body of `Bytes::address_eq_tail(a, b)`. -/
def bytesAddressEqTailBody : Aiur.Generic.Expr F :=
  .letValue (tailArrayPat "a") (.load (.var "a")) <|
  .letValue (tailArrayPat "b") (.load (.var "b")) <|
  .letValue (.bind "pa1") (pack7Expr "a" 1) <|
  .letValue (.bind "pb1") (pack7Expr "b" 1) <|
  .matchValue (.binary .sub (.var "pa1") (.var "pb1"))
    [ (.literal (0 : F),
       .letValue (.bind "pa2") (pack7Expr "a" 8) <|
       .letValue (.bind "pb2") (pack7Expr "b" 8) <|
       .matchValue (.binary .sub (.var "pa2") (.var "pb2"))
         [ (.literal (0 : F),
            .letValue (.bind "pa3") (pack7Expr "a" 15) <|
            .letValue (.bind "pb3") (pack7Expr "b" 15) <|
            .matchValue (.binary .sub (.var "pa3") (.var "pb3"))
              [ (.literal (0 : F),
                 .letValue (.bind "pa4") (pack7Expr "a" 22) <|
                 .letValue (.bind "pb4") (pack7Expr "b" 22) <|
                 .matchValue (.binary .sub (.var "pa4") (.var "pb4"))
                   [ (.literal (0 : F),
                      .letValue (.bind "pa5") (pack3Expr "a" 29) <|
                      .letValue (.bind "pb5") (pack3Expr "b" 29) <|
                      .matchValue (.binary .sub (.var "pa5") (.var "pb5"))
                        [ (.literal (0 : F), .literal (1 : F))
                        , (.wildcard, .literal (0 : F)) ])
                   , (.wildcard, .literal (0 : F)) ])
              , (.wildcard, .literal (0 : F)) ])
         , (.wildcard, .literal (0 : F)) ])
    , (.wildcard, .literal (0 : F)) ]

/-- Expected elaborated body of `Bytes::address_eq(a, b)`. -/
def bytesAddressEqBody : Aiur.Generic.Expr F :=
  .letValue (.bind "av") (.load (.var "a")) <|
  .letValue (.bind "bv") (.load (.var "b")) <|
  .matchValue (.binary .sub (u8f (.index (.var "av") 0)) (u8f (.index (.var "bv") 0)))
    [ (.literal (0 : F), .call "Bytes::address_eq_tail" (some []) [.var "a", .var "b"])
    , (.wildcard, .literal (0 : F)) ]

/-- Expected elaborated non-generic `(name, params, body)` entries in `ContainerPrim`. -/
def expectedMonoContainerFnsNat : List (String × List String × Expr) :=
  [ ("ContainerPrim::nibble_bits", ["b0", "b1", "depth"], cpNibbleBitsBody)
  , ("ContainerPrim::split_u16", ["idx"], cpSplitU16Body)
  , ("ContainerPrim::addr_head2", ["key"], cpAddrHead2Body)
  , ("ContainerPrim::word32_to_bytes4", ["w"], cpWord32ToBytes4Body)
  , ("ContainerPrim::addr_of_words8", ["w0", "w1", "w2", "w3", "w4", "w5", "w6", "w7"],
     cpAddrOfWords8Body cpQual) ]

/-- Expected elaborated 1-parameter generic `(name, typeParam, params, body)` entries in `ContainerPrim`. -/
def expectedGenericContainerFnsNat : List (String × String × List String × Expr) :=
  [ ("ContainerPrim::pick4", "T", ["q", "b0", "b1"], cpPick4Body)
  , ("ContainerPrim::set4", "T", ["q", "b0", "b1", "v"], cpSet4Body)
  , ("ContainerPrim::branch_pick", "T", ["qs", "nib"], cpBranchPickBody cpQual)
  , ("ContainerPrim::branch_set", "T", ["qs", "nib", "v"], cpBranchSetBody cpQual)
  , ("ContainerPrim::idx_nil", "V", [], cpIdxNilBody)
  , ("ContainerPrim::idx_cons", "V", ["hd", "tl"], cpIdxConsBody)
  , ("ContainerPrim::idx_drop", "V", ["list", "n"], cpIdxDropBody cpQual)
  , ("ContainerPrim::idx_lookup", "V", ["list", "idx"], cpIdxLookupBody cpQual)
  , ("ContainerPrim::idx_lookup_or_default", "V", ["list", "idx", "default"],
     cpIdxLookupOrDefaultBody cpQual)
  , ("ContainerPrim::idx16_empty", "V", [], cpIdx16EmptyBody cpQual)
  , ("ContainerPrim::idx16_get_go", "V", ["node", "idx", "b0", "b1", "depth"],
     cpIdx16GetGoBody cpQual)
  , ("ContainerPrim::idx16_get", "V", ["node", "idx"], cpIdx16GetBody cpQual)
  , ("ContainerPrim::idx16_mk_branch", "V", ["ek", "ev", "eb0", "eb1", "depth"],
     cpIdx16MkBranchBody cpQual)
  , ("ContainerPrim::idx16_split_leaf", "V", ["ek", "ev", "idx", "val", "b0", "b1", "depth"],
     cpIdx16SplitLeafBody cpQual)
  , ("ContainerPrim::idx16_set_go", "V", ["node", "idx", "val", "b0", "b1", "depth"],
     cpIdx16SetGoBody cpQual)
  , ("ContainerPrim::idx16_set", "V", ["node", "idx", "val"], cpIdx16SetBody cpQual)
  , ("ContainerPrim::bucket_find", "V", ["es", "key"], cpBucketFindBody cpQual)
  , ("ContainerPrim::bucket_insert", "V", ["es", "key", "val"], cpBucketInsertBody cpQual)
  , ("ContainerPrim::addr_empty", "V", [], cpAddrEmptyBody cpQual)
  , ("ContainerPrim::addr_find_go", "V", ["node", "key", "b0", "b1", "depth"],
     cpAddrFindGoBody cpQual)
  , ("ContainerPrim::addr_find", "V", ["node", "key"], cpAddrFindBody cpQual)
  , ("ContainerPrim::addr_find_or_default", "V", ["node", "key", "default"],
     cpAddrFindOrDefaultBody cpQual)
  , ("ContainerPrim::addr_mk_branch", "V", ["ek", "ev", "depth"], cpAddrMkBranchBody cpQual)
  , ("ContainerPrim::addr_split_leaf", "V", ["ek", "ev", "key", "val", "b0", "b1", "depth"],
     cpAddrSplitLeafBody cpQual)
  , ("ContainerPrim::addr_insert_go", "V", ["node", "key", "val", "b0", "b1", "depth"],
     cpAddrInsertGoBody cpQual)
  , ("ContainerPrim::addr_insert", "V", ["node", "key", "val"], cpAddrInsertBody cpQual) ]

def expectedMonoContainerFns : List (String × List String × Aiur.Generic.Expr F) :=
  expectedMonoContainerFnsNat.map fun e => (e.1, e.2.1, elabBody e.2.2)

def expectedGenericContainerFns : List (String × String × List String × Aiur.Generic.Expr F) :=
  expectedGenericContainerFnsNat.map fun e => (e.1, e.2.1, e.2.2.1, elabBody e.2.2.2)

/-- Base operational contracts needed by `ContainerPrim` (discharged solely from existing
`UInt8` tables/functions and `Bytes::address_eq`). -/
structure ContainerPrimBaseContracts (world : World F) : Prop where
  u8_to_field : ∀ v h r h', EvalFn world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h
  u8_from_fields : ∀ va vb h r h',
    EvalFn world "UInt8::from_fields" [va, vb] h r h' →
    r = .tuple [va, vb] ∧ h' = h ∧
    ∃ a b : Nat, a < 256 ∧ b < 256 ∧ va = .field (a : F) ∧ vb = .field (b : F)
  u8_bit_decomposition : ∀ v h r h',
    EvalFn world "UInt8::bit_decomposition" [v] h r h' →
    h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F) ∧
      r = .tuple ((List.range 8).map fun i => .field (((b / 2 ^ i) % 2 : Nat) : F))
  bytes_address_eq : ∀ a b pa pb h r h',
    AddrRefRel h a pa → AddrRefRel h b pb →
    EvalFn world "Bytes::address_eq" [pa, pb] h r h' →
    r = .field (if a = b then 1 else 0) ∧ h' = h

/-- Complete world hypothesis for `ContainerPrim`. -/
structure ContainerPrimWorld (world : World F) : Prop where
  base : ContainerPrimBaseContracts world
  hasMono : ∀ entry ∈ expectedMonoContainerFns (F := F),
    WorldHasFn world entry.1 entry.2.1 entry.2.2
  hasGeneric : ∀ entry ∈ expectedGenericContainerFns (F := F),
    WorldHasGenericFn world entry.1 entry.2.1 entry.2.2.1 entry.2.2.2

private def checkMonoFnBody (s : Generic.Source F) (nm : String) (ps : List String)
    (body : Aiur.Generic.Expr F) : Bool :=
  match s.program.findFunction? nm with
  | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ps) && (f.body == body)
  | none => false

private def checkGenericFnBody (s : Generic.Source F) (nm tp : String) (ps : List String)
    (body : Aiur.Generic.Expr F) : Bool :=
  match s.program.findFunction? nm with
  | some f => (f.typeParams == [tp]) && (f.params.map Prod.fst == ps) && (f.body == body)
  | none => false

/-- Check ONLY the 2 existing `UInt8` static maps (`range_pair`, `raw_bit_decomposition`) and
their 4 existing tables (`pair_inputs`, `pair_units`, `byte_inputs`, `byte_bits`). -/
def checkContainerPrimBaseTables (s : Generic.Source F) : Bool :=
  checkNoFunction s "UInt8::range_pair" &&
  checkNoFunction s "UInt8::raw_bit_decomposition" &&
  checkMap s "UInt8::range_pair" "UInt8::pair_inputs" "UInt8::pair_units" &&
  checkMap s "UInt8::raw_bit_decomposition" "UInt8::byte_inputs" "UInt8::byte_bits" &&
  checkTable s "UInt8::pair_inputs"
    (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
      fun (a, b) => .tuple [.field (a : F), .field (b : F)]) &&
  checkTable s "UInt8::pair_units"
    (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
      fun _ => .tuple []) &&
  checkTable s "UInt8::byte_inputs"
    ((List.range 256).map fun (x : Nat) => .tuple [.field (x : F)]) &&
  checkTable s "UInt8::byte_bits"
    ((List.range 256).map fun (x : Nat) =>
      .tuple ((List.range 8).map fun i => .field (((x / 2 ^ i) % 2 : Nat) : F)))

/-- Check the 5 base `UInt8` / `Bytes` functions needed by `ContainerPrim`. -/
def checkContainerPrimBaseFns (s : Generic.Source F) : Bool :=
  checkMonoFnBody s "UInt8::to_field" ["byte"] TypedWorld.u8ToFieldExpr &&
  checkMonoFnBody s "UInt8::from_fields" ["a", "b"] TypedWorld.u8FromFieldsExpr &&
  checkMonoFnBody s "UInt8::bit_decomposition" ["x"] u8BitDecompBody &&
  checkMonoFnBody s "Bytes::address_eq_tail" ["a", "b"] bytesAddressEqTailBody &&
  checkMonoFnBody s "Bytes::address_eq" ["a", "b"] bytesAddressEqBody

/-- Check all 31 elaborated `ContainerPrim::*` functions (5 monomorphic + 26 generic). -/
def checkContainerPrimFunctions (s : Generic.Source F) : Bool :=
  (expectedMonoContainerFns (F := F)).all (fun entry =>
    decide (entry.1.toList.head? ≠ some '$') &&
    checkMonoFnBody s entry.1 entry.2.1 entry.2.2) &&
  (expectedGenericContainerFns (F := F)).all (fun entry =>
    checkGenericFnBody s entry.1 entry.2.1 entry.2.2.1 entry.2.2.2)

/-- Complete computable world check for `ContainerPrim`. -/
def checkContainerPrimWorld (s : Generic.Source F) : Bool :=
  checkContainerPrimBaseTables s && checkContainerPrimBaseFns s && checkContainerPrimFunctions s

/-! ### Base Library Contract Proofs (`UInt8`, `Bytes::address_eq`) -/

private theorem mem_zip_map_iff {α β γ : Type*} {f : α → β} {g : α → γ}
    {l : List α} {b : β} {c : γ} :
    (b, c) ∈ (l.map f).zip (l.map g) ↔ ∃ x ∈ l, f x = b ∧ g x = c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩)
      · exact ⟨a, .inl rfl, rfl, rfl⟩
      · exact ⟨x, .inr hx, rfl, rfl⟩
    · rintro ⟨x, rfl | hx, rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨x, hx, rfl, rfl⟩

private theorem evalExpr_constantFields_inv {world : World F} {types : Types}
    {locals : Environment F Nat} :
    ∀ (xs : List F) {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgs world types locals ((xs.map (Value.field : F → Constant F)).map Generic.constantExpr) h vs h' →
      vs = xs.map Value.field ∧ h' = h
  | [], _, _, _, .nil => ⟨rfl, rfl⟩
  | _ :: tl, _, _, _, .cons hd rest => by
    simp only [Generic.constantExpr] at hd
    cases hd
    obtain ⟨rfl, rfl⟩ := evalExpr_constantFields_inv tl rest
    exact ⟨rfl, rfl⟩

private theorem no_evalArgsExit_constantFields {world : World F} {types : Types}
    {locals : Environment F Nat} :
    ∀ (xs : List F) {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      EvalArgsExit world types locals ((xs.map (Value.field : F → Constant F)).map Generic.constantExpr) h t r h' →
      False
  | [], _, _, _, _, ex => by cases ex
  | _ :: tl, _, _, _, _, .head hd => by
    simp only [Generic.constantExpr] at hd
    cases hd
  | _ :: tl, _, _, _, _, .tail _ rest => no_evalArgsExit_constantFields tl rest

private theorem u8_range_pair_of_check {s : Generic.Source F}
    (hNoFn : checkNoFunction s "UInt8::range_pair" = true)
    (hMap : checkMap s "UInt8::range_pair" "UInt8::pair_inputs" "UInt8::pair_units" = true)
    (hIn : checkTable s "UInt8::pair_inputs"
      (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
        fun (a, b) => .tuple [.field (a : F), .field (b : F)]) = true)
    (hOut : checkTable s "UInt8::pair_units"
      (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
        fun _ => .tuple []) = true) :
    ∀ va vb h r h', EvalFn s.world "UInt8::range_pair" [va, vb] h r h' →
      r = .tuple [] ∧ h' = h ∧
      ∃ a b : Nat, a < 256 ∧ b < 256 ∧ va = .field (a : F) ∧ vb = .field (b : F) := by
  have hNoFn' := checkNoFunction_sound hNoFn
  obtain ⟨m0, hm0, hin, hout⟩ := checkMap_sound hMap
  obtain ⟨ti, hti, hti_rows⟩ := checkTable_sound hIn
  obtain ⟨to_, hto, hto_rows⟩ := checkTable_sound hOut
  intro va vb h r h' ev
  cases ev with
  | intro prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn', bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::range_pair" [va, vb] with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      obtain ⟨_, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
      rw [hm0, Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, hin, hout, hti, hto, hti_rows, hto_rows] at hmem
      obtain ⟨⟨a, b⟩, hab, hkeq, hreq⟩ := (mem_zip_map_iff (l := _)).mp hmem
      simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hab
      obtain ⟨a', ha', b', hb', rfl, rfl⟩ := hab
      subst hkeq hreq
      simp only [Generic.constantExpr, List.map] at body
      cases body with
      | tuple ea =>
        cases ea
        have hv := Aiur.Value.toConstant_spec hkey
        simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
          List.cons.injEq, and_true] at hv
        exact ⟨rfl, rfl, a', b', ha', hb', hv.1.symm, hv.2.symm⟩
  | returned prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn', bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::range_pair" [va, vb] with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      obtain ⟨_, _, hfm, _, _, _, hmem, _⟩ := Aiur.lookupMap_spec hlook
      rw [hm0, Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, hin, hout, hti, hto, hti_rows, hto_rows] at hmem
      obtain ⟨⟨_, _⟩, _, _, hreq⟩ := (mem_zip_map_iff (l := _)).mp hmem
      subst hreq
      simp only [Generic.constantExpr, List.map] at body
      cases body with | fromTuple ea => cases ea

private theorem u8_raw_bit_decomposition_of_check {s : Generic.Source F}
    (hNoFn : checkNoFunction s "UInt8::raw_bit_decomposition" = true)
    (hMap : checkMap s "UInt8::raw_bit_decomposition" "UInt8::byte_inputs" "UInt8::byte_bits" = true)
    (hIn : checkTable s "UInt8::byte_inputs"
      ((List.range 256).map fun (x : Nat) => .tuple [.field (x : F)]) = true)
    (hOut : checkTable s "UInt8::byte_bits"
      ((List.range 256).map fun (x : Nat) =>
        .tuple ((List.range 8).map fun i => .field (((x / 2 ^ i) % 2 : Nat) : F))) = true) :
    ∀ v h r h', EvalFn s.world "UInt8::raw_bit_decomposition" [v] h r h' →
      h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F) ∧
        r = .tuple ((List.range 8).map fun i => .field (((b / 2 ^ i) % 2 : Nat) : F)) := by
  have hNoFn' := checkNoFunction_sound hNoFn
  obtain ⟨m0, hm0, hin, hout⟩ := checkMap_sound hMap
  obtain ⟨ti, hti, hti_rows⟩ := checkTable_sound hIn
  obtain ⟨to_, hto, hto_rows⟩ := checkTable_sound hOut
  intro v h r h' ev
  cases ev with
  | intro prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn', bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::raw_bit_decomposition" [v] with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      obtain ⟨_, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
      rw [hm0, Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, hin, hout, hti, hto, hti_rows, hto_rows] at hmem
      obtain ⟨b, hb, hkeq, hreq⟩ := (mem_zip_map_iff (l := List.range 256)).mp hmem
      have hblt : b < 256 := List.mem_range.mp hb
      subst hkeq hreq
      have hmapEq :
          ((List.range 8).map fun i => ((Value.field : F → Constant F) (((b / 2 ^ i) % 2 : Nat) : F))) =
          ((List.range 8).map fun i => (((b / 2 ^ i) % 2 : Nat) : F)).map (Value.field : F → Constant F) := by
        rw [List.map_map]; rfl
      simp only [Generic.constantExpr, hmapEq] at body
      cases body with
      | tuple ea =>
        obtain ⟨rfl, rfl⟩ := evalExpr_constantFields_inv _ ea
        have hv := Aiur.Value.toConstant_spec hkey
        simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
          List.cons.injEq, and_true] at hv
        refine ⟨rfl, b, hblt, hv.symm, ?_⟩
        rw [List.map_map]; rfl
  | returned prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn', bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::raw_bit_decomposition" [v] with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      obtain ⟨_, _, hfm, _, _, _, hmem, _⟩ := Aiur.lookupMap_spec hlook
      rw [hm0, Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, hin, hout, hti, hto, hti_rows, hto_rows] at hmem
      obtain ⟨b, _, _, hreq⟩ := (mem_zip_map_iff (l := List.range 256)).mp hmem
      subst hreq
      have hmapEq :
          ((List.range 8).map fun i => ((Value.field : F → Constant F) (((b / 2 ^ i) % 2 : Nat) : F))) =
          ((List.range 8).map fun i => (((b / 2 ^ i) % 2 : Nat) : F)).map (Value.field : F → Constant F) := by
        rw [List.map_map]; rfl
      simp only [Generic.constantExpr, hmapEq] at body
      cases body with
      | fromTuple ea => exact False.elim (no_evalArgsExit_constantFields _ ea)

private theorem vec32_toList_eq (a : Aiur.Library.Bytes.Address) :
    a.toList =
      [a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7],
       a[8], a[9], a[10], a[11], a[12], a[13], a[14], a[15],
       a[16], a[17], a[18], a[19], a[20], a[21], a[22], a[23],
       a[24], a[25], a[26], a[27], a[28], a[29], a[30], a[31]] := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have hlt : i < 32 := by simpa using hi
  have hget : a.toList[i] = a[i] := by simp
  rw [hget]
  interval_cases i <;> rfl

omit [Field F] in
private theorem matchListWith_binds_aux
    {constant : String → Aiur.Generic.Ty → Except EvalError (Aiur.Generic.Pattern F)}
    {depth : Nat} {types : Types} {h : Heap F} :
    ∀ {P : Aiur.Generic.Pattern F → Prop}
      (ps : List {x // P x}) (ns : List String) (vs : List (SourceValue F)),
      ps.map Subtype.val = ns.map Aiur.Generic.Pattern.bind →
      ns.length = vs.length →
      matchListWith (fun (pat : {x // P x}) value =>
        matchPatternWith constant depth types h pat.val value) ps vs =
        .ok (some (ns.zip vs))
  | _, [], [], [], _, _ => rfl
  | _, [], _ :: _, _, hmap, _ => by simp at hmap
  | _, _ :: _, [], _, hmap, _ => by simp at hmap
  | _, _ :: _, _ :: _, [], _, hlen => by simp at hlen
  | _, ⟨_, _⟩ :: ps, n :: ns, v :: vs, hmap, hlen => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    obtain ⟨rfl, hmap'⟩ := hmap
    have ih := matchListWith_binds_aux (constant := constant) (depth := depth)
      (types := types) (h := h) ps ns vs hmap' hlen
    simp only [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure]
    rw [ih]
    rfl

private theorem attach_map_val_eq {α : Type*} {P : α → Prop} :
    ∀ (l : List α) (f : ∀ x, x ∈ l → {y // P y}) (_ : ∀ x h, (f x h).1 = x),
      (l.attach.map fun x => f x.1 x.2).map Subtype.val = l
  | [], _, _ => rfl
  | b :: tl, f, hf => by
    simp only [List.attach_cons, List.map_cons, hf b List.mem_cons_self, List.cons.injEq, true_and]
    have ih := attach_map_val_eq tl (fun x hx => f x (List.mem_cons_of_mem b hx)) (fun x hx => hf x _)
    rw [List.map_map] at ih
    rw [List.map_map, List.map_map]
    exact ih

private theorem matchPattern_tailArrayPat {world : World F} {h : Heap F}
    (pfx : String) (a : Aiur.Library.Bytes.Address) :
    world.matchPattern [] h (tailArrayPat pfx) (digestV a) =
      .ok (some ((tailBindNames pfx).zip ((a.toList.drop 1).map (bv (F := F))))) := by
  have hv : digestV a = .tuple (bv a[0] :: (a.toList.drop 1).map (bv (F := F))) := by
    simp [digestV, vec32_toList_eq]
  rw [hv]
  have hlen : (tailBindNames pfx).length = ((a.toList.drop 1).map (bv (F := F))).length := by
    simp [tailBindNames]
  simp only [tailArrayPat, World.matchPattern, matchPatternWith, List.length_cons,
    List.length_map, hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.attach_cons, matchListWith, bind, Except.bind, pure, Except.pure]
  have hsub := attach_map_val_eq ((tailBindNames pfx).map (Aiur.Generic.Pattern.bind (α := F)))
    (fun x hx => (⟨x, List.mem_cons_of_mem _ hx⟩ :
      {y // y ∈ Aiur.Generic.Pattern.wildcard :: (tailBindNames pfx).map (Aiur.Generic.Pattern.bind (α := F))}))
    (fun _ _ => rfl)
  rw [matchListWith_binds_aux _ (tailBindNames pfx) ((a.toList.drop 1).map (bv (F := F))) hsub hlen]
  rfl

private theorem list_find?_eq_some_of_getElem {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length),
      p l[i] = true → (∀ j (hj : j < i), p l[j] = false) →
      l.find? p = some l[i]
  | [], _, hi, _, _ => by simp at hi
  | _ :: _, 0, _, hp, _ => by
    simp only [List.getElem_cons_zero] at hp
    simp only [List.find?_cons, List.getElem_cons_zero, hp]
  | x :: xs, i + 1, hi, hp, hprev => by
    have h0 : p x = false := hprev 0 (by omega)
    simp only [List.find?_cons, h0]
    exact list_find?_eq_some_of_getElem p xs i (by simpa using hi) hp
      (fun j hj => hprev (j + 1) (by omega))

private theorem list_find?_eq_none_of_forall {α : Type*} (p : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = false) → l.find? p = none
  | [], _ => rfl
  | x :: xs, hall => by
    simp only [List.find?_cons, hall x List.mem_cons_self]
    exact list_find?_eq_none_of_forall p xs (fun y hy => hall y (List.mem_cons_of_mem _ hy))

private theorem toString_lt32_inj :
    ∀ {a b : Nat}, 1 ≤ a → a < 32 → 1 ≤ b → b < 32 → toString a = toString b → a = b := by
  have h : (List.range 31).Pairwise (fun i j => toString (i + 1) ≠ toString (j + 1)) := by decide
  intro a b ha1 ha2 hb1 hb2 heq
  rcases Nat.lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    have h1 := (List.pairwise_iff_getElem.mp h) (a - 1) (b - 1)
      (by simp; omega) (by simp; omega) (by omega)
    simp only [List.getElem_range] at h1
    rw [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega] at h1
    exact h1 heq
  · rfl
  · exfalso
    have h1 := (List.pairwise_iff_getElem.mp h) (b - 1) (a - 1)
      (by simp; omega) (by simp; omega) (by omega)
    simp only [List.getElem_range] at h1
    rw [show b - 1 + 1 = b by omega, show a - 1 + 1 = a by omega] at h1
    exact h1 heq.symm

private theorem evalExpr_pack7_inv {world : World F}
    (hu8 : ∀ v h r h', EvalFn world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h)
    {locals : Environment F Nat} {pfx : String} {lo : Nat}
    {x0 x1 x2 x3 x4 x5 x6 : UInt8} {h h' : Heap F} {r : SourceValue F}
    (h0 : locals.find? (·.1 == pfx ++ toString (lo + 0)) = some (pfx ++ toString (lo + 0), bv x0))
    (h1 : locals.find? (·.1 == pfx ++ toString (lo + 1)) = some (pfx ++ toString (lo + 1), bv x1))
    (h2 : locals.find? (·.1 == pfx ++ toString (lo + 2)) = some (pfx ++ toString (lo + 2), bv x2))
    (h3 : locals.find? (·.1 == pfx ++ toString (lo + 3)) = some (pfx ++ toString (lo + 3), bv x3))
    (h4 : locals.find? (·.1 == pfx ++ toString (lo + 4)) = some (pfx ++ toString (lo + 4), bv x4))
    (h5 : locals.find? (·.1 == pfx ++ toString (lo + 5)) = some (pfx ++ toString (lo + 5), bv x5))
    (h6 : locals.find? (·.1 == pfx ++ toString (lo + 6)) = some (pfx ++ toString (lo + 6), bv x6))
    (ev : EvalExpr world [] locals (pack7Expr pfx lo) h r h') :
    r = .field (((((((x6.toNat : F) * 256 + (x5.toNat : F)) * 256 +
      (x4.toNat : F)) * 256 + (x3.toNat : F)) * 256 +
      (x2.toNat : F)) * 256 + (x1.toNat : F)) * 256 + (x0.toNat : F)) ∧ h' = h := by
  have hu : ∀ {k : Nat} {xk : UInt8} {h1 h2 : Heap F} {rv : SourceValue F},
      locals.find? (·.1 == pfx ++ toString (lo + k)) = some (pfx ++ toString (lo + k), bv xk) →
      EvalExpr world [] locals (u8f (.var (pfx ++ toString (lo + k)))) h1 rv h2 →
      rv = .field (xk.toNat : F) ∧ h2 = h1 := by
    intro k xk h1 h2 rv hk e
    obtain ⟨vx, _, evx, cal⟩ := evalExpr_call1_inv e
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hk evx
    exact hu8 _ _ _ _ cal
  have hstep : ∀ {accE : Aiur.Generic.Expr F} {accF : F} {k : Nat} {xk : UInt8}
      {h1 h2 : Heap F} {rv : SourceValue F},
      locals.find? (·.1 == pfx ++ toString (lo + k)) = some (pfx ++ toString (lo + k), bv xk) →
      (∀ {h1' h2' rv'}, EvalExpr world [] locals accE h1' rv' h2' → rv' = .field accF ∧ h2' = h1') →
      EvalExpr world [] locals (.binary .add (.binary .mul accE (.literal (256 : F)))
        (u8f (.var (pfx ++ toString (lo + k))))) h1 rv h2 →
      rv = .field (accF * 256 + (xk.toNat : F)) ∧ h2 = h1 := by
    intro accE accF k xk h1 h2 rv hk hacc e
    obtain ⟨vm, vx, _, evm, evx, opa⟩ := evalExpr_binary_inv e
    obtain ⟨va, v256, _, eva, ev256, opm⟩ := evalExpr_binary_inv evm
    obtain ⟨rfl, rfl⟩ := hacc eva
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev256
    obtain rfl := binop_mul opm
    obtain ⟨rfl, rfl⟩ := hu hk evx
    exact ⟨binop_add opa, rfl⟩
  unfold pack7Expr at ev
  exact hstep h0 (fun e => hstep h1 (fun e => hstep h2 (fun e => hstep h3 (fun e =>
    hstep h4 (fun e => hstep h5 (fun e => hu h6 e) e) e) e) e) e) ev

private theorem evalExpr_pack3_inv {world : World F}
    (hu8 : ∀ v h r h', EvalFn world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h)
    {locals : Environment F Nat} {pfx : String} {lo : Nat}
    {x0 x1 x2 : UInt8} {h h' : Heap F} {r : SourceValue F}
    (h0 : locals.find? (·.1 == pfx ++ toString (lo + 0)) = some (pfx ++ toString (lo + 0), bv x0))
    (h1 : locals.find? (·.1 == pfx ++ toString (lo + 1)) = some (pfx ++ toString (lo + 1), bv x1))
    (h2 : locals.find? (·.1 == pfx ++ toString (lo + 2)) = some (pfx ++ toString (lo + 2), bv x2))
    (ev : EvalExpr world [] locals (pack3Expr pfx lo) h r h') :
    r = .field (((x2.toNat : F) * 256 + (x1.toNat : F)) * 256 + (x0.toNat : F)) ∧ h' = h := by
  have hu : ∀ {k : Nat} {xk : UInt8} {h1 h2 : Heap F} {rv : SourceValue F},
      locals.find? (·.1 == pfx ++ toString (lo + k)) = some (pfx ++ toString (lo + k), bv xk) →
      EvalExpr world [] locals (u8f (.var (pfx ++ toString (lo + k)))) h1 rv h2 →
      rv = .field (xk.toNat : F) ∧ h2 = h1 := by
    intro k xk h1 h2 rv hk e
    obtain ⟨vx, _, evx, cal⟩ := evalExpr_call1_inv e
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hk evx
    exact hu8 _ _ _ _ cal
  unfold pack3Expr at ev
  obtain ⟨vm2, vx0, _, evm2, evx0, opa2⟩ := evalExpr_binary_inv ev
  obtain ⟨va1, v256b, _, eva1, ev256b, opm2⟩ := evalExpr_binary_inv evm2
  obtain ⟨vm1, vx1, _, evm1, evx1, opa1⟩ := evalExpr_binary_inv eva1
  obtain ⟨vx2, v256a, _, evx2, ev256a, opm1⟩ := evalExpr_binary_inv evm1
  obtain ⟨rfl, rfl⟩ := hu h2 evx2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev256a
  obtain rfl := binop_mul opm1
  obtain ⟨rfl, rfl⟩ := hu h1 evx1
  obtain rfl := binop_add opa1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev256b
  obtain rfl := binop_mul opm2
  obtain ⟨rfl, rfl⟩ := hu h0 evx0
  exact ⟨binop_add opa2, rfl⟩

private theorem eval_bytes_address_eq_tail_of_world {world : World F}
    (hu8 : ∀ v h r h', EvalFn world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h)
    (hTail : WorldHasFn world "Bytes::address_eq_tail" ["a", "b"] bytesAddressEqTailBody)
    {a b : Aiur.Library.Bytes.Address} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : AddrRefRel h a pa) (hb : AddrRefRel h b pb)
    (ev : EvalFn world "Bytes::address_eq_tail" [pa, pb] h r h') :
    r = .field (Aiur.Library.Bytes.addressEqTail F a b) ∧ h' = h := by
  have hplain : isPlainExpr (bytesAddressEqTailBody (F := F)) = true := by rfl
  obtain ⟨_, body⟩ := evalFn_plain_inv hTail hplain ev
  cases body with
  | letValue evA hmA k1 =>
    cases evA with
    | load evVa hldA =>
      obtain ⟨hva, rfl⟩ := evalExpr_var_eq (by simp; rfl) evVa
      rw [hva, addrRefRel_load ha, Except.ok.injEq] at hldA
      subst hldA
      rw [matchPattern_tailArrayPat "a" a, Except.ok.injEq, Option.some.injEq] at hmA
      subst hmA
      cases k1 with
      | letValue evB hmB k2 =>
        cases evB with
        | load evVb hldB =>
          have hfb : ((tailBindNames "a").zip ((a.toList.drop 1).map (bv (F := F))) ++
              [("a", pa), ("b", pb)]).find? (·.1 == "b") = some ("b", pb) := by
            rw [List.find?_append]
            have hnone : ((tailBindNames "a").zip ((a.toList.drop 1).map (bv (F := F)))).find?
                (·.1 == "b") = none := by
              apply list_find?_eq_none_of_forall
              intro p hp
              have hmem := List.of_mem_zip hp
              simp only [tailBindNames, List.mem_map, List.mem_range] at hmem
              obtain ⟨⟨_, _, hi⟩, _⟩ := hmem
              apply beq_false_of_ne
              intro heq
              have hch := congrArg (fun s => s.toList.head?) (hi.trans heq)
              simp [String.toList_append] at hch
            rw [hnone]; rfl
          obtain ⟨hvb, rfl⟩ := evalExpr_var_eq hfb evVb
          rw [hvb, addrRefRel_load hb, Except.ok.injEq] at hldB
          subst hldB
          rw [matchPattern_tailArrayPat "b" b, Except.ok.injEq, Option.some.injEq] at hmB
          subst hmB
          set bindsB : Environment F Nat :=
            (tailBindNames "b").zip ((b.toList.drop 1).map (bv (F := F)))
          set bindsA : Environment F Nat :=
            (tailBindNames "a").zip ((a.toList.drop 1).map (bv (F := F)))
          set env0 : Environment F Nat := bindsB ++ bindsA ++ [("a", pa), ("b", pb)]
          have hEnvEq : bindsB ++ (bindsA ++ [("a", pa), ("b", pb)]) = env0 := by
            simp [env0, List.append_assoc]
          dsimp only [List.zip, List.zipWith] at k2
          rw [hEnvEq] at k2
          have hfindZip : ∀ (pfx : String) (x : Aiur.Library.Bytes.Address) (k : Nat)
              (hk1 : 1 ≤ k) (hk2 : k < 32),
              ((tailBindNames pfx).zip ((x.toList.drop 1).map (bv (F := F)))).find?
                (·.1 == pfx ++ toString k) = some (pfx ++ toString k, bv x[k]) := by
            intro pfx x k hk1 hk2
            set l := (tailBindNames pfx).zip ((x.toList.drop 1).map (bv (F := F)))
            have hlen : l.length = 31 := by simp [l, tailBindNames]
            have hget : ∀ (j : Nat) (hj : j < 31),
                l[j]'(by omega) = (pfx ++ toString (j + 1), bv x[j + 1]) := by
              intro j hj
              simp [l, tailBindNames]
            have hgetK : l[k - 1]'(by omega) = (pfx ++ toString k, bv x[k]) := by
              have h1 := hget (k - 1) (by omega)
              rw [h1]
              cases k with
              | zero => omega
              | succ k' => rfl
            have hres := list_find?_eq_some_of_getElem (·.1 == pfx ++ toString k) l (k - 1)
              (by omega)
              (by rw [hgetK]; simp)
              (fun j hj => by
                rw [hget j (by omega)]
                apply beq_false_of_ne
                intro heq
                have hts : toString (j + 1) = toString k := by
                  have hlist := congrArg String.toList heq
                  simp only [String.toList_append] at hlist
                  exact String.toList_inj.mp (List.append_cancel_left hlist)
                have := toString_lt32_inj (by omega) (by omega) hk1 hk2 hts
                omega)
            rw [hres, hgetK]
          have hfindB : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 32),
              env0.find? (·.1 == "b" ++ toString k) = some ("b" ++ toString k, bv b[k]) := by
            intro k hk1 hk2
            simp only [env0, List.find?_append]
            rw [show bindsB.find? (·.1 == "b" ++ toString k) = some ("b" ++ toString k, bv b[k]) from
              hfindZip "b" b k hk1 hk2]
            rfl
          have hfindA : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 32),
              env0.find? (·.1 == "a" ++ toString k) = some ("a" ++ toString k, bv a[k]) := by
            intro k hk1 hk2
            have hnoneB : bindsB.find? (·.1 == "a" ++ toString k) = none := by
              apply list_find?_eq_none_of_forall
              intro p hp
              have hmem := List.of_mem_zip hp
              simp only [tailBindNames, List.mem_map, List.mem_range] at hmem
              obtain ⟨⟨_, _, hi⟩, _⟩ := hmem
              apply beq_false_of_ne
              intro heq
              have hch := congrArg (fun s => s.toList.head?) (hi.trans heq)
              simp [String.toList_append] at hch
            simp only [env0, List.find?_append, hnoneB]
            rw [show bindsA.find? (·.1 == "a" ++ toString k) = some ("a" ++ toString k, bv a[k]) from
              hfindZip "a" a k hk1 hk2]
            rfl
          have hstepMatch : ∀ {env : Environment F Nat} {paName pbName : String}
              {lA lB : F} {e0 : Aiur.Generic.Expr F} {h1 h2 : Heap F} {rv : SourceValue F},
              env.find? (·.1 == paName) = some (paName, .field lA) →
              env.find? (·.1 == pbName) = some (pbName, .field lB) →
              EvalExpr world [] env
                (.matchValue (.binary .sub (.var paName) (.var pbName))
                  [(.literal (0 : F), e0), (.wildcard, .literal (0 : F))]) h1 rv h2 →
              (lA - lB = 0 ∧ EvalExpr world [] env e0 h1 rv h2) ∨
              (lA - lB ≠ 0 ∧ rv = .field 0 ∧ h2 = h1) := by
            intro env paName pbName lA lB e0 h1 h2 rv hpa hpb evM
            obtain ⟨vscr, _, bs, armBody, evScr, hsel, evArm⟩ := evalExpr_match_inv evM
            obtain ⟨va', vb', _, eva', evb', ops⟩ := evalExpr_binary_inv evScr
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpa eva'
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpb evb'
            obtain rfl := binop_sub ops
            rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, hsel2⟩
            · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                pure, Except.pure, Except.ok.injEq] at hm1
              split at hm1
              · next heq =>
                have hz : lA - lB = 0 := heq.symm
                injection hm1 with hbs; subst hbs
                exact .inl ⟨hz, evArm⟩
              · simp at hm1
            · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨_, hsel3⟩
              · simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm2
                subst hm2
                have hne : lA - lB ≠ 0 := by
                  intro hz; rw [hz] at hno1
                  simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
                    pure, Except.pure] at hno1
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evArm
                exact .inr ⟨hne, rfl, rfl⟩
              · exact False.elim (selectArm_nil_inv hsel3)
          -- Helper: prepending `"pa*"`/`"pb*"` bindings does not shadow `"a1".."a31"` or `"b1".."b31"`
          have hPHead : ∀ s ∈ (["pa1", "pb1", "pa2", "pb2", "pa3", "pb3", "pa4", "pb4", "pa5", "pb5"] : List String),
              s.toList.head? = some 'p' := by decide
          have hlift1 : ∀ {pfx : String} {k : Nat} {e : Environment F Nat} {nm : String} {v : SourceValue F},
              nm ∈ (["pa1", "pb1", "pa2", "pb2", "pa3", "pb3", "pa4", "pb4", "pa5", "pb5"] : List String) →
              (pfx = "a" ∨ pfx = "b") →
              ((nm, v) :: e).find? (·.1 == pfx ++ toString k) = e.find? (·.1 == pfx ++ toString k) := by
            intro pfx k e nm v hnm hpfx
            have hp := hPHead nm hnm
            have hne : (nm == pfx ++ toString k) = false := by
              apply beq_false_of_ne
              intro heq
              rw [heq] at hp
              rcases hpfx with rfl | rfl <;> simp [String.toList_append] at hp
            simp only [List.find?_cons, hne]
          -- Limb 1
          obtain ⟨vpa1, _, evPa1, k3⟩ := evalExpr_let_bind_inv k2
          obtain ⟨rfl, rfl⟩ := evalExpr_pack7_inv hu8
            (hfindA 1 (by omega) (by omega)) (hfindA 2 (by omega) (by omega))
            (hfindA 3 (by omega) (by omega)) (hfindA 4 (by omega) (by omega))
            (hfindA 5 (by omega) (by omega)) (hfindA 6 (by omega) (by omega))
            (hfindA 7 (by omega) (by omega)) evPa1
          obtain ⟨vpb1, _, evPb1, k4⟩ := evalExpr_let_bind_inv k3
          obtain ⟨rfl, rfl⟩ := evalExpr_pack7_inv hu8
            (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 1 (by omega) (by omega))
            (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 2 (by omega) (by omega))
            (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 3 (by omega) (by omega))
            (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 4 (by omega) (by omega))
            (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 5 (by omega) (by omega))
            (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 6 (by omega) (by omega))
            (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 7 (by omega) (by omega))
            evPb1
          unfold Aiur.Library.Bytes.addressEqTail
          rcases hstepMatch (by simp; rfl) (by simp; rfl) k4 with ⟨hl1, k5⟩ | ⟨hl1, rfl, rfl⟩
          · have hl1' : Aiur.Library.Bytes.limb1 F a - Aiur.Library.Bytes.limb1 F b = 0 := by
              simpa [Aiur.Library.Bytes.limb1] using hl1
            simp only [hl1', ↓reduceIte]
            -- Limb 2
            obtain ⟨vpa2, _, evPa2, k6⟩ := evalExpr_let_bind_inv k5
            obtain ⟨rfl, rfl⟩ := evalExpr_pack7_inv hu8
              (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 8 (by omega) (by omega))
              (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 9 (by omega) (by omega))
              (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 10 (by omega) (by omega))
              (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 11 (by omega) (by omega))
              (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 12 (by omega) (by omega))
              (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 13 (by omega) (by omega))
              (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 14 (by omega) (by omega))
              evPa2
            obtain ⟨vpb2, _, evPb2, k7⟩ := evalExpr_let_bind_inv k6
            obtain ⟨rfl, rfl⟩ := evalExpr_pack7_inv hu8
              (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 8 (by omega) (by omega))
              (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 9 (by omega) (by omega))
              (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 10 (by omega) (by omega))
              (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 11 (by omega) (by omega))
              (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 12 (by omega) (by omega))
              (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 13 (by omega) (by omega))
              (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 14 (by omega) (by omega))
              evPb2
            rcases hstepMatch (by simp; rfl) (by simp; rfl) k7 with ⟨hl2, k8⟩ | ⟨hl2, rfl, rfl⟩
            · have hl2' : Aiur.Library.Bytes.limb2 F a - Aiur.Library.Bytes.limb2 F b = 0 := by
                simpa [Aiur.Library.Bytes.limb2] using hl2
              simp only [hl2', ↓reduceIte]
              -- Limb 3
              obtain ⟨vpa3, _, evPa3, k9⟩ := evalExpr_let_bind_inv k8
              obtain ⟨rfl, rfl⟩ := evalExpr_pack7_inv hu8
                (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 15 (by omega) (by omega))
                (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 16 (by omega) (by omega))
                (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 17 (by omega) (by omega))
                (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 18 (by omega) (by omega))
                (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 19 (by omega) (by omega))
                (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 20 (by omega) (by omega))
                (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 21 (by omega) (by omega))
                evPa3
              obtain ⟨vpb3, _, evPb3, k10⟩ := evalExpr_let_bind_inv k9
              obtain ⟨rfl, rfl⟩ := evalExpr_pack7_inv hu8
                (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 15 (by omega) (by omega))
                (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 16 (by omega) (by omega))
                (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 17 (by omega) (by omega))
                (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 18 (by omega) (by omega))
                (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 19 (by omega) (by omega))
                (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 20 (by omega) (by omega))
                (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 21 (by omega) (by omega))
                evPb3
              rcases hstepMatch (by simp; rfl) (by simp; rfl) k10 with ⟨hl3, k11⟩ | ⟨hl3, rfl, rfl⟩
              · have hl3' : Aiur.Library.Bytes.limb3 F a - Aiur.Library.Bytes.limb3 F b = 0 := by
                  simpa [Aiur.Library.Bytes.limb3] using hl3
                simp only [hl3', ↓reduceIte]
                -- Limb 4
                obtain ⟨vpa4, _, evPa4, k12⟩ := evalExpr_let_bind_inv k11
                obtain ⟨rfl, rfl⟩ := evalExpr_pack7_inv hu8
                  (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 22 (by omega) (by omega))
                  (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 23 (by omega) (by omega))
                  (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 24 (by omega) (by omega))
                  (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 25 (by omega) (by omega))
                  (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 26 (by omega) (by omega))
                  (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 27 (by omega) (by omega))
                  (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 28 (by omega) (by omega))
                  evPa4
                obtain ⟨vpb4, _, evPb4, k13⟩ := evalExpr_let_bind_inv k12
                obtain ⟨rfl, rfl⟩ := evalExpr_pack7_inv hu8
                  (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 22 (by omega) (by omega))
                  (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 23 (by omega) (by omega))
                  (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 24 (by omega) (by omega))
                  (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 25 (by omega) (by omega))
                  (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 26 (by omega) (by omega))
                  (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 27 (by omega) (by omega))
                  (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 28 (by omega) (by omega))
                  evPb4
                rcases hstepMatch (by simp; rfl) (by simp; rfl) k13 with ⟨hl4, k14⟩ | ⟨hl4, rfl, rfl⟩
                · have hl4' : Aiur.Library.Bytes.limb4 F a - Aiur.Library.Bytes.limb4 F b = 0 := by
                    simpa [Aiur.Library.Bytes.limb4] using hl4
                  simp only [hl4', ↓reduceIte]
                  -- Limb 5
                  obtain ⟨vpa5, _, evPa5, k15⟩ := evalExpr_let_bind_inv k14
                  obtain ⟨rfl, rfl⟩ := evalExpr_pack3_inv hu8
                    (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 29 (by omega) (by omega))
                    (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 30 (by omega) (by omega))
                    (by repeat rw [hlift1 (by simp) (.inl rfl)]; exact hfindA 31 (by omega) (by omega))
                    evPa5
                  obtain ⟨vpb5, _, evPb5, k16⟩ := evalExpr_let_bind_inv k15
                  obtain ⟨rfl, rfl⟩ := evalExpr_pack3_inv hu8
                    (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 29 (by omega) (by omega))
                    (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 30 (by omega) (by omega))
                    (by repeat rw [hlift1 (by simp) (.inr rfl)]; exact hfindB 31 (by omega) (by omega))
                    evPb5
                  rcases hstepMatch (by simp; rfl) (by simp; rfl) k16 with ⟨hl5, k17⟩ | ⟨hl5, rfl, rfl⟩
                  · obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv k17
                    have hl5' : Aiur.Library.Bytes.limb5 F a - Aiur.Library.Bytes.limb5 F b = 0 := by
                      simpa [Aiur.Library.Bytes.limb5] using hl5
                    simp [hl5']
                  · have hl5' : Aiur.Library.Bytes.limb5 F a - Aiur.Library.Bytes.limb5 F b ≠ 0 := by
                      simpa [Aiur.Library.Bytes.limb5] using hl5
                    simp [hl5']
                · have hl4' : Aiur.Library.Bytes.limb4 F a - Aiur.Library.Bytes.limb4 F b ≠ 0 := by
                    simpa [Aiur.Library.Bytes.limb4] using hl4
                  simp [hl4']
              · have hl3' : Aiur.Library.Bytes.limb3 F a - Aiur.Library.Bytes.limb3 F b ≠ 0 := by
                  simpa [Aiur.Library.Bytes.limb3] using hl3
                simp [hl3']
            · have hl2' : Aiur.Library.Bytes.limb2 F a - Aiur.Library.Bytes.limb2 F b ≠ 0 := by
                simpa [Aiur.Library.Bytes.limb2] using hl2
              simp [hl2']
          · have hl1' : Aiur.Library.Bytes.limb1 F a - Aiur.Library.Bytes.limb1 F b ≠ 0 := by
              simpa [Aiur.Library.Bytes.limb1] using hl1
            simp [hl1']

private theorem eval_bytes_address_eq_of_world {world : World F} (fc : FieldCompatible F)
    (hu8 : ∀ v h r h', EvalFn world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h)
    (hTail : WorldHasFn world "Bytes::address_eq_tail" ["a", "b"] bytesAddressEqTailBody)
    (hEq : WorldHasFn world "Bytes::address_eq" ["a", "b"] bytesAddressEqBody)
    {a b : Aiur.Library.Bytes.Address} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : AddrRefRel h a pa) (hb : AddrRefRel h b pb)
    (ev : EvalFn world "Bytes::address_eq" [pa, pb] h r h') :
    r = .field (if a = b then 1 else 0) ∧ h' = h := by
  have hplain : isPlainExpr (bytesAddressEqBody (F := F)) = true := by rfl
  obtain ⟨_, body⟩ := evalFn_plain_inv hEq hplain ev
  obtain ⟨vav, _, evAv, k1⟩ := evalExpr_let_bind_inv body
  cases evAv with
  | load evPa hldA =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evPa
    rw [addrRefRel_load ha, Except.ok.injEq] at hldA
    subst hldA
    obtain ⟨vbv, _, evBv, k2⟩ := evalExpr_let_bind_inv k1
    cases evBv with
    | load evPb hldB =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evPb
      rw [addrRefRel_load hb, Except.ok.injEq] at hldB
      subst hldB
      obtain ⟨vscr, _, bs, armBody, evScr, hsel, evArm⟩ := evalExpr_match_inv k2
      obtain ⟨vl, vr, _, evl, evr, ops⟩ := evalExpr_binary_inv evScr
      obtain ⟨vla, _, evla, cala⟩ := evalExpr_call1_inv evl
      obtain ⟨va', eva', pra⟩ := evalExpr_index_inv evla
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva'
      rw [proj_digestV a 0 (by omega), Except.ok.injEq] at pra; subst pra
      obtain ⟨rfl, rfl⟩ := hu8 _ _ _ _ cala
      obtain ⟨vrb, _, evrb, calb⟩ := evalExpr_call1_inv evr
      obtain ⟨vb', evb', prb⟩ := evalExpr_index_inv evrb
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
      rw [proj_digestV b 0 (by omega), Except.ok.injEq] at prb; subst prb
      obtain ⟨rfl, rfl⟩ := hu8 _ _ _ _ calb
      obtain rfl := binop_sub ops
      have hspec := Aiur.Library.Bytes.address_eq_spec fc.u64 a b
      rw [← hspec]
      unfold Aiur.Library.Bytes.addressEq
      rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, hsel2⟩
      · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
          pure, Except.pure, Except.ok.injEq] at hm1
        split at hm1
        · next heq =>
          have hz : (a[0].toNat : F) - (b[0].toNat : F) = 0 := heq.symm
          injection hm1 with hbs; subst hbs
          obtain ⟨va'', vb'', _, _, eva'', evb'', calTail⟩ := evalExpr_call2_inv evArm
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva''
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb''
          obtain ⟨hr, rfl⟩ := eval_bytes_address_eq_tail_of_world hu8 hTail ha hb calTail
          simp [hz, hr]
        · simp at hm1
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨_, hsel3⟩
        · simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm2
          subst hm2
          have hne : (a[0].toNat : F) - (b[0].toNat : F) ≠ 0 := by
            intro hz; rw [hz] at hno1
            simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
              pure, Except.pure] at hno1
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evArm
          simp [hne]
        · exact False.elim (selectArm_nil_inv hsel3)

/-- Soundness of `checkContainerPrimWorld`: any prepared `Generic.Source F` passing the
executable world check satisfies `ContainerPrimWorld s.world`. -/
theorem containerPrimWorld_of_check (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkContainerPrimWorld s = true) : ContainerPrimWorld s.world := by
  simp only [checkContainerPrimWorld, checkContainerPrimBaseTables, checkContainerPrimBaseFns,
    checkContainerPrimFunctions, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hNoRP, hNoBD, hMapRP, hMapBD, hPI, hPU, hBI, hBB,
    hU8To, hU8FF, hU8BD, hEqTail, hEq, hMono, hGen⟩ := h
  have hRP := u8_range_pair_of_check hNoRP hMapRP hPI hPU
  have hRBD := u8_raw_bit_decomposition_of_check hNoBD hMapBD hBI hBB
  have hWTo : WorldHasFn s.world "UInt8::to_field" ["byte"] TypedWorld.u8ToFieldExpr :=
    worldHasFn_of_check s (by decide) hU8To
  have hWFF : WorldHasFn s.world "UInt8::from_fields" ["a", "b"] TypedWorld.u8FromFieldsExpr :=
    worldHasFn_of_check s (by decide) hU8FF
  have hWBD : WorldHasFn s.world "UInt8::bit_decomposition" ["x"] u8BitDecompBody :=
    worldHasFn_of_check s (by decide) hU8BD
  have hWTail : WorldHasFn s.world "Bytes::address_eq_tail" ["a", "b"] bytesAddressEqTailBody :=
    worldHasFn_of_check s (by decide) hEqTail
  have hWEq : WorldHasFn s.world "Bytes::address_eq" ["a", "b"] bytesAddressEqBody :=
    worldHasFn_of_check s (by decide) hEq
  have hu8_to : ∀ v h r h', EvalFn s.world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h := by
    intro v h r h' ev
    obtain ⟨_, body⟩ := evalFn_plain_inv hWTo rfl ev
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) body
    exact ⟨rfl, rfl⟩
  have hu8_ff : ∀ va vb h r h', EvalFn s.world "UInt8::from_fields" [va, vb] h r h' →
      r = .tuple [va, vb] ∧ h' = h ∧
      ∃ a b : Nat, a < 256 ∧ b < 256 ∧ va = .field (a : F) ∧ vb = .field (b : F) := by
    intro va vb h r h' ev
    obtain ⟨_, body⟩ := evalFn_plain_inv hWFF rfl ev
    obtain ⟨_, _, evC, k1⟩ := evalExpr_let_wildcard_inv body
    obtain ⟨va', vb', _, _, eva', evb', calRP⟩ := evalExpr_call2_inv evC
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva'
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
    obtain ⟨_, rfl, a, b, ha, hb, rfl, rfl⟩ := hRP _ _ _ _ _ calRP
    obtain ⟨vr0, vr1, _, evr0, evr1, rfl⟩ := evalExpr_tuple2_inv k1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr1
    exact ⟨rfl, rfl, a, b, ha, hb, rfl, rfl⟩
  have hu8_bd : ∀ v h r h', EvalFn s.world "UInt8::bit_decomposition" [v] h r h' →
      h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F) ∧
        r = .tuple ((List.range 8).map fun i => .field (((b / 2 ^ i) % 2 : Nat) : F)) := by
    intro v h r h' ev
    obtain ⟨_, body⟩ := evalFn_plain_inv hWBD rfl ev
    obtain ⟨vx, _, evx, calBD⟩ := evalExpr_call1_inv body
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evx
    exact hRBD _ _ _ _ calBD
  refine ⟨⟨hu8_to, hu8_ff, hu8_bd,
    fun _ _ _ _ _ _ _ ha hb ev => eval_bytes_address_eq_of_world fc hu8_to hWTail hWEq ha hb ev⟩,
    ?_, ?_⟩
  · intro entry hmem
    have h1 := List.all_eq_true.mp hMono entry hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact worldHasFn_of_check s h1.1 h1.2
  · intro entry hmem
    have h1 := List.all_eq_true.mp hGen entry hmem
    exact worldHasGenericFn_of_check s h1

end WorldAndChecker

/-! ## Section 4: Operational `EvalFn` Soundness Proofs for All `ContainerPrim` Chips -/

section ChipProofs

variable {F : Type} [Field F] [DecidableEq F] {world : World F}

private theorem cpMonoFnN_inv (w : ContainerPrimWorld world) {d : Nat} {nm : String}
    {ps : List String} {body : Expr} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN world d nm args h r h')
    (hmem : (nm, ps, body) ∈ expectedMonoContainerFnsNat)
    (hplain : isPlainExpr body = true) :
    args.length = ps.length ∧
    EvalExprN world d [] (ps.zip args) (elabBody body) h r h' := by
  have hIn : (nm, ps, elabBody (F := F) body) ∈ expectedMonoContainerFns :=
    List.mem_map.mpr ⟨(nm, ps, body), hmem, rfl⟩
  have hplainF : isPlainExpr (elabBody (F := F) body) = true := by
    rw [isPlainExpr_map]; exact hplain
  exact evalFnN_plain_inv (w.hasMono _ hIn) hplainF ev

private theorem cpGenFnN_inv (w : ContainerPrimWorld world) {d : Nat} {nm tp : String}
    {ps : List String} {body : Expr} {ty : Aiur.Generic.Ty}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN world d (Instance.mk nm [ty]).symbol args h r h')
    (hmem : (nm, tp, ps, body) ∈ expectedGenericContainerFnsNat)
    (hplain : isPlainExpr body = true) :
    args.length = ps.length ∧
    EvalExprN world d [(tp, ty)] (ps.zip args) (elabBody body) h r h' := by
  have hIn : (nm, tp, ps, elabBody (F := F) body) ∈ expectedGenericContainerFns :=
    List.mem_map.mpr ⟨(nm, tp, ps, body), hmem, rfl⟩
  have hplainF : isPlainExpr (elabBody (F := F) body) = true := by
    rw [isPlainExpr_map]; exact hplain
  exact evalFnN_generic_plain_inv (w.hasGeneric _ hIn) hplainF ev

omit [DecidableEq F] in
private theorem evalFn_of_bit01_ne_zero {b : Nat} (hb : b < 2) (hne : (b : F) ≠ 0) : b = 1 := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · exact absurd (by simp) hne
  · rfl

private theorem eval_pick4 (w : ContainerPrimWorld world) (ty : Aiur.Generic.Ty)
    {v0 v1 v2 v3 r : SourceValue F} {b0 b1 : Nat} (hb0 : b0 < 2) (hb1 : b1 < 2)
    {h h' : Heap F}
    (ev : EvalFn world (genericFnSym "ContainerPrim::pick4" ty)
      [.tuple [v0, v1, v2, v3], .field (b0 : F), .field (b1 : F)] h r h') :
    h' = h ∧
    r = match b0 + 2 * b1 with | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3 := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpPick4Body, matchE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, Nat.cast_zero] at body
  obtain ⟨vp0, vp1, hm, evM0, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨vb0, _, evb0, hcase0⟩ := evalExprN_match_lit_wild_types_inv evM0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0
  have hmid : hm = h ∧ ((b0 = 0 ∧ vp0 = v0 ∧ vp1 = v2) ∨ (b0 = 1 ∧ vp0 = v1 ∧ vp1 = v3)) := by
    rcases hcase0 with ⟨h0, evT⟩ | ⟨hne, evT⟩
    · have hb0z : b0 = 0 := by
        rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl
        · rfl
        · exact absurd (by simpa using Value.field.inj h0) (one_ne_zero (α := F))
      subst hb0z
      obtain ⟨xa, xb, _, eva, evb, ht⟩ := evalExprN_tuple2_inv evT
      obtain ⟨_, evqa, pa⟩ := evalExprN_index_inv eva
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqa
      obtain rfl := projectValue_tuple_eq rfl pa
      obtain ⟨_, evqb, pb⟩ := evalExprN_index_inv evb
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqb
      obtain rfl := projectValue_tuple_eq rfl pb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
      exact ⟨rfl, .inl ⟨rfl, ht.1, ht.2⟩⟩
    · have hb0o : b0 = 1 := evalFn_of_bit01_ne_zero hb0 (fun h => hne (by rw [h]))
      subst hb0o
      obtain ⟨xa, xb, _, eva, evb, ht⟩ := evalExprN_tuple2_inv evT
      obtain ⟨_, evqa, pa⟩ := evalExprN_index_inv eva
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqa
      obtain rfl := projectValue_tuple_eq rfl pa
      obtain ⟨_, evqb, pb⟩ := evalExprN_index_inv evb
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqb
      obtain rfl := projectValue_tuple_eq rfl pb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
      exact ⟨rfl, .inr ⟨rfl, ht.1, ht.2⟩⟩
  obtain ⟨rfl, hpair⟩ := hmid
  obtain ⟨vb1, _, evb1, hcase1⟩ := evalExprN_match_lit_wild_types_inv k1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1
  rcases hcase1 with ⟨h1, evRes⟩ | ⟨hne1, evRes⟩
  · have hb1z : b1 = 0 := by
      rcases (by omega : b1 = 0 ∨ b1 = 1) with rfl | rfl
      · rfl
      · exact absurd (by simpa using Value.field.inj h1) (one_ne_zero (α := F))
    subst hb1z
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evRes
    rcases hpair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · have hb1o : b1 = 1 := evalFn_of_bit01_ne_zero hb1 (fun h => hne1 (by rw [h]))
    subst hb1o
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evRes
    rcases hpair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

private theorem eval_set4 (w : ContainerPrimWorld world) (ty : Aiur.Generic.Ty)
    {v0 v1 v2 v3 vv r : SourceValue F} {b0 b1 : Nat} (hb0 : b0 < 2) (hb1 : b1 < 2)
    {h h' : Heap F}
    (ev : EvalFn world (genericFnSym "ContainerPrim::set4" ty)
      [.tuple [v0, v1, v2, v3], .field (b0 : F), .field (b1 : F), vv] h r h') :
    h' = h ∧
    r = match b0 + 2 * b1 with
        | 0 => .tuple [vv, v1, v2, v3]
        | 1 => .tuple [v0, vv, v2, v3]
        | 2 => .tuple [v0, v1, vv, v3]
        | _ => .tuple [v0, v1, v2, vv] := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpSet4Body, matchE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, Nat.cast_zero] at body
  obtain ⟨va0, va1, va2, va3, hm, evM0, k1⟩ := evalExprN_let_tuple4_inv body
  obtain ⟨vb0, _, evb0, hcase0⟩ := evalExprN_match_lit_wild_types_inv evM0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0
  have hmid : hm = h ∧
      ((b0 = 0 ∧ va0 = vv ∧ va1 = v1 ∧ va2 = vv ∧ va3 = v3) ∨
       (b0 = 1 ∧ va0 = v0 ∧ va1 = vv ∧ va2 = v2 ∧ va3 = vv)) := by
    rcases hcase0 with ⟨h0, evT⟩ | ⟨hne, evT⟩
    · have hb0z : b0 = 0 := by
        rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl
        · rfl
        · exact absurd (by simpa using Value.field.inj h0) (one_ne_zero (α := F))
      subst hb0z
      obtain ⟨x0, x1, x2, x3, _, _, _, e0, e1, e2, e3, ht⟩ := evalExprN_tuple4_inv evT
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e0
      obtain ⟨_, eq1, p1⟩ := evalExprN_index_inv e1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eq1
      obtain rfl := projectValue_tuple_eq rfl p1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e2
      obtain ⟨_, eq3, p3⟩ := evalExprN_index_inv e3
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eq3
      obtain rfl := projectValue_tuple_eq rfl p3
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
      exact ⟨rfl, .inl ⟨rfl, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩⟩
    · have hb0o : b0 = 1 := evalFn_of_bit01_ne_zero hb0 (fun h => hne (by rw [h]))
      subst hb0o
      obtain ⟨x0, x1, x2, x3, _, _, _, e0, e1, e2, e3, ht⟩ := evalExprN_tuple4_inv evT
      obtain ⟨_, eq0, p0⟩ := evalExprN_index_inv e0
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eq0
      obtain rfl := projectValue_tuple_eq rfl p0
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e1
      obtain ⟨_, eq2, p2⟩ := evalExprN_index_inv e2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eq2
      obtain rfl := projectValue_tuple_eq rfl p2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e3
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
      exact ⟨rfl, .inr ⟨rfl, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩⟩
  obtain ⟨rfl, hquad⟩ := hmid
  obtain ⟨vb1, _, evb1, hcase1⟩ := evalExprN_match_lit_wild_types_inv k1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1
  rcases hcase1 with ⟨h1, evA⟩ | ⟨hne1, evA⟩
  · have hb1z : b1 = 0 := by
      rcases (by omega : b1 = 0 ∨ b1 = 1) with rfl | rfl
      · rfl
      · exact absurd (by simpa using Value.field.inj h1) (one_ne_zero (α := F))
    subst hb1z
    obtain ⟨y0, y1, y2, y3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_inv evA
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e1
    obtain ⟨_, eq2, p2⟩ := evalExprN_index_inv e2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eq2
    obtain rfl := projectValue_tuple_eq rfl p2
    obtain ⟨_, eq3, p3⟩ := evalExprN_index_inv e3
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eq3
    obtain rfl := projectValue_tuple_eq rfl p3
    rcases hquad with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · have hb1o : b1 = 1 := evalFn_of_bit01_ne_zero hb1 (fun h => hne1 (by rw [h]))
    subst hb1o
    obtain ⟨y0, y1, y2, y3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_inv evA
    obtain ⟨_, eq0, p0⟩ := evalExprN_index_inv e0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eq0
    obtain rfl := projectValue_tuple_eq rfl p0
    obtain ⟨_, eq1, p1⟩ := evalExprN_index_inv e1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eq1
    obtain rfl := projectValue_tuple_eq rfl p1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e3
    rcases hquad with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

private theorem eval_branch_pick {α : Type*} (w : ContainerPrimWorld world) (ty : Aiur.Generic.Ty)
    {elemCoreTy : Aiur.Ty} {R : Heap F → α → SourceValue F → Prop}
    {c : Fin 16 → α} {qs r : SourceValue F} {b0 b1 b2 b3 : Nat}
    (hb0 : b0 < 2) (hb1 : b1 < 2) (hb2 : b2 < 2) (hb3 : b3 < 2) {h h' : Heap F}
    (hbr : RepBranch16 elemCoreTy R h c qs)
    (ev : EvalFn world (genericFnSym "ContainerPrim::branch_pick" ty)
      [qs, .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]] h r h') :
    h' = h ∧ R h (c ⟨b0 + 2 * b1 + 4 * b2 + 8 * b3, by omega⟩) r := by
  obtain ⟨q0, q1, q2, q3, rfl, hq0, hq1, hq2, hq3⟩ := hbr
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpBranchPickBody, letE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, cpQual] at body
  obtain ⟨vqp, hQp, evQp, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, vqs', vb2', vb3', ha, hb, hc, _, evqs', evb2', evb3', calP1⟩ := evalExprN_gcall3_inv evQp
  obtain ⟨rfl, hha⟩ := evalExprN_var_eq (by simp; rfl) evqs'; subst ha
  obtain ⟨_, en2, pn2⟩ := evalExprN_index_inv evb2'
  obtain ⟨rfl, hhb⟩ := evalExprN_var_eq (by simp; rfl) en2; subst hb
  obtain rfl := projectValue_tuple_eq rfl pn2
  obtain ⟨_, en3, pn3⟩ := evalExprN_index_inv evb3'
  obtain ⟨rfl, hhc⟩ := evalExprN_var_eq (by simp; rfl) en3; subst hc
  obtain rfl := projectValue_tuple_eq rfl pn3
  have hInst1 : instanceName [("T", ty)] "ContainerPrim::pick4" (some [quadPtrT]) =
      genericFnSym "ContainerPrim::pick4" (.ptr (.array ty 4)) := by
    simp [instanceName, genericFnSym, quadPtrT, pT, Ty.subst]
  rw [hInst1] at calP1
  obtain ⟨hhQp, hvqp⟩ := eval_pick4 w (.ptr (.array ty 4)) hb2 hb3 calP1.toEvalFn
  subst hQp
  obtain ⟨_, vqLoad, vb0', vb1', ha2, hb2h, hc2, _, evqLoad, evb0', evb1', calP2⟩ := evalExprN_gcall3_inv k1
  obtain ⟨vqp', evqp', hld⟩ := evalExprN_load_inv evqLoad
  obtain ⟨rfl, hha2⟩ := evalExprN_var_eq (by simp; rfl) evqp'; subst ha2
  obtain ⟨_, en0, pn0⟩ := evalExprN_index_inv evb0'
  obtain ⟨rfl, hhb2h⟩ := evalExprN_var_eq (by simp; rfl) en0; subst hb2h
  obtain rfl := projectValue_tuple_eq rfl pn0
  obtain ⟨_, en1, pn1⟩ := evalExprN_index_inv evb1'
  obtain ⟨rfl, hhc2⟩ := evalExprN_var_eq (by simp; rfl) en1; subst hc2
  obtain rfl := projectValue_tuple_eq rfl pn1
  have hInst2 : instanceName [("T", ty)] "ContainerPrim::pick4" (some [pT]) =
      genericFnSym "ContainerPrim::pick4" ty := by
    simp [instanceName, genericFnSym, pT, Ty.subst]
  rw [hInst2] at calP2
  have hselQuad : RepQuad4Ptr elemCoreTy R h
      (fun j : Fin 4 => c ⟨4 * (b2 + 2 * b3) + j.1, by omega⟩) vqp := by
    rcases (by omega : b2 = 0 ∨ b2 = 1) with rfl | rfl <;>
      rcases (by omega : b3 = 0 ∨ b3 = 1) with rfl | rfl <;>
      simpa [hvqp] using (by first | exact hq0 | exact hq1 | exact hq2 | exact hq3)
  obtain ⟨addr, w0, w1, w2, w3, rfl, hcell, t0, t1, t2, t3, r0, r1, r2, r3⟩ := hselQuad
  have hqType : (Value.tuple [w0, w1, w2, w3] : SourceValue F).type = quadCoreTy elemCoreTy := by
    simp only [Value.type, quadCoreTy, List.map, List.replicate, t0, t1, t2, t3]
  obtain rfl := loadValue_ptr_eq hcell hqType hld
  obtain ⟨rfl, hrEq⟩ := eval_pick4 w ty hb0 hb1 calP2.toEvalFn
  refine ⟨rfl, ?_⟩
  rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl <;>
    rcases (by omega : b1 = 0 ∨ b1 = 1) with rfl | rfl
  · simpa [hrEq, show 4 * (b2 + 2 * b3) + 0 = 0 + 2 * 0 + 4 * b2 + 8 * b3 by omega] using r0
  · simpa [hrEq, show 4 * (b2 + 2 * b3) + 2 = 0 + 2 * 1 + 4 * b2 + 8 * b3 by omega] using r2
  · simpa [hrEq, show 4 * (b2 + 2 * b3) + 1 = 1 + 2 * 0 + 4 * b2 + 8 * b3 by omega] using r1
  · simpa [hrEq, show 4 * (b2 + 2 * b3) + 3 = 1 + 2 * 1 + 4 * b2 + 8 * b3 by omega] using r3

private theorem eval_branch_set {α : Type*} (w : ContainerPrimWorld world) (ty : Aiur.Generic.Ty)
    {elemCoreTy : Aiur.Ty} {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    {c : Fin 16 → α} {x : α} {qs vx r : SourceValue F} {b0 b1 b2 b3 : Nat}
    (hb0 : b0 < 2) (hb1 : b1 < 2) (hb2 : b2 < 2) (hb3 : b3 < 2) {h h' : Heap F}
    (hbr : RepBranch16 elemCoreTy R h c qs)
    (htx : vx.type = elemCoreTy) (hx : R h x vx)
    (ev : EvalFn world (genericFnSym "ContainerPrim::branch_set" ty)
      [qs, .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)], vx] h r h') :
    Heap.Extends h h' ∧
    RepBranch16 elemCoreTy R h'
      (fun i : Fin 16 => if i.1 = b0 + 2 * b1 + 4 * b2 + 8 * b3 then x else c i) r := by
  obtain ⟨q0, q1, q2, q3, rfl, hq0, hq1, hq2, hq3⟩ := hbr
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpBranchSetBody, letE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, cpQual] at body
  obtain ⟨vqp, hQp, evQp, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, vqs', vb2', vb3', ha, hb, hc, _, evqs', evb2', evb3', calP1⟩ := evalExprN_gcall3_inv evQp
  obtain ⟨rfl, hha⟩ := evalExprN_var_eq (by simp; rfl) evqs'; subst ha
  obtain ⟨_, en2, pn2⟩ := evalExprN_index_inv evb2'
  obtain ⟨rfl, hhb⟩ := evalExprN_var_eq (by simp; rfl) en2; subst hb
  obtain rfl := projectValue_tuple_eq rfl pn2
  obtain ⟨_, en3, pn3⟩ := evalExprN_index_inv evb3'
  obtain ⟨rfl, hhc⟩ := evalExprN_var_eq (by simp; rfl) en3; subst hc
  obtain rfl := projectValue_tuple_eq rfl pn3
  have hInstP : instanceName [("T", ty)] "ContainerPrim::pick4" (some [quadPtrT]) =
      genericFnSym "ContainerPrim::pick4" (.ptr (.array ty 4)) := by
    simp [instanceName, genericFnSym, quadPtrT, pT, Ty.subst]
  rw [hInstP] at calP1
  obtain ⟨hhQp, hvqp⟩ := eval_pick4 w (.ptr (.array ty 4)) hb2 hb3 calP1.toEvalFn
  subst hQp
  obtain ⟨vqn, hm1, evQn, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨vArr, hm0, evS1, rfl, rfl⟩ := evalExprN_store_inv evQn
  obtain ⟨_, vqLoad, vb0', vb1', vv', ha2, hb2h, hc2, hd2, _, evqLoad, evb0', evb1', evv', calS1⟩ :=
    evalExprN_gcall4_inv evS1
  obtain ⟨vqp', evqp', hld⟩ := evalExprN_load_inv evqLoad
  obtain ⟨rfl, hha2⟩ := evalExprN_var_eq (by simp; rfl) evqp'; subst ha2
  obtain ⟨_, en0, pn0⟩ := evalExprN_index_inv evb0'
  obtain ⟨rfl, hhb2h⟩ := evalExprN_var_eq (by simp; rfl) en0; subst hb2h
  obtain rfl := projectValue_tuple_eq rfl pn0
  obtain ⟨_, en1, pn1⟩ := evalExprN_index_inv evb1'
  obtain ⟨rfl, hhc2⟩ := evalExprN_var_eq (by simp; rfl) en1; subst hc2
  obtain rfl := projectValue_tuple_eq rfl pn1
  obtain ⟨rfl, hhd2⟩ := evalExprN_var_eq (by simp; rfl) evv'; subst hd2
  have hInstS1 : instanceName [("T", ty)] "ContainerPrim::set4" (some [pT]) =
      genericFnSym "ContainerPrim::set4" ty := by
    simp [instanceName, genericFnSym, pT, Ty.subst]
  rw [hInstS1] at calS1
  have hselQuad : RepQuad4Ptr elemCoreTy R h
      (fun j : Fin 4 => c ⟨4 * (b2 + 2 * b3) + j.1, by omega⟩) vqp := by
    rcases (by omega : b2 = 0 ∨ b2 = 1) with rfl | rfl <;>
      rcases (by omega : b3 = 0 ∨ b3 = 1) with rfl | rfl <;>
      simpa [hvqp] using (by first | exact hq0 | exact hq1 | exact hq2 | exact hq3)
  obtain ⟨addr, w0, w1, w2, w3, rfl, hcell, t0, t1, t2, t3, r0, r1, r2, r3⟩ := hselQuad
  have hqType : (Value.tuple [w0, w1, w2, w3] : SourceValue F).type = quadCoreTy elemCoreTy := by
    simp only [Value.type, quadCoreTy, List.map, List.replicate, t0, t1, t2, t3]
  obtain rfl := loadValue_ptr_eq hcell hqType hld
  obtain ⟨hhm0, hvArr⟩ := eval_set4 w ty hb0 hb1 calS1.toEvalFn
  subst hm0
  have ext : Heap.Extends h (h ++ [vArr]) := Heap.Extends.snoc h vArr
  have hNewType : vArr.type = quadCoreTy elemCoreTy := by
    rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl <;>
      rcases (by omega : b1 = 0 ∨ b1 = 1) with rfl | rfl
    · simp only [hvArr, Value.type, quadCoreTy, List.map, List.replicate, htx, t1, t2, t3]
    · simp only [hvArr, Value.type, quadCoreTy, List.map, List.replicate, t0, t1, htx, t3]
    · simp only [hvArr, Value.type, quadCoreTy, List.map, List.replicate, t0, htx, t2, t3]
    · simp only [hvArr, Value.type, quadCoreTy, List.map, List.replicate, t0, t1, t2, htx]
  have hNewQuad : RepQuad4Ptr elemCoreTy R (h ++ [vArr])
      (fun j : Fin 4 => if j.1 = b0 + 2 * b1 then x else c ⟨4 * (b2 + 2 * b3) + j.1, by omega⟩)
      (.ptr vArr.type h.length) := by
    rw [hNewType]
    rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl <;>
      rcases (by omega : b1 = 0 ∨ b1 = 1) with rfl | rfl
    · refine ⟨h.length, vx, w1, w2, w3, rfl, by simp [hvArr], htx, t1, t2, t3,
        hR ext hx, hR ext r1, hR ext r2, hR ext r3⟩
    · refine ⟨h.length, w0, w1, vx, w3, rfl, by simp [hvArr], t0, t1, htx, t3,
        hR ext r0, hR ext r1, hR ext hx, hR ext r3⟩
    · refine ⟨h.length, w0, vx, w2, w3, rfl, by simp [hvArr], t0, htx, t2, t3,
        hR ext r0, hR ext hx, hR ext r2, hR ext r3⟩
    · refine ⟨h.length, w0, w1, w2, vx, rfl, by simp [hvArr], t0, t1, t2, htx,
        hR ext r0, hR ext r1, hR ext r2, hR ext hx⟩
  obtain ⟨_, vqs2, vb2_2, vb3_2, vqn', _, _, _, _, _, evqs2, evb2_2, evb3_2, evqn', calS2⟩ :=
    evalExprN_gcall4_inv k2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqs2
  obtain ⟨_, en2', pn2'⟩ := evalExprN_index_inv evb2_2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) en2'
  obtain rfl := projectValue_tuple_eq rfl pn2'
  obtain ⟨_, en3', pn3'⟩ := evalExprN_index_inv evb3_2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) en3'
  obtain rfl := projectValue_tuple_eq rfl pn3'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqn'
  have hInstS2 : instanceName [("T", ty)] "ContainerPrim::set4" (some [quadPtrT]) =
      genericFnSym "ContainerPrim::set4" (.ptr (.array ty 4)) := by
    simp [instanceName, genericFnSym, quadPtrT, pT, Ty.subst]
  rw [hInstS2] at calS2
  obtain ⟨rfl, hrEq⟩ := eval_set4 w (.ptr (.array ty 4)) hb2 hb3 calS2.toEvalFn
  refine ⟨ext, ?_⟩
  have hq0' := hq0.mono hR ext
  have hq1' := hq1.mono hR ext
  have hq2' := hq2.mono hR ext
  have hq3' := hq3.mono hR ext
  rcases (by omega : b2 = 0 ∨ b2 = 1) with rfl | rfl <;>
    rcases (by omega : b3 = 0 ∨ b3 = 1) with rfl | rfl
  · refine ⟨_, q1, q2, q3, hrEq, ?_, ?_, ?_, ?_⟩
    · have hf : (fun j : Fin 4 => if j.1 = b0 + 2 * b1 + 4 * 0 + 8 * 0 then x else c ⟨j.1, by omega⟩) =
          (fun j : Fin 4 => if j.1 = b0 + 2 * b1 then x else c ⟨4 * (0 + 2 * 0) + j.1, by omega⟩) := by
        funext j
        have hiff : j.1 = b0 + 2 * b1 + 4 * 0 + 8 * 0 ↔ j.1 = b0 + 2 * b1 := by omega
        have hidx : (⟨j.1, by omega⟩ : Fin 16) = ⟨4 * (0 + 2 * 0) + j.1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [hiff, hidx]
      dsimp only; rw [hf]; exact hNewQuad
    · have hf : (fun j : Fin 4 => if 4 + j.1 = b0 + 2 * b1 + 4 * 0 + 8 * 0 then x else c ⟨4 + j.1, by omega⟩) =
          (fun j : Fin 4 => c ⟨4 + j.1, by omega⟩) := by
        funext j
        have hne : 4 + j.1 ≠ b0 + 2 * b1 + 4 * 0 + 8 * 0 := by omega
        simp only [hne, ↓reduceIte]
      dsimp only; rw [hf]; exact hq1'
    · have hf : (fun j : Fin 4 => if 8 + j.1 = b0 + 2 * b1 + 4 * 0 + 8 * 0 then x else c ⟨8 + j.1, by omega⟩) =
          (fun j : Fin 4 => c ⟨8 + j.1, by omega⟩) := by
        funext j
        have hne : 8 + j.1 ≠ b0 + 2 * b1 + 4 * 0 + 8 * 0 := by omega
        simp only [hne, ↓reduceIte]
      dsimp only; rw [hf]; exact hq2'
    · have hf : (fun j : Fin 4 => if 12 + j.1 = b0 + 2 * b1 + 4 * 0 + 8 * 0 then x else c ⟨12 + j.1, by omega⟩) =
          (fun j : Fin 4 => c ⟨12 + j.1, by omega⟩) := by
        funext j
        have hne : 12 + j.1 ≠ b0 + 2 * b1 + 4 * 0 + 8 * 0 := by omega
        simp only [hne, ↓reduceIte]
      dsimp only; rw [hf]; exact hq3'
  · refine ⟨q0, q1, _, q3, hrEq, ?_, ?_, ?_, ?_⟩
    · have hf : (fun j : Fin 4 => if j.1 = b0 + 2 * b1 + 4 * 0 + 8 * 1 then x else c ⟨j.1, by omega⟩) =
          (fun j : Fin 4 => c ⟨j.1, by omega⟩) := by
        funext j
        have hne : j.1 ≠ b0 + 2 * b1 + 4 * 0 + 8 * 1 := by omega
        simp only [hne, ↓reduceIte]
      dsimp only; rw [hf]; exact hq0'
    · have hf : (fun j : Fin 4 => if 4 + j.1 = b0 + 2 * b1 + 4 * 0 + 8 * 1 then x else c ⟨4 + j.1, by omega⟩) =
          (fun j : Fin 4 => c ⟨4 + j.1, by omega⟩) := by
        funext j
        have hne : 4 + j.1 ≠ b0 + 2 * b1 + 4 * 0 + 8 * 1 := by omega
        simp only [hne, ↓reduceIte]
      dsimp only; rw [hf]; exact hq1'
    · have hf : (fun j : Fin 4 => if 8 + j.1 = b0 + 2 * b1 + 4 * 0 + 8 * 1 then x else c ⟨8 + j.1, by omega⟩) =
          (fun j : Fin 4 => if j.1 = b0 + 2 * b1 then x else c ⟨4 * (0 + 2 * 1) + j.1, by omega⟩) := by
        funext j
        have hiff : 8 + j.1 = b0 + 2 * b1 + 4 * 0 + 8 * 1 ↔ j.1 = b0 + 2 * b1 := by omega
        have hidx : (⟨8 + j.1, by omega⟩ : Fin 16) = ⟨4 * (0 + 2 * 1) + j.1, by omega⟩ := Fin.ext rfl
        simp only [hiff, hidx]
      dsimp only; rw [hf]; exact hNewQuad
    · have hf : (fun j : Fin 4 => if 12 + j.1 = b0 + 2 * b1 + 4 * 0 + 8 * 1 then x else c ⟨12 + j.1, by omega⟩) =
          (fun j : Fin 4 => c ⟨12 + j.1, by omega⟩) := by
        funext j
        have hne : 12 + j.1 ≠ b0 + 2 * b1 + 4 * 0 + 8 * 1 := by omega
        simp only [hne, ↓reduceIte]
      dsimp only; rw [hf]; exact hq3'
  · refine ⟨q0, _, q2, q3, hrEq, ?_, ?_, ?_, ?_⟩
    · have hf : (fun j : Fin 4 => if j.1 = b0 + 2 * b1 + 4 * 1 + 8 * 0 then x else c ⟨j.1, by omega⟩) =
          (fun j : Fin 4 => c ⟨j.1, by omega⟩) := by
        funext j
        have hne : j.1 ≠ b0 + 2 * b1 + 4 * 1 + 8 * 0 := by omega
        simp only [hne, ↓reduceIte]
      dsimp only; rw [hf]; exact hq0'
    · have hf : (fun j : Fin 4 => if 4 + j.1 = b0 + 2 * b1 + 4 * 1 + 8 * 0 then x else c ⟨4 + j.1, by omega⟩) =
          (fun j : Fin 4 => if j.1 = b0 + 2 * b1 then x else c ⟨4 * (1 + 2 * 0) + j.1, by omega⟩) := by
        funext j
        have hiff : 4 + j.1 = b0 + 2 * b1 + 4 * 1 + 8 * 0 ↔ j.1 = b0 + 2 * b1 := by omega
        have hidx : (⟨4 + j.1, by omega⟩ : Fin 16) = ⟨4 * (1 + 2 * 0) + j.1, by omega⟩ := Fin.ext rfl
        simp only [hiff, hidx]
      dsimp only; rw [hf]; exact hNewQuad
    · have hf : (fun j : Fin 4 => if 8 + j.1 = b0 + 2 * b1 + 4 * 1 + 8 * 0 then x else c ⟨8 + j.1, by omega⟩) =
          (fun j : Fin 4 => c ⟨8 + j.1, by omega⟩) := by
        funext j
        have hne : 8 + j.1 ≠ b0 + 2 * b1 + 4 * 1 + 8 * 0 := by omega
        simp only [hne, ↓reduceIte]
      dsimp only; rw [hf]; exact hq2'
    · have hf : (fun j : Fin 4 => if 12 + j.1 = b0 + 2 * b1 + 4 * 1 + 8 * 0 then x else c ⟨12 + j.1, by omega⟩) =
          (fun j : Fin 4 => c ⟨12 + j.1, by omega⟩) := by
        funext j
        have hne : 12 + j.1 ≠ b0 + 2 * b1 + 4 * 1 + 8 * 0 := by omega
        simp only [hne, ↓reduceIte]
      dsimp only; rw [hf]; exact hq3'
  · refine ⟨q0, q1, q2, _, hrEq, ?_, ?_, ?_, ?_⟩
    · have hf : (fun j : Fin 4 => if j.1 = b0 + 2 * b1 + 4 * 1 + 8 * 1 then x else c ⟨j.1, by omega⟩) =
          (fun j : Fin 4 => c ⟨j.1, by omega⟩) := by
        funext j
        have hne : j.1 ≠ b0 + 2 * b1 + 4 * 1 + 8 * 1 := by omega
        simp only [hne, ↓reduceIte]
      dsimp only; rw [hf]; exact hq0'
    · have hf : (fun j : Fin 4 => if 4 + j.1 = b0 + 2 * b1 + 4 * 1 + 8 * 1 then x else c ⟨4 + j.1, by omega⟩) =
          (fun j : Fin 4 => c ⟨4 + j.1, by omega⟩) := by
        funext j
        have hne : 4 + j.1 ≠ b0 + 2 * b1 + 4 * 1 + 8 * 1 := by omega
        simp only [hne, ↓reduceIte]
      dsimp only; rw [hf]; exact hq1'
    · have hf : (fun j : Fin 4 => if 8 + j.1 = b0 + 2 * b1 + 4 * 1 + 8 * 1 then x else c ⟨8 + j.1, by omega⟩) =
          (fun j : Fin 4 => c ⟨8 + j.1, by omega⟩) := by
        funext j
        have hne : 8 + j.1 ≠ b0 + 2 * b1 + 4 * 1 + 8 * 1 := by omega
        simp only [hne, ↓reduceIte]
      dsimp only; rw [hf]; exact hq2'
    · have hf : (fun j : Fin 4 => if 12 + j.1 = b0 + 2 * b1 + 4 * 1 + 8 * 1 then x else c ⟨12 + j.1, by omega⟩) =
          (fun j : Fin 4 => if j.1 = b0 + 2 * b1 then x else c ⟨4 * (1 + 2 * 1) + j.1, by omega⟩) := by
        funext j
        have hiff : 12 + j.1 = b0 + 2 * b1 + 4 * 1 + 8 * 1 ↔ j.1 = b0 + 2 * b1 := by omega
        have hidx : (⟨12 + j.1, by omega⟩ : Fin 16) = ⟨4 * (1 + 2 * 1) + j.1, by omega⟩ := Fin.ext rfl
        simp only [hiff, hidx]
      dsimp only; rw [hf]; exact hNewQuad

private theorem eval_nibble_bits (fc : FieldCompatible F) (w : ContainerPrimWorld world)
    {b0 b1 : UInt8} {depth : Nat} (hd : depth < 4) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "ContainerPrim::nibble_bits" [bv b0, bv b1, .field (depth : F)] h r h') :
    h' = h ∧
    ∃ c0 c1 c2 c3 : Nat, c0 < 2 ∧ c1 < 2 ∧ c2 < 2 ∧ c3 < 2 ∧
      c0 + 2 * c1 + 4 * c2 + 8 * c3 = nibble2 b0 b1 depth ∧
      r = .tuple [.field (c0 : F), .field (c1 : F), .field (c2 : F), .field (c3 : F)] := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpMonoFnN_inv w evN (by simp [expectedMonoContainerFnsNat]; exact ⟨rfl, rfl⟩) rfl
  simp only [cpNibbleBitsBody, matchE, letE, vE, litE, callE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at body
  obtain ⟨vbyte, vhi, hm, evM0, k1⟩ := evalExprN_let_tuple2_inv body
  cases evM0 with
  | matchValue evDep hsel0 evArm0 =>
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evDep
    have hbyteHi : ∃ (selB : UInt8) (hi : Nat),
        vbyte = bv selB ∧ vhi = .field (hi : F) ∧ hi < 2 ∧
        (if hi = 0 then selB.toNat % 16 else selB.toNat / 16) = nibble2 b0 b1 depth ∧
        hm = h := by
      have hne01 : (0 : F) ≠ 1 := zero_ne_one
      have hne02 : (0 : F) ≠ 2 := fun e => by
        have := fc.natCast_inj (a := 0) (b := 2) (by omega) (by omega) (by simpa using e); omega
      have hne12 : (1 : F) ≠ 2 := fun e => by
        have := fc.natCast_inj (a := 1) (b := 2) (by omega) (by omega) (by simpa using e); omega
      have hne03 : (0 : F) ≠ 3 := fun e => by
        have := fc.natCast_inj (a := 0) (b := 3) (by omega) (by omega) (by simpa using e); omega
      have hne13 : (1 : F) ≠ 3 := fun e => by
        have := fc.natCast_inj (a := 1) (b := 3) (by omega) (by omega) (by simpa using e); omega
      have hne23 : (2 : F) ≠ 3 := fun e => by
        have := fc.natCast_inj (a := 2) (b := 3) (by omega) (by omega) (by simpa using e); omega
      interval_cases depth
      · rcases selectArm_cons_inv hsel0 with ⟨hm0, rfl⟩ | ⟨hno0, _⟩
        · simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm0
          subst hm0
          obtain ⟨xa, xb, _, eva, evb, ht⟩ := evalExprN_tuple2_inv evArm0
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evb
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
          exact ⟨b0, 0, ht.1, by simpa using ht.2, by omega, rfl, rfl⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno0
      · rcases selectArm_cons_inv hsel0 with ⟨hm0, _⟩ | ⟨_, hsel1⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure, hne01] at hm0
        · rcases selectArm_cons_inv hsel1 with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
          · simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm1
            subst hm1
            obtain ⟨xa, xb, _, eva, evb, ht⟩ := evalExprN_tuple2_inv evArm0
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evb
            simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
            exact ⟨b0, 1, ht.1, by simpa using ht.2, by omega, rfl, rfl⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno1
      · rcases selectArm_cons_inv hsel0 with ⟨hm0, _⟩ | ⟨_, hsel1⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure, hne02] at hm0
        · rcases selectArm_cons_inv hsel1 with ⟨hm1, _⟩ | ⟨_, hsel2⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure, hne12] at hm1
          · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
            · simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm2
              subst hm2
              obtain ⟨xa, xb, _, eva, evb, ht⟩ := evalExprN_tuple2_inv evArm0
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evb
              simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
              exact ⟨b1, 0, ht.1, by simpa using ht.2, by omega, rfl, rfl⟩
            · exfalso; simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno2
      · rcases selectArm_cons_inv hsel0 with ⟨hm0, _⟩ | ⟨_, hsel1⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure, hne03] at hm0
        · rcases selectArm_cons_inv hsel1 with ⟨hm1, _⟩ | ⟨_, hsel2⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure, hne13] at hm1
          · rcases selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
            · exfalso; simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure, hne23] at hm2
            · rcases selectArm_cons_inv hsel3 with ⟨hm3, rfl⟩ | ⟨_, hsel4⟩
              · simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm3
                subst hm3
                obtain ⟨xa, xb, _, eva, evb, ht⟩ := evalExprN_tuple2_inv evArm0
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
                obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evb
                simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
                exact ⟨b1, 1, ht.1, by simpa using ht.2, by omega, rfl, rfl⟩
              · exact False.elim (selectArm_nil_inv hsel4)
    obtain ⟨selB, hi, rfl, rfl, hhi, hnibEq, rfl⟩ := hbyteHi
    obtain ⟨vbits, _, evBD, k2⟩ := evalExprN_let_bind_inv k1
    obtain ⟨_, vba, _, _, evba, calBD⟩ := evalExprN_gcall1_inv evBD
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evba
    have hInstBD : instanceName [] "UInt8::bit_decomposition" (some []) = "UInt8::bit_decomposition" := by
      simp [instanceName, Instance.symbol]
    rw [hInstBD] at calBD
    obtain ⟨rfl, bn, hbn, hbeq, rfl⟩ := w.base.u8_bit_decomposition _ _ _ _ calBD.toEvalFn
    have hbnEq : bn = selB.toNat :=
      fc.natCast_inj (by omega) (by have := selB.toNat_lt; omega) (Value.field.inj hbeq).symm
    subst hbnEq
    obtain ⟨vhi', _, evhi', hcaseHi⟩ := evalExprN_match_lit_wild_types_inv k2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhi'
    have hProjBit : ∀ (i : Nat), i < 8 →
        projectValue (.tuple ((List.range 8).map fun j =>
          (Value.field (((selB.toNat / 2 ^ j) % 2 : Nat) : F) : SourceValue F))) i =
          .ok (.field (((selB.toNat / 2 ^ i) % 2 : Nat) : F)) := by
      intro i hi8
      have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
      rw [hr8]
      interval_cases i <;> rfl
    rcases hcaseHi with ⟨hhi0, evA⟩ | ⟨hhiNe, evA⟩
    · have hhiz : hi = 0 := by
        rcases (by omega : hi = 0 ∨ hi = 1) with rfl | rfl
        · rfl
        · exact absurd (by simpa using Value.field.inj hhi0) (one_ne_zero (α := F))
      subst hhiz
      obtain ⟨c0, c1, c2, c3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_inv evA
      obtain ⟨_, eb0, p0⟩ := evalExprN_index_inv e0
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eb0
      rw [hProjBit 0 (by omega), Except.ok.injEq] at p0; subst p0
      obtain ⟨_, eb1, p1⟩ := evalExprN_index_inv e1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eb1
      rw [hProjBit 1 (by omega), Except.ok.injEq] at p1; subst p1
      obtain ⟨_, eb2, p2⟩ := evalExprN_index_inv e2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eb2
      rw [hProjBit 2 (by omega), Except.ok.injEq] at p2; subst p2
      obtain ⟨_, eb3, p3⟩ := evalExprN_index_inv e3
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eb3
      rw [hProjBit 3 (by omega), Except.ok.injEq] at p3; subst p3
      exact ⟨rfl, _, _, _, _, by omega, by omega, by omega, by omega,
        (bits_lo_nibble selB.toNat).trans (by simpa using hnibEq), rfl⟩
    · have hhio : hi = 1 := evalFn_of_bit01_ne_zero hhi (fun h => hhiNe (by rw [h]))
      subst hhio
      obtain ⟨c0, c1, c2, c3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_inv evA
      obtain ⟨_, eb0, p0⟩ := evalExprN_index_inv e0
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eb0
      rw [hProjBit 4 (by omega), Except.ok.injEq] at p0; subst p0
      obtain ⟨_, eb1, p1⟩ := evalExprN_index_inv e1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eb1
      rw [hProjBit 5 (by omega), Except.ok.injEq] at p1; subst p1
      obtain ⟨_, eb2, p2⟩ := evalExprN_index_inv e2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eb2
      rw [hProjBit 6 (by omega), Except.ok.injEq] at p2; subst p2
      obtain ⟨_, eb3, p3⟩ := evalExprN_index_inv e3
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eb3
      rw [hProjBit 7 (by omega), Except.ok.injEq] at p3; subst p3
      exact ⟨rfl, _, _, _, _, by omega, by omega, by omega, by omega,
        (bits_hi_nibble selB.toNat_lt).trans (by simpa using hnibEq), rfl⟩

private theorem eval_split_u16 (w : ContainerPrimWorld world)
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "ContainerPrim::split_u16" [v] h r h') :
    h' = h ∧ ∃ n : Nat, n < 65536 ∧ v = .field (n : F) ∧
      r = .tuple [bv (UInt8.ofNat (n % 256)), bv (UInt8.ofNat ((n / 256) % 256))] := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpMonoFnN_inv w evN (by simp [expectedMonoContainerFnsNat]; exact ⟨rfl, rfl⟩) rfl
  simp only [cpSplitU16Body, letE, seqE, vE, litE, callE, addE, mulE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map, Nat.cast_ofNat] at body
  obtain ⟨vraw, _, evH, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, _, evIdx, _, rfl⟩ := evalExprN_hint_inv evH
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evIdx
  obtain ⟨vlo, vhi, _, evFF, k2⟩ := evalExprN_let_tuple2_inv k1
  obtain ⟨_, vr0, vr1, _, _, _, evr0, evr1, calFF⟩ := evalExprN_gcall2_inv evFF
  obtain ⟨_, ew0, _⟩ := evalExprN_index_inv evr0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ew0
  obtain ⟨_, ew1, _⟩ := evalExprN_index_inv evr1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ew1
  have hInstFF : instanceName [] "UInt8::from_fields" (some []) = "UInt8::from_fields" := by
    simp [instanceName, Instance.symbol]
  rw [hInstFF] at calFF
  obtain ⟨htup, rfl, lo, hi, hlo, hhi, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ calFF.toEvalFn
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup
  obtain ⟨rfl, rfl⟩ := htup
  obtain ⟨_, _, evAss, k3⟩ := evalExprN_let_wildcard_inv k2
  obtain ⟨vlhs, vrhs, _, evLhs, evRhs, hlr, _⟩ := evalExprN_assertEq_inv evAss
  obtain ⟨vtl, vmul, _, evtl, evmul, opa⟩ := evalExprN_binary_inv evLhs
  obtain ⟨_, vlo', _, _, evlo', calT1⟩ := evalExprN_gcall1_inv evtl
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlo'
  have hInstTF : instanceName [] "UInt8::to_field" (some []) = "UInt8::to_field" := by
    simp [instanceName, Instance.symbol]
  rw [hInstTF] at calT1
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ calT1.toEvalFn
  obtain ⟨v256, vth, _, ev256, evth, opm⟩ := evalExprN_binary_inv evmul
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
  obtain ⟨_, vhi', _, _, evhi', calT2⟩ := evalExprN_gcall1_inv evth
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhi'
  rw [hInstTF] at calT2
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ calT2.toEvalFn
  obtain rfl := binop_mul opm
  obtain rfl := binop_add opa
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evRhs
  obtain ⟨va, vb, _, eva, evb, rfl⟩ := evalExprN_tuple2_inv k3
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  let n : Nat := lo + 256 * hi
  have hn : n < 65536 := by omega
  have hcast : ((lo : F) + (256 : F) * (hi : F)) = (n : F) := by
    show ((lo : F) + (256 : F) * (hi : F)) = ((lo + 256 * hi : Nat) : F)
    push_cast; ring
  rw [hcast] at hlr
  refine ⟨rfl, n, hn, hlr.symm, ?_⟩
  have hmod : n % 256 = lo := by omega
  have hdiv : (n / 256) % 256 = hi := by omega
  rw [hmod, hdiv, bv_ofNat hlo, bv_ofNat hhi]

private theorem eval_addr_head2 (w : ContainerPrimWorld world)
    {a : Aiur.Library.Bytes.Address} {pa r : SourceValue F} {h h' : Heap F}
    (ha : AddrRefRel h a pa)
    (ev : EvalFn world "ContainerPrim::addr_head2" [pa] h r h') :
    h' = h ∧ r = .tuple [bv a[0], bv a[1]] := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpMonoFnN_inv w evN (by simp [expectedMonoContainerFnsNat]; exact ⟨rfl, rfl⟩) rfl
  simp only [cpAddrHead2Body, letE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map] at body
  obtain ⟨varr, _, evLd, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨vpa', evpa', hld⟩ := evalExprN_load_inv evLd
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evpa'
  rw [addrRefRel_load ha, Except.ok.injEq] at hld; subst hld
  obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := evalExprN_tuple2_inv k1
  obtain ⟨_, ea0, p0⟩ := evalExprN_index_inv ev0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ea0
  rw [proj_digestV a 0 (by omega), Except.ok.injEq] at p0; subst p0
  obtain ⟨_, ea1, p1⟩ := evalExprN_index_inv ev1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ea1
  rw [proj_digestV a 1 (by omega), Except.ok.injEq] at p1; subst p1
  exact ⟨rfl, rfl⟩

private theorem eval_word32_to_bytes4 (w : ContainerPrimWorld world)
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "ContainerPrim::word32_to_bytes4" [v] h r h') :
    h' = h ∧ ∃ n : Nat, n < U32.base ∧ v = .field (n : F) ∧
      r = .tuple
        [bv (UInt8.ofNat (n % 256)), bv (UInt8.ofNat ((n / 256) % 256)),
         bv (UInt8.ofNat ((n / 65536) % 256)), bv (UInt8.ofNat ((n / 16777216) % 256))] := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpMonoFnN_inv w evN (by simp [expectedMonoContainerFnsNat]; exact ⟨rfl, rfl⟩) rfl
  simp only [cpWord32ToBytes4Body, letE, seqE, vE, litE, callE, addE, mulE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map, Nat.cast_ofNat] at body
  have hInstFF : instanceName [] "UInt8::from_fields" (some []) = "UInt8::from_fields" := by
    simp [instanceName, Instance.symbol]
  have hInstTF : instanceName [] "UInt8::to_field" (some []) = "UInt8::to_field" := by
    simp [instanceName, Instance.symbol]
  obtain ⟨vraw, _, evH, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, _, evW, _, rfl⟩ := evalExprN_hint_inv evH
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evW
  obtain ⟨vb0, vb1, _, evFF1, k2⟩ := evalExprN_let_tuple2_inv k1
  obtain ⟨_, vr0, vr1, _, _, _, evr0, evr1, calFF1⟩ := evalExprN_gcall2_inv evFF1
  obtain ⟨_, ew0, _⟩ := evalExprN_index_inv evr0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ew0
  obtain ⟨_, ew1, _⟩ := evalExprN_index_inv evr1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ew1
  rw [hInstFF] at calFF1
  obtain ⟨ht1, rfl, b0, b1, hb0, hb1, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ calFF1.toEvalFn
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht1
  obtain ⟨rfl, rfl⟩ := ht1
  obtain ⟨vb2, vb3, _, evFF2, k3⟩ := evalExprN_let_tuple2_inv k2
  obtain ⟨_, vr2, vr3, _, _, _, evr2, evr3, calFF2⟩ := evalExprN_gcall2_inv evFF2
  obtain ⟨_, ew2, _⟩ := evalExprN_index_inv evr2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ew2
  obtain ⟨_, ew3, _⟩ := evalExprN_index_inv evr3
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ew3
  rw [hInstFF] at calFF2
  obtain ⟨ht2, rfl, b2, b3, hb2, hb3, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ calFF2.toEvalFn
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht2
  obtain ⟨rfl, rfl⟩ := ht2
  obtain ⟨vrec, _, evRec, k4⟩ := evalExprN_let_bind_inv k3
  obtain ⟨v012, vm3, _, ev012, evm3, opa3⟩ := evalExprN_binary_inv evRec
  obtain ⟨v01, vm2, _, ev01, evm2, opa2⟩ := evalExprN_binary_inv ev012
  obtain ⟨vt0, vm1, _, evt0, evm1, opa1⟩ := evalExprN_binary_inv ev01
  obtain ⟨_, v0', _, _, ev0', calT0⟩ := evalExprN_gcall1_inv evt0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev0'
  rw [hInstTF] at calT0
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ calT0.toEvalFn
  obtain ⟨vc1, vt1, _, evc1, evt1, opm1⟩ := evalExprN_binary_inv evm1
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evc1
  obtain ⟨_, v1', _, _, ev1', calT1⟩ := evalExprN_gcall1_inv evt1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev1'
  rw [hInstTF] at calT1
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ calT1.toEvalFn
  obtain rfl := binop_mul opm1
  obtain rfl := binop_add opa1
  obtain ⟨vc2, vt2, _, evc2, evt2, opm2⟩ := evalExprN_binary_inv evm2
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evc2
  obtain ⟨_, v2', _, _, ev2', calT2⟩ := evalExprN_gcall1_inv evt2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev2'
  rw [hInstTF] at calT2
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ calT2.toEvalFn
  obtain rfl := binop_mul opm2
  obtain rfl := binop_add opa2
  obtain ⟨vc3, vt3, _, evc3, evt3, opm3⟩ := evalExprN_binary_inv evm3
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evc3
  obtain ⟨_, v3', _, _, ev3', calT3⟩ := evalExprN_gcall1_inv evt3
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev3'
  rw [hInstTF] at calT3
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ calT3.toEvalFn
  obtain rfl := binop_mul opm3
  obtain rfl := binop_add opa3
  obtain ⟨_, _, evAss, k5⟩ := evalExprN_let_wildcard_inv k4
  obtain ⟨vlhs, vrhs, _, evLhs, evRhs, hlr, _⟩ := evalExprN_assertEq_inv evAss
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evLhs
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evRhs
  obtain ⟨r0, r1, r2, r3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_inv k5
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e3
  let n : Nat := U32.pack b0 b1 b2 b3
  have hn : n < U32.base := U32.pack_lt hb0 hb1 hb2 hb3
  have hcast :
      (((b0 : F) + (256 : F) * (b1 : F)) + (65536 : F) * (b2 : F)) + (16777216 : F) * (b3 : F) =
        (n : F) := by
    show _ = ((b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 : Nat) : F)
    push_cast; ring
  rw [hcast] at hlr
  refine ⟨rfl, n, hn, hlr.symm, ?_⟩
  have h0 : n % 256 = b0 := by unfold n U32.pack; omega
  have h1 : (n / 256) % 256 = b1 := by unfold n U32.pack; omega
  have h2 : (n / 65536) % 256 = b2 := by unfold n U32.pack; omega
  have h3 : (n / 16777216) % 256 = b3 := by unfold n U32.pack; omega
  rw [h0, h1, h2, h3, bv_ofNat hb0, bv_ofNat hb1, bv_ofNat hb2, bv_ofNat hb3]

/-- Pack 8 little-endian 32-bit naturals into a 32-byte `Aiur.Library.Bytes.Address`. -/
def addressOfWords8 (n0 n1 n2 n3 n4 n5 n6 n7 : Nat) : Aiur.Library.Bytes.Address :=
  let wb (n : Nat) : List UInt8 :=
    [UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256),
     UInt8.ofNat ((n / 65536) % 256), UInt8.ofNat ((n / 16777216) % 256)]
  ⟨(wb n0 ++ wb n1 ++ wb n2 ++ wb n3 ++ wb n4 ++ wb n5 ++ wb n6 ++ wb n7).toArray, by simp [wb]⟩

private theorem eval_addr_of_words8 (w : ContainerPrimWorld world)
    {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "ContainerPrim::addr_of_words8" [v0, v1, v2, v3, v4, v5, v6, v7] h r h') :
    Heap.Extends h h' ∧
    ∃ n0 n1 n2 n3 n4 n5 n6 n7 : Nat,
      n0 < U32.base ∧ n1 < U32.base ∧ n2 < U32.base ∧ n3 < U32.base ∧
      n4 < U32.base ∧ n5 < U32.base ∧ n6 < U32.base ∧ n7 < U32.base ∧
      v0 = .field (n0 : F) ∧ v1 = .field (n1 : F) ∧ v2 = .field (n2 : F) ∧ v3 = .field (n3 : F) ∧
      v4 = .field (n4 : F) ∧ v5 = .field (n5 : F) ∧ v6 = .field (n6 : F) ∧ v7 = .field (n7 : F) ∧
      AddrRefRel h' (addressOfWords8 n0 n1 n2 n3 n4 n5 n6 n7) r := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpMonoFnN_inv w evN (by simp [expectedMonoContainerFnsNat]; exact ⟨rfl, rfl⟩) rfl
  simp only [cpAddrOfWords8Body, letE, vE, callE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map, cpQual] at body
  have hInstW : instanceName [] "ContainerPrim::word32_to_bytes4" (some []) =
      "ContainerPrim::word32_to_bytes4" := by
    simp [instanceName, Instance.symbol]
  have hstep : ∀ {env : Environment F Nat} {wn an : String} {vw : SourceValue F}
      {rest : Aiur.Generic.Expr F} {h1 h2 : Heap F} {rv : SourceValue F},
      env.find? (·.1 == wn) = some (wn, vw) →
      EvalExprN world d [] env
        (.letValue (.bind an) (.call "ContainerPrim::word32_to_bytes4" (some []) [.var wn]) rest)
        h1 rv h2 →
      ∃ n : Nat, n < U32.base ∧ vw = .field (n : F) ∧
        EvalExprN world d []
          ((an, .tuple [bv (UInt8.ofNat (n % 256)), bv (UInt8.ofNat ((n / 256) % 256)),
            bv (UInt8.ofNat ((n / 65536) % 256)), bv (UInt8.ofNat ((n / 16777216) % 256))]) :: env)
          rest h1 rv h2 := by
    intro env wn an vw rest h1 h2 rv hlk e
    obtain ⟨va, _, evC, k⟩ := evalExprN_let_bind_inv e
    obtain ⟨_, vw', _, _, evw', calW⟩ := evalExprN_gcall1_inv evC
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq hlk evw'
    rw [hInstW] at calW
    obtain ⟨rfl, n, hn, rfl, rfl⟩ := eval_word32_to_bytes4 w calW.toEvalFn
    exact ⟨n, hn, rfl, k⟩
  obtain ⟨n0, hn0, rfl, k1⟩ := hstep (by simp; rfl) body
  obtain ⟨n1, hn1, rfl, k2⟩ := hstep (by simp; rfl) k1
  obtain ⟨n2, hn2, rfl, k3⟩ := hstep (by simp; rfl) k2
  obtain ⟨n3, hn3, rfl, k4⟩ := hstep (by simp; rfl) k3
  obtain ⟨n4, hn4, rfl, k5⟩ := hstep (by simp; rfl) k4
  obtain ⟨n5, hn5, rfl, k6⟩ := hstep (by simp; rfl) k5
  obtain ⟨n6, hn6, rfl, k7⟩ := hstep (by simp; rfl) k6
  obtain ⟨n7, hn7, rfl, k8⟩ := hstep (by simp; rfl) k7
  obtain ⟨vArr, hm, evArr, rfl, rfl⟩ := evalExprN_store_inv k8
  cases evArr with
  | array ea =>
    have hidx : ∀ {env : Environment F Nat} {an : String} {vs : List (SourceValue F)}
        {i : Nat} {v : SourceValue F} {h1 h2 : Heap F} {rv : SourceValue F},
        env.find? (·.1 == an) = some (an, .tuple vs) →
        vs[i]? = some v →
        EvalExprN world d [] env (.index (.var an) i) h1 rv h2 →
        rv = v ∧ h2 = h1 := by
      intro env an vs i v h1 h2 rv hlk hget e
      obtain ⟨va, eva, pr⟩ := evalExprN_index_inv e
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq hlk eva
      exact ⟨projectValue_tuple_eq hget pr, rfl⟩
    have hstep4 : ∀ {env : Environment F Nat} {an : String} {b0 b1 b2 b3 : SourceValue F}
        {es : List (Aiur.Generic.Expr F)} {h1 h2 : Heap F} {vs : List (SourceValue F)},
        env.find? (·.1 == an) = some (an, .tuple [b0, b1, b2, b3]) →
        EvalArgsN world d [] env
          (.index (.var an) 0 :: .index (.var an) 1 :: .index (.var an) 2 :: .index (.var an) 3 :: es)
          h1 vs h2 →
        ∃ vs', EvalArgsN world d [] env es h1 vs' h2 ∧
          vs = b0 :: b1 :: b2 :: b3 :: vs' := by
      intro env an b0 b1 b2 b3 es h1 h2 vs hlk eargs
      cases eargs with
      | cons e0 t0 =>
        cases t0 with
        | cons e1 t1 =>
          cases t1 with
          | cons e2 t2 =>
            cases t2 with
            | cons e3 t3 =>
              obtain ⟨rfl, hh0⟩ := hidx hlk rfl e0
              rw [hh0] at e1
              obtain ⟨rfl, hh1⟩ := hidx hlk rfl e1
              rw [hh1] at e2
              obtain ⟨rfl, hh2⟩ := hidx hlk rfl e2
              rw [hh2] at e3
              obtain ⟨rfl, hh3⟩ := hidx hlk rfl e3
              rw [hh3] at t3
              exact ⟨_, t3, rfl⟩
    obtain ⟨vs1, ea1, rfl⟩ := hstep4 rfl ea
    obtain ⟨vs2, ea2, rfl⟩ := hstep4 rfl ea1
    obtain ⟨vs3, ea3, rfl⟩ := hstep4 rfl ea2
    obtain ⟨vs4, ea4, rfl⟩ := hstep4 rfl ea3
    obtain ⟨vs5, ea5, rfl⟩ := hstep4 rfl ea4
    obtain ⟨vs6, ea6, rfl⟩ := hstep4 rfl ea5
    obtain ⟨vs7, ea7, rfl⟩ := hstep4 rfl ea6
    obtain ⟨vs8, ea8, rfl⟩ := hstep4 rfl ea7
    cases ea8
    have hdig :
        (Value.tuple
          [ bv (UInt8.ofNat (n0 % 256)), bv (UInt8.ofNat ((n0 / 256) % 256)),
            bv (UInt8.ofNat ((n0 / 65536) % 256)), bv (UInt8.ofNat ((n0 / 16777216) % 256)),
            bv (UInt8.ofNat (n1 % 256)), bv (UInt8.ofNat ((n1 / 256) % 256)),
            bv (UInt8.ofNat ((n1 / 65536) % 256)), bv (UInt8.ofNat ((n1 / 16777216) % 256)),
            bv (UInt8.ofNat (n2 % 256)), bv (UInt8.ofNat ((n2 / 256) % 256)),
            bv (UInt8.ofNat ((n2 / 65536) % 256)), bv (UInt8.ofNat ((n2 / 16777216) % 256)),
            bv (UInt8.ofNat (n3 % 256)), bv (UInt8.ofNat ((n3 / 256) % 256)),
            bv (UInt8.ofNat ((n3 / 65536) % 256)), bv (UInt8.ofNat ((n3 / 16777216) % 256)),
            bv (UInt8.ofNat (n4 % 256)), bv (UInt8.ofNat ((n4 / 256) % 256)),
            bv (UInt8.ofNat ((n4 / 65536) % 256)), bv (UInt8.ofNat ((n4 / 16777216) % 256)),
            bv (UInt8.ofNat (n5 % 256)), bv (UInt8.ofNat ((n5 / 256) % 256)),
            bv (UInt8.ofNat ((n5 / 65536) % 256)), bv (UInt8.ofNat ((n5 / 16777216) % 256)),
            bv (UInt8.ofNat (n6 % 256)), bv (UInt8.ofNat ((n6 / 256) % 256)),
            bv (UInt8.ofNat ((n6 / 65536) % 256)), bv (UInt8.ofNat ((n6 / 16777216) % 256)),
            bv (UInt8.ofNat (n7 % 256)), bv (UInt8.ofNat ((n7 / 256) % 256)),
            bv (UInt8.ofNat ((n7 / 65536) % 256)), bv (UInt8.ofNat ((n7 / 16777216) % 256)) ] : SourceValue F) =
        digestV (F := F) (addressOfWords8 n0 n1 n2 n3 n4 n5 n6 n7) := by
      simp [digestV, addressOfWords8, bv]
    refine ⟨Heap.Extends.snoc _ _, n0, n1, n2, n3, n4, n5, n6, n7,
      hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [hdig, digestV_type]
    exact addrRefRel_alloc _

/-! ### Memoized `IdxTable` Operational Soundness (`idx_nil`, `idx_cons`, `idx_drop`, `idx_lookup`, `idx_lookup_or_default`) -/

theorem eval_idx_nil {α : Type*} (w : ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world (genericFnSym "ContainerPrim::idx_nil" valTy) [] h r h') :
    Heap.Extends h h' ∧ Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h' [] r := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpIdxNilBody, Aiur.Generic.Expr.map, List.map] at body
  obtain ⟨vc, _, evC, rfl, rfl⟩ := evalExprN_store_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_construct0_inv evC
  have hInst : instanceName [("V", valTy)] "Lists::Node" (some [pV]) =
      Aiur.Library.List.nodeEnumName valTy := by
    simp [instanceName, Aiur.Library.List.nodeEnumName, pV, Ty.subst]
  simp only [Value.type, hInst]
  exact ⟨Heap.Extends.snoc _ _, .nil (by simp)⟩

theorem eval_idx_cons {α : Type*} (w : ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    {x : α} {xs : List α} {vx ptl r : SourceValue F} {h h' : Heap F}
    (hx : R h x vx)
    (hxs : Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h xs ptl)
    (ev : EvalFn world (genericFnSym "ContainerPrim::idx_cons" valTy) [vx, ptl] h r h') :
    Heap.Extends h h' ∧
    Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h' (x :: xs) r := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpIdxConsBody, vE, Aiur.Generic.Expr.map, List.map] at body
  obtain ⟨vc, _, evC, rfl, rfl⟩ := evalExprN_store_inv body
  obtain ⟨vh', vt', _, evh', evt', rfl⟩ := evalExprN_construct2_inv evC
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evh'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt'
  have hInst : instanceName [("V", valTy)] "Lists::Node" (some [pV]) =
      Aiur.Library.List.nodeEnumName valTy := by
    simp [instanceName, Aiur.Library.List.nodeEnumName, pV, Ty.subst]
  simp only [Value.type, hInst]
  have ext := Heap.Extends.snoc h (.construct (Aiur.Library.List.nodeEnumName valTy) "Cons" [vx, ptl])
  exact ⟨ext, .cons (by simp) (hR ext hx) (hxs.mono hR ext)⟩

private theorem eval_idx_drop_N {α : Type*} (w : ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} :
    ∀ (d : Nat) {xs : List α} {p r : SourceValue F} {x : F} {h h' : Heap F},
      Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h xs p →
      EvalFnN world d (genericFnSym "ContainerPrim::idx_drop" valTy) [p, .field x] h r h' →
      ∃ k : Nat, (k : F) = x ∧ (∀ j < k, (j : F) ≠ x) ∧ Heap.Extends h h' ∧
        Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h' (xs.drop k) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro xs p r x h h' hxs evN
    obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
    simp only [cpIdxDropBody, matchE, vE, subE, litE, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map, cpQual, Nat.cast_zero,
      Nat.cast_one] at body
    obtain ⟨vn, _, evn, hcase⟩ := evalExprN_match_lit_wild_types_inv body
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evn
    rcases hcase with ⟨hx0, evZero⟩ | ⟨hxNe, evRecMatch⟩
    · have hxEq : x = 0 := Value.field.inj hx0
      subst hxEq
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evZero
      exact ⟨0, by simp, fun j hj => by omega, Heap.Extends.refl _, hxs⟩
    · have hne0 : x ≠ 0 := fun h => hxNe (by rw [h])
      cases evRecMatch with
      | matchValue evLoad hsel evArm =>
        obtain ⟨vrec, evRecCall, hld⟩ := evalExprN_load_inv evLoad
        obtain ⟨d', vp', vsub, _, _, hlt, evp', evsub, calRec⟩ := evalExprN_gcall2_inv evRecCall
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
        obtain ⟨vx', v1', _, evx', ev1', ops⟩ := evalExprN_binary_inv evsub
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx'
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1'
        obtain rfl := binop_sub ops
        have hInstDrop : instanceName [("V", valTy)] "ContainerPrim::idx_drop" (some [pV]) =
            genericFnSym "ContainerPrim::idx_drop" valTy := by
          simp [instanceName, genericFnSym, pV, Ty.subst]
        rw [hInstDrop] at calRec
        obtain ⟨k', hk'Eq, hk'Min, ext1, hdrop⟩ := ih d' hlt hxs calRec
        have hCtorNm : constructorName [("V", valTy)] (.named "Lists::Node" [pV]) =
            Aiur.Library.List.nodeEnumName valTy := by
          simp [constructorName, Aiur.Library.List.nodeEnumName, pV, Ty.subst, Ty.toCore]
        have hInstNode : instanceName [("V", valTy)] "Lists::Node" (some [pV]) =
            Aiur.Library.List.nodeEnumName valTy := by
          simp [instanceName, Aiur.Library.List.nodeEnumName, pV, Ty.subst]
        have hkSucc : ((k' + 1 : Nat) : F) = x := by
          push_cast; rw [hk'Eq]; ring
        have hkMin : ∀ j < k' + 1, (j : F) ≠ x := by
          intro j hj hjeq
          cases j with
          | zero => exact hne0 (by simpa using hjeq.symm)
          | succ j' =>
            apply hk'Min j' (by omega)
            have h1 : (j' : F) + 1 = x := by simpa [Nat.cast_succ] using hjeq
            rw [← h1]; ring
        generalize hys : xs.drop k' = ys at hdrop
        cases hdrop with
        | nil hcell =>
          obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
          rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
          · simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hm1
            subst hm1
            obtain ⟨vc, _, evC, rfl, rfl⟩ := evalExprN_store_inv evArm
            obtain ⟨rfl, rfl⟩ := evalExprN_construct0_inv evC
            simp only [Value.type, hInstNode]
            refine ⟨k' + 1, hkSucc, hkMin, ext1.trans (Heap.Extends.snoc _ _), ?_⟩
            rw [list_drop_succ_eq, hys]
            exact .nil (by simp)
          · exfalso
            simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno1
        | cons hcell _ htail =>
          obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
          rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
          · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
            · simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hm2
              subst hm2
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evArm
              refine ⟨k' + 1, hkSucc, hkMin, ext1, ?_⟩
              rw [list_drop_succ_eq, hys]
              exact htail
            · exfalso
              simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hno2

omit [DecidableEq F] in
private theorem nat_eq_of_min_cast (fc : FieldCompatible F) {n k : Nat} (hn : n < 2 ^ 57)
    (heq : (k : F) = (n : F)) (hmin : ∀ j < k, (j : F) ≠ (n : F)) : k = n := by
  rcases Nat.lt_trichotomy k n with hlt | rfl | hgt
  · exact fc.natCast_inj (lt_trans hlt hn) hn heq
  · rfl
  · exact absurd rfl (hmin n hgt)

/-- Operational soundness of `ContainerPrim::idx_drop<V>`. -/
theorem eval_idx_drop {α : Type*} (fc : FieldCompatible F) (w : ContainerPrimWorld world)
    (valTy : Aiur.Generic.Ty) {R : Heap F → α → SourceValue F → Prop}
    {xs : List α} {n : Nat} (hn : n < 2 ^ 57) {p r : SourceValue F} {h h' : Heap F}
    (hxs : Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h xs p)
    (ev : EvalFn world (genericFnSym "ContainerPrim::idx_drop" valTy) [p, .field (n : F)] h r h') :
    Heap.Extends h h' ∧
    Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h' (xs.drop n) r := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨k, hkeq, hkmin, ext, hrep⟩ := eval_idx_drop_N w valTy d hxs evN
  have hkn : k = n := nat_eq_of_min_cast fc hn hkeq hkmin
  subst hkn
  exact ⟨ext, hrep⟩

/-- Operational soundness of `ContainerPrim::idx_lookup<V>`. -/
theorem eval_idx_lookup {α : Type*} (fc : FieldCompatible F) (w : ContainerPrimWorld world)
    (valTy : Aiur.Generic.Ty) {R : Heap F → α → SourceValue F → Prop}
    {xs : List α} {n : Nat} (hn : n < 2 ^ 57) {p r : SourceValue F} {h h' : Heap F}
    (hxs : Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h xs p)
    (ev : EvalFn world (genericFnSym "ContainerPrim::idx_lookup" valTy) [p, .field (n : F)] h r h') :
    Heap.Extends h h' ∧ RepOption (optionEnumName valTy) R h' xs[n]? r := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpIdxLookupBody, matchE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, cpQual] at body
  cases body with
  | matchValue evLoad hsel evArm =>
    obtain ⟨vdrop, evDrop, hld⟩ := evalExprN_load_inv evLoad
    obtain ⟨_, vp', vidx', _, _, _, evp', evidx', calDrop⟩ := evalExprN_gcall2_inv evDrop
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evidx'
    have hInstDrop : instanceName [("V", valTy)] "ContainerPrim::idx_drop" (some [pV]) =
        genericFnSym "ContainerPrim::idx_drop" valTy := by
      simp [instanceName, genericFnSym, pV, Ty.subst]
    rw [hInstDrop] at calDrop
    obtain ⟨ext, hdrop⟩ := eval_idx_drop fc w valTy hn hxs calDrop.toEvalFn
    have hCtorNm : constructorName [("V", valTy)] (.named "Lists::Node" [pV]) =
        Aiur.Library.List.nodeEnumName valTy := by
      simp [constructorName, Aiur.Library.List.nodeEnumName, pV, Ty.subst, Ty.toCore]
    have hInstOpt : instanceName [("V", valTy)] "Options::Option" (some [pV]) =
        optionEnumName valTy := by
      simp [instanceName, optionEnumName, pV, Ty.subst]
    generalize hys : xs.drop n = ys at hdrop
    rw [← list_drop_match_getElem? xs n, hys]
    cases hdrop with
    | nil hcell =>
      obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
      rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
      · simp [World.matchPattern, matchPatternWith, hCtorNm,
          matchListWith, bind, Except.bind, pure, Except.pure] at hm1
        subst hm1
        obtain ⟨rfl, rfl⟩ := evalExprN_construct0_inv evArm
        rw [hInstOpt]
        exact ⟨ext, .none⟩
      · exfalso
        simp [World.matchPattern, matchPatternWith, hCtorNm,
          matchListWith, bind, Except.bind, pure, Except.pure] at hno1
    | cons hcell hhead _ =>
      obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
      rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
      · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
        · simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm2
          subst hm2
          obtain ⟨vv, evv, rfl⟩ := evalExprN_construct1_inv evArm
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evv
          rw [hInstOpt]
          exact ⟨ext, .some hhead⟩
        · exfalso
          simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hno2

/-- Operational soundness of `ContainerPrim::idx_lookup_or_default<V>`. -/
theorem eval_idx_lookup_or_default {α : Type*} (fc : FieldCompatible F) (w : ContainerPrimWorld world)
    (valTy : Aiur.Generic.Ty) {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    {xs : List α} {n : Nat} (hn : n < 2 ^ 57) {dVal : α} {p vd r : SourceValue F} {h h' : Heap F}
    (hxs : Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h xs p)
    (hd : R h dVal vd)
    (ev : EvalFn world (genericFnSym "ContainerPrim::idx_lookup_or_default" valTy)
      [p, .field (n : F), vd] h r h') :
    Heap.Extends h h' ∧ R h' (xs[n]?.getD dVal) r := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpIdxLookupOrDefaultBody, matchE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, cpQual] at body
  cases body with
  | matchValue evLoad hsel evArm =>
    obtain ⟨vdrop, evDrop, hld⟩ := evalExprN_load_inv evLoad
    obtain ⟨_, vp', vidx', _, _, _, evp', evidx', calDrop⟩ := evalExprN_gcall2_inv evDrop
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evidx'
    have hInstDrop : instanceName [("V", valTy)] "ContainerPrim::idx_drop" (some [pV]) =
        genericFnSym "ContainerPrim::idx_drop" valTy := by
      simp [instanceName, genericFnSym, pV, Ty.subst]
    rw [hInstDrop] at calDrop
    obtain ⟨ext, hdrop⟩ := eval_idx_drop fc w valTy hn hxs calDrop.toEvalFn
    have hCtorNm : constructorName [("V", valTy)] (.named "Lists::Node" [pV]) =
        Aiur.Library.List.nodeEnumName valTy := by
      simp [constructorName, Aiur.Library.List.nodeEnumName, pV, Ty.subst, Ty.toCore]
    generalize hys : xs.drop n = ys at hdrop
    rw [← list_drop_match_getElem? xs n, hys]
    cases hdrop with
    | nil hcell =>
      obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
      rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
      · simp [World.matchPattern, matchPatternWith, hCtorNm,
          matchListWith, bind, Except.bind, pure, Except.pure] at hm1
        subst hm1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evArm
        exact ⟨ext, hR ext hd⟩
      · exfalso
        simp [World.matchPattern, matchPatternWith, hCtorNm,
          matchListWith, bind, Except.bind, pure, Except.pure] at hno1
    | cons hcell hhead _ =>
      obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
      rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
      · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
        · simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm2
          subst hm2
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evArm
          exact ⟨ext, hhead⟩
        · exfalso
          simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hno2

/-! ### 16-Way Static Radix `Idx16Table` Operational Soundness -/

theorem eval_idx16_empty {α : Type*} (w : ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world (genericFnSym "ContainerPrim::idx16_empty" valTy) [] h r h') :
    Heap.Extends h h' ∧ RepIdx16Tree (idx16NodeEnum valTy) R h' .empty r := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpIdx16EmptyBody, Aiur.Generic.Expr.map, List.map, cpQual] at body
  obtain ⟨vc, _, evC, rfl, rfl⟩ := evalExprN_store_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_construct0_inv evC
  have hInst : instanceName [("V", valTy)] "ContainerPrim::Idx16Node" (some [pV]) =
      idx16NodeEnum valTy := by
    simp [instanceName, idx16NodeEnum, pV, Ty.subst]
  simp only [Value.type, hInst]
  exact ⟨Heap.Extends.snoc _ _, .empty (by simp)⟩

private theorem eval_idx16_get_go_N {α : Type*} (fc : FieldCompatible F)
    (w : ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} :
    ∀ (d : Nat) {pref : Nat → Nat} {depth q : Nat} {t : Idx16Tree α}
      {p r : SourceValue F} {h h' : Heap F},
      Idx16Tree.Wf pref depth t → q < 65536 →
      RepIdx16Tree (idx16NodeEnum valTy) R h t p →
      EvalFnN world d (genericFnSym "ContainerPrim::idx16_get_go" valTy)
        [p, .field (q : F), bv (UInt8.ofNat (q % 256)), bv (UInt8.ofNat ((q / 256) % 256)),
         .field (depth : F)] h r h' →
      h' = h ∧ RepOption (optionEnumName valTy) R h (t.getGo q depth) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro pref depth q t p r h h' hwf hq ht evN
    obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
    simp only [cpIdx16GetGoBody, matchE, letE, vE, subE, addE, litE, callE, idx16NodeTy, idx16PtrTy,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, cpQual,
      Nat.cast_zero, Nat.cast_one] at body
    have hCtorNm : constructorName [("V", valTy)] (.named "ContainerPrim::Idx16Node" [pV]) =
        idx16NodeEnum valTy := by
      simp [constructorName, idx16NodeEnum, pV, Ty.subst, Ty.toCore]
    have hInstOpt : instanceName [("V", valTy)] "Options::Option" (some [pV]) =
        optionEnumName valTy := by
      simp [instanceName, optionEnumName, pV, Ty.subst]
    cases body with
    | matchValue evLoad hsel evArm =>
      obtain ⟨vp', evp', hld⟩ := evalExprN_load_inv evLoad
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
      cases t with
      | empty =>
        obtain ⟨addr, rfl, hcell⟩ := ht
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
        · simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm1
          subst hm1
          obtain ⟨rfl, rfl⟩ := evalExprN_construct0_inv evArm
          rw [hInstOpt, Idx16Tree.getGo]
          exact ⟨rfl, .none⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hno1
      | leaf ek evVal =>
        obtain ⟨addr, vev, rfl, hcell, hek, hvev⟩ := ht
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
        · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
          · simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hm2
            subst hm2
            obtain ⟨vsub, _, evSub, hcase⟩ := evalExprN_match_lit_wild_types_inv evArm
            obtain ⟨vek', vq', _, evek', evq', ops⟩ := evalExprN_binary_inv evSub
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evek'
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq'
            obtain rfl := binop_sub ops
            rw [Idx16Tree.getGo]
            rcases hcase with ⟨hz, evSome⟩ | ⟨hne, evNone⟩
            · have hsub0 : (ek : F) - (q : F) = 0 := Value.field.inj hz
              have hekq : ek = q := (fc.sub_eq_zero_iff (by omega) (by omega)).mp hsub0
              obtain ⟨vv, evv, rfl⟩ := evalExprN_construct1_inv evSome
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evv
              rw [hInstOpt]; simp [hekq, hvev, RepOption.some]
            · have hne' : ek ≠ q := fun heq => hne (by rw [heq, sub_self])
              obtain ⟨rfl, rfl⟩ := evalExprN_construct0_inv evNone
              rw [hInstOpt]; simp [hne', RepOption.none]
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno2
      | branch cs =>
        obtain ⟨addr, vqs, rfl, hcell, hbr⟩ := ht
        change RepBranch16 (.ptr (.enum (idx16NodeEnum valTy)))
          (RepIdx16Tree (idx16NodeEnum valTy) R) h cs vqs at hbr
        obtain ⟨hd4, hwfCs⟩ := hwf
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
        · rcases selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm2
          · rcases selectArm_cons_inv hsel3 with ⟨hm3, rfl⟩ | ⟨hno3, _⟩
            · simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hm3
              subst hm3
              obtain ⟨vnib, _, evNib, k1⟩ := evalExprN_let_bind_inv evArm
              obtain ⟨_, vb0', vb1', vdep', _, _, _, _, evb0', evb1', evdep', calNib⟩ :=
                evalExprN_gcall3_inv evNib
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evdep'
              have hInstNib : instanceName [("V", valTy)] "ContainerPrim::nibble_bits" (some []) =
                  "ContainerPrim::nibble_bits" := by simp [instanceName, Instance.symbol]
              rw [hInstNib] at calNib
              obtain ⟨rfl, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hnibEq, rfl⟩ :=
                eval_nibble_bits fc w hd4 calNib.toEvalFn
              obtain ⟨vch, _, evPick, k2⟩ := evalExprN_let_bind_inv k1
              obtain ⟨_, vqs', vnib', _, _, _, evqs', evnib', calPick⟩ := evalExprN_gcall2_inv evPick
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqs'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evnib'
              have hInstPick : instanceName [("V", valTy)] "ContainerPrim::branch_pick"
                  (some [.ptr (.named "ContainerPrim::Idx16Node" [pV])]) =
                  genericFnSym "ContainerPrim::branch_pick"
                    (.ptr (.named "ContainerPrim::Idx16Node" [valTy])) := by
                simp [instanceName, genericFnSym, pV, Ty.subst]
              rw [hInstPick] at calPick
              obtain ⟨rfl, hch⟩ := eval_branch_pick w _ hc0 hc1 hc2 hc3 hbr calPick.toEvalFn
              obtain ⟨d', vch', vq', vb0'', vb1'', vdep'', _, _, _, _, _, hlt,
                evch', evq', evb0'', evb1'', evdep'', calRec⟩ := evalExprN_gcall5_inv k2
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evch'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0''
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1''
              obtain ⟨vd', v1', _, evd', ev1', opa⟩ := evalExprN_binary_inv evdep''
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evd'
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1'
              obtain rfl := binop_add opa
              have hInstRec : instanceName [("V", valTy)] "ContainerPrim::idx16_get_go" (some [pV]) =
                  genericFnSym "ContainerPrim::idx16_get_go" valTy := by
                simp [instanceName, genericFnSym, pV, Ty.subst]
              rw [hInstRec, show (depth : F) + 1 = ((depth + 1 : Nat) : F) by push_cast; ring] at calRec
              have hIdxEq : (⟨c0 + 2 * c1 + 4 * c2 + 8 * c3, by omega⟩ : Fin 16) =
                  ⟨nibbleU16 q depth, nibbleU16_lt16 q depth⟩ := Fin.ext hnibEq
              rw [hIdxEq] at hch
              obtain ⟨rfl, hres⟩ := ih d' hlt (hwfCs _) hq hch calRec
              refine ⟨rfl, ?_⟩
              rw [Idx16Tree.getGo]; simp only [hd4, ↓reduceDIte]
              exact hres
            · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hno3

/-- Operational soundness of `ContainerPrim::idx16_get<V>`. -/
theorem eval_idx16_get {α : Type*} (fc : FieldCompatible F) (w : ContainerPrimWorld world)
    (valTy : Aiur.Generic.Ty) {R : Heap F → α → SourceValue F → Prop}
    {pref : Nat → Nat} {t : Idx16Tree α} {p vq r : SourceValue F} {h h' : Heap F}
    (hwf : Idx16Tree.Wf pref 0 t) (ht : RepIdx16Tree (idx16NodeEnum valTy) R h t p)
    (ev : EvalFn world (genericFnSym "ContainerPrim::idx16_get" valTy) [p, vq] h r h') :
    h' = h ∧ ∃ q : Nat, q < 65536 ∧ vq = .field (q : F) ∧
      RepOption (optionEnumName valTy) R h (t.get q) r := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpIdx16GetBody, vE, litE, callE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, cpQual, Nat.cast_zero] at body
  obtain ⟨vb0, vb1, _, evSp, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨_, vq', _, _, evq', calSp⟩ := evalExprN_gcall1_inv evSp
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq'
  have hInstSp : instanceName [("V", valTy)] "ContainerPrim::split_u16" (some []) =
      "ContainerPrim::split_u16" := by simp [instanceName, Instance.symbol]
  rw [hInstSp] at calSp
  obtain ⟨rfl, q, hq, rfl, htup⟩ := eval_split_u16 w calSp.toEvalFn
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup
  obtain ⟨rfl, rfl⟩ := htup
  obtain ⟨_, vp', vq'', vb0', vb1', v0', _, _, _, _, _, _, evp', evq'', evb0', evb1', ev0', calGo⟩ :=
    evalExprN_gcall5_inv k1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq''
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0'
  have hInstGo : instanceName [("V", valTy)] "ContainerPrim::idx16_get_go" (some [pV]) =
      genericFnSym "ContainerPrim::idx16_get_go" valTy := by
    simp [instanceName, genericFnSym, pV, Ty.subst]
  rw [hInstGo] at calGo
  obtain ⟨rfl, hres⟩ := eval_idx16_get_go_N fc w valTy _ hwf hq ht (by simpa using calGo)
  exact ⟨rfl, q, hq, rfl, hres⟩

private theorem eval_idx16_mk_branch {α : Type*} (fc : FieldCompatible F)
    (w : ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    {ek depth : Nat} (hek : ek < 65536) (hd : depth < 4)
    {evVal : α} {vev r : SourceValue F} {h h' : Heap F}
    (hvev : R h evVal vev)
    (ev : EvalFn world (genericFnSym "ContainerPrim::idx16_mk_branch" valTy)
      [.field (ek : F), vev, bv (UInt8.ofNat (ek % 256)), bv (UInt8.ofNat ((ek / 256) % 256)),
       .field (depth : F)] h r h') :
    Heap.Extends h h' ∧
    RepBranch16 (.ptr (.enum (idx16NodeEnum valTy))) (RepIdx16Tree (idx16NodeEnum valTy) R) h'
      (fun i : Fin 16 => if i.1 = nibbleU16 ek depth then .leaf ek evVal else .empty) r := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpIdx16MkBranchBody, letE, vE, callE, idx16PtrTy, idx16NodeTy, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map, cpQual] at body
  have hInstN : instanceName [("V", valTy)] "ContainerPrim::Idx16Node" (some [pV]) =
      idx16NodeEnum valTy := by simp [instanceName, idx16NodeEnum, pV, Ty.subst]
  obtain ⟨ve, _, evE, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨vce, h0, evCE, rfl, rfl⟩ := evalExprN_store_inv evE
  obtain ⟨rfl, hh0⟩ := evalExprN_construct0_inv evCE
  subst h0
  simp only [Value.type, hInstN] at k1
  let h1 : Heap F := h ++ [.construct (idx16NodeEnum valTy) "Empty" []]
  have ext1 : Heap.Extends h h1 := Heap.Extends.snoc _ _
  have hEmptyRep : RepIdx16Tree (idx16NodeEnum valTy) R h1 .empty
      (.ptr (.enum (idx16NodeEnum valTy)) h.length) := .empty (by simp [h1])
  obtain ⟨veq, _, evEq, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨vqa, h1', evQA, rfl, rfl⟩ := evalExprN_store_inv evEq
  obtain ⟨a0, a1, a2, a3, _, _, _, ea0, ea1, ea2, ea3, rfl⟩ := evalExprN_array4_inv evQA
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ea0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ea1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ea2
  obtain ⟨rfl, hh1⟩ := evalExprN_var_eq (by simp; rfl) ea3
  subst h1'
  let pEmpty : SourceValue F := .ptr (.enum (idx16NodeEnum valTy)) h.length
  let h2 : Heap F := h1 ++ [.tuple [pEmpty, pEmpty, pEmpty, pEmpty]]
  have ext2 : Heap.Extends h h2 := ext1.trans (Heap.Extends.snoc _ _)
  have hEmptyRep2 : RepIdx16Tree (idx16NodeEnum valTy) R h2 .empty pEmpty :=
    hEmptyRep.mono hR (Heap.Extends.snoc _ _)
  have hQuadType : (Value.tuple [pEmpty, pEmpty, pEmpty, pEmpty] : SourceValue F).type =
      quadCoreTy (.ptr (.enum (idx16NodeEnum valTy))) := by
    simp [pEmpty, Value.type, quadCoreTy]
  have hEqQuad : RepQuad4Ptr (.ptr (.enum (idx16NodeEnum valTy)))
      (RepIdx16Tree (idx16NodeEnum valTy) R) h2 (fun _ => .empty)
      (.ptr (quadCoreTy (.ptr (.enum (idx16NodeEnum valTy)))) h1.length) :=
    ⟨h1.length, pEmpty, pEmpty, pEmpty, pEmpty, rfl, by simp [h2],
      by simp [pEmpty, Value.type], by simp [pEmpty, Value.type],
      by simp [pEmpty, Value.type], by simp [pEmpty, Value.type],
      hEmptyRep2, hEmptyRep2, hEmptyRep2, hEmptyRep2⟩
  change EvalExprN world _ [("V", valTy)]
    (("eq", Value.ptr (Value.tuple [pEmpty, pEmpty, pEmpty, pEmpty]).type h1.length) :: _)
    _ h2 r h' at k2
  rw [hQuadType] at k2
  obtain ⟨vnib, _, evNib, k3⟩ := evalExprN_let_bind_inv k2
  obtain ⟨_, vb0', vb1', vd', _, _, _, _, evb0', evb1', evd', calNib⟩ := evalExprN_gcall3_inv evNib
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evd'
  have hInstNib : instanceName [("V", valTy)] "ContainerPrim::nibble_bits" (some []) =
      "ContainerPrim::nibble_bits" := by simp [instanceName, Instance.symbol]
  rw [hInstNib] at calNib
  obtain ⟨rfl, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hnibEq, rfl⟩ :=
    eval_nibble_bits fc w hd calNib.toEvalFn
  obtain ⟨_, vqs, vnib', vleaf, _, _, _, _, evqs, evnib', evleaf, calSet⟩ := evalExprN_gcall3_inv k3
  obtain ⟨q0, q1, q2, q3, _, _, _, eq0, eq1, eq2, eq3, rfl⟩ := evalExprN_array4_inv evqs
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eq0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eq1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eq2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eq3
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evnib'
  obtain ⟨vlf, h2', evLF, rfl, rfl⟩ := evalExprN_store_inv evleaf
  obtain ⟨vk', vv', _, evk', evv', rfl⟩ := evalExprN_construct2_inv evLF
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evk'
  obtain ⟨rfl, hh2⟩ := evalExprN_var_eq (by simp; rfl) evv'
  subst h2'
  simp only [Value.type, hInstN] at calSet
  let h3 : Heap F := h2 ++ [.construct (idx16NodeEnum valTy) "Leaf" [.field (ek : F), vev]]
  have ext3 : Heap.Extends h h3 := ext2.trans (Heap.Extends.snoc _ _)
  have hLeafRep : RepIdx16Tree (idx16NodeEnum valTy) R h3 (.leaf ek evVal)
      (.ptr (.enum (idx16NodeEnum valTy)) h2.length) :=
    .leaf (by simp [h3]) hek (hR ext3 hvev)
  have hEqQuad3 := hEqQuad.mono (repIdx16Tree_heapMono₂ _ hR) (Heap.Extends.snoc h2 (.construct (idx16NodeEnum valTy) "Leaf" [.field (ek : F), vev]))
  have hBrEmpty : RepBranch16 (.ptr (.enum (idx16NodeEnum valTy)))
      (RepIdx16Tree (idx16NodeEnum valTy) R) h3 (fun _ => .empty)
      (.tuple [.ptr (quadCoreTy (.ptr (.enum (idx16NodeEnum valTy)))) h1.length,
               .ptr (quadCoreTy (.ptr (.enum (idx16NodeEnum valTy)))) h1.length,
               .ptr (quadCoreTy (.ptr (.enum (idx16NodeEnum valTy)))) h1.length,
               .ptr (quadCoreTy (.ptr (.enum (idx16NodeEnum valTy)))) h1.length]) :=
    ⟨_, _, _, _, rfl, hEqQuad3, hEqQuad3, hEqQuad3, hEqQuad3⟩
  have hInstBS : instanceName [("V", valTy)] "ContainerPrim::branch_set"
      (some [.ptr (.named "ContainerPrim::Idx16Node" [pV])]) =
      genericFnSym "ContainerPrim::branch_set" (.ptr (.named "ContainerPrim::Idx16Node" [valTy])) := by
    simp [instanceName, genericFnSym, pV, Ty.subst]
  rw [hInstBS] at calSet
  obtain ⟨ext4, hbr⟩ := eval_branch_set w _ (repIdx16Tree_heapMono₂ _ hR)
    hc0 hc1 hc2 hc3 hBrEmpty (by simp [Value.type]) hLeafRep calSet.toEvalFn
  rw [hnibEq] at hbr
  exact ⟨ext3.trans ext4, hbr⟩

private theorem eval_idx16_set_go_N {α : Type*} (fc : FieldCompatible F)
    (w : ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R) :
    ∀ (d : Nat) {pref : Nat → Nat} {depth k : Nat} {val : α} {t : Idx16Tree α}
      {p vv r : SourceValue F} {h h' : Heap F},
      Idx16Tree.Wf pref depth t → depth ≤ 4 → k < 65536 →
      (∀ i < depth, nibbleU16 k i = pref i) →
      RepIdx16Tree (idx16NodeEnum valTy) R h t p → R h val vv →
      EvalFnN world d (genericFnSym "ContainerPrim::idx16_set_go" valTy)
        [p, .field (k : F), vv, bv (UInt8.ofNat (k % 256)), bv (UInt8.ofNat ((k / 256) % 256)),
         .field (depth : F)] h r h' →
      ∃ t', Heap.Extends h h' ∧ RepIdx16Tree (idx16NodeEnum valTy) R h' t' r ∧
        Idx16Tree.Wf pref depth t' ∧
        ∀ q < 65536, (∀ i < depth, nibbleU16 q i = pref i) →
          t'.getGo q depth = if q = k then some val else t.getGo q depth := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro pref depth k val t p vv r h h' hwf hdLe hk hpref ht hvv evN
    obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
    simp only [cpIdx16SetGoBody, matchE, letE, vE, subE, addE, litE, callE, idx16NodeTy, idx16PtrTy,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, cpQual,
      Nat.cast_zero, Nat.cast_one] at body
    have hCtorNm : constructorName [("V", valTy)] (.named "ContainerPrim::Idx16Node" [pV]) =
        idx16NodeEnum valTy := by
      simp [constructorName, idx16NodeEnum, pV, Ty.subst, Ty.toCore]
    have hInstN : instanceName [("V", valTy)] "ContainerPrim::Idx16Node" (some [pV]) =
        idx16NodeEnum valTy := by simp [instanceName, idx16NodeEnum, pV, Ty.subst]
    cases body with
    | matchValue evLoad hsel evArm =>
      obtain ⟨vp', evp', hld⟩ := evalExprN_load_inv evLoad
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
      cases t with
      | empty =>
        obtain ⟨addr, rfl, hcell⟩ := ht
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
        · simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm1
          subst hm1
          obtain ⟨vc, h0, evC, rfl, rfl⟩ := evalExprN_store_inv evArm
          obtain ⟨vk', vv', ha, evk', evv', rfl⟩ := evalExprN_construct2_inv evC
          obtain ⟨rfl, hha⟩ := evalExprN_var_eq (by simp; rfl) evk'; subst ha
          obtain ⟨rfl, hh0⟩ := evalExprN_var_eq (by simp; rfl) evv'; subst h0
          simp only [Value.type, hInstN]
          have ext := Heap.Extends.snoc h (.construct (idx16NodeEnum valTy) "Leaf" [.field (k : F), vv])
          refine ⟨.leaf k val, ext, .leaf (by simp) hk (hR ext hvv), ⟨hdLe, hk, hpref⟩, ?_⟩
          intro q _ _
          by_cases hqk : q = k
          · subst hqk; simp [Idx16Tree.getGo]
          · have hkq : k ≠ q := Ne.symm hqk; simp [Idx16Tree.getGo, hqk, hkq]
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hno1
      | leaf ek evVal =>
        obtain ⟨addr, vev, rfl, hcell, hek, hvev⟩ := ht
        obtain ⟨_, _, hprefEk⟩ := hwf
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
        · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
          · simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hm2
            subst hm2
            obtain ⟨vsub, _, evSub, hcase⟩ := evalExprN_match_lit_wild_types_inv evArm
            obtain ⟨vek', vk', _, evek', evk', ops⟩ := evalExprN_binary_inv evSub
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evek'
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evk'
            obtain rfl := binop_sub ops
            rcases hcase with ⟨hz, evSame⟩ | ⟨hne, evSplit⟩
            · have hekk : ek = k := (fc.sub_eq_zero_iff (by omega) (by omega)).mp (Value.field.inj hz)
              obtain ⟨vc, h0, evC, rfl, rfl⟩ := evalExprN_store_inv evSame
              obtain ⟨vk'', vv'', ha, evk'', evv'', rfl⟩ := evalExprN_construct2_inv evC
              obtain ⟨rfl, hha⟩ := evalExprN_var_eq (by simp; rfl) evk''; subst ha
              obtain ⟨rfl, hh0⟩ := evalExprN_var_eq (by simp; rfl) evv''; subst h0
              simp only [Value.type, hInstN]
              have ext := Heap.Extends.snoc h (.construct (idx16NodeEnum valTy) "Leaf" [.field (k : F), vv])
              refine ⟨.leaf k val, ext, .leaf (by simp) hk (hR ext hvv), ⟨hdLe, hk, hpref⟩, ?_⟩
              intro q _ _
              by_cases hqk : q = k
              · subst hqk; simp [Idx16Tree.getGo]
              · have hkq : k ≠ q := Ne.symm hqk; simp [Idx16Tree.getGo, hqk, hkq, hekk]
            · have hne' : ek ≠ k := fun heq => hne (by rw [heq, sub_self])
              have hd4 : depth < 4 := by
                by_contra hge
                have hdEq : depth = 4 := by omega
                subst hdEq
                exact hne' (eq_of_nibbleU16_eq hek hk
                  ((hprefEk 0 (by omega)).trans (hpref 0 (by omega)).symm)
                  ((hprefEk 1 (by omega)).trans (hpref 1 (by omega)).symm)
                  ((hprefEk 2 (by omega)).trans (hpref 2 (by omega)).symm)
                  ((hprefEk 3 (by omega)).trans (hpref 3 (by omega)).symm))
              -- Invert call to `idx16_split_leaf`
              obtain ⟨d1, x0, x1, x2, x3, x4, x5, x6, _, _, _, _, _, _, _, hlt1,
                e0, e1, e2, e3, e4, e5, e6, calSplit⟩ := evalExprN_gcall7_inv evSplit
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e0
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e1
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e2
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e3
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e4
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e5
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e6
              have hInstSpl : instanceName [("V", valTy)] "ContainerPrim::idx16_split_leaf" (some [pV]) =
                  genericFnSym "ContainerPrim::idx16_split_leaf" valTy := by
                simp [instanceName, genericFnSym, pV, Ty.subst]
              rw [hInstSpl] at calSplit
              obtain ⟨_, splBody⟩ := cpGenFnN_inv w calSplit (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
              simp only [cpIdx16SplitLeafBody, letE, vE, callE, Aiur.Generic.Expr.map,
                Aiur.Generic.Pattern.map, List.map, cpQual] at splBody
              obtain ⟨veb0, veb1, _, evSpEk, s1⟩ := evalExprN_let_tuple2_inv splBody
              obtain ⟨_, vek'', _, _, evek'', calSpEk⟩ := evalExprN_gcall1_inv evSpEk
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evek''
              have hInstSp : instanceName [("V", valTy)] "ContainerPrim::split_u16" (some []) =
                  "ContainerPrim::split_u16" := by simp [instanceName, Instance.symbol]
              rw [hInstSp] at calSpEk
              obtain ⟨rfl, ek', hek', hfeq, htup⟩ := eval_split_u16 w calSpEk.toEvalFn
              have hekEq : ek' = ek := fc.natCast_inj (by omega) (by omega) (Value.field.inj hfeq).symm
              subst ek'
              simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup
              obtain ⟨rfl, rfl⟩ := htup
              obtain ⟨vqs, hMk, evMk, s2⟩ := evalExprN_let_bind_inv s1
              obtain ⟨_, y0, y1, y2, y3, y4, _, _, _, _, _, _, ey0, ey1, ey2, ey3, ey4, calMk⟩ :=
                evalExprN_gcall5_inv evMk
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ey0
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ey1
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ey2
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ey3
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ey4
              have hInstMk : instanceName [("V", valTy)] "ContainerPrim::idx16_mk_branch" (some [pV]) =
                  genericFnSym "ContainerPrim::idx16_mk_branch" valTy := by
                simp [instanceName, genericFnSym, pV, Ty.subst]
              rw [hInstMk] at calMk
              obtain ⟨ext1, hbr⟩ := eval_idx16_mk_branch fc w valTy hR hek hd4 hvev calMk.toEvalFn
              obtain ⟨d2, z0, z1, z2, z3, z4, z5, _, _, _, _, _, _, hlt2,
                ez0, ez1, ez2, ez3, ez4, ez5, calRec⟩ := evalExprN_gcall6_inv s2
              obtain ⟨vcBr, hBr, evCBr, rfl, rfl⟩ := evalExprN_store_inv ez0
              obtain ⟨vqs', evqs', rfl⟩ := evalExprN_construct1_inv evCBr
              obtain ⟨rfl, hhBr⟩ := evalExprN_var_eq (by simp; rfl) evqs'; subst hBr
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ez1
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ez2
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ez3
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ez4
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ez5
              have hInstRec : instanceName [("V", valTy)] "ContainerPrim::idx16_set_go" (some [pV]) =
                  genericFnSym "ContainerPrim::idx16_set_go" valTy := by
                simp [instanceName, genericFnSym, pV, Ty.subst]
              simp only [Value.type, hInstN, hInstRec] at calRec
              have ext2 := ext1.trans (Heap.Extends.snoc hMk (.construct (idx16NodeEnum valTy) "Branch" [vqs]))
              let tBr : Idx16Tree α :=
                .branch fun i : Fin 16 => if i.1 = nibbleU16 ek depth then .leaf ek evVal else .empty
              have hBrRep : RepIdx16Tree (idx16NodeEnum valTy) R
                  (hMk ++ [.construct (idx16NodeEnum valTy) "Branch" [vqs]]) tBr
                  (.ptr (.enum (idx16NodeEnum valTy)) hMk.length) :=
                .branch (by simp)
                  (hbr.mono (repIdx16Tree_heapMono₂ _ hR)
                    (Heap.Extends.snoc hMk (.construct (idx16NodeEnum valTy) "Branch" [vqs])))
              obtain ⟨t', ext3, ht', hwf', hget'⟩ :=
                ih d2 (Nat.lt_trans hlt2 hlt1) (Idx16Tree.wf_mkBranch hd4 hek hprefEk)
                  hdLe hk hpref hBrRep (hR ext2 hvv) calRec
              refine ⟨t', ext2.trans ext3, ht', hwf', fun q hq hqp => ?_⟩
              rw [hget' q hq hqp, Idx16Tree.getGo_mkBranch hd4, Idx16Tree.getGo]
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno2
      | branch cs =>
        obtain ⟨addr, vqs, rfl, hcell, hbr⟩ := ht
        change RepBranch16 (.ptr (.enum (idx16NodeEnum valTy)))
          (RepIdx16Tree (idx16NodeEnum valTy) R) h cs vqs at hbr
        obtain ⟨hd4, hwfCs⟩ := hwf
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
        · rcases selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm2
          · rcases selectArm_cons_inv hsel3 with ⟨hm3, rfl⟩ | ⟨hno3, _⟩
            · simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hm3
              subst hm3
              obtain ⟨vnib, _, evNib, k1⟩ := evalExprN_let_bind_inv evArm
              obtain ⟨_, vb0', vb1', vd', _, _, _, _, evb0', evb1', evd', calNib⟩ :=
                evalExprN_gcall3_inv evNib
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evd'
              have hInstNib : instanceName [("V", valTy)] "ContainerPrim::nibble_bits" (some []) =
                  "ContainerPrim::nibble_bits" := by simp [instanceName, Instance.symbol]
              rw [hInstNib] at calNib
              obtain ⟨rfl, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hnibEq, rfl⟩ :=
                eval_nibble_bits fc w hd4 calNib.toEvalFn
              obtain ⟨vold, _, evPick, k2⟩ := evalExprN_let_bind_inv k1
              obtain ⟨_, vqs', vnib', _, _, _, evqs', evnib', calPick⟩ := evalExprN_gcall2_inv evPick
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqs'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evnib'
              have hInstPick : instanceName [("V", valTy)] "ContainerPrim::branch_pick"
                  (some [.ptr (.named "ContainerPrim::Idx16Node" [pV])]) =
                  genericFnSym "ContainerPrim::branch_pick"
                    (.ptr (.named "ContainerPrim::Idx16Node" [valTy])) := by
                simp [instanceName, genericFnSym, pV, Ty.subst]
              rw [hInstPick] at calPick
              obtain ⟨rfl, hold⟩ := eval_branch_pick w _ hc0 hc1 hc2 hc3 hbr calPick.toEvalFn
              let ik : Fin 16 := ⟨nibbleU16 k depth, nibbleU16_lt16 k depth⟩
              have hIdxEq : (⟨c0 + 2 * c1 + 4 * c2 + 8 * c3, by omega⟩ : Fin 16) = ik :=
                Fin.ext hnibEq
              rw [hIdxEq] at hold
              obtain ⟨vnew, _, evRec, k3⟩ := evalExprN_let_bind_inv k2
              obtain ⟨d', vo', vk', vv', vb0'', vb1'', vd'', _, _, _, _, _, _, hlt,
                evo', evk', evv', evb0'', evb1'', evd'', calRec⟩ := evalExprN_gcall6_inv evRec
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evk'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evv'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0''
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1''
              obtain ⟨vd1, v1', _, evd1, ev1', opa⟩ := evalExprN_binary_inv evd''
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evd1
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1'
              obtain rfl := binop_add opa
              have hInstRec : instanceName [("V", valTy)] "ContainerPrim::idx16_set_go" (some [pV]) =
                  genericFnSym "ContainerPrim::idx16_set_go" valTy := by
                simp [instanceName, genericFnSym, pV, Ty.subst]
              rw [hInstRec, show (depth : F) + 1 = ((depth + 1 : Nat) : F) by push_cast; ring] at calRec
              have hprefK1 : ∀ i < depth + 1, nibbleU16 k i = (if i = depth then ik.1 else pref i) := by
                intro i hi
                by_cases hid : i = depth
                · subst hid; simp [ik]
                · simp [hid, hpref i (by omega)]
              obtain ⟨c', ext1, hc', hwfC', hgetC'⟩ :=
                ih d' hlt (hwfCs ik) (by omega) hk hprefK1 hold hvv calRec
              obtain ⟨vcBr, _, evCBr, rfl, rfl⟩ := evalExprN_store_inv k3
              obtain ⟨vqsNew, evSet, rfl⟩ := evalExprN_construct1_inv evCBr
              obtain ⟨_, vqs'', vnib'', vnew', _, _, _, _, evqs'', evnib'', evnew', calSet⟩ :=
                evalExprN_gcall3_inv evSet
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqs''
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evnib''
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evnew'
              have hInstSet : instanceName [("V", valTy)] "ContainerPrim::branch_set"
                  (some [.ptr (.named "ContainerPrim::Idx16Node" [pV])]) =
                  genericFnSym "ContainerPrim::branch_set"
                    (.ptr (.named "ContainerPrim::Idx16Node" [valTy])) := by
                simp [instanceName, genericFnSym, pV, Ty.subst]
              rw [hInstSet] at calSet
              obtain ⟨ext2, hbrNew⟩ := eval_branch_set w _ (repIdx16Tree_heapMono₂ _ hR)
                hc0 hc1 hc2 hc3 (hbr.mono (repIdx16Tree_heapMono₂ _ hR) ext1)
                hc'.type_eq hc' calSet.toEvalFn
              simp only [Value.type, hInstN]
              rw [hnibEq] at hbrNew
              let cs' : Fin 16 → Idx16Tree α := fun i => if i.1 = ik.1 then c' else cs i
              have ext3 := (ext1.trans ext2).trans
                (Heap.Extends.snoc _ (.construct (idx16NodeEnum valTy) "Branch" [vqsNew]))
              refine ⟨.branch cs', ext3,
                .branch (by simp)
                  (hbrNew.mono (repIdx16Tree_heapMono₂ _ hR)
                    (Heap.Extends.snoc _ (.construct (idx16NodeEnum valTy) "Branch" [vqsNew]))),
                ⟨hd4, fun i => ?_⟩, fun q hq hqp => ?_⟩
              · by_cases hi : i.1 = ik.1
                · have hEqI : i = ik := Fin.ext hi
                  subst hEqI; simpa [cs'] using hwfC'
                · simp [cs', hi, hwfCs i]
              · rw [Idx16Tree.getGo, Idx16Tree.getGo]
                simp only [hd4, ↓reduceDIte]
                by_cases hqn : nibbleU16 q depth = ik.1
                · simp only [cs', hqn, ↓reduceIte]
                  have hqp1 : ∀ i < depth + 1, nibbleU16 q i = (if i = depth then ik.1 else pref i) := by
                    intro i hi
                    by_cases hid : i = depth
                    · subst hid; simp [hqn]
                    · simp [hid, hqp i (by omega)]
                  simpa only [Fin.eta] using hgetC' q hq hqp1
                · simp only [cs', hqn, ↓reduceIte]
                  have hqne : q ≠ k := fun heq => hqn (by rw [heq])
                  simp [hqne]
            · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hno3

/-- Operational soundness of `ContainerPrim::idx16_set<V>`. -/
theorem eval_idx16_set {α : Type*} (fc : FieldCompatible F) (w : ContainerPrimWorld world)
    (valTy : Aiur.Generic.Ty) {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    {pref : Nat → Nat} {t : Idx16Tree α} {val : α} {p vk vv r : SourceValue F} {h h' : Heap F}
    (hwf : Idx16Tree.Wf pref 0 t) (ht : RepIdx16Tree (idx16NodeEnum valTy) R h t p) (hvv : R h val vv)
    (ev : EvalFn world (genericFnSym "ContainerPrim::idx16_set" valTy) [p, vk, vv] h r h') :
    ∃ (k : Nat) (t' : Idx16Tree α), k < 65536 ∧ vk = .field (k : F) ∧ Heap.Extends h h' ∧
      RepIdx16Tree (idx16NodeEnum valTy) R h' t' r ∧ Idx16Tree.Wf pref 0 t' ∧
      ∀ q < 65536, t'.get q = if q = k then some val else t.get q := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpIdx16SetBody, vE, litE, callE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, cpQual, Nat.cast_zero] at body
  obtain ⟨vb0, vb1, _, evSp, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨_, vk', _, _, evk', calSp⟩ := evalExprN_gcall1_inv evSp
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evk'
  have hInstSp : instanceName [("V", valTy)] "ContainerPrim::split_u16" (some []) =
      "ContainerPrim::split_u16" := by simp [instanceName, Instance.symbol]
  rw [hInstSp] at calSp
  obtain ⟨rfl, k, hk, rfl, htup⟩ := eval_split_u16 w calSp.toEvalFn
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup
  obtain ⟨rfl, rfl⟩ := htup
  obtain ⟨_, vp', vk'', vv', vb0', vb1', v0', _, _, _, _, _, _, _,
    evp', evk'', evv', evb0', evb1', ev0', calGo⟩ := evalExprN_gcall6_inv k1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evk''
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evv'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0'
  have hInstGo : instanceName [("V", valTy)] "ContainerPrim::idx16_set_go" (some [pV]) =
      genericFnSym "ContainerPrim::idx16_set_go" valTy := by
    simp [instanceName, genericFnSym, pV, Ty.subst]
  rw [hInstGo] at calGo
  obtain ⟨t', ext, ht', hwf', hget'⟩ :=
    eval_idx16_set_go_N fc w valTy hR _ hwf (by omega) hk (fun _ hi => by omega) ht hvv (by simpa using calGo)
  exact ⟨k, t', hk, rfl, ext, ht', hwf', fun q hq => hget' q hq (fun _ hi => by omega)⟩

/-! ### 16-Way `FlatRadixMap` Operational Soundness (`bucket_*`, `addr_*`) -/

private theorem eval_bucket_find_N {α : Type*} (w : ContainerPrimWorld world)
    (valTy : Aiur.Generic.Ty) {R : Heap F → α → SourceValue F → Prop} :
    ∀ (d : Nat) {es : List (Aiur.Library.Bytes.Address × α)} {q : Aiur.Library.Bytes.Address}
      {pes pq r : SourceValue F} {h h' : Heap F},
      RepAddrBucket (addrBucketEnum valTy) R h es pes → AddrRefRel h q pq →
      EvalFnN world d (genericFnSym "ContainerPrim::bucket_find" valTy) [pes, pq] h r h' →
      h' = h ∧ RepOption (optionEnumName valTy) R h (bucketFind q es) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro es q pes pq r h h' hes hq evN
    obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
    simp only [cpBucketFindBody, matchE, vE, callE, addrBucketTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map, cpQual, Nat.cast_one] at body
    have hCtorNm : constructorName [("V", valTy)] (.named "ContainerPrim::AddrBucket" [pV]) =
        addrBucketEnum valTy := by
      simp [constructorName, addrBucketEnum, pV, Ty.subst, Ty.toCore]
    have hInstOpt : instanceName [("V", valTy)] "Options::Option" (some [pV]) =
        optionEnumName valTy := by simp [instanceName, optionEnumName, pV, Ty.subst]
    cases body with
    | matchValue evLoad hsel evArm =>
      obtain ⟨vp', evp', hld⟩ := evalExprN_load_inv evLoad
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
      cases hes with
      | nil hcell =>
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
        · simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm1
          subst hm1
          obtain ⟨rfl, rfl⟩ := evalExprN_construct0_inv evArm
          rw [hInstOpt]; exact ⟨rfl, .none⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hno1
      | @cons _ ek evVal rest vek vev vrest hcell hek hvev hrest =>
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
        · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
          · simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hm2
            subst hm2
            obtain ⟨veq, _, evEq, hcase⟩ := evalExprN_match_lit_wild_types_inv evArm
            obtain ⟨_, vek', vq', _, _, _, evek', evq', calEq⟩ := evalExprN_gcall2_inv evEq
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evek'
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq'
            have hInstEq : instanceName [("V", valTy)] "Bytes::address_eq" (some []) =
                "Bytes::address_eq" := by simp [instanceName, Instance.symbol]
            rw [hInstEq] at calEq
            obtain ⟨rfl, rfl⟩ := w.base.bytes_address_eq ek q vek pq _ _ _ hek hq calEq.toEvalFn
            unfold bucketFind
            rcases hcase with ⟨h1, evSome⟩ | ⟨hne, evRec⟩
            · have heq : ek = q := by
                by_contra h
                simp only [h, ↓reduceIte, Value.field.injEq] at h1
                exact zero_ne_one h1
              obtain ⟨vv, evv, rfl⟩ := evalExprN_construct1_inv evSome
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evv
              rw [hInstOpt]; simp [heq, hvev, RepOption.some]
            · have hne' : ek ≠ q := fun h => hne (by simp [h])
              obtain ⟨d', vr', vq'', _, _, hlt, evr', evq'', calRec⟩ := evalExprN_gcall2_inv evRec
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq''
              have hInstRec : instanceName [("V", valTy)] "ContainerPrim::bucket_find" (some [pV]) =
                  genericFnSym "ContainerPrim::bucket_find" valTy := by
                simp [instanceName, genericFnSym, pV, Ty.subst]
              rw [hInstRec] at calRec
              obtain ⟨rfl, hres⟩ := ih d' hlt hrest hq calRec
              simp [hne', hres]
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno2

private theorem eval_bucket_insert_N {α : Type*} (w : ContainerPrimWorld world)
    (valTy : Aiur.Generic.Ty) {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R) :
    ∀ (d : Nat) {es : List (Aiur.Library.Bytes.Address × α)}
      {k : Aiur.Library.Bytes.Address} {val : α}
      {pes pk pv r : SourceValue F} {h h' : Heap F},
      RepAddrBucket (addrBucketEnum valTy) R h es pes → AddrRefRel h k pk → R h val pv →
      EvalFnN world d (genericFnSym "ContainerPrim::bucket_insert" valTy) [pes, pk, pv] h r h' →
      Heap.Extends h h' ∧
      RepAddrBucket (addrBucketEnum valTy) R h' (bucketInsert k val es) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro es k val pes pk pv r h h' hes hk hval evN
    obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
    simp only [cpBucketInsertBody, matchE, vE, callE, addrBucketTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map, cpQual, Nat.cast_one] at body
    have hCtorNm : constructorName [("V", valTy)] (.named "ContainerPrim::AddrBucket" [pV]) =
        addrBucketEnum valTy := by
      simp [constructorName, addrBucketEnum, pV, Ty.subst, Ty.toCore]
    have hInstB : instanceName [("V", valTy)] "ContainerPrim::AddrBucket" (some [pV]) =
        addrBucketEnum valTy := by simp [instanceName, addrBucketEnum, pV, Ty.subst]
    cases body with
    | matchValue evLoad hsel evArm =>
      obtain ⟨vp', evp', hld⟩ := evalExprN_load_inv evLoad
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
      cases hes with
      | nil hcell =>
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
        · simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm1
          subst hm1
          obtain ⟨vc1, _, evC1, rfl, rfl⟩ := evalExprN_store_inv evArm
          obtain ⟨vk', vv', vnil, ha, hb, evk', evv', evnil, rfl⟩ := evalExprN_construct3_inv evC1
          obtain ⟨rfl, hha⟩ := evalExprN_var_eq (by simp; rfl) evk'; subst ha
          obtain ⟨rfl, hhb⟩ := evalExprN_var_eq (by simp; rfl) evv'; subst hb
          obtain ⟨vc0, h0, evC0, rfl, rfl⟩ := evalExprN_store_inv evnil
          obtain ⟨rfl, hh0⟩ := evalExprN_construct0_inv evC0; subst h0
          simp only [Value.type, hInstB]
          let h1 : Heap F := h ++ [.construct (addrBucketEnum valTy) "Nil" []]
          let h2 : Heap F := h1 ++ [.construct (addrBucketEnum valTy) "Cons"
            [pk, pv, .ptr (.enum (addrBucketEnum valTy)) h.length]]
          have ext1 : Heap.Extends h h1 := Heap.Extends.snoc _ _
          have ext2 : Heap.Extends h h2 := ext1.trans (Heap.Extends.snoc _ _)
          have hNilRep : RepAddrBucket (addrBucketEnum valTy) R h1 []
              (.ptr (.enum (addrBucketEnum valTy)) h.length) := .nil (by simp [h1])
          have hConsRep : RepAddrBucket (addrBucketEnum valTy) R h2 [(k, val)]
              (.ptr (.enum (addrBucketEnum valTy)) h1.length) :=
            .cons (by simp [h2]) (addrRefRel_mono ext2 hk) (hR ext2 hval)
              (hNilRep.mono hR (Heap.Extends.snoc _ _))
          exact ⟨ext2, hConsRep⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hno1
      | @cons _ ek evVal rest vek vev vrest hcell hek hvev hrest =>
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
        · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
          · simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hm2
            subst hm2
            obtain ⟨veq, hEq, evEq, hcase⟩ := evalExprN_match_lit_wild_types_inv evArm
            obtain ⟨_, vek', vk', ha, hb, _, evek', evk', calEq⟩ := evalExprN_gcall2_inv evEq
            obtain ⟨rfl, hha⟩ := evalExprN_var_eq (by simp; rfl) evek'; subst ha
            obtain ⟨rfl, hhb⟩ := evalExprN_var_eq (by simp; rfl) evk'; subst hb
            have hInstEq : instanceName [("V", valTy)] "Bytes::address_eq" (some []) =
                "Bytes::address_eq" := by simp [instanceName, Instance.symbol]
            rw [hInstEq] at calEq
            obtain ⟨rfl, hhEq⟩ := w.base.bytes_address_eq ek k vek pk _ _ _ hek hk calEq.toEvalFn
            subst hEq
            unfold bucketInsert
            rcases hcase with ⟨h1, evHit⟩ | ⟨hne, evMiss⟩
            · have heq : ek = k := by
                by_contra h
                simp only [h, ↓reduceIte, Value.field.injEq] at h1
                exact zero_ne_one h1
              obtain ⟨vc, h0, evC, rfl, rfl⟩ := evalExprN_store_inv evHit
              obtain ⟨vk'', vv'', vr'', ha, hb, evk'', evv'', evr'', rfl⟩ := evalExprN_construct3_inv evC
              obtain ⟨rfl, hha⟩ := evalExprN_var_eq (by simp; rfl) evk''; subst ha
              obtain ⟨rfl, hhb⟩ := evalExprN_var_eq (by simp; rfl) evv''; subst hb
              obtain ⟨rfl, hh0⟩ := evalExprN_var_eq (by simp; rfl) evr''; subst h0
              simp only [Value.type, hInstB, heq, ↓reduceIte]
              have ext := Heap.Extends.snoc h (.construct (addrBucketEnum valTy) "Cons" [pk, pv, vrest])
              exact ⟨ext, .cons (by simp) (addrRefRel_mono ext hk) (hR ext hval) (hrest.mono hR ext)⟩
            · have hne' : ek ≠ k := fun h => hne (by simp [h])
              obtain ⟨vc, _, evC, rfl, rfl⟩ := evalExprN_store_inv evMiss
              obtain ⟨vek'', vev'', vnewR, _, _, evek'', evev'', evRec, rfl⟩ := evalExprN_construct3_inv evC
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evek''
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evev''
              obtain ⟨d', vr', vk'', vv'', _, _, _, hlt, evr', evk'', evv'', calRec⟩ :=
                evalExprN_gcall3_inv evRec
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evk''
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evv''
              have hInstRec : instanceName [("V", valTy)] "ContainerPrim::bucket_insert" (some [pV]) =
                  genericFnSym "ContainerPrim::bucket_insert" valTy := by
                simp [instanceName, genericFnSym, pV, Ty.subst]
              rw [hInstRec] at calRec
              obtain ⟨ext1, hnewR⟩ := ih d' hlt hrest hk hval calRec
              simp only [Value.type, hInstB, hne', ↓reduceIte]
              have ext2 := ext1.trans
                (Heap.Extends.snoc _ (.construct (addrBucketEnum valTy) "Cons" [vek, vev, vnewR]))
              exact ⟨ext2, .cons (by simp) (addrRefRel_mono ext2 hek) (hR ext2 hvev)
                (hnewR.mono hR (Heap.Extends.snoc _ (.construct (addrBucketEnum valTy) "Cons" [vek, vev, vnewR])))⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno2

/-- Operational soundness of `ContainerPrim::addr_empty<V>`. -/
theorem eval_addr_empty {α : Type*} (w : ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world (genericFnSym "ContainerPrim::addr_empty" valTy) [] h r h') :
    Heap.Extends h h' ∧
    RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h' .empty r := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpAddrEmptyBody, Aiur.Generic.Expr.map, List.map, cpQual] at body
  obtain ⟨vc, _, evC, rfl, rfl⟩ := evalExprN_store_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_construct0_inv evC
  have hInst : instanceName [("V", valTy)] "ContainerPrim::RadixNode" (some [pV]) =
      radixNodeEnum valTy := by simp [instanceName, radixNodeEnum, pV, Ty.subst]
  simp only [Value.type, hInst]
  exact ⟨Heap.Extends.snoc _ _, .empty (by simp)⟩

private theorem eval_addr_find_go_N {α : Type*} (fc : FieldCompatible F)
    (w : ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} :
    ∀ (d : Nat) {pref : Nat → Nat} {depth : Nat} {q : Aiur.Library.Bytes.Address}
      {t : RadixMap α} {p pq r : SourceValue F} {h h' : Heap F},
      RadixMap.Wf pref depth t →
      RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p →
      AddrRefRel h q pq →
      EvalFnN world d (genericFnSym "ContainerPrim::addr_find_go" valTy)
        [p, pq, bv q[0], bv q[1], .field (depth : F)] h r h' →
      h' = h ∧ RepOption (optionEnumName valTy) R h (t.findGo q depth) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro pref depth q t p pq r h h' hwf ht hq evN
    obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
    simp only [cpAddrFindGoBody, matchE, letE, vE, addE, litE, callE, radixNodeTy, radixPtrTy,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, cpQual,
      Nat.cast_one] at body
    have hCtorNm : constructorName [("V", valTy)] (.named "ContainerPrim::RadixNode" [pV]) =
        radixNodeEnum valTy := by
      simp [constructorName, radixNodeEnum, pV, Ty.subst, Ty.toCore]
    have hInstOpt : instanceName [("V", valTy)] "Options::Option" (some [pV]) =
        optionEnumName valTy := by simp [instanceName, optionEnumName, pV, Ty.subst]
    cases body with
    | matchValue evLoad hsel evArm =>
      obtain ⟨vp', evp', hld⟩ := evalExprN_load_inv evLoad
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
      cases t with
      | empty =>
        obtain ⟨addr, rfl, hcell⟩ := ht
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
        · simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm1
          subst hm1
          obtain ⟨rfl, rfl⟩ := evalExprN_construct0_inv evArm
          rw [hInstOpt, RadixMap.findGo]
          exact ⟨rfl, .none⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hno1
      | leaf ek evVal =>
        obtain ⟨addr, vek, vev, rfl, hcell, hek, hvev⟩ := ht
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
        · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
          · simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hm2
            subst hm2
            obtain ⟨veq, _, evEq, hcase⟩ := evalExprN_match_lit_wild_types_inv evArm
            obtain ⟨_, vek', vq', _, _, _, evek', evq', calEq⟩ := evalExprN_gcall2_inv evEq
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evek'
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq'
            have hInstEq : instanceName [("V", valTy)] "Bytes::address_eq" (some []) =
                "Bytes::address_eq" := by simp [instanceName, Instance.symbol]
            rw [hInstEq] at calEq
            obtain ⟨rfl, rfl⟩ := w.base.bytes_address_eq ek q vek pq _ _ _ hek hq calEq.toEvalFn
            rw [RadixMap.findGo]
            rcases hcase with ⟨h1, evSome⟩ | ⟨hne, evNone⟩
            · have heq : ek = q := by
                by_contra h
                simp only [h, ↓reduceIte, Value.field.injEq] at h1
                exact zero_ne_one h1
              obtain ⟨vv, evv, rfl⟩ := evalExprN_construct1_inv evSome
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evv
              rw [hInstOpt]; simp [heq, hvev, RepOption.some]
            · have hne' : ek ≠ q := fun h => hne (by simp [h])
              obtain ⟨rfl, rfl⟩ := evalExprN_construct0_inv evNone
              rw [hInstOpt]; simp [hne', RepOption.none]
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno2
      | branch cs =>
        obtain ⟨addr, vqs, rfl, hcell, hbr⟩ := ht
        change RepBranch16 (.ptr (.enum (radixNodeEnum valTy)))
          (RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R) h cs vqs at hbr
        obtain ⟨hd4, hwfCs⟩ := hwf
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
        · rcases selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm2
          · rcases selectArm_cons_inv hsel3 with ⟨hm3, rfl⟩ | ⟨hno3, _⟩
            · simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hm3
              subst hm3
              obtain ⟨vnib, _, evNib, k1⟩ := evalExprN_let_bind_inv evArm
              obtain ⟨_, vb0', vb1', vd', _, _, _, _, evb0', evb1', evd', calNib⟩ :=
                evalExprN_gcall3_inv evNib
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evd'
              have hInstNib : instanceName [("V", valTy)] "ContainerPrim::nibble_bits" (some []) =
                  "ContainerPrim::nibble_bits" := by simp [instanceName, Instance.symbol]
              rw [hInstNib] at calNib
              obtain ⟨rfl, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hnibEq, rfl⟩ :=
                eval_nibble_bits fc w hd4 calNib.toEvalFn
              obtain ⟨vch, _, evPick, k2⟩ := evalExprN_let_bind_inv k1
              obtain ⟨_, vqs', vnib', _, _, _, evqs', evnib', calPick⟩ := evalExprN_gcall2_inv evPick
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqs'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evnib'
              have hInstPick : instanceName [("V", valTy)] "ContainerPrim::branch_pick"
                  (some [.ptr (.named "ContainerPrim::RadixNode" [pV])]) =
                  genericFnSym "ContainerPrim::branch_pick"
                    (.ptr (.named "ContainerPrim::RadixNode" [valTy])) := by
                simp [instanceName, genericFnSym, pV, Ty.subst]
              rw [hInstPick] at calPick
              obtain ⟨rfl, hch⟩ := eval_branch_pick w _ hc0 hc1 hc2 hc3 hbr calPick.toEvalFn
              obtain ⟨d', vch', vq', vb0'', vb1'', vd'', _, _, _, _, _, hlt,
                evch', evq', evb0'', evb1'', evd'', calRec⟩ := evalExprN_gcall5_inv k2
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evch'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0''
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1''
              obtain ⟨vd1, v1', _, evd1, ev1', opa⟩ := evalExprN_binary_inv evd''
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evd1
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1'
              obtain rfl := binop_add opa
              have hInstRec : instanceName [("V", valTy)] "ContainerPrim::addr_find_go" (some [pV]) =
                  genericFnSym "ContainerPrim::addr_find_go" valTy := by
                simp [instanceName, genericFnSym, pV, Ty.subst]
              rw [hInstRec, show (depth : F) + 1 = ((depth + 1 : Nat) : F) by push_cast; ring] at calRec
              have hIdxEq : (⟨c0 + 2 * c1 + 4 * c2 + 8 * c3, by omega⟩ : Fin 16) =
                  ⟨addrNibble q depth, addrNibble_lt16 q depth⟩ := Fin.ext hnibEq
              rw [hIdxEq] at hch
              obtain ⟨rfl, hres⟩ := ih d' hlt (hwfCs _) hch hq calRec
              refine ⟨rfl, ?_⟩
              rw [RadixMap.findGo]; simp only [hd4, ↓reduceDIte]
              exact hres
            · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hno3
      | bucket es =>
        obtain ⟨addr, ves, rfl, hcell, hes⟩ := ht
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
        · rcases selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm2
          · rcases selectArm_cons_inv hsel3 with ⟨hm3, _⟩ | ⟨_, hsel4⟩
            · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm3
            · rcases selectArm_cons_inv hsel4 with ⟨hm4, rfl⟩ | ⟨hno4, _⟩
              · simp [World.matchPattern, matchPatternWith, hCtorNm,
                  matchListWith, bind, Except.bind, pure, Except.pure] at hm4
                subst hm4
                obtain ⟨_, ves', vq', _, _, _, eves', evq', calBF⟩ := evalExprN_gcall2_inv evArm
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eves'
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq'
                have hInstBF : instanceName [("V", valTy)] "ContainerPrim::bucket_find" (some [pV]) =
                    genericFnSym "ContainerPrim::bucket_find" valTy := by
                  simp [instanceName, genericFnSym, pV, Ty.subst]
                rw [hInstBF] at calBF
                rw [RadixMap.findGo]
                exact eval_bucket_find_N w valTy _ hes hq calBF
              · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
                  matchListWith, bind, Except.bind, pure, Except.pure] at hno4

/-- Operational soundness of `ContainerPrim::addr_find<V>`. -/
theorem eval_addr_find {α : Type*} (fc : FieldCompatible F) (w : ContainerPrimWorld world)
    (valTy : Aiur.Generic.Ty) {R : Heap F → α → SourceValue F → Prop}
    {pref : Nat → Nat} {t : RadixMap α} {q : Aiur.Library.Bytes.Address}
    {p pq r : SourceValue F} {h h' : Heap F}
    (hwf : RadixMap.Wf pref 0 t)
    (ht : RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p)
    (hq : AddrRefRel h q pq)
    (ev : EvalFn world (genericFnSym "ContainerPrim::addr_find" valTy) [p, pq] h r h') :
    h' = h ∧ RepOption (optionEnumName valTy) R h (t.find q) r := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpAddrFindBody, vE, litE, callE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, cpQual, Nat.cast_zero] at body
  obtain ⟨vb0, vb1, _, evH2, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨_, vq', _, _, evq', calH2⟩ := evalExprN_gcall1_inv evH2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq'
  have hInstH2 : instanceName [("V", valTy)] "ContainerPrim::addr_head2" (some []) =
      "ContainerPrim::addr_head2" := by simp [instanceName, Instance.symbol]
  rw [hInstH2] at calH2
  obtain ⟨rfl, htup⟩ := eval_addr_head2 w hq calH2.toEvalFn
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup
  obtain ⟨rfl, rfl⟩ := htup
  obtain ⟨_, vp', vq'', vb0', vb1', v0', _, _, _, _, _, _, evp', evq'', evb0', evb1', ev0', calGo⟩ :=
    evalExprN_gcall5_inv k1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq''
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0'
  have hInstGo : instanceName [("V", valTy)] "ContainerPrim::addr_find_go" (some [pV]) =
      genericFnSym "ContainerPrim::addr_find_go" valTy := by
    simp [instanceName, genericFnSym, pV, Ty.subst]
  rw [hInstGo] at calGo
  exact eval_addr_find_go_N fc w valTy _ hwf ht hq (by simpa using calGo)

/-- Operational soundness of `ContainerPrim::addr_find_or_default<V>`. -/
theorem eval_addr_find_or_default {α : Type*} (fc : FieldCompatible F)
    (w : ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop}
    {pref : Nat → Nat} {t : RadixMap α} {q : Aiur.Library.Bytes.Address} {dVal : α}
    {p pq vd r : SourceValue F} {h h' : Heap F}
    (hwf : RadixMap.Wf pref 0 t)
    (ht : RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p)
    (hq : AddrRefRel h q pq) (hd : R h dVal vd)
    (ev : EvalFn world (genericFnSym "ContainerPrim::addr_find_or_default" valTy) [p, pq, vd] h r h') :
    h' = h ∧ R h ((t.find q).getD dVal) r := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpAddrFindOrDefaultBody, matchE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, cpQual] at body
  cases body with
  | matchValue evF hsel evArm =>
    obtain ⟨_, vp', vq', _, _, _, evp', evq', calF⟩ := evalExprN_gcall2_inv evF
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq'
    have hInstF : instanceName [("V", valTy)] "ContainerPrim::addr_find" (some [pV]) =
        genericFnSym "ContainerPrim::addr_find" valTy := by
      simp [instanceName, genericFnSym, pV, Ty.subst]
    rw [hInstF] at calF
    obtain ⟨rfl, hopt⟩ := eval_addr_find fc w valTy hwf ht hq calF.toEvalFn
    have hCtorNm : constructorName [("V", valTy)] (.named "Options::Option" [pV]) =
        optionEnumName valTy := by
      simp [constructorName, optionEnumName, pV, Ty.subst, Ty.toCore]
    generalize t.find q = res at hopt
    cases hopt with
    | none =>
      rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
      · simp [World.matchPattern, matchPatternWith, hCtorNm,
          matchListWith, bind, Except.bind, pure, Except.pure] at hm1
        subst hm1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evArm
        exact ⟨rfl, hd⟩
      · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
          matchListWith, bind, Except.bind, pure, Except.pure] at hno1
    | some hv =>
      rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
      · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
        · simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm2
          subst hm2
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evArm
          exact ⟨rfl, hv⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hno2

private theorem eval_addr_mk_branch {α : Type*} (fc : FieldCompatible F)
    (w : ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    {ek : Aiur.Library.Bytes.Address} {evVal : α} {depth : Nat} (hd : depth < 4)
    {vek vev r : SourceValue F} {h h' : Heap F}
    (hek : AddrRefRel h ek vek) (hvev : R h evVal vev)
    (ev : EvalFn world (genericFnSym "ContainerPrim::addr_mk_branch" valTy)
      [vek, vev, .field (depth : F)] h r h') :
    Heap.Extends h h' ∧
    RepBranch16 (.ptr (.enum (radixNodeEnum valTy)))
      (RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R) h'
      (fun i : Fin 16 => if i.1 = addrNibble ek depth then .leaf ek evVal else .empty) r := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpAddrMkBranchBody, letE, vE, callE, radixPtrTy, radixNodeTy, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map, cpQual] at body
  have hInstN : instanceName [("V", valTy)] "ContainerPrim::RadixNode" (some [pV]) =
      radixNodeEnum valTy := by simp [instanceName, radixNodeEnum, pV, Ty.subst]
  obtain ⟨veb0, veb1, hH2, evH2, k0⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨_, vek', hH2a, _, evek', calH2⟩ := evalExprN_gcall1_inv evH2
  obtain ⟨rfl, hhH2a⟩ := evalExprN_var_eq (by simp; rfl) evek'; subst hH2a
  have hInstH2 : instanceName [("V", valTy)] "ContainerPrim::addr_head2" (some []) =
      "ContainerPrim::addr_head2" := by simp [instanceName, Instance.symbol]
  rw [hInstH2] at calH2
  obtain ⟨hhH2, htup⟩ := eval_addr_head2 w hek calH2.toEvalFn
  subst hH2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup
  obtain ⟨rfl, rfl⟩ := htup
  obtain ⟨ve, _, evE, k1⟩ := evalExprN_let_bind_inv k0
  obtain ⟨vce, h0, evCE, rfl, rfl⟩ := evalExprN_store_inv evE
  obtain ⟨rfl, hh0⟩ := evalExprN_construct0_inv evCE
  subst h0
  simp only [Value.type, hInstN] at k1
  let h1 : Heap F := h ++ [.construct (radixNodeEnum valTy) "Empty" []]
  have ext1 : Heap.Extends h h1 := Heap.Extends.snoc _ _
  have hEmptyRep : RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h1 .empty
      (.ptr (.enum (radixNodeEnum valTy)) h.length) := .empty (by simp [h1])
  obtain ⟨veq, _, evEq, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨vqa, h1', evQA, rfl, rfl⟩ := evalExprN_store_inv evEq
  obtain ⟨a0, a1, a2, a3, _, _, _, ea0, ea1, ea2, ea3, rfl⟩ := evalExprN_array4_inv evQA
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ea0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ea1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ea2
  obtain ⟨rfl, hh1⟩ := evalExprN_var_eq (by simp; rfl) ea3
  subst h1'
  let pEmpty : SourceValue F := .ptr (.enum (radixNodeEnum valTy)) h.length
  let h2 : Heap F := h1 ++ [.tuple [pEmpty, pEmpty, pEmpty, pEmpty]]
  have ext2 : Heap.Extends h h2 := ext1.trans (Heap.Extends.snoc _ _)
  have hEmptyRep2 : RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h2 .empty pEmpty :=
    hEmptyRep.mono hR (Heap.Extends.snoc _ _)
  have hQuadType : (Value.tuple [pEmpty, pEmpty, pEmpty, pEmpty] : SourceValue F).type =
      quadCoreTy (.ptr (.enum (radixNodeEnum valTy))) := by
    simp [pEmpty, Value.type, quadCoreTy]
  have hEqQuad : RepQuad4Ptr (.ptr (.enum (radixNodeEnum valTy)))
      (RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R) h2 (fun _ => .empty)
      (.ptr (quadCoreTy (.ptr (.enum (radixNodeEnum valTy)))) h1.length) :=
    ⟨h1.length, pEmpty, pEmpty, pEmpty, pEmpty, rfl, by simp [h2],
      by simp [pEmpty, Value.type], by simp [pEmpty, Value.type],
      by simp [pEmpty, Value.type], by simp [pEmpty, Value.type],
      hEmptyRep2, hEmptyRep2, hEmptyRep2, hEmptyRep2⟩
  change EvalExprN world _ [("V", valTy)]
    (("eq", Value.ptr (Value.tuple [pEmpty, pEmpty, pEmpty, pEmpty]).type h1.length) :: _)
    _ h2 r h' at k2
  rw [hQuadType] at k2
  obtain ⟨vnib, _, evNib, k3⟩ := evalExprN_let_bind_inv k2
  obtain ⟨_, vb0', vb1', vd', _, _, _, _, evb0', evb1', evd', calNib⟩ := evalExprN_gcall3_inv evNib
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evd'
  have hInstNib : instanceName [("V", valTy)] "ContainerPrim::nibble_bits" (some []) =
      "ContainerPrim::nibble_bits" := by simp [instanceName, Instance.symbol]
  rw [hInstNib] at calNib
  obtain ⟨rfl, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hnibEq, rfl⟩ :=
    eval_nibble_bits fc w hd calNib.toEvalFn
  obtain ⟨_, vqs, vnib', vleaf, _, _, _, _, evqs, evnib', evleaf, calSet⟩ := evalExprN_gcall3_inv k3
  obtain ⟨q0, q1, q2, q3, _, _, _, eq0, eq1, eq2, eq3, rfl⟩ := evalExprN_array4_inv evqs
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eq0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eq1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eq2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eq3
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evnib'
  obtain ⟨vlf, h2', evLF, rfl, rfl⟩ := evalExprN_store_inv evleaf
  obtain ⟨vk'', vv'', _, evk'', evv'', rfl⟩ := evalExprN_construct2_inv evLF
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evk''
  obtain ⟨rfl, hh2⟩ := evalExprN_var_eq (by simp; rfl) evv''
  subst h2'
  simp only [Value.type, hInstN] at calSet
  let h3 : Heap F := h2 ++ [.construct (radixNodeEnum valTy) "Leaf" [vek, vev]]
  have ext3 : Heap.Extends h h3 := ext2.trans (Heap.Extends.snoc _ _)
  have hLeafRep : RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h3 (.leaf ek evVal)
      (.ptr (.enum (radixNodeEnum valTy)) h2.length) :=
    .leaf (by simp [h3]) (addrRefRel_mono ext3 hek) (hR ext3 hvev)
  have hEqQuad3 := hEqQuad.mono (repRadixMap_heapMono₂ _ _ hR) (Heap.Extends.snoc h2 (.construct (radixNodeEnum valTy) "Leaf" [vek, vev]))
  have hBrEmpty : RepBranch16 (.ptr (.enum (radixNodeEnum valTy)))
      (RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R) h3 (fun _ => .empty)
      (.tuple [.ptr (quadCoreTy (.ptr (.enum (radixNodeEnum valTy)))) h1.length,
               .ptr (quadCoreTy (.ptr (.enum (radixNodeEnum valTy)))) h1.length,
               .ptr (quadCoreTy (.ptr (.enum (radixNodeEnum valTy)))) h1.length,
               .ptr (quadCoreTy (.ptr (.enum (radixNodeEnum valTy)))) h1.length]) :=
    ⟨_, _, _, _, rfl, hEqQuad3, hEqQuad3, hEqQuad3, hEqQuad3⟩
  have hInstBS : instanceName [("V", valTy)] "ContainerPrim::branch_set"
      (some [.ptr (.named "ContainerPrim::RadixNode" [pV])]) =
      genericFnSym "ContainerPrim::branch_set" (.ptr (.named "ContainerPrim::RadixNode" [valTy])) := by
    simp [instanceName, genericFnSym, pV, Ty.subst]
  rw [hInstBS] at calSet
  obtain ⟨ext4, hbr⟩ := eval_branch_set w _ (repRadixMap_heapMono₂ _ _ hR)
    hc0 hc1 hc2 hc3 hBrEmpty (by simp [Value.type]) hLeafRep calSet.toEvalFn
  rw [hnibEq] at hbr
  exact ⟨ext3.trans ext4, hbr⟩

private theorem eval_addr_insert_go_N {α : Type*} (fc : FieldCompatible F)
    (w : ContainerPrimWorld world) (valTy : Aiur.Generic.Ty)
    {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R) :
    ∀ (d : Nat) {pref : Nat → Nat} {depth : Nat} {k : Aiur.Library.Bytes.Address} {val : α}
      {t : RadixMap α} {p pk pv r : SourceValue F} {h h' : Heap F},
      RadixMap.Wf pref depth t → depth ≤ 4 →
      (∀ i < depth, addrNibble k i = pref i) →
      RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p →
      AddrRefRel h k pk → R h val pv →
      EvalFnN world d (genericFnSym "ContainerPrim::addr_insert_go" valTy)
        [p, pk, pv, bv k[0], bv k[1], .field (depth : F)] h r h' →
      ∃ t', Heap.Extends h h' ∧
        RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h' t' r ∧
        RadixMap.Wf pref depth t' ∧
        ∀ q, (∀ i < depth, addrNibble q i = pref i) →
          t'.findGo q depth = if q = k then some val else t.findGo q depth := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro pref depth k val t p pk pv r h h' hwf hdLe hpref ht hk hvv evN
    obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
    simp only [cpAddrInsertGoBody, matchE, letE, vE, addE, litE, callE, radixNodeTy, radixPtrTy,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, cpQual,
      Nat.cast_one] at body
    have hCtorNm : constructorName [("V", valTy)] (.named "ContainerPrim::RadixNode" [pV]) =
        radixNodeEnum valTy := by
      simp [constructorName, radixNodeEnum, pV, Ty.subst, Ty.toCore]
    have hInstN : instanceName [("V", valTy)] "ContainerPrim::RadixNode" (some [pV]) =
        radixNodeEnum valTy := by simp [instanceName, radixNodeEnum, pV, Ty.subst]
    have hInstB : instanceName [("V", valTy)] "ContainerPrim::AddrBucket" (some [pV]) =
        addrBucketEnum valTy := by simp [instanceName, addrBucketEnum, pV, Ty.subst]
    cases body with
    | matchValue evLoad hsel evArm =>
      obtain ⟨vp', evp', hld⟩ := evalExprN_load_inv evLoad
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
      cases t with
      | empty =>
        obtain ⟨addr, rfl, hcell⟩ := ht
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, rfl⟩ | ⟨hno1, _⟩
        · simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm1
          subst hm1
          obtain ⟨vc, h0, evC, rfl, rfl⟩ := evalExprN_store_inv evArm
          obtain ⟨vk', vv', ha, evk', evv', rfl⟩ := evalExprN_construct2_inv evC
          obtain ⟨rfl, hha⟩ := evalExprN_var_eq (by simp; rfl) evk'; subst ha
          obtain ⟨rfl, hh0⟩ := evalExprN_var_eq (by simp; rfl) evv'; subst h0
          simp only [Value.type, hInstN]
          have ext := Heap.Extends.snoc h (.construct (radixNodeEnum valTy) "Leaf" [pk, pv])
          refine ⟨.leaf k val, ext, .leaf (by simp) (addrRefRel_mono ext hk) (hR ext hvv),
            ⟨hdLe, hpref⟩, fun q _ => ?_⟩
          by_cases hqk : q = k
          · subst hqk; simp [RadixMap.findGo]
          · have hkq : k ≠ q := Ne.symm hqk; simp [RadixMap.findGo, hqk, hkq]
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
            matchListWith, bind, Except.bind, pure, Except.pure] at hno1
      | leaf ek evVal =>
        obtain ⟨addr, vek, vev, rfl, hcell, hek, hvev⟩ := ht
        obtain ⟨_, hprefEk⟩ := hwf
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
        · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
          · simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hm2
            subst hm2
            obtain ⟨veq, hEq, evEq, hcase⟩ := evalExprN_match_lit_wild_types_inv evArm
            obtain ⟨_, vek', vk', ha, hb, _, evek', evk', calEq⟩ := evalExprN_gcall2_inv evEq
            obtain ⟨rfl, hha⟩ := evalExprN_var_eq (by simp; rfl) evek'; subst ha
            obtain ⟨rfl, hhb⟩ := evalExprN_var_eq (by simp; rfl) evk'; subst hb
            have hInstEq : instanceName [("V", valTy)] "Bytes::address_eq" (some []) =
                "Bytes::address_eq" := by simp [instanceName, Instance.symbol]
            rw [hInstEq] at calEq
            obtain ⟨rfl, hhEq⟩ := w.base.bytes_address_eq ek k vek pk _ _ _ hek hk calEq.toEvalFn
            subst hEq
            rcases hcase with ⟨h1, evSame⟩ | ⟨_, evSplit⟩
            · have hekk : ek = k := by
                by_contra h
                simp only [h, ↓reduceIte, Value.field.injEq] at h1
                exact zero_ne_one h1
              obtain ⟨vc, h0, evC, rfl, rfl⟩ := evalExprN_store_inv evSame
              obtain ⟨vk'', vv'', ha, evk'', evv'', rfl⟩ := evalExprN_construct2_inv evC
              obtain ⟨rfl, hha⟩ := evalExprN_var_eq (by simp; rfl) evk''; subst ha
              obtain ⟨rfl, hh0⟩ := evalExprN_var_eq (by simp; rfl) evv''; subst h0
              simp only [Value.type, hInstN]
              have ext := Heap.Extends.snoc h (.construct (radixNodeEnum valTy) "Leaf" [pk, pv])
              refine ⟨.leaf k val, ext, .leaf (by simp) (addrRefRel_mono ext hk) (hR ext hvv),
                ⟨hdLe, hpref⟩, fun q _ => ?_⟩
              by_cases hqk : q = k
              · subst hqk; simp [RadixMap.findGo]
              · have hkq : k ≠ q := Ne.symm hqk; simp [RadixMap.findGo, hqk, hkq, hekk]
            · -- Invert call to `addr_split_leaf`
              obtain ⟨d1, x0, x1, x2, x3, x4, x5, x6, _, _, _, _, _, _, _, hlt1,
                e0, e1, e2, e3, e4, e5, e6, calSplit⟩ := evalExprN_gcall7_inv evSplit
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e0
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e1
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e2
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e3
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e4
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e5
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e6
              have hInstSpl : instanceName [("V", valTy)] "ContainerPrim::addr_split_leaf" (some [pV]) =
                  genericFnSym "ContainerPrim::addr_split_leaf" valTy := by
                simp [instanceName, genericFnSym, pV, Ty.subst]
              rw [hInstSpl] at calSplit
              obtain ⟨_, splBody⟩ := cpGenFnN_inv w calSplit (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
              simp only [cpAddrSplitLeafBody, matchE, letE, vE, Aiur.Generic.Expr.map,
                Aiur.Generic.Pattern.map, List.map, cpQual, Nat.cast_ofNat] at splBody
              obtain ⟨vd', _, evd', hcase4⟩ := evalExprN_match_lit_wild_types_inv splBody
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evd'
              rcases hcase4 with ⟨hd4eq, evBkt⟩ | ⟨hd4ne, evBr⟩
              · have hdEq : depth = 4 :=
                  fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj hd4eq)
                subst hdEq
                obtain ⟨vcBkt, _, evCBkt, rfl, rfl⟩ := evalExprN_store_inv evBkt
                obtain ⟨vcons1, evCons1, rfl⟩ := evalExprN_construct1_inv evCBkt
                obtain ⟨vcC1, _, evCC1, rfl, rfl⟩ := evalExprN_store_inv evCons1
                obtain ⟨y0, y1, vcons2, ha1, hb1, ey0, ey1, evCons2, rfl⟩ := evalExprN_construct3_inv evCC1
                obtain ⟨rfl, hha1⟩ := evalExprN_var_eq (by simp; rfl) ey0; subst ha1
                obtain ⟨rfl, hhb1⟩ := evalExprN_var_eq (by simp; rfl) ey1; subst hb1
                obtain ⟨vcC2, _, evCC2, rfl, rfl⟩ := evalExprN_store_inv evCons2
                obtain ⟨z0, z1, vnil, ha2, hb2, ez0, ez1, evNil, rfl⟩ := evalExprN_construct3_inv evCC2
                obtain ⟨rfl, hha2⟩ := evalExprN_var_eq (by simp; rfl) ez0; subst ha2
                obtain ⟨rfl, hhb2⟩ := evalExprN_var_eq (by simp; rfl) ez1; subst hb2
                obtain ⟨vcNil, h0, evCNil, rfl, rfl⟩ := evalExprN_store_inv evNil
                obtain ⟨rfl, hh0⟩ := evalExprN_construct0_inv evCNil; subst h0
                simp only [Value.type, hInstN, hInstB]
                let h1 : Heap F := h ++ [.construct (addrBucketEnum valTy) "Nil" []]
                let h2 : Heap F := h1 ++ [.construct (addrBucketEnum valTy) "Cons"
                  [vek, vev, .ptr (.enum (addrBucketEnum valTy)) h.length]]
                let h3 : Heap F := h2 ++ [.construct (addrBucketEnum valTy) "Cons"
                  [pk, pv, .ptr (.enum (addrBucketEnum valTy)) h1.length]]
                let h4 : Heap F := h3 ++ [.construct (radixNodeEnum valTy) "Bucket"
                  [.ptr (.enum (addrBucketEnum valTy)) h2.length]]
                have ext1 : Heap.Extends h h1 := Heap.Extends.snoc _ _
                have ext2 : Heap.Extends h h2 := ext1.trans (Heap.Extends.snoc _ _)
                have ext3 : Heap.Extends h h3 := ext2.trans (Heap.Extends.snoc _ _)
                have ext4 : Heap.Extends h h4 := ext3.trans (Heap.Extends.snoc _ _)
                have hNilRep : RepAddrBucket (addrBucketEnum valTy) R h1 []
                    (.ptr (.enum (addrBucketEnum valTy)) h.length) := .nil (by simp [h1])
                have hC2Rep : RepAddrBucket (addrBucketEnum valTy) R h2 [(ek, evVal)]
                    (.ptr (.enum (addrBucketEnum valTy)) h1.length) :=
                  .cons (by simp [h2]) (addrRefRel_mono ext2 hek) (hR ext2 hvev)
                    (hNilRep.mono hR (Heap.Extends.snoc _ _))
                have hC1Rep : RepAddrBucket (addrBucketEnum valTy) R h3 [(k, val), (ek, evVal)]
                    (.ptr (.enum (addrBucketEnum valTy)) h2.length) :=
                  .cons (by simp [h3]) (addrRefRel_mono ext3 hk) (hR ext3 hvv)
                    (hC2Rep.mono hR (Heap.Extends.snoc _ _))
                have hBktRep : RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h4
                    (.bucket [(k, val), (ek, evVal)])
                    (.ptr (.enum (radixNodeEnum valTy)) h3.length) :=
                  .bucket (by simp [h4]) (hC1Rep.mono hR (Heap.Extends.snoc _ _))
                refine ⟨.bucket [(k, val), (ek, evVal)], ext4, hBktRep,
                  ⟨rfl, fun e he => ?_⟩, fun q _ => ?_⟩
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl
                  · exact hpref
                  · exact hprefEk
                · by_cases hqk : q = k
                  · subst hqk; simp [RadixMap.findGo, bucketFind]
                  · have hkq : k ≠ q := Ne.symm hqk
                    simp [RadixMap.findGo, bucketFind, hqk, hkq]
              · have hdLt4 : depth < 4 := by
                  have : depth ≠ 4 := fun h => hd4ne (by rw [h]; simp)
                  omega
                obtain ⟨vqs, hMk, evMk, s2⟩ := evalExprN_let_bind_inv evBr
                obtain ⟨_, y0, y1, y2, _, _, _, _, ey0, ey1, ey2, calMk⟩ := evalExprN_gcall3_inv evMk
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ey0
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ey1
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ey2
                have hInstMk : instanceName [("V", valTy)] "ContainerPrim::addr_mk_branch" (some [pV]) =
                    genericFnSym "ContainerPrim::addr_mk_branch" valTy := by
                  simp [instanceName, genericFnSym, pV, Ty.subst]
                rw [hInstMk] at calMk
                obtain ⟨ext1, hbr⟩ := eval_addr_mk_branch fc w valTy hR hdLt4 hek hvev calMk.toEvalFn
                obtain ⟨d2, z0, z1, z2, z3, z4, z5, _, _, _, _, _, _, hlt2,
                  ez0, ez1, ez2, ez3, ez4, ez5, calRec⟩ := evalExprN_gcall6_inv s2
                obtain ⟨vcBr, hBr, evCBr, rfl, rfl⟩ := evalExprN_store_inv ez0
                obtain ⟨vqs', evqs', rfl⟩ := evalExprN_construct1_inv evCBr
                obtain ⟨rfl, hhBr⟩ := evalExprN_var_eq (by simp; rfl) evqs'; subst hBr
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ez1
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ez2
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ez3
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ez4
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ez5
                have hInstRec : instanceName [("V", valTy)] "ContainerPrim::addr_insert_go" (some [pV]) =
                    genericFnSym "ContainerPrim::addr_insert_go" valTy := by
                  simp [instanceName, genericFnSym, pV, Ty.subst]
                simp only [Value.type, hInstN, hInstRec] at calRec
                have ext2 := ext1.trans
                  (Heap.Extends.snoc hMk (.construct (radixNodeEnum valTy) "Branch" [vqs]))
                let tBr : RadixMap α :=
                  .branch fun i : Fin 16 => if i.1 = addrNibble ek depth then .leaf ek evVal else .empty
                have hBrRep : RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R
                    (hMk ++ [.construct (radixNodeEnum valTy) "Branch" [vqs]]) tBr
                    (.ptr (.enum (radixNodeEnum valTy)) hMk.length) :=
                  .branch (by simp)
                    (hbr.mono (repRadixMap_heapMono₂ _ _ hR)
                      (Heap.Extends.snoc hMk (.construct (radixNodeEnum valTy) "Branch" [vqs])))
                obtain ⟨t', ext3, ht', hwf', hfind'⟩ :=
                  ih d2 (Nat.lt_trans hlt2 hlt1) (RadixMap.wf_mkBranch hdLt4 hprefEk)
                    hdLe hpref hBrRep (addrRefRel_mono ext2 hk) (hR ext2 hvv) calRec
                refine ⟨t', ext2.trans ext3, ht', hwf', fun q hqp => ?_⟩
                rw [hfind' q hqp, RadixMap.findGo_mkBranch hdLt4, RadixMap.findGo]
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
              matchListWith, bind, Except.bind, pure, Except.pure] at hno2
      | branch cs =>
        obtain ⟨addr, vqs, rfl, hcell, hbr⟩ := ht
        change RepBranch16 (.ptr (.enum (radixNodeEnum valTy)))
          (RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R) h cs vqs at hbr
        obtain ⟨hd4, hwfCs⟩ := hwf
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
        · rcases selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm2
          · rcases selectArm_cons_inv hsel3 with ⟨hm3, rfl⟩ | ⟨hno3, _⟩
            · simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hm3
              subst hm3
              obtain ⟨vnib, _, evNib, k1⟩ := evalExprN_let_bind_inv evArm
              obtain ⟨_, vb0', vb1', vd', _, _, _, _, evb0', evb1', evd', calNib⟩ :=
                evalExprN_gcall3_inv evNib
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evd'
              have hInstNib : instanceName [("V", valTy)] "ContainerPrim::nibble_bits" (some []) =
                  "ContainerPrim::nibble_bits" := by simp [instanceName, Instance.symbol]
              rw [hInstNib] at calNib
              obtain ⟨rfl, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hnibEq, rfl⟩ :=
                eval_nibble_bits fc w hd4 calNib.toEvalFn
              obtain ⟨vold, _, evPick, k2⟩ := evalExprN_let_bind_inv k1
              obtain ⟨_, vqs', vnib', _, _, _, evqs', evnib', calPick⟩ := evalExprN_gcall2_inv evPick
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqs'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evnib'
              have hInstPick : instanceName [("V", valTy)] "ContainerPrim::branch_pick"
                  (some [.ptr (.named "ContainerPrim::RadixNode" [pV])]) =
                  genericFnSym "ContainerPrim::branch_pick"
                    (.ptr (.named "ContainerPrim::RadixNode" [valTy])) := by
                simp [instanceName, genericFnSym, pV, Ty.subst]
              rw [hInstPick] at calPick
              obtain ⟨rfl, hold⟩ := eval_branch_pick w _ hc0 hc1 hc2 hc3 hbr calPick.toEvalFn
              let ik : Fin 16 := ⟨addrNibble k depth, addrNibble_lt16 k depth⟩
              have hIdxEq : (⟨c0 + 2 * c1 + 4 * c2 + 8 * c3, by omega⟩ : Fin 16) = ik :=
                Fin.ext hnibEq
              rw [hIdxEq] at hold
              obtain ⟨vnew, _, evRec, k3⟩ := evalExprN_let_bind_inv k2
              obtain ⟨d', vo', vk', vv', vb0'', vb1'', vd'', _, _, _, _, _, _, hlt,
                evo', evk', evv', evb0'', evb1'', evd'', calRec⟩ := evalExprN_gcall6_inv evRec
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evk'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evv'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0''
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1''
              obtain ⟨vd1, v1', _, evd1, ev1', opa⟩ := evalExprN_binary_inv evd''
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evd1
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1'
              obtain rfl := binop_add opa
              have hInstRec : instanceName [("V", valTy)] "ContainerPrim::addr_insert_go" (some [pV]) =
                  genericFnSym "ContainerPrim::addr_insert_go" valTy := by
                simp [instanceName, genericFnSym, pV, Ty.subst]
              rw [hInstRec, show (depth : F) + 1 = ((depth + 1 : Nat) : F) by push_cast; ring] at calRec
              have hprefK1 : ∀ i < depth + 1, addrNibble k i = (if i = depth then ik.1 else pref i) := by
                intro i hi
                by_cases hid : i = depth
                · subst hid; simp [ik]
                · simp [hid, hpref i (by omega)]
              obtain ⟨c', ext1, hc', hwfC', hfindC'⟩ :=
                ih d' hlt (hwfCs ik) (by omega) hprefK1 hold hk hvv calRec
              obtain ⟨vcBr, _, evCBr, rfl, rfl⟩ := evalExprN_store_inv k3
              obtain ⟨vqsNew, evSet, rfl⟩ := evalExprN_construct1_inv evCBr
              obtain ⟨_, vqs'', vnib'', vnew', _, _, _, _, evqs'', evnib'', evnew', calSet⟩ :=
                evalExprN_gcall3_inv evSet
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqs''
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evnib''
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evnew'
              have hInstSet : instanceName [("V", valTy)] "ContainerPrim::branch_set"
                  (some [.ptr (.named "ContainerPrim::RadixNode" [pV])]) =
                  genericFnSym "ContainerPrim::branch_set"
                    (.ptr (.named "ContainerPrim::RadixNode" [valTy])) := by
                simp [instanceName, genericFnSym, pV, Ty.subst]
              rw [hInstSet] at calSet
              obtain ⟨ext2, hbrNew⟩ := eval_branch_set w _ (repRadixMap_heapMono₂ _ _ hR)
                hc0 hc1 hc2 hc3 (hbr.mono (repRadixMap_heapMono₂ _ _ hR) ext1)
                hc'.type_eq hc' calSet.toEvalFn
              simp only [Value.type, hInstN]
              rw [hnibEq] at hbrNew
              let cs' : Fin 16 → RadixMap α := fun i => if i.1 = ik.1 then c' else cs i
              have ext3 := (ext1.trans ext2).trans
                (Heap.Extends.snoc _ (.construct (radixNodeEnum valTy) "Branch" [vqsNew]))
              refine ⟨.branch cs', ext3,
                .branch (by simp)
                  (hbrNew.mono (repRadixMap_heapMono₂ _ _ hR)
                    (Heap.Extends.snoc _ (.construct (radixNodeEnum valTy) "Branch" [vqsNew]))),
                ⟨hd4, fun i => ?_⟩, fun q hqp => ?_⟩
              · by_cases hi : i.1 = ik.1
                · have hEqI : i = ik := Fin.ext hi
                  subst hEqI; simpa [cs'] using hwfC'
                · simp [cs', hi, hwfCs i]
              · rw [RadixMap.findGo, RadixMap.findGo]
                simp only [hd4, ↓reduceDIte]
                by_cases hqn : addrNibble q depth = ik.1
                · simp only [cs', hqn, ↓reduceIte]
                  have hqp1 : ∀ i < depth + 1, addrNibble q i = (if i = depth then ik.1 else pref i) := by
                    intro i hi
                    by_cases hid : i = depth
                    · subst hid; simp [hqn]
                    · simp [hid, hqp i (by omega)]
                  simpa only [Fin.eta] using hfindC' q hqp1
                · simp only [cs', hqn, ↓reduceIte]
                  have hqne : q ≠ k := fun heq => hqn (by rw [heq])
                  simp [hqne]
            · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
                matchListWith, bind, Except.bind, pure, Except.pure] at hno3
      | bucket es =>
        obtain ⟨addr, ves, rfl, hcell, hes⟩ := ht
        obtain ⟨hd4eq, hwfEs⟩ := hwf
        subst hd4eq
        obtain rfl := loadValue_ptr_eq hcell (by simp only [Value.type]) hld
        rcases selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm1
        · rcases selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
          · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm2
          · rcases selectArm_cons_inv hsel3 with ⟨hm3, _⟩ | ⟨_, hsel4⟩
            · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm3
            · rcases selectArm_cons_inv hsel4 with ⟨hm4, rfl⟩ | ⟨hno4, _⟩
              · simp [World.matchPattern, matchPatternWith, hCtorNm,
                  matchListWith, bind, Except.bind, pure, Except.pure] at hm4
                subst hm4
                obtain ⟨vcB, _, evCB, rfl, rfl⟩ := evalExprN_store_inv evArm
                obtain ⟨vnewEs, evBI, rfl⟩ := evalExprN_construct1_inv evCB
                obtain ⟨_, ves', vk', vv', _, _, _, _, eves', evk', evv', calBI⟩ := evalExprN_gcall3_inv evBI
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eves'
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evk'
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evv'
                have hInstBI : instanceName [("V", valTy)] "ContainerPrim::bucket_insert" (some [pV]) =
                    genericFnSym "ContainerPrim::bucket_insert" valTy := by
                  simp [instanceName, genericFnSym, pV, Ty.subst]
                rw [hInstBI] at calBI
                obtain ⟨ext1, hnewEs⟩ := eval_bucket_insert_N w valTy hR _ hes hk hvv calBI
                simp only [Value.type, hInstN]
                have ext2 := ext1.trans
                  (Heap.Extends.snoc _ (.construct (radixNodeEnum valTy) "Bucket" [vnewEs]))
                refine ⟨.bucket (bucketInsert k val es), ext2,
                  .bucket (by simp)
                    (hnewEs.mono hR (Heap.Extends.snoc _ (.construct (radixNodeEnum valTy) "Bucket" [vnewEs]))),
                  ⟨rfl, fun e he => ?_⟩, fun q _ => ?_⟩
                · rcases mem_bucketInsert he with rfl | hmem
                  · exact hpref
                  · exact hwfEs e hmem
                · simp [RadixMap.findGo, bucketFind_bucketInsert]
              · exfalso; simp [World.matchPattern, matchPatternWith, hCtorNm,
                  matchListWith, bind, Except.bind, pure, Except.pure] at hno4

/-- Operational soundness of `ContainerPrim::addr_insert<V>`. -/
theorem eval_addr_insert {α : Type*} (fc : FieldCompatible F) (w : ContainerPrimWorld world)
    (valTy : Aiur.Generic.Ty) {R : Heap F → α → SourceValue F → Prop} (hR : HeapMono₂ R)
    {pref : Nat → Nat} {t : RadixMap α} {k : Aiur.Library.Bytes.Address} {val : α}
    {p pk pv r : SourceValue F} {h h' : Heap F}
    (hwf : RadixMap.Wf pref 0 t)
    (ht : RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p)
    (hk : AddrRefRel h k pk) (hvv : R h val pv)
    (ev : EvalFn world (genericFnSym "ContainerPrim::addr_insert" valTy) [p, pk, pv] h r h') :
    ∃ t', Heap.Extends h h' ∧
      RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h' t' r ∧
      RadixMap.Wf pref 0 t' ∧
      ∀ q, t'.find q = if q = k then some val else t.find q := by
  obtain ⟨_, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨_, body⟩ := cpGenFnN_inv w evN (by simp [expectedGenericContainerFnsNat]; exact ⟨rfl, rfl, rfl⟩) rfl
  simp only [cpAddrInsertBody, vE, litE, callE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, cpQual, Nat.cast_zero] at body
  obtain ⟨vb0, vb1, _, evH2, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨_, vk', _, _, evk', calH2⟩ := evalExprN_gcall1_inv evH2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evk'
  have hInstH2 : instanceName [("V", valTy)] "ContainerPrim::addr_head2" (some []) =
      "ContainerPrim::addr_head2" := by simp [instanceName, Instance.symbol]
  rw [hInstH2] at calH2
  obtain ⟨rfl, htup⟩ := eval_addr_head2 w hk calH2.toEvalFn
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup
  obtain ⟨rfl, rfl⟩ := htup
  obtain ⟨_, vp', vk'', vv', vb0', vb1', v0', _, _, _, _, _, _, _,
    evp', evk'', evv', evb0', evb1', ev0', calGo⟩ := evalExprN_gcall6_inv k1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evk''
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evv'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0'
  have hInstGo : instanceName [("V", valTy)] "ContainerPrim::addr_insert_go" (some [pV]) =
      genericFnSym "ContainerPrim::addr_insert_go" valTy := by
    simp [instanceName, genericFnSym, pV, Ty.subst]
  rw [hInstGo] at calGo
  obtain ⟨t', ext, ht', hwf', hfind'⟩ :=
    eval_addr_insert_go_N fc w valTy hR _ hwf (by omega) (fun _ hi => by omega) ht hk hvv
      (by simpa using calGo)
  exact ⟨t', ext, ht', hwf', fun q => hfind' q (fun _ hi => by omega)⟩

end ChipProofs

/-! ## Section 5: Bundled `ContainerPrimContracts` & Concrete Multi-Field Instantiations -/

section BundledContracts

variable {F : Type} [Field F] [DecidableEq F]

/-- Bundled operational `EvalFn` contracts for all verified `ContainerPrim` chips over any
prime field `[Field F] [DecidableEq F]` satisfying `FieldCompatible F` (`p ≥ 2^57`),
parametric over any monomorphic value type `valTy : Aiur.Generic.Ty` and heap-monotone
representation relation `R`. -/
structure ContainerPrimContracts (world : World F) : Prop where
  bytes_address_eq : ∀ a b pa pb h r h',
    AddrRefRel h a pa → AddrRefRel h b pb →
    EvalFn world "Bytes::address_eq" [pa, pb] h r h' →
    r = .field (if a = b then 1 else 0) ∧ h' = h
  addr_of_words8 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 h r h',
    EvalFn world "ContainerPrim::addr_of_words8" [v0, v1, v2, v3, v4, v5, v6, v7] h r h' →
    Heap.Extends h h' ∧
    ∃ n0 n1 n2 n3 n4 n5 n6 n7 : Nat,
      n0 < U32.base ∧ n1 < U32.base ∧ n2 < U32.base ∧ n3 < U32.base ∧
      n4 < U32.base ∧ n5 < U32.base ∧ n6 < U32.base ∧ n7 < U32.base ∧
      v0 = .field (n0 : F) ∧ v1 = .field (n1 : F) ∧ v2 = .field (n2 : F) ∧ v3 = .field (n3 : F) ∧
      v4 = .field (n4 : F) ∧ v5 = .field (n5 : F) ∧ v6 = .field (n6 : F) ∧ v7 = .field (n7 : F) ∧
      AddrRefRel h' (addressOfWords8 n0 n1 n2 n3 n4 n5 n6 n7) r
  -- Memoized IdxTable (`Lists::List<V>`)
  idx_nil : ∀ {α : Type} (valTy : Aiur.Generic.Ty) (R : Heap F → α → SourceValue F → Prop) h r h',
    EvalFn world (genericFnSym "ContainerPrim::idx_nil" valTy) [] h r h' →
    Heap.Extends h h' ∧ Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h' [] r
  idx_cons : ∀ {α : Type} (valTy : Aiur.Generic.Ty) (R : Heap F → α → SourceValue F → Prop),
    HeapMono₂ R → ∀ x xs vx ptl h r h',
    R h x vx → Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h xs ptl →
    EvalFn world (genericFnSym "ContainerPrim::idx_cons" valTy) [vx, ptl] h r h' →
    Heap.Extends h h' ∧
    Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h' (x :: xs) r
  idx_drop : ∀ {α : Type} (valTy : Aiur.Generic.Ty) (R : Heap F → α → SourceValue F → Prop)
    (xs : List α) (n : Nat) p h r h', n < 2 ^ 57 →
    Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h xs p →
    EvalFn world (genericFnSym "ContainerPrim::idx_drop" valTy) [p, .field (n : F)] h r h' →
    Heap.Extends h h' ∧
    Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h' (xs.drop n) r
  idx_lookup : ∀ {α : Type} (valTy : Aiur.Generic.Ty) (R : Heap F → α → SourceValue F → Prop)
    (xs : List α) (n : Nat) p h r h', n < 2 ^ 57 →
    Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h xs p →
    EvalFn world (genericFnSym "ContainerPrim::idx_lookup" valTy) [p, .field (n : F)] h r h' →
    Heap.Extends h h' ∧ RepOption (optionEnumName valTy) R h' xs[n]? r
  idx_lookup_or_default : ∀ {α : Type} (valTy : Aiur.Generic.Ty)
    (R : Heap F → α → SourceValue F → Prop), HeapMono₂ R →
    ∀ (xs : List α) (n : Nat) dVal p vd h r h', n < 2 ^ 57 →
    Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName valTy) R h xs p → R h dVal vd →
    EvalFn world (genericFnSym "ContainerPrim::idx_lookup_or_default" valTy)
      [p, .field (n : F), vd] h r h' →
    Heap.Extends h h' ∧ R h' (xs[n]?.getD dVal) r
  -- 16-way static radix Idx16Table (`&Idx16Node<V>`)
  idx16_empty : ∀ {α : Type} (valTy : Aiur.Generic.Ty) (R : Heap F → α → SourceValue F → Prop) h r h',
    EvalFn world (genericFnSym "ContainerPrim::idx16_empty" valTy) [] h r h' →
    Heap.Extends h h' ∧ RepIdx16Tree (idx16NodeEnum valTy) R h' .empty r
  idx16_get : ∀ {α : Type} (valTy : Aiur.Generic.Ty) (R : Heap F → α → SourceValue F → Prop)
    pref t p vq h r h',
    Idx16Tree.Wf pref 0 t → RepIdx16Tree (idx16NodeEnum valTy) R h t p →
    EvalFn world (genericFnSym "ContainerPrim::idx16_get" valTy) [p, vq] h r h' →
    h' = h ∧ ∃ q : Nat, q < 65536 ∧ vq = .field (q : F) ∧
      RepOption (optionEnumName valTy) R h (t.get q) r
  idx16_set : ∀ {α : Type} (valTy : Aiur.Generic.Ty) (R : Heap F → α → SourceValue F → Prop),
    HeapMono₂ R → ∀ pref t val p vk vv h r h',
    Idx16Tree.Wf pref 0 t → RepIdx16Tree (idx16NodeEnum valTy) R h t p → R h val vv →
    EvalFn world (genericFnSym "ContainerPrim::idx16_set" valTy) [p, vk, vv] h r h' →
    ∃ (k : Nat) (t' : Idx16Tree α), k < 65536 ∧ vk = .field (k : F) ∧ Heap.Extends h h' ∧
      RepIdx16Tree (idx16NodeEnum valTy) R h' t' r ∧ Idx16Tree.Wf pref 0 t' ∧
      ∀ q < 65536, t'.get q = if q = k then some val else t.get q
  -- 16-way FlatRadixMap (`&RadixNode<V>`)
  addr_empty : ∀ {α : Type} (valTy : Aiur.Generic.Ty) (R : Heap F → α → SourceValue F → Prop) h r h',
    EvalFn world (genericFnSym "ContainerPrim::addr_empty" valTy) [] h r h' →
    Heap.Extends h h' ∧ RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h' .empty r
  addr_find : ∀ {α : Type} (valTy : Aiur.Generic.Ty) (R : Heap F → α → SourceValue F → Prop)
    pref t q p pq h r h',
    RadixMap.Wf pref 0 t →
    RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p → AddrRefRel h q pq →
    EvalFn world (genericFnSym "ContainerPrim::addr_find" valTy) [p, pq] h r h' →
    h' = h ∧ RepOption (optionEnumName valTy) R h (t.find q) r
  addr_find_or_default : ∀ {α : Type} (valTy : Aiur.Generic.Ty)
    (R : Heap F → α → SourceValue F → Prop) pref t q dVal p pq vd h r h',
    RadixMap.Wf pref 0 t →
    RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p →
    AddrRefRel h q pq → R h dVal vd →
    EvalFn world (genericFnSym "ContainerPrim::addr_find_or_default" valTy) [p, pq, vd] h r h' →
    h' = h ∧ R h ((t.find q).getD dVal) r
  addr_insert : ∀ {α : Type} (valTy : Aiur.Generic.Ty) (R : Heap F → α → SourceValue F → Prop),
    HeapMono₂ R → ∀ pref t k val p pk pv h r h',
    RadixMap.Wf pref 0 t →
    RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h t p →
    AddrRefRel h k pk → R h val pv →
    EvalFn world (genericFnSym "ContainerPrim::addr_insert" valTy) [p, pk, pv] h r h' →
    ∃ t', Heap.Extends h h' ∧
      RepRadixMap (radixNodeEnum valTy) (addrBucketEnum valTy) R h' t' r ∧
      RadixMap.Wf pref 0 t' ∧
      ∀ q, t'.find q = if q = k then some val else t.find q

/-- Construct `ContainerPrimContracts` from `ContainerPrimWorld` over any `FieldCompatible F` field. -/
theorem ContainerPrimContracts.ofWorld (fc : FieldCompatible F) {world : World F}
    (w : ContainerPrimWorld world) : ContainerPrimContracts world where
  bytes_address_eq := w.base.bytes_address_eq
  addr_of_words8 := fun _ _ _ _ _ _ _ _ _ _ _ ev => eval_addr_of_words8 w ev
  idx_nil := fun valTy _ _ _ _ ev => eval_idx_nil w valTy ev
  idx_cons := fun valTy _ hR _ _ _ _ _ _ _ hx hxs ev => eval_idx_cons w valTy hR hx hxs ev
  idx_drop := fun valTy _ _ _ _ _ _ _ hn hxs ev => eval_idx_drop fc w valTy hn hxs ev
  idx_lookup := fun valTy _ _ _ _ _ _ _ hn hxs ev => eval_idx_lookup fc w valTy hn hxs ev
  idx_lookup_or_default := fun valTy _ hR _ _ _ _ _ _ _ _ hn hxs hd ev =>
    eval_idx_lookup_or_default fc w valTy hR hn hxs hd ev
  idx16_empty := fun valTy _ _ _ _ ev => eval_idx16_empty w valTy ev
  idx16_get := fun valTy _ _ _ _ _ _ _ _ hwf ht ev => eval_idx16_get fc w valTy hwf ht ev
  idx16_set := fun valTy _ hR _ _ _ _ _ _ _ _ _ hwf ht hvv ev =>
    eval_idx16_set fc w valTy hR hwf ht hvv ev
  addr_empty := fun valTy _ _ _ _ ev => eval_addr_empty w valTy ev
  addr_find := fun valTy _ _ _ _ _ _ _ _ _ hwf ht hq ev => eval_addr_find fc w valTy hwf ht hq ev
  addr_find_or_default := fun valTy _ _ _ _ _ _ _ _ _ _ _ hwf ht hq hd ev =>
    eval_addr_find_or_default fc w valTy hwf ht hq hd ev
  addr_insert := fun valTy _ hR _ _ _ _ _ _ _ _ _ _ hwf ht hk hvv ev =>
    eval_addr_insert fc w valTy hR hwf ht hk hvv ev

/-- **Top-level computable check → operational `ContainerPrimContracts`** over ANY prime field
`[Field F] [DecidableEq F]` satisfying `FieldCompatible F`. -/
theorem ContainerPrimContracts.ofCheck (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkContainerPrimWorld s = true) : ContainerPrimContracts s.world :=
  ContainerPrimContracts.ofWorld fc (containerPrimWorld_of_check fc h)

/-- Concrete Goldilocks (`2^64 - 2^32 + 1`) instantiation of `ContainerPrimContracts.ofCheck`. -/
theorem ContainerPrimContracts.ofCheckGoldilocks {s : Generic.Source Aiur.Library.U32.Goldilocks.F}
    (h : checkContainerPrimWorld s = true) : ContainerPrimContracts s.world :=
  ContainerPrimContracts.ofCheck goldilocks_fieldCompatible h

/-- Concrete BN254 `Fr` instantiation of `ContainerPrimContracts.ofCheck`. -/
theorem ContainerPrimContracts.ofCheckBN254 {s : Generic.Source Aiur.Library.Field.BN254.F}
    (h : checkContainerPrimWorld s = true) : ContainerPrimContracts s.world :=
  ContainerPrimContracts.ofCheck fieldCompatible_bn254 h

/-- Concrete BLS12-381 `Fr` instantiation of `ContainerPrimContracts.ofCheck`. -/
theorem ContainerPrimContracts.ofCheckBLS12381 {s : Generic.Source Aiur.Library.Field.BLS12381.F}
    (h : checkContainerPrimWorld s = true) : ContainerPrimContracts s.world :=
  ContainerPrimContracts.ofCheck fieldCompatible_bls12381 h

end BundledContracts

/-! ## Section 6: Elaboration Smoke Check & Kernel-Checked Axiom Fences -/

/-- Goldilocks elaboration smoke test assembling `UInt8` (templates) + `Options` + `Lists` +
`Bytes` + `ContainerPrim` + a smoke module exercising BOTH `Field` AND pointer-boxed `&Box`
monomorphic instantiations across `idx_*`, `idx16_*`, and `addr_*`, and verifying
`Aiur.Modules.prepare`, `checkContainerPrimBaseFns`, and all 31 functions in
`checkContainerPrimFunctions`. -/
def smokeCheckContainerPrimElab (_ : Unit) : String :=
  let boxPtrTy : Lower.Ty := .ptr (.named "Box" [])
  let smokeEntryMod : Aiur.Modules.Program Nat :=
    { modules := [{
        name := "ContainerSmoke"
        body := .definitions { program := {
          enums := [{
            name := "Box"
            typeParams := []
            constructors := [{ name := "Mk", fields := [.field] }]
          }]
          functions :=
            [ { name := "smoke_field"
                params := [("k", .field), ("v", .field), ("idx", .field)]
                result := .field
                isInline := false
                body :=
                  letE "xs" (.call "ContainerPrim::idx_cons" (some [.field])
                    [vE "v", .call "ContainerPrim::idx_nil" (some [.field]) []]) <|
                  letE "x1" (.call "ContainerPrim::idx_lookup_or_default" (some [.field])
                    [vE "xs", vE "idx", litE 0]) <|
                  letE "t0" (.call "ContainerPrim::idx16_empty" (some [.field]) []) <|
                  letE "t1" (.call "ContainerPrim::idx16_set" (some [.field]) [vE "t0", vE "idx", vE "x1"]) <|
                  letE "r1" (matchE (.call "ContainerPrim::idx16_get" (some [.field]) [vE "t1", vE "idx"])
                    [ (.construct (.named "Options::Option" [.field]) "None" [], litE 0)
                    , (.construct (.named "Options::Option" [.field]) "Some" [.bind "z"], vE "z") ]) <|
                  letE "addr" (callE "ContainerPrim::addr_of_words8"
                    [vE "k", litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0]) <|
                  letE "m0" (.call "ContainerPrim::addr_empty" (some [.field]) []) <|
                  letE "m1" (.call "ContainerPrim::addr_insert" (some [.field]) [vE "m0", vE "addr", vE "r1"]) <|
                  .call "ContainerPrim::addr_find_or_default" (some [.field]) [vE "m1", vE "addr", litE 0] }
            , { name := "smoke_ptr"
                params := [("k", .field), ("v", .field), ("idx", .field)]
                result := .field
                isInline := false
                body :=
                  letE "bv" (.store (.construct "Box" (some []) "Mk" [vE "v"])) <|
                  letE "xs" (.call "ContainerPrim::idx_cons" (some [boxPtrTy])
                    [vE "bv", .call "ContainerPrim::idx_nil" (some [boxPtrTy]) []]) <|
                  letE "b1" (matchE (.call "ContainerPrim::idx_lookup" (some [boxPtrTy]) [vE "xs", vE "idx"])
                    [ (.construct (.named "Options::Option" [boxPtrTy]) "None" [], vE "bv")
                    , (.construct (.named "Options::Option" [boxPtrTy]) "Some" [.bind "z"], vE "z") ]) <|
                  letE "t0" (.call "ContainerPrim::idx16_empty" (some [boxPtrTy]) []) <|
                  letE "t1" (.call "ContainerPrim::idx16_set" (some [boxPtrTy]) [vE "t0", vE "idx", vE "b1"]) <|
                  letE "b2" (matchE (.call "ContainerPrim::idx16_get" (some [boxPtrTy]) [vE "t1", vE "idx"])
                    [ (.construct (.named "Options::Option" [boxPtrTy]) "None" [], vE "bv")
                    , (.construct (.named "Options::Option" [boxPtrTy]) "Some" [.bind "z"], vE "z") ]) <|
                  letE "addr" (callE "ContainerPrim::addr_of_words8"
                    [vE "k", litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0]) <|
                  letE "m0" (.call "ContainerPrim::addr_empty" (some [boxPtrTy]) []) <|
                  letE "m1" (.call "ContainerPrim::addr_insert" (some [boxPtrTy]) [vE "m0", vE "addr", vE "b2"]) <|
                  matchE (.call "ContainerPrim::addr_find" (some [boxPtrTy]) [vE "m1", vE "addr"])
                    [ (.construct (.named "Options::Option" [boxPtrTy]) "None" [], litE 0)
                    , (.construct (.named "Options::Option" [boxPtrTy]) "Some" [.bind "p"],
                       matchE (.load (vE "p"))
                         [ (.construct (.named "Box" []) "Mk" [.bind "out"], vE "out") ]) ] } ]
        }}
      }] }
  let prog : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F :=
    (((((Aiur.Library.U8.templates.append Aiur.Library.Option.declarations).append
        Aiur.Library.List.declarations).append
        Aiur.Library.Bytes.declarations).append containerPrimModule).append smokeEntryMod).toField _
  match Aiur.Modules.prepare prog ["ContainerSmoke::smoke_field", "ContainerSmoke::smoke_ptr"] with
  | .error e => s!"prepare_error: {e}"
  | .ok prep =>
    let s := prep.environment.source
    if !checkMonoFnBody s "UInt8::to_field" ["byte"] TypedWorld.u8ToFieldExpr then
      "fail: UInt8::to_field"
    else if !checkMonoFnBody s "UInt8::from_fields" ["a", "b"] TypedWorld.u8FromFieldsExpr then
      "fail: UInt8::from_fields"
    else if !checkMonoFnBody s "UInt8::bit_decomposition" ["x"] u8BitDecompBody then
      "fail: UInt8::bit_decomposition"
    else if !checkMonoFnBody s "Bytes::address_eq_tail" ["a", "b"] bytesAddressEqTailBody then
      "fail: Bytes::address_eq_tail"
    else if !checkMonoFnBody s "Bytes::address_eq" ["a", "b"] bytesAddressEqBody then
      "fail: Bytes::address_eq"
    else
      match (expectedMonoContainerFns (F := Aiur.Library.U32.Goldilocks.F)).find? fun entry =>
          !(decide (entry.1.toList.head? ≠ some '$') &&
            checkMonoFnBody s entry.1 entry.2.1 entry.2.2) with
      | some bad => s!"fail: mono fn {bad.1}"
      | none =>
        match (expectedGenericContainerFns (F := Aiur.Library.U32.Goldilocks.F)).find? fun entry =>
            !checkGenericFnBody s entry.1 entry.2.1 entry.2.2.1 entry.2.2.2 with
        | some bad => s!"fail: generic fn {bad.1}"
        | none =>
          if checkContainerPrimBaseFns s && checkContainerPrimFunctions s then "ok"
          else "fail: aggregate check"

#guard smokeCheckContainerPrimElab () == "ok"

/-- info: 'IxCC.AiurBackend.ContainerPrimSpec.ContainerPrimContracts.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContainerPrimContracts.ofCheck

/-- info: 'IxCC.AiurBackend.ContainerPrimSpec.ContainerPrimContracts.ofCheckGoldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContainerPrimContracts.ofCheckGoldilocks

/-- info: 'IxCC.AiurBackend.ContainerPrimSpec.ContainerPrimContracts.ofCheckBN254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContainerPrimContracts.ofCheckBN254

/-- info: 'IxCC.AiurBackend.ContainerPrimSpec.ContainerPrimContracts.ofCheckBLS12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContainerPrimContracts.ofCheckBLS12381

end IxCC.AiurBackend.ContainerPrimSpec
