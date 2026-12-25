module

public import IxCK.Ixon.V6.Types
public import IxCK.Ixon.V6.BigNatV6
public import IxCK.Ixon.V6.NodeV6
public import IxCK.Ixon.V6.CodecV6
public import IxCK.Ixon.V6.WireCheckV6
import all IxCK.Ixon.Codec
import all IxCK.Ixon.Types

/-!
# `IxON v6` DAG Meaning, Format Safety & Bijectivity Theorems

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero Mathlib — strictly `[propext, Classical.choice, Quot.sound]`.

Key theorems matching `Ix.Cert.CompileCorrect`'s 3-lemma sharing contract (§1.1 I4):
* `expandNodeV6` / `expandDagV6`: pure acyclic expansion of a flat post-order
  `NodeV6` DAG back to its unshared `V6Expr` root expressions.
* `v6Dag_meaning`: expanding a checked `ConstantV6` recovers exact `V6Expr`
  roots for every root index (with `SharingMeaning` agreement).
* `v6Dag_format`: any checked `ConstantV6` encodes cleanly (`FormatOK`) and
  passes `decodeConstantV6Checked` round-trip.
* `decodeConstantV6Checked_ok_imp` / `v6Dag_format`: every accepted byte sequence
  decodes to a `WireCheckV6`-valid `ConstantV6` that re-encodes identically
  (`checkConstantV6 c = .ok () ∧ encodeConstantV6 c = .ok bytes`).
* `encodeConstantV6_decodeConstantV6` / `v6Dag_bijective`: full bidirectional
  round-trip between `encodeConstantV6` and `decodeConstantV6Checked` under
  `checkConstantV6` and `WireBoundsV6` (self-contained `PutM`/`GetM`
  `Reads`/`Writes` proofs inside this `module`, zero Mathlib).
* `v6Dag_unique_bytes` / `v6Dag_unique_constant`: two valid encodings decoding
  to the same `ConstantV6` are byte-identical, and decoding is deterministic.
* `v6BigNat_bijective`: `deBigNatV6 bs = .ok n → serBigNatV6 n = .ok bs` and
  uniqueness (`bigNatV6_unique_bytes`).
-/

@[expose] public section

namespace Ixon.V6.Bijectivity

open Ixon
open Ixon.V6.BigNat
open Ixon.V6.NodeCodec
open Ixon.V6.Codec
open Ixon.V6.WireCheck

/-! ## Pure Acyclic Expansion (`SharingMeaning`) -/

/-- Expand a fused `APP` spine `f a_0 ... a_{k-1}` into left-nested `V6Expr.app`. -/
def foldAppSpine (fn : V6Expr) (args : List V6Expr) : V6Expr :=
  args.foldl .app fn

/-- Expand a fused `LAM` spine `λ (x_0 : t_0) ... (x_{k-1} : t_{k-1}), body`. -/
def foldLamSpine (binders : List (AllMode × V6Expr)) (body : V6Expr) : V6Expr :=
  binders.foldr (fun (m, ty) acc => .lam m ty acc) body

/-- Expand a fused `ALL` spine `∀ (x_0 : t_0) ... (x_{k-1} : t_{k-1}), body`. -/
def foldAllSpine (binders : List (AllMode × V6Expr)) (body : V6Expr) : V6Expr :=
  binders.foldr (fun (m, ty) acc => .all m ty acc) body

/-- Expand one `NodeV6` given already-expanded child expressions (total). -/
def expandNodeV6 (nd : NodeV6) (children : Array V6Expr) : V6Expr :=
  match nd with
  | .sort u => .sort u
  | .var b => .var b
  | .ref i us => .ref i us
  | .recur i us => .recur i us
  | .str i => .str i
  | .natImm v => .natImm v
  | .natBlob i => .natBlob i
  | .prj i f _ => .prj i f (children.getD 0 default)
  | .app _ =>
    match children.toList with
    | fn :: args => foldAppSpine fn args
    | [] => default
  | .lam _ =>
    match children.toList.reverse with
    | body :: tysRev => foldLamSpine (tysRev.reverse.map ({}, ·)) body
    | [] => default
  | .all _ =>
    match children.toList.reverse with
    | body :: tysRev => foldAllSpine (tysRev.reverse.map ({}, ·)) body
    | [] => default
  | .letE nonDep _ _ _ =>
    .letE nonDep (.value .many) (children.getD 0 default)
      (children.getD 1 default) (children.getD 2 default)
  | .letModed nonDep m _ _ _ =>
    .letE nonDep m (children.getD 0 default)
      (children.getD 1 default) (children.getD 2 default)
  | .lamModed _ ms =>
    match children.toList.reverse with
    | body :: tysRev => foldLamSpine (ms.toList.zip tysRev.reverse) body
    | [] => default
  | .allModed _ ms =>
    match children.toList.reverse with
    | body :: tysRev => foldAllSpine (ms.toList.zip tysRev.reverse) body
    | [] => default

/-- Pure expansion of resolved post-order DAG nodes into unshared `V6Expr` roots. -/
def expandResolved (nodes : Array NodeV6) (childIds : Array (Array Nat))
    (rootIds : Array Nat) : Array V6Expr := Id.run do
  let mut exprs : Array V6Expr := Array.mkEmpty nodes.size
  for i in [0:nodes.size] do
    let cs := childIds[i]!.map fun cid => exprs.getD cid default
    exprs := exprs.push (expandNodeV6 nodes[i]! cs)
  return rootIds.map fun rid => exprs.getD rid default

/-- Expand an entire `ConstantV6` post-order DAG back to its unshared `V6Expr`
root tuple, using resolved child indices from `resolveAndCheckNodes`. -/
def expandDagV6 (c : ConstantV6) : Except String (Array V6Expr) := do
  if c.hdr.isProj then
    return #[]
  let (childIds, _, rootIds) ← resolveAndCheckNodes c
  return expandResolved c.nodes childIds rootIds

/-- Well-formedness predicate combining `WireCheckV6` acceptance and exact
re-encoding (`FormatOK`). -/
def FormatOK (c : ConstantV6) (bytes : ByteArray) : Prop :=
  checkConstantV6 c = .ok () ∧ encodeConstantV6 c = .ok bytes

/-- Semantic meaning relation (`SharingMeaning`): `bytes` decodes to a valid
`ConstantV6` whose acyclic post-order DAG expands to `roots`. -/
def SharingMeaning (c : ConstantV6) (roots : Array V6Expr) : Prop :=
  checkConstantV6 c = .ok () ∧ expandDagV6 c = .ok roots

/-! ## Core Bijectivity, Format, & Meaning Theorems -/

/-- **`v6Dag_meaning`**: every valid `ConstantV6` passing `WireCheckV6`
uniquely expands to an unshared `V6Expr` root tuple. -/
theorem v6Dag_meaning {c : ConstantV6} (hc : checkConstantV6 c = .ok ()) :
    ∃ roots : Array V6Expr, SharingMeaning c roots := by
  by_cases hproj : c.hdr.isProj = true
  · exact ⟨#[], hc, by simp [expandDagV6, hproj, pure, Except.pure]⟩
  · cases hres : resolveAndCheckNodes c with
    | error e =>
      exfalso
      have hc' := hc
      unfold checkConstantV6 at hc'
      cases hhdr : checkVariantHdr c.hdr with
      | error _ =>
        change (checkVariantHdr c.hdr >>= _) = Except.ok () at hc'
        rw [hhdr] at hc'; cases hc'
      | ok _ =>
        change (checkVariantHdr c.hdr >>= _) = Except.ok () at hc'
        rw [hhdr] at hc'
        change (if c.hdr.isProj = true then _ else _) = Except.ok () at hc'
        rw [ite_eq_right hproj] at hc'
        by_cases h1 : (!Addr64.tableValid c.constRefs) = true
        · rw [ite_eq_left h1] at hc'; cases hc'
        rw [ite_eq_right h1] at hc'
        by_cases h2 : (!Addr64.tableValid c.natBlobs) = true
        · rw [ite_eq_left h2] at hc'; cases hc'
        rw [ite_eq_right h2] at hc'
        by_cases h3 : (!Addr64.tableValid c.strBlobs) = true
        · rw [ite_eq_left h3] at hc'; cases hc'
        rw [ite_eq_right h3] at hc'
        by_cases h4 : (!univTableSorted c.univs) = true
        · rw [ite_eq_left h4] at hc'; cases hc'
        rw [ite_eq_right h4] at hc'
        by_cases h5 : c.nodes.isEmpty = true
        · rw [ite_eq_left h5] at hc'; cases hc'
        rw [ite_eq_right h5] at hc'
        change (resolveAndCheckNodes c >>= _) = Except.ok () at hc'
        rw [hres] at hc'; cases hc'
    | ok triple =>
      obtain ⟨childIds, _, rootIds⟩ := triple
      exact ⟨expandResolved c.nodes childIds rootIds, hc,
        by simp [expandDagV6, hproj, hres, bind, Except.bind, pure, Except.pure]⟩

/-- **Reverse direction of `v6Dag_bijective`**: every accepted byte sequence
decodes to a `WireCheckV6`-valid `ConstantV6` that re-encodes identically. -/
theorem decodeConstantV6Checked_ok_imp {bytes : ByteArray} {c : ConstantV6}
    (h : decodeConstantV6Checked bytes = .ok c) :
    FormatOK c bytes := by
  unfold decodeConstantV6Checked at h
  simp only [bind, Except.bind] at h
  cases hd : decodeConstantV6 bytes with
  | error e => simp [hd] at h
  | ok c0 =>
    simp only [hd] at h
    cases hc : checkConstantV6 c0 with
    | error e => simp [hc] at h
    | ok _ =>
      simp only [hc] at h
      cases he : encodeConstantV6 c0 with
      | error e => simp [he] at h
      | ok re =>
        simp only [he] at h
        split at h
        · contradiction
        · rename_i hneq
          have hcEq : c0 = c := by
            simp only [pure, Except.pure, Except.ok.injEq] at h
            exact h
          have hreEq : re = bytes := by
            cases hb : (re != bytes) with
            | false => simpa [bne, hb] using hb
            | true => simp [hb] at hneq
          subst hcEq hreEq
          exact ⟨hc, he⟩

/-- **`v6Dag_format`**: every byte sequence passing `decodeConstantV6Checked`
has a unique canonical encoding and preserves `FormatOK`. -/
theorem v6Dag_format {bytes : ByteArray} {c : ConstantV6}
    (h : decodeConstantV6Checked bytes = .ok c) :
    checkConstantV6 c = .ok () ∧ encodeConstantV6 c = .ok bytes :=
  decodeConstantV6Checked_ok_imp h

/-- **`v6Dag_unique_bytes`**: two valid `IxON v6` wire encodings decoding to the
same `ConstantV6` are byte-identical (no Merkle de-lamination!). -/
theorem v6Dag_unique_bytes {b₁ b₂ : ByteArray} {c : ConstantV6}
    (h₁ : decodeConstantV6Checked b₁ = .ok c)
    (h₂ : decodeConstantV6Checked b₂ = .ok c) :
    b₁ = b₂ := by
  have he₁ := (decodeConstantV6Checked_ok_imp h₁).2
  have he₂ := (decodeConstantV6Checked_ok_imp h₂).2
  rw [he₁] at he₂
  exact Except.ok.inj he₂

/-- **`v6Dag_unique_constant`**: deterministic decoder (no ambiguity). -/
theorem v6Dag_unique_constant {b : ByteArray} {c₁ c₂ : ConstantV6}
    (h₁ : decodeConstantV6Checked b = .ok c₁)
    (h₂ : decodeConstantV6Checked b = .ok c₂) :
    c₁ = c₂ := by
  rw [h₁] at h₂
  exact Except.ok.inj h₂

/-- **`v6BigNat_bijective`**: `deBigNatV6` and `serBigNatV6` satisfy strict
canonical re-encoding and byte uniqueness for all `n >= 2^64`. -/
theorem v6BigNat_bijective {bs : ByteArray} {n : Nat}
    (h : deBigNatV6 bs = .ok n) :
    serBigNatV6 n = .ok bs ∧ twoPow64 ≤ n := by
  refine ⟨serBigNatV6_deBigNatV6 h, ?_⟩
  have hser := serBigNatV6_deBigNatV6 h
  unfold serBigNatV6 at hser
  exact Nat.le_of_not_lt fun hlt => by
    change (if n < twoPow64 then _ else _) = Except.ok bs at hser
    rw [ite_eq_left hlt] at hser
    cases hser

/-! ## Forward `PutM`/`GetM` Round-Trip (`encodeConstantV6_decodeConstantV6`) -/

/-- Exact universe well-formedness predicate: every compressed successor run
fits in a `UInt64` (necessary because `putUniv` encodes run counts mod `2^64`). -/
def univWireWF : Ixon.Univ → Prop
  | .zero => True
  | u@(.succ inner) => u.succCountNat < UInt64.size ∧ univWireWF inner
  | .max a b => univWireWF a ∧ univWireWF b
  | .imax a b => univWireWF a ∧ univWireWF b
  | .var _ => True

/-- Exact 64-bit representability bounds for `ConstantV6` wire counts and
`univWireWF` successor runs (necessary because `putTagN` and `putUniv`
encode counts modulo `2^64`). -/
structure WireBoundsV6 (c : ConstantV6) : Prop where
  refs_lt : c.constRefs.size < UInt64.size
  nats_lt : c.natBlobs.size < UInt64.size
  strs_lt : c.strBlobs.size < UInt64.size
  univs_lt : c.univs.size < UInt64.size
  nodes_lt : c.nodes.size < UInt64.size
  roots_lt : c.hdr.nRoots < UInt64.size
  univs_wf : ∀ u ∈ c.univs.toList, univWireWF u
  muts_ctors_lt : match c.hdr with
    | .muts members => ∀ m ∈ members.toList, match m with
      | .indc _ _ _ _ ctors => ctors.size < UInt64.size
      | _ => True
    | _ => True

section CodecRoundTrip

private def Reads (getm : GetM α) (bytes : ByteArray) (value : α) : Prop :=
  ∀ before after,
    getm { idx := before.size, bytes := before ++ bytes ++ after } =
      .ok value { idx := before.size + bytes.size, bytes := before ++ bytes ++ after }

private def Writes (putm : PutM Unit) (bytes : ByteArray) : Prop :=
  ∀ before, putm.run before = ((), before ++ bytes)

private theorem Reads.pure {α : Type} (value : α) :
    Reads (pure value : GetM α) ByteArray.empty value := by
  intro before after
  change (EStateM.pure value) _ = _
  simp [EStateM.pure]

private theorem Reads.bind {α β : Type} {getm : GetM α} {next : α → GetM β}
    {left right : ByteArray} {middle : α} {value : β}
    (hleft : Reads getm left middle) (hright : Reads (next middle) right value) :
    Reads (getm >>= next) (left ++ right) value := by
  intro before after
  change (EStateM.bind getm next) _ = _
  rw [show before ++ (left ++ right) ++ after = before ++ left ++ (right ++ after) by
    simp [ByteArray.append_assoc]]
  rw [EStateM.bind, hleft before (right ++ after)]
  simpa [ByteArray.append_assoc, Nat.add_assoc] using hright (before ++ left) after

private theorem Reads.map {α β : Type} {getm : GetM α} {f : α → β}
    {bytes : ByteArray} {value : α} (h : Reads getm bytes value) :
    Reads (f <$> getm) bytes (f value) := by
  intro before after
  have h1 := h before after
  change (EStateM.map f getm) { idx := before.size, bytes := before ++ bytes ++ after } = _
  simp only [EStateM.map, h1]

private theorem Reads.checkCount {α : Type} {getm : GetM α} {bytes : ByteArray} {value : α}
    (count : UInt64) (minBytes : Nat)
    (hsize : count.toNat * minBytes ≤ bytes.size)
    (hread : Reads getm bytes value) :
    Reads (do Ixon.checkCount count minBytes; getm) bytes value := by
  intro before after
  have hrem : ¬ count.toNat * minBytes > (before ++ bytes ++ after).size - before.size := by
    simp only [ByteArray.size_append]; omega
  have hchk : Ixon.checkCount count minBytes
      { idx := before.size, bytes := before ++ bytes ++ after } =
      .ok () { idx := before.size, bytes := before ++ bytes ++ after } := by
    unfold Ixon.checkCount
    change (EStateM.bind EStateM.get _) _ = _
    simp only [EStateM.bind, EStateM.get, hrem, ite_false]
    rfl
  change (EStateM.bind (Ixon.checkCount count minBytes) _) _ = _
  rw [EStateM.bind, hchk]
  exact hread before after

private theorem Writes.pure : Writes (pure () : PutM Unit) ByteArray.empty := by
  intro before
  change ((), before) = ((), before ++ ByteArray.empty)
  simp [ByteArray.append_empty]

private theorem Writes.bind {leftM rightM : PutM Unit} {left right : ByteArray}
    (hleft : Writes leftM left) (hright : Writes rightM right) :
    Writes (leftM >>= fun _ => rightM) (left ++ right) := by
  intro before
  change StateT.bind leftM (fun _ => rightM) before = _
  have hl := hleft before
  change leftM before = ((), before ++ left) at hl
  have hr := hright (before ++ left)
  change rightM (before ++ left) = ((), (before ++ left) ++ right) at hr
  rw [StateT.bind, hl]
  change rightM (before ++ left) = _
  rw [hr]
  simp [ByteArray.append_assoc]

private theorem Writes.runPut {putm : PutM Unit} {bytes : ByteArray}
    (h : Writes putm bytes) : Ixon.runPut putm = bytes := by
  rw [Ixon.runPut, h ByteArray.empty]
  simp

private theorem runGetExact_of_reads {α : Type} {getm : GetM α} {bytes : ByteArray} {value : α}
    (h : Reads getm bytes value) : Ixon.runGetExact getm bytes = .ok value := by
  unfold Ixon.runGetExact
  have hr := h ByteArray.empty ByteArray.empty
  simp only [ByteArray.empty_append, ByteArray.append_empty,
    ByteArray.size_empty, Nat.zero_add] at hr
  change EStateM.run getm { idx := 0, bytes } = _ at hr
  rw [hr]
  simp

private theorem putU8_writes (byte : UInt8) : Writes (putU8 byte) [byte].toByteArray := by
  intro before
  simp only [putU8, StateT.run]
  change StateT.modifyGet _ before = _
  simp [StateT.modifyGet]
  rfl

private theorem getU8_reads (byte : UInt8) : Reads getU8 [byte].toByteArray byte := by
  intro before after
  unfold getU8
  change (EStateM.bind EStateM.get _) ({ idx := before.size, bytes := before ++ [byte].toByteArray ++ after } : Ixon.GetState) = _
  simp only [EStateM.bind, EStateM.get]
  rw [ite_eq_left (by simp only [ByteArray.size_append, List.size_toByteArray, List.length_cons, List.length_nil]; omega)]
  change (EStateM.bind (EStateM.set _) _) _ = _
  simp only [EStateM.bind, EStateM.set]
  change (EStateM.pure _) _ = _
  simp only [EStateM.pure, EStateM.Result.ok.injEq]
  constructor
  · rw [getElem!_pos _ _ (by simp only [ByteArray.size_append, List.size_toByteArray, List.length_cons, List.length_nil]; omega)]
    rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append, List.size_toByteArray, List.length_cons, List.length_nil]; omega)]
    rw [ByteArray.getElem_append_right (by omega)]
    simp
  · simp

private theorem putBytes_writes (bs : ByteArray) : Writes (putBytes bs) bs := by
  intro before
  simp only [putBytes, StateT.run]
  change StateT.modifyGet _ before = _
  simp [StateT.modifyGet]
  rfl

private theorem getBytes_reads (bs : ByteArray) : Reads (getBytes bs.size) bs bs := by
  intro before after
  unfold getBytes
  change (EStateM.bind EStateM.get _) ({ idx := before.size, bytes := before ++ bs ++ after } : Ixon.GetState) = _
  simp only [EStateM.bind, EStateM.get]
  rw [ite_eq_left (by simp [ByteArray.size_append])]
  change (EStateM.bind (EStateM.set _) _) _ = _
  simp only [EStateM.bind, EStateM.set]
  change (EStateM.pure _) _ = _
  simp only [EStateM.pure, EStateM.Result.ok.injEq]
  constructor
  · calc (before ++ bs ++ after).extract before.size (before.size + bs.size)
        = (bs ++ after).extract 0 bs.size := by
          rw [show before ++ bs ++ after = before ++ (bs ++ after) by simp [ByteArray.append_assoc]]
          simpa using ByteArray.extract_append_size_add (a := before) (b := bs ++ after) (i := 0) (j := bs.size)
      _ = bs := ByteArray.extract_append_eq_left rfl
  · simp

private theorem uint64_lowByte_or_shifted (x : UInt64) :
    x.toUInt8.toUInt64 ||| ((x >>> 8) <<< 8) = x := by
  rw [← UInt64.toNat_inj]
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
    UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]
  change x.toNat % 256 ||| (x.toNat >>> 8 <<< 8) % 18446744073709551616 = x.toNat
  have hhigh : x.toNat >>> 8 <<< 8 < 18446744073709551616 :=
    Nat.lt_of_le_of_lt
      (by simpa [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] using Nat.div_mul_le_self x.toNat (2 ^ 8))
      x.toNat_lt
  rw [Nat.mod_eq_of_lt hhigh, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  simpa [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm] using
    Nat.mod_add_div x.toNat 256

private def trimmedBytes : UInt64 → Nat → ByteArray
  | _, 0 => ByteArray.empty
  | x, len + 1 => [x.toUInt8].toByteArray ++ trimmedBytes (x >>> 8) len

private def shiftBytes : UInt64 → Nat → UInt64
  | x, 0 => x
  | x, len + 1 => shiftBytes (x >>> 8) len

private theorem shiftBytes_toNat (x : UInt64) (len : Nat) :
    (shiftBytes x len).toNat = x.toNat >>> (8 * len) := by
  induction len generalizing x with
  | zero => simp [shiftBytes]
  | succ len ih =>
    simp only [shiftBytes, ih, UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reduceMod]
    rw [← Nat.shiftRight_add]; congr 1; omega

private theorem trimmed_roundtrip (x : UInt64) (len : Nat) (h : shiftBytes x len = 0) :
    x.toNat < 2 ^ (8 * len) := by
  have ht : (shiftBytes x len).toNat = 0 := congrArg UInt64.toNat h
  rw [shiftBytes_toNat, Nat.shiftRight_eq_div_pow] at ht
  have hpos : 0 < 2 ^ (8 * len) := Nat.pow_pos (by decide)
  exact Nat.lt_of_div_eq_zero hpos ht

private theorem shiftBytes_eq_zero_of_lt (x : UInt64) (len : Nat)
    (h : x.toNat < 2 ^ (8 * len)) : shiftBytes x len = 0 := by
  rw [← UInt64.toNat_inj, shiftBytes_toNat, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt h

private theorem putU64TrimmedLEAux_writes (x : UInt64) (len : Nat) :
    Writes (putU64TrimmedLEAux x len) (trimmedBytes x len) := by
  induction len generalizing x with
  | zero => simpa [putU64TrimmedLEAux, trimmedBytes] using Writes.pure
  | succ len ih =>
    simpa [putU64TrimmedLEAux, trimmedBytes] using (putU8_writes x.toUInt8).bind (ih (x >>> 8))

private theorem getU64TrimmedLEAux_reads (x : UInt64) (len : Nat)
    (hbound : x.toNat < 2 ^ (8 * len)) :
    Reads (getU64TrimmedLEAux len) (trimmedBytes x len) x := by
  induction len generalizing x with
  | zero =>
    have hx : x = 0 := UInt64.toNat_inj.mp (by simp at hbound; exact hbound)
    subst hx; simpa [getU64TrimmedLEAux, trimmedBytes] using Reads.pure (0 : UInt64)
  | succ len ih =>
    have hshift : (x >>> 8).toNat < 2 ^ (8 * len) := by
      simp only [UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ (8 * (len + 1)) = 2 ^ 8 * 2 ^ (8 * len) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow] at hbound
      exact Nat.div_lt_of_lt_mul hbound
    have h := (getU8_reads x.toUInt8).bind
      (next := fun lo : UInt8 => do
        let hi ← getU64TrimmedLEAux len
        pure (lo.toUInt64 ||| (hi <<< 8)))
      ((ih (x >>> 8) hshift).bind
        (next := fun hi : UInt64 => pure (x.toUInt8.toUInt64 ||| (hi <<< 8)))
        (Reads.pure (x.toUInt8.toUInt64 ||| ((x >>> 8) <<< 8))))
    rw [uint64_lowByte_or_shifted] at h
    simpa [getU64TrimmedLEAux, trimmedBytes, ByteArray.append_empty] using h

private theorem putU64LELen_writes (x : UInt64) (len : Nat) :
    Writes (putU64LELen x len) (trimmedBytes x len) := by
  induction len generalizing x with
  | zero => simpa [putU64LELen, trimmedBytes] using Writes.pure
  | succ len ih =>
    simpa [putU64LELen, trimmedBytes] using (putU8_writes x.toUInt8).bind (ih (x >>> 8))

private theorem getU64LELen_reads (x : UInt64) (len : Nat)
    (hbound : x.toNat < 2 ^ (8 * len)) :
    Reads (getU64LELen len) (trimmedBytes x len) x := by
  induction len generalizing x with
  | zero =>
    have hx : x = 0 := UInt64.toNat_inj.mp (by simp at hbound; exact hbound)
    subst hx; simpa [getU64LELen, trimmedBytes] using Reads.pure (0 : UInt64)
  | succ len ih =>
    have hshift : (x >>> 8).toNat < 2 ^ (8 * len) := by
      simp only [UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ (8 * (len + 1)) = 2 ^ 8 * 2 ^ (8 * len) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow] at hbound
      exact Nat.div_lt_of_lt_mul hbound
    have h := (getU8_reads x.toUInt8).bind
      (next := fun lo : UInt8 => do
        let hi ← getU64LELen len
        pure (lo.toUInt64 ||| (hi <<< 8)))
      ((ih (x >>> 8) hshift).bind
        (next := fun hi : UInt64 => pure (x.toUInt8.toUInt64 ||| (hi <<< 8)))
        (Reads.pure (x.toUInt8.toUInt64 ||| ((x >>> 8) <<< 8))))
    rw [uint64_lowByte_or_shifted] at h
    simpa [getU64LELen, trimmedBytes, ByteArray.append_empty] using h

private def tagNBytes (f : Nat) (flag : UInt8) (value : UInt64) : ByteArray :=
  let v := value.toNat
  let lead := 2 ^ (8 - f - 1)
  let mbit := 2 ^ (8 - f - 2)
  if v < tagNEnd1 f then
    [tagNHeader f flag v].toByteArray
  else if v < tagNEnd2 f then
    [tagNHeader f flag (lead + (v - tagNEnd1 f) / 256)].toByteArray ++
      [((v - tagNEnd1 f) % 256).toUInt8].toByteArray
  else if v < tagNEnd3 f then
    [tagNHeader f flag (lead + mbit)].toByteArray ++ trimmedBytes (v - tagNEnd2 f).toUInt64 2
  else if v < tagNEnd4 f then
    [tagNHeader f flag (lead + mbit + 1)].toByteArray ++ trimmedBytes (v - tagNEnd3 f).toUInt64 3
  else if v < tagNEnd5 f then
    [tagNHeader f flag (lead + mbit + 2)].toByteArray ++ trimmedBytes (v - tagNEnd4 f).toUInt64 4
  else
    [tagNHeader f flag (lead + mbit + 3)].toByteArray ++ trimmedBytes (v - tagNEnd5 f).toUInt64 8

private theorem tagNBytes_size_pos (f : Nat) (flag : UInt8) (value : UInt64) :
    0 < (tagNBytes f flag value).size := by
  unfold tagNBytes
  by_cases h1 : value.toNat < tagNEnd1 f
  · simp [h1]
  · by_cases h2 : value.toNat < tagNEnd2 f
    · simp [h1, h2]
    · by_cases h3 : value.toNat < tagNEnd3 f
      · simp only [h1, h2, h3, ↓reduceIte, ByteArray.size_append, List.size_toByteArray,
          List.length_cons, List.length_nil]; omega
      · by_cases h4 : value.toNat < tagNEnd4 f
        · simp only [h1, h2, h3, h4, ↓reduceIte, ByteArray.size_append, List.size_toByteArray,
            List.length_cons, List.length_nil]; omega
        · by_cases h5 : value.toNat < tagNEnd5 f
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, ByteArray.size_append, List.size_toByteArray,
              List.length_cons, List.length_nil]; omega
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, ByteArray.size_append, List.size_toByteArray,
              List.length_cons, List.length_nil]; omega

private theorem putTagN_writes (f : Nat) (flag : UInt8) (value : UInt64) :
    Writes (putTagN f flag value) (tagNBytes f flag value) := by
  unfold putTagN tagNBytes
  dsimp only
  split
  · exact putU8_writes _
  · split
    · exact (putU8_writes _).bind (putU8_writes _)
    · split
      · exact (putU8_writes _).bind (putU64TrimmedLEAux_writes _ 2)
      · split
        · exact (putU8_writes _).bind (putU64TrimmedLEAux_writes _ 3)
        · split
          · exact (putU8_writes _).bind (putU64TrimmedLEAux_writes _ 4)
          · exact (putU8_writes _).bind (putU64TrimmedLEAux_writes _ 8)

private theorem tagNHeader_split (f : Nat) (flag : UInt8) (payload : Nat)
    (hf : f = 0 ∨ f = 2 ∨ f = 4) (hflag : flag.toNat < 2 ^ f) (hp : payload < 2 ^ (8 - f)) :
    (tagNHeader f flag payload).toNat / 2 ^ (8 - f) = flag.toNat ∧
    (tagNHeader f flag payload).toNat % 2 ^ (8 - f) = payload := by
  have hlt : flag.toNat * 2 ^ (8 - f) + payload < 256 := by
    rcases hf with rfl | rfl | rfl <;> omega
  have hto : (tagNHeader f flag payload).toNat = flag.toNat * 2 ^ (8 - f) + payload := by
    unfold tagNHeader
    simpa [UInt8.toNat_ofNat] using Nat.mod_eq_of_lt hlt
  rw [hto]
  constructor
  · have hpos : 0 < 2 ^ (8 - f) := by rcases hf with rfl | rfl | rfl <;> decide
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hp, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]

private inductive RelList {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : RelList R [] []
  | cons {a b as bs} : R a b → RelList R as bs → RelList R (a :: as) (b :: bs)

private theorem push_append_toArray {α : Type} (acc : Array α) (x : α) (xs : List α) :
    acc.push x ++ xs.toArray = acc ++ (x :: xs).toArray := by
  rw [Array.push_eq_append, Array.append_assoc]
  congr 1
  apply Array.ext <;> simp

private theorem array_getElem!_set! {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hi : i < a.size) (hj : j < a.size) :
    (a.set! i v)[j]! = if i = j then v else a[j]! := by
  have hsz : (a.setIfInBounds i v).size = a.size := Array.size_setIfInBounds
  rw [getElem!_pos (a.set! i v) j (by change j < (a.setIfInBounds i v).size; rw [hsz]; exact hj),
    getElem!_pos a j hj]
  by_cases he : i = j
  · subst he; rw [ite_eq_left rfl]; exact Array.getElem_setIfInBounds_self (by rw [hsz]; exact hi)
  · rw [ite_eq_right he]
    change (a.setIfInBounds i v)[j]'(by rw [hsz]; exact hj) = a[j]'hj
    exact Array.getElem_setIfInBounds_ne (by exact hj) he

private theorem forIn_range'_shift {α : Type} (getm : GetM α) :
    ∀ (n start : Nat) (a0 : Array α),
      forIn (m := GetM) (List.range' start n) a0
        (fun _ s => getm >>= fun v => Pure.pure (ForInStep.yield (s.push v))) =
      forIn (m := GetM) (List.range' 0 n) a0
        (fun _ s => getm >>= fun v => Pure.pure (ForInStep.yield (s.push v)))
  | 0, _, _ => rfl
  | n + 1, start, a0 => by
    simp only [List.range'_succ, List.forIn_cons, bind_assoc, pure_bind]
    congr 1; funext v
    rw [forIn_range'_shift getm n (start + 1), forIn_range'_shift getm n 1]

private theorem Reads.bind_pure {α β : Type} {getm : GetM α} {f : α → β}
    {bytes : ByteArray} {v : α} (h : Reads getm bytes v) :
    Reads (getm >>= fun a => Pure.pure (f a)) bytes (f v) := by
  intro before after
  have h1 := h before after
  change EStateM.bind getm (fun a => EStateM.pure (f a)) _ = _
  rw [EStateM.bind, h1]
  rfl

private theorem forIn_id_yield_eq_foldl {α β : Type} (f : β → α → β) :
    ∀ (xs : List α) (acc : β),
      forIn (m := Id) xs acc (fun a b => pure (ForInStep.yield (f b a))) = xs.foldl f acc
  | [], _ => rfl
  | x :: xs, acc => by
    rw [List.forIn_cons, List.foldl_cons]
    exact forIn_id_yield_eq_foldl f xs (f acc x)

private theorem getTagN_reads (f : Nat) (hf : f = 0 ∨ f = 2 ∨ f = 4) (flag : UInt8)
    (value : UInt64) (hflag : flag.toNat < 2 ^ f) :
    Reads (getTagN f) (tagNBytes f flag value) ⟨flag, value⟩ := by
  have hvn : value.toNat < 2 ^ 64 := value.toNat_lt
  have hflag_eq : flag.toNat.toUInt8 = flag := UInt8.ofNat_toNat
  have hval_id : value.toNat.toUInt64 = value := by
    rw [← UInt64.toNat_inj]
    change value.toNat % 2 ^ 64 = value.toNat
    exact Nat.mod_eq_of_lt hvn
  unfold tagNBytes getTagN
  dsimp only
  split
  · rename_i h1
    have hsp := tagNHeader_split f flag value.toNat hf hflag
      (by rcases hf with rfl | rfl | rfl <;> simp only [tagNEnd1] at h1 ⊢ <;> omega)
    have hlt1 : value.toNat < 2 ^ (8 - f - 1) := by simpa [tagNEnd1] using h1
    have hres := (getU8_reads (tagNHeader f flag value.toNat)).bind
      (next := fun b =>
        let flag' := (b.toNat / 2 ^ (8 - f)).toUInt8
        let p := b.toNat % 2 ^ (8 - f)
        if p < 2 ^ (8 - f - 1) then pure ⟨flag', p.toUInt64⟩
        else if p - 2 ^ (8 - f - 1) < 2 ^ (8 - f - 2) then
          getU8 >>= fun lo =>
            pure ⟨flag', (tagNEnd1 f + (p - 2 ^ (8 - f - 1)) * 256 + lo.toNat).toUInt64⟩
        else getTagNWide f flag' (p - 2 ^ (8 - f - 1) - 2 ^ (8 - f - 2)))
      (by simp only [hsp.1, hsp.2, hlt1, hflag_eq, ↓reduceIte, hval_id]; exact Reads.pure _)
    simpa [ByteArray.append_empty] using hres
  · rename_i h1
    split
    · rename_i h2
      let d := value.toNat - tagNEnd1 f
      have hpay : 2 ^ (8 - f - 1) + d / 256 < 2 ^ (8 - f) := by
        rcases hf with rfl | rfl | rfl <;> simp only [tagNEnd1, tagNEnd2, d] at h1 h2 ⊢ <;> omega
      have hsp := tagNHeader_split f flag (2 ^ (8 - f - 1) + d / 256) hf hflag hpay
      have hnot1 : ¬ 2 ^ (8 - f - 1) + d / 256 < 2 ^ (8 - f - 1) := by omega
      have h2' : d / 256 < 2 ^ (8 - f - 2) := by
        rcases hf with rfl | rfl | rfl <;> simp only [tagNEnd1, tagNEnd2, d] at h1 h2 ⊢ <;> omega
      have hlo : (d % 256).toUInt8.toNat = d % 256 := Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
      have hval : (tagNEnd1 f + d / 256 * 256 + d % 256).toUInt64 = value := by
        rw [← UInt64.toNat_inj]
        change (tagNEnd1 f + d / 256 * 256 + d % 256) % 2 ^ 64 = value.toNat
        have hsum : tagNEnd1 f + d / 256 * 256 + d % 256 = value.toNat := by omega
        rw [hsum, Nat.mod_eq_of_lt hvn]
      have hsub : 2 ^ (8 - f - 1) + d / 256 - 2 ^ (8 - f - 1) = d / 256 := Nat.add_sub_cancel_left _ _
      have hloR := (getU8_reads (d % 256).toUInt8).bind
        (next := fun lo : UInt8 => pure (⟨flag, (tagNEnd1 f + d / 256 * 256 + lo.toNat).toUInt64⟩ : TagN))
        (Reads.pure (⟨flag, (tagNEnd1 f + d / 256 * 256 + (d % 256).toUInt8.toNat).toUInt64⟩ : TagN))
      rw [hlo, hval] at hloR
      have hstep := (getU8_reads (tagNHeader f flag (2 ^ (8 - f - 1) + d / 256))).bind
        (next := fun b =>
          let flag' := (b.toNat / 2 ^ (8 - f)).toUInt8
          let p := b.toNat % 2 ^ (8 - f)
          if p < 2 ^ (8 - f - 1) then pure ⟨flag', p.toUInt64⟩
          else if p - 2 ^ (8 - f - 1) < 2 ^ (8 - f - 2) then
            getU8 >>= fun lo =>
              pure ⟨flag', (tagNEnd1 f + (p - 2 ^ (8 - f - 1)) * 256 + lo.toNat).toUInt64⟩
          else getTagNWide f flag' (p - 2 ^ (8 - f - 1) - 2 ^ (8 - f - 2)))
        (by
          simp only [hsp.1, hsp.2, hnot1, hsub, h2', hflag_eq, ↓reduceIte]
          simpa [ByteArray.append_empty] using hloR)
      exact hstep
    · rename_i h2
      have hwide : ∀ (k : Nat) (base : Nat) (code : Nat) (hlen : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 8),
          base ≤ value.toNat → value.toNat - base < 2 ^ (8 * k) →
          (k = 2 → code = 0 ∧ base = tagNEnd2 f) →
          (k = 3 → code = 1 ∧ base = tagNEnd3 f) →
          (k = 4 → code = 2 ∧ base = tagNEnd4 f) →
          (k = 8 → code = 3 ∧ base = tagNEnd5 f) →
          Reads (getU8 >>= fun b =>
            let flag' := (b.toNat / 2 ^ (8 - f)).toUInt8
            let p := b.toNat % 2 ^ (8 - f)
            if p < 2 ^ (8 - f - 1) then pure ⟨flag', p.toUInt64⟩
            else if p - 2 ^ (8 - f - 1) < 2 ^ (8 - f - 2) then
              getU8 >>= fun lo =>
                pure ⟨flag', (tagNEnd1 f + (p - 2 ^ (8 - f - 1)) * 256 + lo.toNat).toUInt64⟩
            else getTagNWide f flag' (p - 2 ^ (8 - f - 1) - 2 ^ (8 - f - 2)))
            ([tagNHeader f flag (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + code)].toByteArray ++
              trimmedBytes (value.toNat - base).toUInt64 k)
            ⟨flag, value⟩ := by
        intro k base code hlen hge hlt hc0 hc1 hc2 hc3
        have hcode_lt : code < 4 := by
          rcases hlen with rfl | rfl | rfl | rfl
          · exact (hc0 rfl).1 ▸ by decide
          · exact (hc1 rfl).1 ▸ by decide
          · exact (hc2 rfl).1 ▸ by decide
          · exact (hc3 rfl).1 ▸ by decide
        have hpay : 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + code < 2 ^ (8 - f) := by
          rcases hf with rfl | rfl | rfl <;> simp only [Nat.reduceSub, Nat.reducePow] at * <;> omega
        have hsp := tagNHeader_split f flag (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + code) hf hflag hpay
        have hnot1 : ¬ 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + code < 2 ^ (8 - f - 1) :=
          Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        have hnot2 : ¬ 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + code - 2 ^ (8 - f - 1) <
            2 ^ (8 - f - 2) := by
          have hsub : 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + code - 2 ^ (8 - f - 1) =
              2 ^ (8 - f - 2) + code := by
            rw [Nat.add_assoc, Nat.add_sub_cancel_left]
          rw [hsub]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
        have hcs : 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + code - 2 ^ (8 - f - 1) -
            2 ^ (8 - f - 2) = code := by omega
        have hdx : ((value.toNat - base).toUInt64).toNat = value.toNat - base :=
          Nat.mod_eq_of_lt (by omega)
        have htr := getU64TrimmedLEAux_reads (value.toNat - base).toUInt64 k (by rw [hdx]; exact hlt)
        have hval : (base + (value.toNat - base)).toUInt64 = value := by
          rw [Nat.add_sub_of_le hge, hval_id]
        have hrw : Reads (getTagNWide f flag code) (trimmedBytes (value.toNat - base).toUInt64 k)
            ⟨flag, value⟩ := by
          rcases hlen with rfl | rfl | rfl | rfl
          · obtain ⟨rfl, rfl⟩ := hc0 rfl
            have hb := htr.bind (next := fun x : UInt64 => pure (⟨flag, (tagNEnd2 f + x.toNat).toUInt64⟩ : TagN))
              (Reads.pure (⟨flag, (tagNEnd2 f + ((value.toNat - tagNEnd2 f).toUInt64).toNat).toUInt64⟩ : TagN))
            rw [hdx, hval] at hb
            simpa [getTagNWide, ByteArray.append_empty] using hb
          · obtain ⟨rfl, rfl⟩ := hc1 rfl
            have hb := htr.bind (next := fun x : UInt64 => pure (⟨flag, (tagNEnd3 f + x.toNat).toUInt64⟩ : TagN))
              (Reads.pure (⟨flag, (tagNEnd3 f + ((value.toNat - tagNEnd3 f).toUInt64).toNat).toUInt64⟩ : TagN))
            rw [hdx, hval] at hb
            simpa [getTagNWide, ByteArray.append_empty] using hb
          · obtain ⟨rfl, rfl⟩ := hc2 rfl
            have hb := htr.bind (next := fun x : UInt64 => pure (⟨flag, (tagNEnd4 f + x.toNat).toUInt64⟩ : TagN))
              (Reads.pure (⟨flag, (tagNEnd4 f + ((value.toNat - tagNEnd4 f).toUInt64).toNat).toUInt64⟩ : TagN))
            rw [hdx, hval] at hb
            simpa [getTagNWide, ByteArray.append_empty] using hb
          · obtain ⟨rfl, rfl⟩ := hc3 rfl
            have hfit : tagNEnd5 f + (value.toNat - tagNEnd5 f) < 2 ^ 64 := by omega
            have hb := htr.bind (next := fun x : UInt64 =>
                if tagNEnd5 f + x.toNat < 2 ^ 64 then pure (⟨flag, (tagNEnd5 f + x.toNat).toUInt64⟩ : TagN)
                else throw "TagN value exceeds UInt64")
              (by simp only [hdx, hfit, ↓reduceIte]; rw [hval]; exact Reads.pure _)
            simpa [getTagNWide, ByteArray.append_empty] using hb
        have hret := (getU8_reads (tagNHeader f flag (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + code))).bind
          (next := fun b =>
            let flag' := (b.toNat / 2 ^ (8 - f)).toUInt8
            let p := b.toNat % 2 ^ (8 - f)
            if p < 2 ^ (8 - f - 1) then pure ⟨flag', p.toUInt64⟩
            else if p - 2 ^ (8 - f - 1) < 2 ^ (8 - f - 2) then
              getU8 >>= fun lo =>
                pure ⟨flag', (tagNEnd1 f + (p - 2 ^ (8 - f - 1)) * 256 + lo.toNat).toUInt64⟩
            else getTagNWide f flag' (p - 2 ^ (8 - f - 1) - 2 ^ (8 - f - 2)))
          (by simp only [hsp.1, hsp.2, hnot1, hnot2, hcs, hflag_eq, ↓reduceIte]; exact hrw)
        exact hret
      split
      · rename_i h3
        exact hwide 2 (tagNEnd2 f) 0 (.inl rfl)
          (Nat.le_of_not_lt h2)
          (by unfold tagNEnd3 at h3; omega)
          (fun _ => ⟨rfl, rfl⟩) (by omega) (by omega) (by omega)
      · rename_i h3
        split
        · rename_i h4
          exact hwide 3 (tagNEnd3 f) 1 (.inr (.inl rfl))
            (Nat.le_of_not_lt h3)
            (by unfold tagNEnd4 at h4; omega)
            (by omega) (fun _ => ⟨rfl, rfl⟩) (by omega) (by omega)
        · rename_i h4
          split
          · rename_i h5
            exact hwide 4 (tagNEnd4 f) 2 (.inr (.inr (.inl rfl)))
              (Nat.le_of_not_lt h4)
              (by unfold tagNEnd5 at h5; omega)
              (by omega) (by omega) (fun _ => ⟨rfl, rfl⟩) (by omega)
          · rename_i h5
            exact hwide 8 (tagNEnd5 f) 3 (.inr (.inr (.inr rfl)))
              (Nat.le_of_not_lt h5)
              (by omega)
              (by omega) (by omega) (by omega) (fun _ => ⟨rfl, rfl⟩)

private theorem putTagN0_writes (v : UInt64) : Writes (putTagN0 0 v) (tagNBytes 0 0 v) :=
  putTagN_writes 0 0 v

private theorem getTagN0_reads (v : UInt64) : Reads getTagN0 (tagNBytes 0 0 v) ⟨0, v⟩ :=
  getTagN_reads 0 (.inl rfl) 0 v (by decide)

private theorem putTagN4_writes (flag : UInt8) (v : UInt64) :
    Writes (putTagN4 flag v) (tagNBytes 4 flag v) :=
  putTagN_writes 4 flag v

private theorem getTagN4_reads (flag : UInt8) (v : UInt64) (hf : flag.toNat < 16) :
    Reads getTagN4 (tagNBytes 4 flag v) ⟨flag, v⟩ :=
  getTagN_reads 4 (.inr (.inr rfl)) flag v (by simpa using hf)

private theorem putTagN2_writes (flag : UInt8) (v : UInt64) :
    Writes (putTagN 2 flag v) (tagNBytes 2 flag v) :=
  putTagN_writes 2 flag v

private theorem getTagN2_reads (flag : UInt8) (v : UInt64) (hf : flag.toNat < 4) :
    Reads (getTagN 2) (tagNBytes 2 flag v) ⟨flag, v⟩ :=
  getTagN_reads 2 (.inr (.inl rfl)) flag v (by simpa using hf)

private theorem succCountNat_addSucc (count : Nat) (base : Ixon.Univ)
    (hb : ∀ u, base ≠ .succ u) :
    (Ixon.Univ.addSucc count base).succCountNat = count := by
  induction count with
  | zero =>
    cases base with
    | zero => rfl
    | succ u => exact absurd rfl (hb u)
    | max _ _ => rfl
    | imax _ _ => rfl
    | var _ => rfl
  | succ n ih =>
    simp only [Ixon.Univ.addSucc, Ixon.Univ.succCountNat, ih]; omega

private theorem addSucc_succCountNat (u : Ixon.Univ) :
    u.succBase.addSucc u.succCountNat = u := by
  induction u with
  | zero => rfl
  | succ inner ih =>
    simp only [Ixon.Univ.succBase, Ixon.Univ.succCountNat]
    rw [Nat.add_comm, Ixon.Univ.addSucc, ih]
  | max _ _ => rfl
  | imax _ _ => rfl
  | var _ => rfl

private theorem univ_wireEncode_size_pos (u : Ixon.Univ) : 0 < (univBytes u).size := by
  have hw : ∀ u : Ixon.Univ, ∃ bs, Writes (Ixon.putUniv u) bs ∧ 0 < bs.size := by
    intro u
    refine WellFounded.induction (C := fun u : Ixon.Univ =>
      ∃ bs, Writes (Ixon.putUniv u) bs ∧ 0 < bs.size)
      (measure (fun u : Ixon.Univ => sizeOf u)).wf u ?_
    intro u ih
    cases u with
    | zero =>
      exact ⟨tagNBytes 2 Ixon.Univ.FLAG_ZERO_SUCC 0,
        by simpa [Ixon.putUniv] using putTagN2_writes Ixon.Univ.FLAG_ZERO_SUCC 0,
        tagNBytes_size_pos _ _ _⟩
    | succ inner =>
      let u : Ixon.Univ := .succ inner
      have hlt : sizeOf u.succBase < sizeOf u := by
        change sizeOf inner.succBase < 1 + sizeOf inner
        have := Ixon.Univ.succBase_sizeOf_le inner; omega
      obtain ⟨bs, hbs, hpos⟩ := ih u.succBase hlt
      exact ⟨tagNBytes 2 Ixon.Univ.FLAG_ZERO_SUCC u.succCount ++ bs,
        by simpa [Ixon.putUniv, u] using (putTagN2_writes Ixon.Univ.FLAG_ZERO_SUCC u.succCount).bind hbs,
        by simp only [ByteArray.size_append]; exact Nat.add_pos_left (tagNBytes_size_pos _ _ _) _⟩
    | max a b =>
      obtain ⟨ba, ha, _⟩ := ih a (by simp_wf; omega)
      obtain ⟨bb, hb, _⟩ := ih b (by simp_wf; omega)
      exact ⟨tagNBytes 2 Ixon.Univ.FLAG_MAX 0 ++ (ba ++ bb),
        by simpa [Ixon.putUniv] using (putTagN2_writes Ixon.Univ.FLAG_MAX 0).bind (ha.bind hb),
        by simp only [ByteArray.size_append]; exact Nat.add_pos_left (tagNBytes_size_pos _ _ _) _⟩
    | imax a b =>
      obtain ⟨ba, ha, _⟩ := ih a (by simp_wf; omega)
      obtain ⟨bb, hb, _⟩ := ih b (by simp_wf; omega)
      exact ⟨tagNBytes 2 Ixon.Univ.FLAG_IMAX 0 ++ (ba ++ bb),
        by simpa [Ixon.putUniv] using (putTagN2_writes Ixon.Univ.FLAG_IMAX 0).bind (ha.bind hb),
        by simp only [ByteArray.size_append]; exact Nat.add_pos_left (tagNBytes_size_pos _ _ _) _⟩
    | var idx =>
      exact ⟨tagNBytes 2 Ixon.Univ.FLAG_VAR idx,
        by simpa [Ixon.putUniv] using putTagN2_writes Ixon.Univ.FLAG_VAR idx,
        tagNBytes_size_pos _ _ _⟩
  obtain ⟨bs, hbs, hpos⟩ := hw u
  have heq : univBytes u = bs := hbs.runPut
  rwa [heq]

private theorem putUniv_writes_univBytes (u : Ixon.Univ) :
    Writes (Ixon.putUniv u) (univBytes u) := by
  have hw : ∀ u : Ixon.Univ, ∃ bs, Writes (Ixon.putUniv u) bs := by
    intro u
    refine WellFounded.induction (C := fun u : Ixon.Univ => ∃ bs, Writes (Ixon.putUniv u) bs)
      (measure (fun u : Ixon.Univ => sizeOf u)).wf u ?_
    intro u ih
    cases u with
    | zero => exact ⟨_, by simpa [Ixon.putUniv] using putTagN2_writes Ixon.Univ.FLAG_ZERO_SUCC 0⟩
    | succ inner =>
      let u : Ixon.Univ := .succ inner
      have hlt : sizeOf u.succBase < sizeOf u := by
        change sizeOf inner.succBase < 1 + sizeOf inner
        have := Ixon.Univ.succBase_sizeOf_le inner; omega
      obtain ⟨bs, hbs⟩ := ih u.succBase hlt
      exact ⟨_, by simpa [Ixon.putUniv, u] using (putTagN2_writes Ixon.Univ.FLAG_ZERO_SUCC u.succCount).bind hbs⟩
    | max a b =>
      obtain ⟨ba, ha⟩ := ih a (by simp_wf; omega)
      obtain ⟨bb, hb⟩ := ih b (by simp_wf; omega)
      exact ⟨_, by simpa [Ixon.putUniv] using (putTagN2_writes Ixon.Univ.FLAG_MAX 0).bind (ha.bind hb)⟩
    | imax a b =>
      obtain ⟨ba, ha⟩ := ih a (by simp_wf; omega)
      obtain ⟨bb, hb⟩ := ih b (by simp_wf; omega)
      exact ⟨_, by simpa [Ixon.putUniv] using (putTagN2_writes Ixon.Univ.FLAG_IMAX 0).bind (ha.bind hb)⟩
    | var idx => exact ⟨_, by simpa [Ixon.putUniv] using putTagN2_writes Ixon.Univ.FLAG_VAR idx⟩
  obtain ⟨bs, hbs⟩ := hw u
  have heq : univBytes u = bs := hbs.runPut
  rwa [heq]

private theorem getUnivFuel_reads_univBytes (u : Ixon.Univ) (h : univWireWF u) :
    ∀ fuel, (univBytes u).size ≤ fuel → Reads (Ixon.getUnivFuel fuel) (univBytes u) u := by
  revert h
  refine WellFounded.induction (C := fun u : Ixon.Univ =>
    univWireWF u → ∀ fuel, (univBytes u).size ≤ fuel →
      Reads (Ixon.getUnivFuel fuel) (univBytes u) u)
    (measure (fun u : Ixon.Univ => sizeOf u)).wf u ?_
  intro u ih hw fuel hfuel
  cases fuel with
  | zero =>
    exact absurd (Nat.lt_of_lt_of_le (univ_wireEncode_size_pos u) hfuel) (Nat.not_lt_zero _)
  | succ fuel =>
    cases u with
    | zero =>
      have heq : univBytes .zero = tagNBytes 2 Ixon.Univ.FLAG_ZERO_SUCC 0 := by
        exact (by simpa [Ixon.putUniv] using putTagN2_writes Ixon.Univ.FLAG_ZERO_SUCC 0 :
          Writes (Ixon.putUniv .zero) _).runPut
      rw [heq]
      have hr := (getTagN2_reads Ixon.Univ.FLAG_ZERO_SUCC 0 (by decide)).bind
        (next := Ixon.getUnivFromTag (Ixon.getUnivFuel fuel)) (Reads.pure Ixon.Univ.zero)
      simpa [Ixon.getUnivFuel, Ixon.getUnivFromTag, Ixon.Univ.FLAG_ZERO_SUCC,
        ByteArray.append_empty] using hr
    | succ inner =>
      let u : Ixon.Univ := .succ inner
      have hcnt_lt : u.succCountNat < UInt64.size := hw.1
      have hbase_wf : univWireWF u.succBase := by
        have : ∀ x : Ixon.Univ, univWireWF x → univWireWF x.succBase := by
          intro x hx; induction x with
          | zero | max _ _ | imax _ _ | var _ => exact hx
          | succ _ ihx => exact ihx hx.2
        exact this inner hw.2
      have hputU : Writes (Ixon.putUniv u) (tagNBytes 2 Ixon.Univ.FLAG_ZERO_SUCC u.succCount ++ univBytes u.succBase) := by
        simpa [Ixon.putUniv, u] using
          (putTagN2_writes Ixon.Univ.FLAG_ZERO_SUCC u.succCount).bind (putUniv_writes_univBytes u.succBase)
      have heq : univBytes u = tagNBytes 2 Ixon.Univ.FLAG_ZERO_SUCC u.succCount ++ univBytes u.succBase :=
        hputU.runPut
      rw [heq] at hfuel ⊢
      have hpos := tagNBytes_size_pos 2 Ixon.Univ.FLAG_ZERO_SUCC u.succCount
      have hbfuel : (univBytes u.succBase).size ≤ fuel := by
        simp only [ByteArray.size_append] at hfuel; omega
      have hblt : sizeOf u.succBase < sizeOf u := by
        change sizeOf inner.succBase < 1 + sizeOf inner
        have := Ixon.Univ.succBase_sizeOf_le inner; omega
      have hcnt_pos : 0 < u.succCountNat := by
        simp only [u, Ixon.Univ.succCountNat]; omega
      have hcnt_toNat : u.succCount.toNat = u.succCountNat := Nat.mod_eq_of_lt hcnt_lt
      have hcnt_ne : (u.succCount == 0) = false := by
        cases hb : (u.succCount == 0) with
        | false => rfl
        | true =>
          have := congrArg UInt64.toNat (beq_iff_eq.mp hb)
          rw [hcnt_toNat] at this
          exact absurd this (Nat.ne_of_gt hcnt_pos)
      have hrest := (ih u.succBase hblt hbase_wf fuel hbfuel).bind
        (next := fun b : Ixon.Univ => pure (b.addSucc u.succCount.toNat))
        (by rw [hcnt_toNat, addSucc_succCountNat]; exact Reads.pure u)
      have hr := (getTagN2_reads Ixon.Univ.FLAG_ZERO_SUCC u.succCount (by decide)).bind
        (next := Ixon.getUnivFromTag (Ixon.getUnivFuel fuel))
        (by simpa [Ixon.getUnivFromTag, Ixon.Univ.FLAG_ZERO_SUCC, hcnt_ne,
          ByteArray.append_empty] using hrest)
      simpa [Ixon.getUnivFuel] using hr
    | max a b =>
      have hputM : Writes (Ixon.putUniv (.max a b))
          (tagNBytes 2 Ixon.Univ.FLAG_MAX 0 ++ (univBytes a ++ univBytes b)) := by
        simpa [Ixon.putUniv] using (putTagN2_writes Ixon.Univ.FLAG_MAX 0).bind
          ((putUniv_writes_univBytes a).bind (putUniv_writes_univBytes b))
      have heq : univBytes (.max a b) =
          tagNBytes 2 Ixon.Univ.FLAG_MAX 0 ++ (univBytes a ++ univBytes b) := hputM.runPut
      rw [heq] at hfuel ⊢
      have hpos := tagNBytes_size_pos 2 Ixon.Univ.FLAG_MAX 0
      have haf : (univBytes a).size ≤ fuel := by simp only [ByteArray.size_append] at hfuel; omega
      have hbf : (univBytes b).size ≤ fuel := by simp only [ByteArray.size_append] at hfuel; omega
      have hra := ih a (by simp_wf; omega) hw.1 fuel haf
      have hrb := ih b (by simp_wf; omega) hw.2 fuel hbf
      have hpair : Reads (do let x ← Ixon.getUnivFuel fuel; let y ← Ixon.getUnivFuel fuel; pure (Ixon.Univ.max x y))
          (univBytes a ++ univBytes b) (Ixon.Univ.max a b) := by
        simpa [ByteArray.append_empty] using
          hra.bind (next := fun x : Ixon.Univ => Ixon.getUnivFuel fuel >>= fun y => pure (Ixon.Univ.max x y))
            (hrb.bind (next := fun y : Ixon.Univ => pure (Ixon.Univ.max a y)) (Reads.pure (Ixon.Univ.max a b)))
      have hr := (getTagN2_reads Ixon.Univ.FLAG_MAX 0 (by decide)).bind
        (next := Ixon.getUnivFromTag (Ixon.getUnivFuel fuel))
        (by simpa [Ixon.getUnivFromTag, Ixon.Univ.FLAG_MAX] using hpair)
      simpa [Ixon.getUnivFuel] using hr
    | imax a b =>
      have hputI : Writes (Ixon.putUniv (.imax a b))
          (tagNBytes 2 Ixon.Univ.FLAG_IMAX 0 ++ (univBytes a ++ univBytes b)) := by
        simpa [Ixon.putUniv] using (putTagN2_writes Ixon.Univ.FLAG_IMAX 0).bind
          ((putUniv_writes_univBytes a).bind (putUniv_writes_univBytes b))
      have heq : univBytes (.imax a b) =
          tagNBytes 2 Ixon.Univ.FLAG_IMAX 0 ++ (univBytes a ++ univBytes b) := hputI.runPut
      rw [heq] at hfuel ⊢
      have hpos := tagNBytes_size_pos 2 Ixon.Univ.FLAG_IMAX 0
      have haf : (univBytes a).size ≤ fuel := by simp only [ByteArray.size_append] at hfuel; omega
      have hbf : (univBytes b).size ≤ fuel := by simp only [ByteArray.size_append] at hfuel; omega
      have hra := ih a (by simp_wf; omega) hw.1 fuel haf
      have hrb := ih b (by simp_wf; omega) hw.2 fuel hbf
      have hpair : Reads (do let x ← Ixon.getUnivFuel fuel; let y ← Ixon.getUnivFuel fuel; pure (Ixon.Univ.imax x y))
          (univBytes a ++ univBytes b) (Ixon.Univ.imax a b) := by
        simpa [ByteArray.append_empty] using
          hra.bind (next := fun x : Ixon.Univ => Ixon.getUnivFuel fuel >>= fun y => pure (Ixon.Univ.imax x y))
            (hrb.bind (next := fun y : Ixon.Univ => pure (Ixon.Univ.imax a y)) (Reads.pure (Ixon.Univ.imax a b)))
      have hr := (getTagN2_reads Ixon.Univ.FLAG_IMAX 0 (by decide)).bind
        (next := Ixon.getUnivFromTag (Ixon.getUnivFuel fuel))
        (by simpa [Ixon.getUnivFromTag, Ixon.Univ.FLAG_IMAX] using hpair)
      simpa [Ixon.getUnivFuel] using hr
    | var idx =>
      have heq : univBytes (.var idx) = tagNBytes 2 Ixon.Univ.FLAG_VAR idx :=
        (by simpa [Ixon.putUniv] using putTagN2_writes Ixon.Univ.FLAG_VAR idx :
          Writes (Ixon.putUniv (.var idx)) _).runPut
      rw [heq]
      have hr := (getTagN2_reads Ixon.Univ.FLAG_VAR idx (by decide)).bind
        (next := Ixon.getUnivFromTag (Ixon.getUnivFuel fuel)) (Reads.pure (Ixon.Univ.var idx))
      simpa [Ixon.getUnivFuel, Ixon.getUnivFromTag, Ixon.Univ.FLAG_VAR,
        ByteArray.append_empty] using hr

private theorem getUniv_reads_univBytes (u : Ixon.Univ) (h : univWireWF u) :
    Reads Ixon.getUniv (univBytes u) u := by
  intro before after
  unfold Ixon.getUniv
  change (EStateM.bind EStateM.get _) _ = _
  simp only [EStateM.bind, EStateM.get]
  exact getUnivFuel_reads_univBytes u h _ (by simp only [ByteArray.size_append]; omega) before after

/-! ### List / Array Loop Combinators -/

private def listBytes {α : Type} (enc : α → ByteArray) : List α → ByteArray
  | [] => ByteArray.empty
  | x :: xs => enc x ++ listBytes enc xs

private theorem listBytes_size_ge {α : Type} (enc : α → ByteArray) (k : Nat)
    (hk : ∀ x, k ≤ (enc x).size) : ∀ xs : List α, xs.length * k ≤ (listBytes enc xs).size
  | [] => by simp [listBytes]
  | x :: xs => by
    have h1 := hk x
    have h2 := listBytes_size_ge enc k hk xs
    simp only [listBytes, List.length_cons, ByteArray.size_append]
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem putMany_writes {α : Type} (putm : α → PutM Unit) (enc : α → ByteArray)
    (P : α → Prop) : ∀ xs : List α, (∀ x ∈ xs, P x) →
      (∀ x, P x → Writes (putm x) (enc x)) →
      Writes (xs.foldlM (fun _ x => putm x) ()) (listBytes enc xs)
  | [], _, _ => by simpa [listBytes] using Writes.pure
  | x :: xs, hP, hw => by
    simpa [List.foldlM_cons, listBytes] using
      (hw x (hP x List.mem_cons_self)).bind
        (putMany_writes putm enc P xs (fun y hy => hP y (List.mem_cons_of_mem _ hy)) hw)

private theorem arrayPut_writes {α : Type} (putm : α → PutM Unit) (enc : α → ByteArray)
    (P : α → Prop) (arr : Array α) (hP : ∀ x ∈ arr.toList, P x)
    (hw : ∀ x, P x → Writes (putm x) (enc x)) :
    Writes (do for x in arr do putm x) (listBytes enc arr.toList) := by
  have heq : (do for x in arr do putm x) = arr.toList.foldlM (fun _ x => putm x) () := by
    rw [← Array.forIn_toList]; simp
  rw [heq]; exact putMany_writes putm enc P arr.toList hP hw

private theorem forIn_range_push_reads {α : Type} (getm : GetM α) (enc : α → ByteArray)
    (P : α → Prop) (hr : ∀ x, P x → Reads getm (enc x) x) :
    ∀ (xs : List α) (acc : Array α), (∀ x ∈ xs, P x) →
      Reads (forIn (m := GetM) (List.range' 0 xs.length) acc fun _ s =>
        getm >>= fun v => pure (ForInStep.yield (s.push v)))
        (listBytes enc xs) (acc ++ xs.toArray)
  | [], acc, _ => by
    simpa [listBytes] using Reads.pure acc
  | x :: xs, acc, hP => by
    have hrange : ∀ (n start : Nat) (a0 : Array α),
        forIn (m := GetM) (List.range' start n) a0
          (fun _ s => getm >>= fun v => pure (ForInStep.yield (s.push v))) =
        forIn (m := GetM) (List.range' 0 n) a0
          (fun _ s => getm >>= fun v => pure (ForInStep.yield (s.push v))) := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ n ih =>
        intro start a0
        simp only [List.range'_succ, List.forIn_cons, bind_assoc, pure_bind]
        congr 1; funext v; rw [ih (start + 1), ih 1]
    have htail := forIn_range_push_reads getm enc P hr xs (acc.push x)
      (fun y hy => hP y (List.mem_cons_of_mem _ hy))
    rw [push_append_toArray] at htail
    have hhead := (hr x (hP x List.mem_cons_self)).bind
      (next := fun v => forIn (m := GetM) (List.range' 1 xs.length) (acc.push v)
        (fun _ s => getm >>= fun w => pure (ForInStep.yield (s.push w))))
      (by rwa [hrange xs.length 1 (acc.push x)])
    simpa [List.length_cons, List.range'_succ, List.forIn_cons, listBytes,
      bind_assoc, pure_bind] using hhead

private theorem arrayGet_reads {α : Type} (getm : GetM α) (enc : α → ByteArray)
    (P : α → Prop) (arr : Array α) (hP : ∀ x ∈ arr.toList, P x)
    (hr : ∀ x, P x → Reads getm (enc x) x) :
    Reads (do
      let mut out := Array.mkEmpty arr.size
      for _ in [0:arr.size] do out := out.push (← getm)
      pure out) (listBytes enc arr.toList) arr := by
  have h := forIn_range_push_reads getm enc P hr arr.toList (Array.mkEmpty arr.size) hP
  have hacc : Array.mkEmpty arr.size ++ arr.toList.toArray = arr := by simp
  rw [hacc] at h
  simpa [Std.Legacy.Range.forIn_eq_forIn_range', Array.length_toList] using h

private theorem putAddr64_ok {a : Addr64} {p : PutM Unit}
    (h : putAddr64 a = .ok p) : a.hash.size = 64 ∧ p = putBytes a.hash := by
  unfold putAddr64 at h
  split at h
  · rename_i hs
    cases h
    exact ⟨beq_iff_eq.mp hs, rfl⟩
  · cases h

private theorem getAddr64_reads (a : Addr64) (hs : a.hash.size = 64) :
    Reads getAddr64 a.hash a := by
  unfold getAddr64
  have h := getBytes_reads a.hash
  rw [hs] at h
  exact h.map

/-! ### `NodeV6` Round-Trip -/

private theorem packHdr_split (op aux : UInt8) (hop : op.toNat < 16) (haux : aux.toNat < 16) :
    packHdr op aux >>> 4 = op ∧ packHdr op aux &&& 0x0F = aux := by
  have hnat : (packHdr op aux).toNat = op.toNat * 16 + aux.toNat := by
    unfold packHdr
    simp only [UInt8.toNat_or, UInt8.toNat_shiftLeft, UInt8.toNat_and, UInt8.reduceToNat, Nat.reduceMod]
    have hmask : ∀ n, n < 16 → n &&& 15 = n := fun n hn => by
      have h : ∀ x : Fin 16, x.val &&& 15 = x.val := by decide
      exact h ⟨n, hn⟩
    have h1 : aux.toNat &&& 15 = aux.toNat := hmask aux.toNat haux
    have h2 : (op.toNat <<< 4) % 256 = op.toNat * 16 := by
      rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    have h3 : op.toNat <<< 4 ||| aux.toNat = op.toNat <<< 4 + aux.toNat :=
      (Nat.shiftLeft_add_eq_or_of_lt haux op.toNat).symm
    rw [← Nat.shiftLeft_eq op.toNat 4, h3]
  constructor
  · rw [← UInt8.toNat_inj, UInt8.toNat_shiftRight, hnat]
    simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow]
    omega
  · rw [← UInt8.toNat_inj, UInt8.toNat_and, hnat]
    simp only [UInt8.reduceToNat]
    have : ∀ a b : Fin 16, (a.val * 16 + b.val) &&& 15 = b.val := by decide
    exact this ⟨op.toNat, hop⟩ ⟨aux.toNat, haux⟩

private theorem u8_shr_or (a b c : UInt8) : (a ||| b) >>> c = (a >>> c) ||| (b >>> c) := by
  rw [← UInt8.toNat_inj]
  apply Nat.eq_of_testBit_eq
  intro i
  simp [UInt8.toNat_shiftRight, UInt8.toNat_or, Nat.testBit_shiftRight, Nat.testBit_or]

private theorem u8_and_or_right (a b c : UInt8) : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  rw [← UInt8.toNat_inj]
  apply Nat.eq_of_testBit_eq
  intro i
  simp [UInt8.toNat_and, UInt8.toNat_or, Nat.testBit_and, Nat.testBit_or, Bool.and_or_distrib_right]

private theorem getBit_packMaskBytes (slots : Array SlotRef) :
    ∀ (i : Nat) (hi : i < slots.size),
      ((packMaskBytes slots)[i / 8]! >>> (i % 8).toUInt8) &&& 1 =
        if (slots[i]'hi).isImplicit then 1 else 0 := by
  intro i hi
  let nBytes := (slots.size + 7) / 8
  let step (out : Array UInt8) (j : Nat) : Array UInt8 :=
    if (slots[j]!).isImplicit then
      let bIdx := j / 8
      let bit := (1 : UInt8) <<< (j % 8).toUInt8
      out.set! bIdx (out[bIdx]! ||| bit)
    else out
  have hinv : ∀ (k : Nat) (hk : k ≤ slots.size) (out : Array UInt8),
      out.size = nBytes →
      (∀ (j : Nat), j < slots.size →
        ((out[j / 8]! >>> (j % 8).toUInt8) &&& 1 == 1) =
          (decide (j < k) && (slots[j]!).isImplicit)) →
      let res := (List.range' k (slots.size - k)).foldl step out
      res.size = nBytes ∧
      (∀ (j : Nat), j < slots.size →
        ((res[j / 8]! >>> (j % 8).toUInt8) &&& 1 == 1) = (slots[j]!).isImplicit) := by
    intro k hk out hsz hbit
    generalize hm : slots.size - k = m
    induction m generalizing k out with
    | zero =>
      have hkeq : k = slots.size := by omega
      subst hkeq
      refine ⟨hsz, fun j hj => ?_⟩
      simpa [hj] using hbit j hj
    | succ m ih =>
      have hklt : k < slots.size := by omega
      have hlen : slots.size - (k + 1) = m := by omega
      have hr : List.range' k (m + 1) = k :: List.range' (k + 1) m := List.range'_succ
      simp only [hr, List.foldl_cons]
      refine ih (k + 1) (by omega) (step out k) ?_ ?_ hlen
      · unfold step; split <;> simp [hsz]
      · intro j hj
        unfold step
        by_cases hki : (slots[k]!).isImplicit = true
        · simp only [hki, ↓reduceIte]
          have hkb : k / 8 < out.size := by rw [hsz]; omega
          have hjb : j / 8 < out.size := by rw [hsz]; omega
          let v := out[k / 8]! ||| (1 : UInt8) <<< (k % 8).toUInt8
          have hset_sz : (out.set! (k / 8) v).size = out.size := Array.size_setIfInBounds
          rw [array_getElem!_set! out (k / 8) (j / 8) v hkb hjb]
          by_cases heqB : j / 8 = k / 8
          · rw [ite_eq_left heqB.symm]
            have hprev := hbit j hj
            rw [heqB] at hprev
            rw [show (v >>> (j % 8).toUInt8) &&& 1 =
              ((out[k / 8]! >>> (j % 8).toUInt8) &&& 1) |||
              ((((1 : UInt8) <<< (k % 8).toUInt8) >>> (j % 8).toUInt8) &&& 1) by
              dsimp only [v]; rw [u8_shr_or, u8_and_or_right]]
            by_cases hjk : j = k
            · subst hjk
              have hbit1 : (((1 : UInt8) <<< (j % 8).toUInt8) >>> (j % 8).toUInt8) &&& 1 = 1 := by
                have hmod : j % 8 < 8 := Nat.mod_lt _ (by decide)
                revert hmod; generalize j % 8 = r; intro hmod
                match r, hmod with
                | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
              rw [hbit1]
              have : (∀ a : UInt8, ((a &&& 1) ||| 1 == 1) = true) := by decide
              simp [this, hki]
            · have hneMod : j % 8 ≠ k % 8 := by omega
              have hbit0 : (((1 : UInt8) <<< (k % 8).toUInt8) >>> (j % 8).toUInt8) &&& 1 = 0 := by
                have hm1 : k % 8 < 8 := Nat.mod_lt _ (by decide)
                have hm2 : j % 8 < 8 := Nat.mod_lt _ (by decide)
                revert hm1 hm2 hneMod; generalize k % 8 = r1; generalize j % 8 = r2
                intro hm1 hm2 hne
                match r1, r2, hm1, hm2 with
                | 0, 0, _, _ | 0, 1, _, _ | 0, 2, _, _ | 0, 3, _, _ | 0, 4, _, _ | 0, 5, _, _ | 0, 6, _, _ | 0, 7, _, _
                | 1, 0, _, _ | 1, 1, _, _ | 1, 2, _, _ | 1, 3, _, _ | 1, 4, _, _ | 1, 5, _, _ | 1, 6, _, _ | 1, 7, _, _
                | 2, 0, _, _ | 2, 1, _, _ | 2, 2, _, _ | 2, 3, _, _ | 2, 4, _, _ | 2, 5, _, _ | 2, 6, _, _ | 2, 7, _, _
                | 3, 0, _, _ | 3, 1, _, _ | 3, 2, _, _ | 3, 3, _, _ | 3, 4, _, _ | 3, 5, _, _ | 3, 6, _, _ | 3, 7, _, _
                | 4, 0, _, _ | 4, 1, _, _ | 4, 2, _, _ | 4, 3, _, _ | 4, 4, _, _ | 4, 5, _, _ | 4, 6, _, _ | 4, 7, _, _
                | 5, 0, _, _ | 5, 1, _, _ | 5, 2, _, _ | 5, 3, _, _ | 5, 4, _, _ | 5, 5, _, _ | 5, 6, _, _ | 5, 7, _, _
                | 6, 0, _, _ | 6, 1, _, _ | 6, 2, _, _ | 6, 3, _, _ | 6, 4, _, _ | 6, 5, _, _ | 6, 6, _, _ | 6, 7, _, _
                | 7, 0, _, _ | 7, 1, _, _ | 7, 2, _, _ | 7, 3, _, _ | 7, 4, _, _ | 7, 5, _, _ | 7, 6, _, _ | 7, 7, _, _ =>
                  first | contradiction | decide
              rw [hbit0, UInt8.or_zero, hprev]
              have hltiff : decide (j < k + 1) = decide (j < k) := by
                rw [Bool.eq_iff_iff]; simp; omega
              rw [hltiff]
          · rw [ite_eq_right (Ne.symm heqB), hbit j hj]
            have hjk : j ≠ k := fun h => heqB (by rw [h])
            have hltiff : decide (j < k + 1) = decide (j < k) := by
              rw [Bool.eq_iff_iff]; simp; omega
            rw [hltiff]
        · simp only [hki, Bool.false_eq_true, ↓reduceIte]
          rw [hbit j hj]
          by_cases hjk : j = k
          · subst hjk; simp [hki]
          · have hltiff : decide (j < k + 1) = decide (j < k) := by
              rw [Bool.eq_iff_iff]; simp; omega
            rw [hltiff]
  have hbase := hinv 0 (Nat.zero_le _) (Array.replicate nBytes 0) (by simp)
    (fun j hj => by
      have hjb : j / 8 < nBytes := by omega
      rw [getElem!_pos _ _ (by simp [hjb]), Array.getElem_replicate]
      simp)
  have hbase1 : ((List.range' 0 slots.size).foldl step (Array.replicate nBytes 0)).size = nBytes := by
    simpa [Nat.sub_zero] using hbase.1
  have hbase2 : ∀ j, j < slots.size →
      (((List.range' 0 slots.size).foldl step (Array.replicate nBytes 0))[j / 8]! >>>
        (j % 8).toUInt8 &&& 1 == 1) = slots[j]!.isImplicit := by
    simpa [Nat.sub_zero] using hbase.2
  have hmask : packMaskBytes slots =
      ByteArray.mk ((List.range' 0 slots.size).foldl step (Array.replicate nBytes 0)) := by
    unfold packMaskBytes
    change ByteArray.mk (forIn (m := Id) _ _ _) = _
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.div_one, Nat.add_sub_cancel]
    have hfor : forIn (m := Id) (List.range' 0 slots.size) (Array.replicate nBytes 0)
        (fun i __s => if slots[i]!.isImplicit = true then
            pure (ForInStep.yield (__s.setIfInBounds (i / 8) (__s[i / 8]! ||| (1 : UInt8) <<< UInt8.ofNat (i % 8))))
          else pure (ForInStep.yield __s)) =
      (List.range' 0 slots.size).foldl step (Array.replicate nBytes 0) := by
      have hfn : (fun (i : Nat) (__s : Array UInt8) =>
          if slots[i]!.isImplicit = true then
            Pure.pure (f := Id) (ForInStep.yield (__s.setIfInBounds (i / 8) (__s[i / 8]! ||| (1 : UInt8) <<< UInt8.ofNat (i % 8))))
          else Pure.pure (f := Id) (ForInStep.yield __s)) =
        (fun (i : Nat) (__s : Array UInt8) => Pure.pure (f := Id) (ForInStep.yield (step __s i))) := by
        funext i __s; dsimp only [step]
        by_cases h : slots[i]!.isImplicit = true <;> simp [h]
      change forIn (m := Id) _ _ _ = _
      rw [show (fun i __s => if slots[i]!.isImplicit = true then
            pure (ForInStep.yield (__s.setIfInBounds (i / 8) (__s[i / 8]! ||| (1 : UInt8) <<< UInt8.ofNat (i % 8))))
          else pure (ForInStep.yield __s)) =
        (fun i __s => Pure.pure (f := Id) (ForInStep.yield (step __s i))) from hfn]
      exact forIn_id_yield_eq_foldl step (List.range' 0 slots.size) (Array.replicate nBytes 0)
    exact congrArg ByteArray.mk (Eq.trans rfl hfor)
  rw [hmask]
  have hb := hbase2 i hi
  have hpos : i / 8 < ((List.range' 0 slots.size).foldl step (Array.replicate nBytes 0)).size := by
    rw [hbase1]; omega
  have hget : ∀ (d : Array UInt8) (j : Nat), (ByteArray.mk d)[j]! = d[j]! := by
    intro d j
    by_cases hj : j < d.size
    · rw [getElem!_pos (ByteArray.mk d) j hj, getElem!_pos d j hj]; rfl
    · rw [getElem!_neg (ByteArray.mk d) j hj, getElem!_neg d j hj]
  rw [hget]
  have hb' : ((((List.range' 0 slots.size).foldl step (Array.replicate nBytes 0))[i / 8]'hpos >>>
      (i % 8).toUInt8) &&& 1 == 1) = (slots[i]'hi).isImplicit := by
    rw [getElem!_pos _ (i / 8) hpos, getElem!_pos slots i hi] at hb
    exact hb
  rw [getElem!_pos _ (i / 8) hpos]
  have h01 : ∀ x : UInt8, x &&& 1 = 0 ∨ x &&& 1 = 1 := by decide
  change ((((List.range' 0 slots.size).foldl step (Array.replicate nBytes 0))[i / 8]'hpos >>>
      (i % 8).toUInt8) &&& 1) = if (slots[i]'hi).isImplicit then 1 else 0
  rcases h01 (((List.range' 0 slots.size).foldl step (Array.replicate nBytes 0))[i / 8]'hpos >>>
      (i % 8).toUInt8) with h0 | h1
  · rw [h0] at hb' ⊢
    cases his : (slots[i]'hi).isImplicit <;> simp_all
  · rw [h1] at hb' ⊢
    cases his : (slots[i]'hi).isImplicit <;> simp_all

private theorem maskPadZero_packMaskBytes (slots : Array SlotRef) :
    maskPadZero (packMaskBytes slots) slots.size = true := by
  unfold maskPadZero
  by_cases hrem : (slots.size % 8 == 0 || (packMaskBytes slots).size == 0) = true
  · simp [hrem]
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hrem
    simp only
    let nBytes := (slots.size + 7) / 8
    let step (out : Array UInt8) (j : Nat) : Array UInt8 :=
      if (slots[j]!).isImplicit then
        let bIdx := j / 8
        let bit := (1 : UInt8) <<< (j % 8).toUInt8
        out.set! bIdx (out[bIdx]! ||| bit)
      else out
    have hpad : ∀ (k : Nat) (hk : k ≤ slots.size) (out : Array UInt8),
        out.size = nBytes →
        (out[nBytes - 1]! &&& (((0xFF : Nat) <<< (slots.size % 8)).toUInt8)) = 0 →
        let res := (List.range' k (slots.size - k)).foldl step out
        res.size = nBytes ∧
        (res[nBytes - 1]! &&& (((0xFF : Nat) <<< (slots.size % 8)).toUInt8)) = 0 := by
      intro k hk out hsz hzero
      generalize hm : slots.size - k = m
      induction m generalizing k out with
      | zero =>
        have : k = slots.size := by omega
        subst this; exact ⟨hsz, hzero⟩
      | succ m ih =>
        have hklt : k < slots.size := by omega
        have hlen : slots.size - (k + 1) = m := by omega
        rw [show List.range' k (m + 1) = k :: List.range' (k + 1) m from List.range'_succ,
          List.foldl_cons]
        refine ih (k + 1) (by omega) (step out k) ?_ ?_ hlen
        · unfold step; split <;> simp [hsz]
        · unfold step
          split
          · have hlast : nBytes - 1 < out.size := by rw [hsz]; omega
            have hkb : k / 8 < out.size := by rw [hsz]; omega
            let v := out[k / 8]! ||| (1 : UInt8) <<< (k % 8).toUInt8
            have hset_sz : (out.set! (k / 8) v).size = out.size := Array.size_setIfInBounds
            rw [array_getElem!_set! out (k / 8) (nBytes - 1) v hkb hlast]
            by_cases heq : k / 8 = nBytes - 1
            · rw [ite_eq_left heq]
              dsimp only [v]
              rw [u8_and_or_right, heq, hzero, UInt8.zero_or]
              have hkrem : k % 8 < slots.size % 8 := by omega
              have hsrem : slots.size % 8 < 8 := Nat.mod_lt _ (by decide)
              have hfin : ∀ r1 r2 : Fin 8, r1.val < r2.val →
                  ((1 : UInt8) <<< r1.val.toUInt8) &&& ((0xFF : Nat) <<< r2.val).toUInt8 = 0 := by decide
              exact hfin ⟨k % 8, Nat.mod_lt _ (by decide)⟩ ⟨slots.size % 8, hsrem⟩ hkrem
            · rw [ite_eq_right heq, hzero]
          · exact hzero
    have hnb_pos : 0 < nBytes := by dsimp only [nBytes]; omega
    have hres := hpad 0 (Nat.zero_le _) (Array.replicate nBytes 0) (by simp)
      (by rw [getElem!_pos _ _ (by simp; omega), Array.getElem_replicate]; simp)
    have hres1 : ((List.range' 0 slots.size).foldl step (Array.replicate nBytes 0)).size = nBytes := by
      simpa [Nat.sub_zero] using hres.1
    have hres2 : ((List.range' 0 slots.size).foldl step (Array.replicate nBytes 0))[nBytes - 1]! &&&
        ((0xFF : Nat) <<< (slots.size % 8)).toUInt8 = 0 := by
      simpa [Nat.sub_zero] using hres.2
    have hmask : packMaskBytes slots =
        ByteArray.mk ((List.range' 0 slots.size).foldl step (Array.replicate nBytes 0)) := by
      unfold packMaskBytes
      change ByteArray.mk (forIn (m := Id) _ _ _) = _
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.div_one, Nat.add_sub_cancel]
      have hfor : forIn (m := Id) (List.range' 0 slots.size) (Array.replicate nBytes 0)
          (fun i __s => if slots[i]!.isImplicit = true then
              pure (ForInStep.yield (__s.setIfInBounds (i / 8) (__s[i / 8]! ||| (1 : UInt8) <<< UInt8.ofNat (i % 8))))
            else pure (ForInStep.yield __s)) =
        (List.range' 0 slots.size).foldl step (Array.replicate nBytes 0) := by
        have hfn : (fun (i : Nat) (__s : Array UInt8) =>
            if slots[i]!.isImplicit = true then
              Pure.pure (f := Id) (ForInStep.yield (__s.setIfInBounds (i / 8) (__s[i / 8]! ||| (1 : UInt8) <<< UInt8.ofNat (i % 8))))
            else Pure.pure (f := Id) (ForInStep.yield __s)) =
          (fun (i : Nat) (__s : Array UInt8) => Pure.pure (f := Id) (ForInStep.yield (step __s i))) := by
          funext i __s; dsimp only [step]
          by_cases h : slots[i]!.isImplicit = true <;> simp [h]
        change forIn (m := Id) _ _ _ = _
        rw [show (fun i __s => if slots[i]!.isImplicit = true then
              pure (ForInStep.yield (__s.setIfInBounds (i / 8) (__s[i / 8]! ||| (1 : UInt8) <<< UInt8.ofNat (i % 8))))
            else pure (ForInStep.yield __s)) =
          (fun i __s => Pure.pure (f := Id) (ForInStep.yield (step __s i))) from hfn]
        exact forIn_id_yield_eq_foldl step (List.range' 0 slots.size) (Array.replicate nBytes 0)
      exact congrArg ByteArray.mk (Eq.trans rfl hfor)
    rw [hmask]
    change (if (slots.size % 8 == 0 || ((List.range' 0 slots.size).foldl step (Array.replicate nBytes 0)).size == 0) = true then true else _) = true
    have hrem0 : (slots.size % 8 == 0) = false := beq_false_of_ne hrem.1
    have hnb0 : (nBytes == 0) = false := beq_false_of_ne (by omega)
    rw [hres1, hrem0, hnb0]
    simp only [Bool.false_or, Bool.false_eq_true, ite_false, beq_iff_eq]
    have hbsize : (ByteArray.mk ((List.range' 0 slots.size).foldl step (Array.replicate nBytes 0))).size = nBytes := by
      change ((List.range' 0 slots.size).foldl step (Array.replicate nBytes 0)).size = nBytes
      exact hres1
    have hget : ∀ (d : Array UInt8) (j : Nat), (ByteArray.mk d)[j]! = d[j]! := by
      intro d j
      by_cases hj : j < d.size
      · rw [getElem!_pos (ByteArray.mk d) j hj, getElem!_pos d j hj]; rfl
      · rw [getElem!_neg (ByteArray.mk d) j hj, getElem!_neg d j hj]
    rw [hbsize, hget]
    exact hres2

private def explicitDeltasBytes : List SlotRef → ByteArray
  | [] => ByteArray.empty
  | .implicit :: rest => explicitDeltasBytes rest
  | .explicit d :: rest => tagNBytes 0 0 d ++ explicitDeltasBytes rest

private theorem putExplicitDeltas_writes (slots : Array SlotRef) :
    Writes (putExplicitDeltas slots) (explicitDeltasBytes slots.toList) := by
  unfold putExplicitDeltas
  rw [← Array.forIn_toList]
  have h : ∀ xs : List SlotRef,
      Writes (xs.foldlM (fun _ s => match s with | .implicit => pure () | .explicit d => putTagN0 0 d) ())
        (explicitDeltasBytes xs) := by
    intro xs
    induction xs with
    | nil => simpa [explicitDeltasBytes] using Writes.pure
    | cons s ss ih =>
      cases s with
      | implicit =>
        intro before
        change StateT.run (StateT.bind (StateT.pure ()) fun _ =>
          ss.foldlM (fun _ s => match s with | .implicit => pure () | .explicit d => putTagN0 0 d) ()) before = _
        simp only [explicitDeltasBytes]
        exact ih before
      | explicit d =>
        simpa [List.foldlM_cons, explicitDeltasBytes] using (putTagN0_writes d).bind ih
  have hfor := h slots.toList
  have heq : (forIn (m := PutM) slots.toList () fun s _ =>
      match s with | .implicit => pure (ForInStep.yield ()) | .explicit d => putTagN0 0 d >>= fun _ => pure (ForInStep.yield ())) =
    slots.toList.foldlM (fun _ s => match s with | .implicit => pure () | .explicit d => putTagN0 0 d) () := by
    have : ∀ xs : List SlotRef,
        forIn (m := PutM) xs () (fun s _ =>
          match s with | .implicit => pure (ForInStep.yield ()) | .explicit d => putTagN0 0 d >>= fun _ => pure (ForInStep.yield ())) =
        xs.foldlM (fun _ s => match s with | .implicit => pure () | .explicit d => putTagN0 0 d) () := by
      intro xs; induction xs with
      | nil => rfl
      | cons s ss ih =>
        cases s with
        | implicit => simp only [List.forIn_cons, List.foldlM_cons, pure_bind, ih]
        | explicit d => simp only [List.forIn_cons, List.foldlM_cons, bind_assoc, pure_bind, ih]
    exact this slots.toList
  rw [← heq] at hfor
  exact hfor

private theorem getSlotsFromMask_reads (slots : Array SlotRef) :
    Reads (getSlotsFromMask slots.size (packMaskBytes slots))
      (explicitDeltasBytes slots.toList) slots := by
  have hloop : ∀ (k : Nat) (hk : k ≤ slots.size) (acc : Array SlotRef),
      Reads (forIn (m := GetM) (List.range' k (slots.size - k)) acc fun i out =>
        let isImp := (((packMaskBytes slots)[i / 8]! >>> (i % 8).toUInt8) &&& 1) == 1
        if isImp then pure (ForInStep.yield (out.push .implicit))
        else getTagN0 >>= fun d => pure (ForInStep.yield (out.push (.explicit d.value))))
        (explicitDeltasBytes (slots.toList.drop k))
        (acc ++ (slots.toList.drop k).toArray) := by
    intro k hk acc
    generalize hm : slots.size - k = m
    induction m generalizing k acc with
    | zero =>
      have hkeq : k = slots.size := by omega
      subst hkeq
      simpa [List.drop_eq_nil_of_le (by simp : slots.toList.length ≤ slots.size),
        explicitDeltasBytes] using Reads.pure acc
    | succ m ih =>
      have hklt : k < slots.size := by omega
      have hlen : slots.size - (k + 1) = m := by omega
      have hdrop : slots.toList.drop k = (slots[k]'hklt) :: slots.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hklt)]
        simp
      have hbit := getBit_packMaskBytes slots k hklt
      have hpush : acc.push (slots[k]'hklt) ++ (slots.toList.drop (k + 1)).toArray =
          acc ++ (slots.toList.drop k).toArray := by
        rw [hdrop, push_append_toArray]
      have htail := ih (k + 1) (by omega) (acc.push (slots[k]'hklt)) hlen
      rw [hpush, hdrop] at htail
      rw [show List.range' k (m + 1) = k :: List.range' (k + 1) m from List.range'_succ,
        List.forIn_cons, hdrop]
      cases hs : slots[k]'hklt with
      | implicit =>
        simp only [hs, SlotRef.isImplicit, ↓reduceIte] at hbit
        simp only [hbit, beq_self_eq_true, ↓reduceIte, pure_bind, explicitDeltasBytes]
        simp only [hs] at htail
        simpa only [ForInStep.yield] using htail
      | explicit d =>
        simp only [hs, SlotRef.isImplicit, Bool.false_eq_true, ↓reduceIte] at hbit
        have hne : ((0 : UInt8) == 1) = false := rfl
        simp only [hbit, hne, Bool.false_eq_true, ↓reduceIte, explicitDeltasBytes, bind_assoc, pure_bind]
        simp only [hs] at htail
        exact (getTagN0_reads d).bind (by simpa only [ForInStep.yield] using htail)
  have h := hloop 0 (Nat.zero_le _) (Array.mkEmpty slots.size)
  simp only [Nat.sub_zero, List.drop_zero, Array.toArray_toList] at h
  simpa [getSlotsFromMask, Std.Legacy.Range.forIn_eq_forIn_range'] using h

private theorem packMaskBytes_size (slots : Array SlotRef) :
    (packMaskBytes slots).size = (slots.size + 7) / 8 := by
  unfold packMaskBytes
  dsimp only [Id.run]
  have hszf : ∀ (xs : List Nat) (acc : Array UInt8),
      (forIn (m := Id) xs acc (fun i __s =>
        if slots[i]!.isImplicit = true then
          pure (ForInStep.yield (__s.set! (i / 8) (__s[i / 8]! ||| (1 : UInt8) <<< (i % 8).toUInt8)))
        else pure (ForInStep.yield __s))).size = acc.size := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc; rw [List.forIn_cons]
      by_cases h : slots[x]!.isImplicit = true
      · simp only [h]
        exact (ih _).trans (by simp [Array.size_setIfInBounds])
      · simp only [h]
        exact ih acc
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact (hszf _ _).trans (Array.size_replicate)

private theorem putSpineCore_spec (op : UInt8) (slots : Array SlotRef)
    (hge : 2 ≤ slots.size) (hlt : slots.size < UInt64.size) :
    ∃ bs aux, Writes (putSpineCore op slots) bs ∧
      bs.extract 0 1 = [packHdr op aux].toByteArray ∧ aux.toNat < 16 ∧ 1 ≤ bs.size ∧
      Reads (getSpineCore aux) (bs.extract 1 bs.size) slots := by
  unfold putSpineCore
  let k := slots.size - 1
  by_cases hk1 : k = 1
  · have hsz2 : slots.size = 2 := by omega
    have h0 : 0 < slots.size := by omega
    have h1 : 1 < slots.size := by omega
    let b0 : UInt8 := if (slots[0]'h0).isImplicit then 1 else 0
    let b1 : UInt8 := if (slots[1]'h1).isImplicit then 2 else 0
    have haux_lt : (b0 ||| b1).toNat < 16 := by
      dsimp only [b0, b1]; split <;> split <;> decide
    have haux_le3 : b0 ||| b1 ≤ 3 := by
      dsimp only [b0, b1]; split <;> split <;> decide
    have hlist : slots.toList = [slots[0]'h0, slots[1]'h1] := by
      apply List.ext_getElem
      · simp [hsz2]
      · intro i hi1 hi2
        match i, hi1 with
        | 0, _ => simp
        | 1, _ => simp
    have hw := (putU8_writes (packHdr op (b0 ||| b1))).bind (putExplicitDeltas_writes slots)
    refine ⟨[packHdr op (b0 ||| b1)].toByteArray ++ explicitDeltasBytes slots.toList, b0 ||| b1,
      by
        have h1' : slots.size - 1 = 1 := hk1
        have hw' := hw
        simp only [h1', getElem!_pos slots 0 h0, getElem!_pos slots 1 h1]
        exact hw',
      by simp [ByteArray.extract_append_eq_left], haux_lt,
      by simp [ByteArray.size_append], ?_⟩
    have hext : ([packHdr op (b0 ||| b1)].toByteArray ++ explicitDeltasBytes slots.toList).extract
        1 ([packHdr op (b0 ||| b1)].toByteArray ++ explicitDeltasBytes slots.toList).size =
        explicitDeltasBytes slots.toList := by
      have hx := ByteArray.extract_append_size_add (a := [packHdr op (b0 ||| b1)].toByteArray)
        (b := explicitDeltasBytes slots.toList) (i := 0) (j := (explicitDeltasBytes slots.toList).size)
      simpa [ByteArray.size_append, ByteArray.extract_zero_size] using hx
    rw [hext, hlist]
    unfold getSpineCore
    simp only [haux_le3, ↓reduceIte]
    cases hs0 : slots[0]'h0 with
    | implicit =>
      cases hs1 : slots[1]'h1 with
      | implicit =>
        have hb : b0 ||| b1 = 3 := by simp [b0, b1, hs0, hs1, SlotRef.isImplicit]
        have hslots : slots = #[SlotRef.implicit, SlotRef.implicit] := by
          apply Array.ext (by simp [hsz2])
          intro i hi1 hi2
          match i, hi1 with | 0, _ => exact hs0 | 1, _ => exact hs1
        have hbit0 : ((3 : UInt8) &&& 1 == 1) = true := by decide
        have hbit1 : ((3 : UInt8) &&& 2 == 2) = true := by decide
        rw [hb, hslots]; simp only [explicitDeltasBytes, hbit0, hbit1, ↓reduceIte]
        exact Reads.pure (#[SlotRef.implicit, SlotRef.implicit] : Array SlotRef)
      | explicit d1 =>
        have hb : b0 ||| b1 = 1 := by simp [b0, b1, hs0, hs1, SlotRef.isImplicit]
        have hslots : slots = #[SlotRef.implicit, SlotRef.explicit d1] := by
          apply Array.ext (by simp [hsz2])
          intro i hi1 hi2
          match i, hi1 with | 0, _ => exact hs0 | 1, _ => exact hs1
        have hbit0 : ((1 : UInt8) &&& 1 == 1) = true := by decide
        have hbit1 : ((1 : UInt8) &&& 2 == 2) = false := by decide
        rw [hb, hslots]; simp only [explicitDeltasBytes, hbit0, hbit1, ↓reduceIte, Bool.false_eq_true, ByteArray.append_empty, pure_bind, map_eq_pure_bind, bind_assoc]
        rw [show tagNBytes 0 0 d1 = tagNBytes 0 0 d1 ++ ByteArray.empty from (ByteArray.append_empty).symm]
        exact (getTagN0_reads d1).bind (Reads.pure (#[SlotRef.implicit, SlotRef.explicit d1] : Array SlotRef))
    | explicit d0 =>
      cases hs1 : slots[1]'h1 with
      | implicit =>
        have hb : b0 ||| b1 = 2 := by simp [b0, b1, hs0, hs1, SlotRef.isImplicit]
        have hslots : slots = #[SlotRef.explicit d0, SlotRef.implicit] := by
          apply Array.ext (by simp [hsz2])
          intro i hi1 hi2
          match i, hi1 with | 0, _ => exact hs0 | 1, _ => exact hs1
        have hbit0 : ((2 : UInt8) &&& 1 == 1) = false := by decide
        have hbit1 : ((2 : UInt8) &&& 2 == 2) = true := by decide
        rw [hb, hslots]; simp only [explicitDeltasBytes, hbit0, hbit1, ↓reduceIte, Bool.false_eq_true, ByteArray.append_empty, pure_bind, map_eq_pure_bind, bind_assoc]
        rw [show tagNBytes 0 0 d0 = tagNBytes 0 0 d0 ++ ByteArray.empty from (ByteArray.append_empty).symm]
        exact (getTagN0_reads d0).bind (Reads.pure (#[SlotRef.explicit d0, SlotRef.implicit] : Array SlotRef))
      | explicit d1 =>
        have hb : b0 ||| b1 = 0 := by simp [b0, b1, hs0, hs1, SlotRef.isImplicit]
        have hslots : slots = #[SlotRef.explicit d0, SlotRef.explicit d1] := by
          apply Array.ext (by simp [hsz2])
          intro i hi1 hi2
          match i, hi1 with | 0, _ => exact hs0 | 1, _ => exact hs1
        have hbit0 : ((0 : UInt8) &&& 1 == 1) = false := by decide
        have hbit1 : ((0 : UInt8) &&& 2 == 2) = false := by decide
        rw [hb, hslots]; simp only [explicitDeltasBytes, hbit0, hbit1, ↓reduceIte, Bool.false_eq_true, ByteArray.append_empty, pure_bind, map_eq_pure_bind, bind_assoc]
        rw [show tagNBytes 0 0 d1 = tagNBytes 0 0 d1 ++ ByteArray.empty from (ByteArray.append_empty).symm]
        exact (getTagN0_reads d0).bind ((getTagN0_reads d1).bind (Reads.pure (#[SlotRef.explicit d0, SlotRef.explicit d1] : Array SlotRef)))
  · by_cases hall : allImplicit slots = true
    · have hk_ge2 : 2 ≤ k := by dsimp only [k] at hk1 ⊢; omega
      have hkm_lt : k - 2 < UInt64.size := by dsimp only [k]; omega
      have hkm_toNat : (UInt64.ofNat (k - 2)).toNat = k - 2 := by
        change (k - 2) % UInt64.size = k - 2; exact Nat.mod_eq_of_lt hkm_lt
      have hw := (putU8_writes (packHdr op 15)).bind (putTagN0_writes (UInt64.ofNat (k - 2)))
      refine ⟨[packHdr op 15].toByteArray ++ tagNBytes 0 0 (UInt64.ofNat (k - 2)), 15,
        by
          have hk1b : (slots.size - 1 == 1) = false := beq_false_of_ne hk1
          simp only [hk1b, hall, Bool.false_eq_true, ↓reduceIte]
          exact hw,
        by simp [ByteArray.extract_append_eq_left], by decide, by simp [ByteArray.size_append], ?_⟩
      have hext : ([packHdr op 15].toByteArray ++ tagNBytes 0 0 (k - 2).toUInt64).extract
          1 ([packHdr op 15].toByteArray ++ tagNBytes 0 0 (k - 2).toUInt64).size =
          tagNBytes 0 0 (k - 2).toUInt64 := by
        have hx := ByteArray.extract_append_size_add (a := [packHdr op 15].toByteArray)
          (b := tagNBytes 0 0 (k - 2).toUInt64) (i := 0) (j := (tagNBytes 0 0 (k - 2).toUInt64).size)
        simpa [ByteArray.size_append, ByteArray.extract_zero_size] using hx
      rw [hext]
      unfold getSpineCore
      have hrep : Array.replicate (2 + (k - 2) + 1) SlotRef.implicit = slots := by
        apply Array.ext
        · simp; omega
        · intro i hi1 hi2
          have hall' := Array.all_eq_true.mp hall i hi2
          cases hs : slots[i]'hi2 with
          | implicit => simp
          | explicit _ => simp [hs, SlotRef.isImplicit] at hall'
      have hnof : ¬ (2 + (k - 2) + 1 ≥ UInt64.size) := by omega
      rw [show tagNBytes 0 0 (UInt64.ofNat (k - 2)) = tagNBytes 0 0 (UInt64.ofNat (k - 2)) ++ ByteArray.empty from (ByteArray.append_empty).symm]
      refine (getTagN0_reads (UInt64.ofNat (k - 2))).bind ?_
      simp only [hkm_toNat, hnof, ↓reduceIte, hrep]
      exact Reads.pure slots
    · by_cases hk11 : k ≤ 11
      · have haux_lt : (UInt8.ofNat (k + 2)).toNat < 16 := by
          change (k + 2) % 256 < 16; rw [Nat.mod_eq_of_lt (by omega)]; dsimp only [k] at hk11 ⊢; omega
        have haux_nat : (UInt8.ofNat (k + 2)).toNat = k + 2 := by
          change (k + 2) % 256 = k + 2; exact Nat.mod_eq_of_lt (by dsimp only [k] at hk11 ⊢; omega)
        have hk1b : (slots.size - 1 == 1) = false := beq_false_of_ne hk1
        have hk11' : slots.size - 1 ≤ 11 := hk11
        have hw := (putU8_writes (packHdr op (UInt8.ofNat (k + 2)))).bind
          ((putBytes_writes (packMaskBytes slots)).bind (putExplicitDeltas_writes slots))
        refine ⟨[packHdr op (UInt8.ofNat (k + 2))].toByteArray ++
          (packMaskBytes slots ++ explicitDeltasBytes slots.toList), UInt8.ofNat (k + 2),
          by simp only [hk1b, hall, hk11', Bool.false_eq_true, ↓reduceIte]; exact hw,
          by simp [ByteArray.extract_append_eq_left], haux_lt, by simp [ByteArray.size_append], ?_⟩
        have hext : ([packHdr op (UInt8.ofNat (k + 2))].toByteArray ++
            (packMaskBytes slots ++ explicitDeltasBytes slots.toList)).extract
            1 ([packHdr op (UInt8.ofNat (k + 2))].toByteArray ++
              (packMaskBytes slots ++ explicitDeltasBytes slots.toList)).size =
            packMaskBytes slots ++ explicitDeltasBytes slots.toList := by
          have hx := ByteArray.extract_append_size_add (a := [packHdr op (UInt8.ofNat (k + 2))].toByteArray)
            (b := packMaskBytes slots ++ explicitDeltasBytes slots.toList)
            (i := 0) (j := (packMaskBytes slots ++ explicitDeltasBytes slots.toList).size)
          simp only [List.size_toByteArray, List.length_cons, List.length_nil, Nat.add_zero,
            ByteArray.extract_zero_size] at hx
          rw [show ([packHdr op (UInt8.ofNat (k + 2))].toByteArray ++
            (packMaskBytes slots ++ explicitDeltasBytes slots.toList)).size =
            1 + (packMaskBytes slots ++ explicitDeltasBytes slots.toList).size by simp [ByteArray.size_append]]
          exact hx
        rw [hext]
        unfold getSpineCore
        have hgt3 : ¬ (UInt8.ofNat (k + 2) ≤ 3) := by
          intro h; have := UInt8.le_iff_toNat_le.mp h
          rw [haux_nat, show (3 : UInt8).toNat = 3 by decide] at this; dsimp only [k] at hk1 hk11 ⊢; omega
        have hle13 : UInt8.ofNat (k + 2) ≤ 13 := by
          apply UInt8.le_iff_toNat_le.mpr
          rw [haux_nat, show (13 : UInt8).toNat = 13 by decide]; dsimp only [k] at hk11 ⊢; omega
        have hcnt : k + 2 - 2 + 1 = slots.size := by dsimp only [k]; omega
        have hmsz := packMaskBytes_size slots
        have hmaskRead := getBytes_reads (packMaskBytes slots)
        rw [hmsz] at hmaskRead
        have hpad := maskPadZero_packMaskBytes slots
        simp only [hgt3, hle13, haux_nat, hcnt, ↓reduceIte]
        refine hmaskRead.bind ?_
        simp only [hpad, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [show explicitDeltasBytes slots.toList = explicitDeltasBytes slots.toList ++ ByteArray.empty from (ByteArray.append_empty).symm]
        exact (getSlotsFromMask_reads slots).bind (by simp only [hall, Bool.false_eq_true, ↓reduceIte]; exact Reads.pure slots)
      · have hkm_toNat : (UInt64.ofNat (k - 12)).toNat = k - 12 := by
          change (k - 12) % UInt64.size = k - 12; exact Nat.mod_eq_of_lt (by dsimp only [k]; omega)
        have hk1b : (slots.size - 1 == 1) = false := beq_false_of_ne hk1
        have hk11' : ¬ (slots.size - 1 ≤ 11) := hk11
        have hw := (putU8_writes (packHdr op 14)).bind
          ((putTagN0_writes (UInt64.ofNat (k - 12))).bind
            ((putBytes_writes (packMaskBytes slots)).bind (putExplicitDeltas_writes slots)))
        refine ⟨[packHdr op 14].toByteArray ++
          (tagNBytes 0 0 (UInt64.ofNat (k - 12)) ++ (packMaskBytes slots ++ explicitDeltasBytes slots.toList)), 14,
          by simp only [hk1b, hall, hk11', Bool.false_eq_true, ↓reduceIte]; exact hw,
          by simp [ByteArray.extract_append_eq_left], by decide, by simp [ByteArray.size_append], ?_⟩
        have hext : ([packHdr op 14].toByteArray ++
            (tagNBytes 0 0 (UInt64.ofNat (k - 12)) ++ (packMaskBytes slots ++ explicitDeltasBytes slots.toList))).extract
            1 ([packHdr op 14].toByteArray ++
              (tagNBytes 0 0 (UInt64.ofNat (k - 12)) ++ (packMaskBytes slots ++ explicitDeltasBytes slots.toList))).size =
            tagNBytes 0 0 (UInt64.ofNat (k - 12)) ++
              (packMaskBytes slots ++ explicitDeltasBytes slots.toList) := by
          have hx := ByteArray.extract_append_size_add (a := [packHdr op 14].toByteArray)
            (b := tagNBytes 0 0 (UInt64.ofNat (k - 12)) ++ (packMaskBytes slots ++ explicitDeltasBytes slots.toList))
            (i := 0) (j := (tagNBytes 0 0 (UInt64.ofNat (k - 12)) ++ (packMaskBytes slots ++ explicitDeltasBytes slots.toList)).size)
          simp only [List.size_toByteArray, List.length_cons, List.length_nil, Nat.add_zero,
            ByteArray.extract_zero_size] at hx
          rw [show ([packHdr op 14].toByteArray ++
            (tagNBytes 0 0 (UInt64.ofNat (k - 12)) ++ (packMaskBytes slots ++ explicitDeltasBytes slots.toList))).size =
            1 + (tagNBytes 0 0 (UInt64.ofNat (k - 12)) ++ (packMaskBytes slots ++ explicitDeltasBytes slots.toList)).size
            by simp [ByteArray.size_append]]
          exact hx
        rw [hext]
        unfold getSpineCore
        have hcnt : 12 + (k - 12) + 1 = slots.size := by dsimp only [k] at hk11 ⊢; omega
        have hnof : ¬ (slots.size ≥ UInt64.size) := by omega
        have hmsz := packMaskBytes_size slots
        have hmaskRead := getBytes_reads (packMaskBytes slots)
        rw [hmsz] at hmaskRead
        have hpad := maskPadZero_packMaskBytes slots
        refine (getTagN0_reads (UInt64.ofNat (k - 12))).bind ?_
        simp only [hkm_toNat, hcnt, hnof, ↓reduceIte]
        refine hmaskRead.bind ?_
        simp only [hpad, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [show explicitDeltasBytes slots.toList = explicitDeltasBytes slots.toList ++ ByteArray.empty from (ByteArray.append_empty).symm]
        exact (getSlotsFromMask_reads slots).bind (by simp only [hall, Bool.false_eq_true, ↓reduceIte]; exact Reads.pure slots)

private theorem putInlineIdx_spec (op : UInt8) (v : UInt64) :
    ∃ aux rest, Writes (putInlineIdx op v) ([packHdr op aux].toByteArray ++ rest) ∧
      aux.toNat < 16 ∧ Reads (getInlineIdx aux) rest v := by
  unfold putInlineIdx
  by_cases h14 : v.toNat ≤ 14
  · have hlt : v.toUInt8.toNat < 16 := by
      have hv : v.toNat < 256 := by omega
      change v.toNat % 256 < 16
      rw [Nat.mod_eq_of_lt hv]; omega
    refine ⟨v.toUInt8, ByteArray.empty, by simpa [h14, ByteArray.append_empty] using putU8_writes _,
      hlt, ?_⟩
    have hle : v.toUInt8 ≤ 14 := by
      apply UInt8.le_iff_toNat_le.mpr
      have hv : v.toNat < 256 := by omega
      change v.toNat % 256 ≤ 14
      rw [Nat.mod_eq_of_lt hv]; exact h14
    have hveq : v.toUInt8.toUInt64 = v := by
      rw [← UInt64.toNat_inj, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
      exact Nat.mod_eq_of_lt (by omega)
    simpa [getInlineIdx, hle, hveq] using Reads.pure v
  · have hsub : (v - 15).toNat = v.toNat - 15 :=
      UInt64.toNat_sub_of_le v 15 (UInt64.le_iff_toNat_le.mpr (by change 15 ≤ v.toNat; omega))
    have hvn : v.toNat < 18446744073709551616 := v.toNat_lt
    have hnof : ¬ (15 + (v - 15).toNat ≥ UInt64.size) := by
      have hs : UInt64.size = 18446744073709551616 := rfl
      omega
    have hadd : (15 : UInt64) + (v - 15) = v := by
      rw [← UInt64.toNat_inj, UInt64.toNat_add, hsub]
      change (15 + (v.toNat - 15)) % 18446744073709551616 = v.toNat
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    refine ⟨15, tagNBytes 0 0 (v - 15),
      by simp only [h14, ↓reduceIte]; exact (putU8_writes _).bind (putTagN0_writes (v - 15)),
      by decide, ?_⟩
    unfold getInlineIdx
    have h15 : ¬ ((15 : UInt8) ≤ 14) := by decide
    simp only [h15, ↓reduceIte]
    rw [show tagNBytes 0 0 (v - 15) = tagNBytes 0 0 (v - 15) ++ ByteArray.empty from (ByteArray.append_empty).symm]
    refine (getTagN0_reads (v - 15)).bind ?_
    simp only [hnof, ↓reduceIte]
    change Reads (Pure.pure ((15 : UInt64) + (v - 15))) ByteArray.empty v
    rw [hadd]; exact Reads.pure v

private theorem stateT_bind_eq {α β : Type} (m : PutM α) (f : α → PutM β) :
    StateT.bind m f = m >>= f := rfl

private theorem stateT_pure_eq {α : Type} (x : α) :
    (StateT.pure x : PutM α) = pure x := rfl

private theorem byteArray_extract_split_at (a : ByteArray) (i : Nat) (h : i ≤ a.size) :
    a.extract 0 i ++ a.extract i a.size = a := by
  apply ByteArray.ext
  apply Array.ext
  · rw [ByteArray.data_append, Array.size_append, ByteArray.data_extract, ByteArray.data_extract,
      Array.size_extract, Array.size_extract]
    have hs : a.data.size = a.size := rfl
    rw [hs]; omega
  · intro k hk1 hk2
    have hsz1 : (a.extract 0 i).data.size = i := by
      rw [ByteArray.data_extract, Array.size_extract]
      have hs : a.data.size = a.size := rfl
      rw [hs]; omega
    by_cases hki : k < i
    · have hl := Array.getElem_append_left (xs := (a.extract 0 i).data) (ys := (a.extract i a.size).data) (i := k)
        (h := by rw [ByteArray.data_append] at hk1; exact hk1) (hlt := by rw [hsz1]; exact hki)
      simpa only [ByteArray.data_append, ByteArray.data_extract, Array.getElem_extract, Nat.zero_add] using hl
    · have hr := Array.getElem_append_right (xs := (a.extract 0 i).data) (ys := (a.extract i a.size).data) (i := k)
        (h := by rw [ByteArray.data_append] at hk1; exact hk1) (hle := by rw [hsz1]; omega)
      simp only [ByteArray.data_append, ByteArray.data_extract] at hr ⊢
      have hidx : i + (k - (a.data.extract 0 i).size) = k := by rw [Array.size_extract]; omega
      simpa only [Array.getElem_extract, hidx] using hr

private theorem putNodeV6_getNodeV6_aux {nd : NodeV6} {p : PutM Unit}
    (hp : putNodeV6 nd = .ok p) :
    ∃ bs, Writes p bs ∧ Reads getNodeV6 bs nd ∧ 0 < bs.size := by
  unfold putNodeV6 at hp
  by_cases hwf : nodeWF nd = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind] at hp
    cases nd with
    | sort u =>
      cases hp
      obtain ⟨aux, rest, hw, haux, hr⟩ := putInlineIdx_spec NodeV6.OP_SORT u
      have hsp := packHdr_split NodeV6.OP_SORT aux (by decide) haux
      exact ⟨_, hw, by
          unfold getNodeV6
          refine (getU8_reads (packHdr NodeV6.OP_SORT aux)).bind ?_
          rw [hsp.1, hsp.2]; exact hr.map,
        by simp [ByteArray.size_append]; omega⟩
    | var b =>
      cases hp
      obtain ⟨aux, rest, hw, haux, hr⟩ := putInlineIdx_spec NodeV6.OP_VAR b
      have hsp := packHdr_split NodeV6.OP_VAR aux (by decide) haux
      exact ⟨_, hw, by
          unfold getNodeV6
          refine (getU8_reads (packHdr NodeV6.OP_VAR aux)).bind ?_
          rw [hsp.1, hsp.2]; exact hr.map,
        by simp [ByteArray.size_append]; omega⟩
    | str i =>
      cases hp
      obtain ⟨aux, rest, hw, haux, hr⟩ := putInlineIdx_spec NodeV6.OP_STR i
      have hsp := packHdr_split NodeV6.OP_STR aux (by decide) haux
      exact ⟨_, hw, by
          unfold getNodeV6
          refine (getU8_reads (packHdr NodeV6.OP_STR aux)).bind ?_
          rw [hsp.1, hsp.2]; exact hr.map,
        by simp [ByteArray.size_append]; omega⟩
    | natBlob i =>
      cases hp
      obtain ⟨aux, rest, hw, haux, hr⟩ := putInlineIdx_spec NodeV6.OP_NAT_BLOB i
      have hsp := packHdr_split NodeV6.OP_NAT_BLOB aux (by decide) haux
      exact ⟨_, hw, by
          unfold getNodeV6
          refine (getU8_reads (packHdr NodeV6.OP_NAT_BLOB aux)).bind ?_
          rw [hsp.1, hsp.2]; exact hr.map,
        by simp [ByteArray.size_append]; omega⟩
    | natImm v =>
      cases hp
      by_cases h11 : v.toNat ≤ 11
      · have hlt : v.toUInt8.toNat < 16 := by simp [Nat.mod_eq_of_lt (show v.toNat < 256 by omega)]; omega
        have hsp := packHdr_split NodeV6.OP_NAT_IMM v.toUInt8 (by decide) hlt
        have hle : v.toUInt8 ≤ 11 := UInt8.le_iff_toNat_le.mpr (by simp [Nat.mod_eq_of_lt (show v.toNat < 256 by omega)]; exact h11)
        have hv : v.toUInt8.toUInt64 = v := by rw [← UInt64.toNat_inj]; simp [Nat.mod_eq_of_lt (show v.toNat < 256 by omega)]
        exact ⟨[packHdr NodeV6.OP_NAT_IMM v.toUInt8].toByteArray,
          by simpa [h11] using putU8_writes _,
          by
            unfold getNodeV6
            rw [show [packHdr NodeV6.OP_NAT_IMM v.toUInt8].toByteArray =
              [packHdr NodeV6.OP_NAT_IMM v.toUInt8].toByteArray ++ ByteArray.empty from (ByteArray.append_empty).symm]
            refine (getU8_reads (packHdr NodeV6.OP_NAT_IMM v.toUInt8)).bind ?_
            rw [hsp.1, hsp.2]; simp only [NodeV6.OP_NAT_IMM, hle, ↓reduceIte, hv]
            exact Reads.pure _,
          by simp⟩
      · by_cases h8 : v.toNat ≤ 0xFF
        · have hsp := packHdr_split NodeV6.OP_NAT_IMM 12 (by decide) (by decide)
          have hgt : ¬ (v.toUInt8.toNat ≤ 11) := by simp [Nat.mod_eq_of_lt (show v.toNat < 256 by omega)]; omega
          have h12n : ¬ ((12 : UInt8) ≤ 11) := by decide
          have hv : v.toUInt8.toUInt64 = v := by rw [← UInt64.toNat_inj]; simp [Nat.mod_eq_of_lt (show v.toNat < 256 by omega)]
          exact ⟨[packHdr NodeV6.OP_NAT_IMM 12].toByteArray ++ [v.toUInt8].toByteArray,
            by simpa only [h11, h8, Bool.false_eq_true, ↓reduceIte, stateT_bind_eq] using
              (putU8_writes (packHdr NodeV6.OP_NAT_IMM 12)).bind (putU8_writes v.toUInt8),
            by
              unfold getNodeV6
              refine (getU8_reads (packHdr NodeV6.OP_NAT_IMM 12)).bind ?_
              rw [hsp.1, hsp.2]; simp only [NodeV6.OP_NAT_IMM, h12n, beq_self_eq_true, ↓reduceIte]
              rw [show [v.toUInt8].toByteArray = [v.toUInt8].toByteArray ++ ByteArray.empty from (ByteArray.append_empty).symm]
              refine (getU8_reads v.toUInt8).bind ?_
              simp only [hgt, ↓reduceIte, hv]
              exact Reads.pure _,
            by simp⟩
        · by_cases h16 : v.toNat ≤ 0xFFFF
          · have hsp := packHdr_split NodeV6.OP_NAT_IMM 13 (by decide) (by decide)
            have h13a : ¬ ((13 : UInt8) ≤ 11) := by decide
            have h13b : ((13 : UInt8) == 12) = false := by decide
            exact ⟨[packHdr NodeV6.OP_NAT_IMM 13].toByteArray ++ trimmedBytes v 2,
              by simpa only [h11, h8, h16, Bool.false_eq_true, ↓reduceIte, stateT_bind_eq] using
                (putU8_writes (packHdr NodeV6.OP_NAT_IMM 13)).bind (putU64LELen_writes v 2),
              by
                unfold getNodeV6
                refine (getU8_reads (packHdr NodeV6.OP_NAT_IMM 13)).bind ?_
                rw [hsp.1, hsp.2]; simp only [NodeV6.OP_NAT_IMM, h13a, h13b, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                rw [show trimmedBytes v 2 = trimmedBytes v 2 ++ ByteArray.empty from (ByteArray.append_empty).symm]
                refine (getU64LELen_reads v 2 (by omega)).bind ?_
                simp only [h8, ↓reduceIte]
                exact Reads.pure _,
              by simp [ByteArray.size_append]; omega⟩
          · by_cases h32 : v.toNat ≤ 0xFFFFFFFF
            · have hsp := packHdr_split NodeV6.OP_NAT_IMM 14 (by decide) (by decide)
              have h14a : ¬ ((14 : UInt8) ≤ 11) := by decide
              have h14b : ((14 : UInt8) == 12) = false := by decide
              have h14c : ((14 : UInt8) == 13) = false := by decide
              exact ⟨[packHdr NodeV6.OP_NAT_IMM 14].toByteArray ++ trimmedBytes v 4,
                by simpa only [h11, h8, h16, h32, Bool.false_eq_true, ↓reduceIte, stateT_bind_eq] using
                  (putU8_writes (packHdr NodeV6.OP_NAT_IMM 14)).bind (putU64LELen_writes v 4),
                by
                  unfold getNodeV6
                  refine (getU8_reads (packHdr NodeV6.OP_NAT_IMM 14)).bind ?_
                  rw [hsp.1, hsp.2]; simp only [NodeV6.OP_NAT_IMM, h14a, h14b, h14c, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                  rw [show trimmedBytes v 4 = trimmedBytes v 4 ++ ByteArray.empty from (ByteArray.append_empty).symm]
                  refine (getU64LELen_reads v 4 (by omega)).bind ?_
                  simp only [h16, ↓reduceIte]
                  exact Reads.pure _,
                by simp [ByteArray.size_append]; omega⟩
            · have hsp := packHdr_split NodeV6.OP_NAT_IMM 15 (by decide) (by decide)
              have h15a : ¬ ((15 : UInt8) ≤ 11) := by decide
              have h15b : ((15 : UInt8) == 12) = false := by decide
              have h15c : ((15 : UInt8) == 13) = false := by decide
              have h15d : ((15 : UInt8) == 14) = false := by decide
              exact ⟨[packHdr NodeV6.OP_NAT_IMM 15].toByteArray ++ trimmedBytes v 8,
                by simpa only [h11, h8, h16, h32, Bool.false_eq_true, ↓reduceIte, stateT_bind_eq] using
                  (putU8_writes (packHdr NodeV6.OP_NAT_IMM 15)).bind (putU64LELen_writes v 8),
                by
                  unfold getNodeV6
                  refine (getU8_reads (packHdr NodeV6.OP_NAT_IMM 15)).bind ?_
                  rw [hsp.1, hsp.2]; simp only [NodeV6.OP_NAT_IMM, h15a, h15b, h15c, h15d, Bool.false_eq_true, ↓reduceIte]
                  rw [show trimmedBytes v 8 = trimmedBytes v 8 ++ ByteArray.empty from (ByteArray.append_empty).symm]
                  refine (getU64LELen_reads v 8 v.toNat_lt).bind ?_
                  simp only [h32, ↓reduceIte]
                  exact Reads.pure _,
                by simp [ByteArray.size_append]; omega⟩
    | ref idx us =>
      cases hp
      have hus_lt : us.size < UInt64.size := by simpa [nodeWF] using hwf
      have husW := arrayPut_writes (putTagN0 0) (tagNBytes 0 0) (fun _ => True) us
        (fun _ _ => trivial) (fun u _ => putTagN0_writes u)
      have husR := arrayGet_reads (getTagN0 >>= fun t => pure t.value) (tagNBytes 0 0) (fun _ => True) us
        (fun _ _ => trivial) (fun u _ => by
          rw [show tagNBytes 0 0 u = tagNBytes 0 0 u ++ ByteArray.empty from (ByteArray.append_empty).symm]
          exact (getTagN0_reads u).bind (Reads.pure u))
      have hcnt : us.size.toUInt64.toNat * 1 ≤ (listBytes (tagNBytes 0 0) us.toList).size := by
        rw [show us.size.toUInt64.toNat = us.size from Nat.mod_eq_of_lt hus_lt, Nat.mul_one, ← Array.length_toList]
        simpa using listBytes_size_ge (tagNBytes 0 0) 1 (fun u => tagNBytes_size_pos 0 0 u) us.toList
      by_cases h13 : us.size ≤ 13
      · have haux_lt : us.size.toUInt8.toNat < 16 := by simp [Nat.mod_eq_of_lt (show us.size < 256 by omega)]; omega
        have hsp := packHdr_split NodeV6.OP_REF us.size.toUInt8 (by decide) haux_lt
        have hne15 : (us.size.toUInt8 == 15) = false := by
          cases hb : (us.size.toUInt8 == 15) with | false => rfl | true =>
            have := congrArg UInt8.toNat (beq_iff_eq.mp hb); simp [Nat.mod_eq_of_lt (show us.size < 256 by omega)] at this; omega
        have hle13 : us.size.toUInt8 ≤ 13 := UInt8.le_iff_toNat_le.mpr (by simp [Nat.mod_eq_of_lt (show us.size < 256 by omega)]; exact h13)
        have hsz : us.size.toUInt8.toNat = us.size := Nat.mod_eq_of_lt (by omega)
        exact ⟨[packHdr NodeV6.OP_REF us.size.toUInt8].toByteArray ++ (tagNBytes 0 0 idx ++ listBytes (tagNBytes 0 0) us.toList),
          by simpa only [h13, ↓reduceIte, stateT_bind_eq, Array.forIn_toList] using
            (putU8_writes (packHdr NodeV6.OP_REF us.size.toUInt8)).bind ((putTagN0_writes idx).bind husW),
          by
            unfold getNodeV6
            refine (getU8_reads (packHdr NodeV6.OP_REF us.size.toUInt8)).bind ?_
            rw [hsp.1, hsp.2]
            simp only [NodeV6.OP_REF, hne15, hle13, hsz, Bool.false_eq_true, ↓reduceIte]
            refine (getTagN0_reads idx).bind ?_
            have h := (Reads.checkCount us.size.toUInt64 1 hcnt husR).bind_pure (f := fun v => NodeV6.ref idx v)
            simp only [bind_assoc, pure_bind] at h ⊢
            exact h,
          by simp [ByteArray.size_append]; omega⟩
      · have hsp := packHdr_split NodeV6.OP_REF 14 (by decide) (by decide)
        have hsub : (us.size - 14).toUInt64.toNat = us.size - 14 := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hus_lt)
        have hnof : ¬ (14 + (us.size - 14) ≥ UInt64.size) := by omega
        have hadd : 14 + (us.size - 14) = us.size := by omega
        exact ⟨[packHdr NodeV6.OP_REF 14].toByteArray ++ (tagNBytes 0 0 (us.size - 14).toUInt64 ++ (tagNBytes 0 0 idx ++ listBytes (tagNBytes 0 0) us.toList)),
          by simpa only [h13, Bool.false_eq_true, ↓reduceIte, stateT_bind_eq, Array.forIn_toList] using
            (putU8_writes (packHdr NodeV6.OP_REF 14)).bind ((putTagN0_writes (us.size - 14).toUInt64).bind ((putTagN0_writes idx).bind husW)),
          by
            unfold getNodeV6
            refine (getU8_reads (packHdr NodeV6.OP_REF 14)).bind ?_
            rw [hsp.1, hsp.2]
            simp only [NodeV6.OP_REF, show ¬ ((14 : UInt8) ≤ 13) by decide,
              show ((14 : UInt8) == 15) = false by decide, Bool.false_eq_true, ↓reduceIte]
            refine (getTagN0_reads (us.size - 14).toUInt64).bind ?_
            simp only [hsub, hadd]
            have hnof' : ¬ (us.size ≥ UInt64.size) := by omega
            simp only [hnof', ↓reduceIte]
            refine (getTagN0_reads idx).bind ?_
            have h := (Reads.checkCount us.size.toUInt64 1 hcnt husR).bind_pure (f := fun v => NodeV6.ref idx v)
            simp only [bind_assoc, pure_bind] at h ⊢
            exact h,
          by simp [ByteArray.size_append]; omega⟩
    | recur idx us =>
      cases hp
      have hus_lt : us.size < UInt64.size := by simpa [nodeWF] using hwf
      have husW := arrayPut_writes (putTagN0 0) (tagNBytes 0 0) (fun _ => True) us
        (fun _ _ => trivial) (fun u _ => putTagN0_writes u)
      have husR := arrayGet_reads (getTagN0 >>= fun t => pure t.value) (tagNBytes 0 0) (fun _ => True) us
        (fun _ _ => trivial) (fun u _ => by
          rw [show tagNBytes 0 0 u = tagNBytes 0 0 u ++ ByteArray.empty from (ByteArray.append_empty).symm]
          exact (getTagN0_reads u).bind (Reads.pure u))
      have hcnt : us.size.toUInt64.toNat * 1 ≤ (listBytes (tagNBytes 0 0) us.toList).size := by
        rw [show us.size.toUInt64.toNat = us.size from Nat.mod_eq_of_lt hus_lt, Nat.mul_one, ← Array.length_toList]
        simpa using listBytes_size_ge (tagNBytes 0 0) 1 (fun u => tagNBytes_size_pos 0 0 u) us.toList
      by_cases h13 : us.size ≤ 13
      · have haux_lt : us.size.toUInt8.toNat < 16 := by simp [Nat.mod_eq_of_lt (show us.size < 256 by omega)]; omega
        have hsp := packHdr_split NodeV6.OP_RECUR us.size.toUInt8 (by decide) haux_lt
        have hne15 : (us.size.toUInt8 == 15) = false := by
          cases hb : (us.size.toUInt8 == 15) with | false => rfl | true =>
            have := congrArg UInt8.toNat (beq_iff_eq.mp hb); simp [Nat.mod_eq_of_lt (show us.size < 256 by omega)] at this; omega
        have hle13 : us.size.toUInt8 ≤ 13 := UInt8.le_iff_toNat_le.mpr (by simp [Nat.mod_eq_of_lt (show us.size < 256 by omega)]; exact h13)
        have hsz : us.size.toUInt8.toNat = us.size := Nat.mod_eq_of_lt (by omega)
        exact ⟨[packHdr NodeV6.OP_RECUR us.size.toUInt8].toByteArray ++ (tagNBytes 0 0 idx ++ listBytes (tagNBytes 0 0) us.toList),
          by simpa only [h13, ↓reduceIte, stateT_bind_eq, Array.forIn_toList] using
            (putU8_writes (packHdr NodeV6.OP_RECUR us.size.toUInt8)).bind ((putTagN0_writes idx).bind husW),
          by
            unfold getNodeV6
            refine (getU8_reads (packHdr NodeV6.OP_RECUR us.size.toUInt8)).bind ?_
            rw [hsp.1, hsp.2]
            simp only [NodeV6.OP_RECUR, hne15, hle13, hsz, Bool.false_eq_true, ↓reduceIte]
            refine (getTagN0_reads idx).bind ?_
            have h := (Reads.checkCount us.size.toUInt64 1 hcnt husR).bind_pure (f := fun v => NodeV6.recur idx v)
            simp only [bind_assoc, pure_bind] at h ⊢
            exact h,
          by simp [ByteArray.size_append]; omega⟩
      · have hsp := packHdr_split NodeV6.OP_RECUR 14 (by decide) (by decide)
        have hsub : (us.size - 14).toUInt64.toNat = us.size - 14 := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hus_lt)
        have hnof : ¬ (14 + (us.size - 14) ≥ UInt64.size) := by omega
        have hadd : 14 + (us.size - 14) = us.size := by omega
        exact ⟨[packHdr NodeV6.OP_RECUR 14].toByteArray ++ (tagNBytes 0 0 (us.size - 14).toUInt64 ++ (tagNBytes 0 0 idx ++ listBytes (tagNBytes 0 0) us.toList)),
          by simpa only [h13, Bool.false_eq_true, ↓reduceIte, stateT_bind_eq, Array.forIn_toList] using
            (putU8_writes (packHdr NodeV6.OP_RECUR 14)).bind ((putTagN0_writes (us.size - 14).toUInt64).bind ((putTagN0_writes idx).bind husW)),
          by
            unfold getNodeV6
            refine (getU8_reads (packHdr NodeV6.OP_RECUR 14)).bind ?_
            rw [hsp.1, hsp.2]
            simp only [NodeV6.OP_RECUR, show ¬ ((14 : UInt8) ≤ 13) by decide,
              show ((14 : UInt8) == 15) = false by decide, Bool.false_eq_true, ↓reduceIte]
            refine (getTagN0_reads (us.size - 14).toUInt64).bind ?_
            simp only [hsub, hadd]
            have hnof' : ¬ (us.size ≥ UInt64.size) := by omega
            simp only [hnof', ↓reduceIte]
            refine (getTagN0_reads idx).bind ?_
            have h := (Reads.checkCount us.size.toUInt64 1 hcnt husR).bind_pure (f := fun v => NodeV6.recur idx v)
            simp only [bind_assoc, pure_bind] at h ⊢
            exact h,
          by simp [ByteArray.size_append]; omega⟩
    | prj refIdx field child =>
      cases hp
      let b0 : UInt8 := if child.isImplicit then 1 else 0
      let b1 : UInt8 := if field == 0 then 2 else 0
      by_cases hf0 : field = 0
      · subst hf0
        cases child with
        | implicit =>
          exact ⟨[packHdr NodeV6.OP_PRJ 3].toByteArray ++ tagNBytes 0 0 refIdx,
            by
              have h3 : (1 ||| 2 : UInt8) = 3 := by decide
              simpa only [SlotRef.isImplicit, ↓reduceIte, beq_self_eq_true, bne_self_eq_false,
                Bool.false_eq_true, h3, stateT_bind_eq, stateT_pure_eq, bind_pure, ByteArray.append_empty] using
                (putU8_writes (packHdr NodeV6.OP_PRJ 3)).bind ((putTagN0_writes refIdx).bind Writes.pure),
            by
              unfold getNodeV6
              refine (getU8_reads (packHdr NodeV6.OP_PRJ 3)).bind ?_
              have hsp3 := packHdr_split NodeV6.OP_PRJ 3 (by decide) (by decide)
              rw [hsp3.1, hsp3.2]
              simp only [NodeV6.OP_PRJ, show ((3 : UInt8) &&& 0x0C) = 0 by decide,
                show ((0 : UInt8) != 0) = false by decide,
                show ((3 : UInt8) &&& 2) = 2 by decide, show ((3 : UInt8) &&& 1) = 1 by decide,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
              have h := (getTagN0_reads refIdx).bind_pure (f := fun t => NodeV6.prj t.value 0 .implicit)
              simp only [pure_bind] at h ⊢
              exact h,
            by simp [ByteArray.size_append]; omega⟩
        | explicit d =>
          exact ⟨[packHdr NodeV6.OP_PRJ 2].toByteArray ++ (tagNBytes 0 0 refIdx ++ tagNBytes 0 0 d),
            by
              have h2 : (0 ||| 2 : UInt8) = 2 := by decide
              simpa only [SlotRef.isImplicit, ↓reduceIte, beq_self_eq_true, bne_self_eq_false,
                Bool.false_eq_true, h2, stateT_bind_eq, stateT_pure_eq, bind_pure] using
                (putU8_writes (packHdr NodeV6.OP_PRJ 2)).bind ((putTagN0_writes refIdx).bind (putTagN0_writes d)),
            by
              unfold getNodeV6
              refine (getU8_reads (packHdr NodeV6.OP_PRJ 2)).bind ?_
              have hsp2 := packHdr_split NodeV6.OP_PRJ 2 (by decide) (by decide)
              rw [hsp2.1, hsp2.2]
              simp only [NodeV6.OP_PRJ, show ((2 : UInt8) &&& 0x0C) = 0 by decide,
                show ((0 : UInt8) != 0) = false by decide,
                show ((2 : UInt8) &&& 2) = 2 by decide, show ((2 : UInt8) &&& 1) = 0 by decide,
                beq_self_eq_true, show ((0 : UInt8) == 1) = false by decide,
                Bool.false_eq_true, ↓reduceIte]
              refine (getTagN0_reads refIdx).bind ?_
              have h := (getTagN0_reads d).bind_pure (f := fun t => NodeV6.prj refIdx 0 (.explicit t.value))
              simp only [map_eq_pure_bind, bind_assoc, pure_bind] at h ⊢
              exact h,
            by simp [ByteArray.size_append]; omega⟩
      · have hfne : (field == 0) = false := beq_false_of_ne hf0
        have hfpos : 1 ≤ field.toNat := by
          cases h : field.toNat with
          | zero => exact absurd (UInt64.toNat_inj.mp h) hf0
          | succ _ => omega
        have hsub : (field - 1).toNat = field.toNat - 1 :=
          UInt64.toNat_sub_of_le field 1 (UInt64.le_iff_toNat_le.mpr hfpos)
        have hnof : ¬ ((field - 1).toNat + 1 ≥ UInt64.size) := by
          rw [hsub]; have hlt := field.toNat_lt; change field.toNat < 18446744073709551616 at hlt
          change ¬ (field.toNat - 1 + 1 ≥ 18446744073709551616); omega
        have hadd : (field - 1) + 1 = field := by
          rw [← UInt64.toNat_inj, UInt64.toNat_add, hsub,
            show (1 : UInt64).toNat = 1 by decide,
            Nat.mod_eq_of_lt (by have hlt := field.toNat_lt; change field.toNat < 18446744073709551616 at hlt; change _ < 18446744073709551616; omega)]; omega
        have hfbne : (field != 0) = true := by simp [bne, hfne]
        cases child with
        | implicit =>
          exact ⟨[packHdr NodeV6.OP_PRJ 1].toByteArray ++ (tagNBytes 0 0 refIdx ++ tagNBytes 0 0 (field - 1)),
            by
              have h1 : (1 ||| 0 : UInt8) = 1 := by decide
              simpa only [SlotRef.isImplicit, hfne, hfbne, ↓reduceIte, Bool.false_eq_true,
                h1, stateT_bind_eq, stateT_pure_eq, bind_pure, ByteArray.append_empty] using
                (putU8_writes (packHdr NodeV6.OP_PRJ 1)).bind ((putTagN0_writes refIdx).bind ((putTagN0_writes (field - 1)).bind Writes.pure)),
            by
              unfold getNodeV6
              refine (getU8_reads (packHdr NodeV6.OP_PRJ 1)).bind ?_
              have hsp1 := packHdr_split NodeV6.OP_PRJ 1 (by decide) (by decide)
              rw [hsp1.1, hsp1.2]
              simp only [NodeV6.OP_PRJ, show ((1 : UInt8) &&& 0x0C) = 0 by decide,
                show ((0 : UInt8) != 0) = false by decide,
                show ((1 : UInt8) &&& 2) = 0 by decide, show ((1 : UInt8) &&& 1) = 1 by decide,
                show ((0 : UInt8) == 2) = false by decide, beq_self_eq_true,
                Bool.false_eq_true, ↓reduceIte]
              refine (getTagN0_reads refIdx).bind ?_
              rw [show tagNBytes 0 0 (field - 1) = tagNBytes 0 0 (field - 1) ++ ByteArray.empty from (ByteArray.append_empty).symm]
              refine (getTagN0_reads (field - 1)).bind ?_
              simp only [hnof, hadd, ↓reduceIte]
              exact Reads.pure _,
            by simp [ByteArray.size_append]; omega⟩
        | explicit d =>
          exact ⟨[packHdr NodeV6.OP_PRJ 0].toByteArray ++ (tagNBytes 0 0 refIdx ++ (tagNBytes 0 0 (field - 1) ++ tagNBytes 0 0 d)),
            by
              have h0 : (0 ||| 0 : UInt8) = 0 := by decide
              simpa only [SlotRef.isImplicit, hfne, hfbne, ↓reduceIte, Bool.false_eq_true,
                h0, stateT_bind_eq, stateT_pure_eq, bind_pure] using
                (putU8_writes (packHdr NodeV6.OP_PRJ 0)).bind ((putTagN0_writes refIdx).bind ((putTagN0_writes (field - 1)).bind (putTagN0_writes d))),
            by
              unfold getNodeV6
              refine (getU8_reads (packHdr NodeV6.OP_PRJ 0)).bind ?_
              have hsp0 := packHdr_split NodeV6.OP_PRJ 0 (by decide) (by decide)
              rw [hsp0.1, hsp0.2]
              simp only [NodeV6.OP_PRJ, show ((0 : UInt8) &&& 0x0C) = 0 by decide,
                show ((0 : UInt8) &&& 2) = 0 by decide, show ((0 : UInt8) &&& 1) = 0 by decide,
                show ((0 : UInt8) == 2) = false by decide, show ((0 : UInt8) == 1) = false by decide,
                Bool.false_eq_true, ↓reduceIte]
              refine (getTagN0_reads refIdx).bind ?_
              refine (getTagN0_reads (field - 1)).bind ?_
              simp only [hnof, hadd, ↓reduceIte]
              have h := (getTagN0_reads d).bind_pure (f := fun t => NodeV6.prj refIdx field (.explicit t.value))
              simp only [map_eq_pure_bind, bind_assoc, pure_bind] at h ⊢
              exact h,
            by simp [ByteArray.size_append]; omega⟩
    | app ss =>
      cases hp
      simp only [nodeWF, Bool.and_eq_true, decide_eq_true_eq] at hwf
      obtain ⟨bs, aux, hw, hext0, haux, hsz1, hr⟩ := putSpineCore_spec NodeV6.OP_APP ss hwf.1 hwf.2
      have hsp := packHdr_split NodeV6.OP_APP aux (by decide) haux
      have hbs : bs = [packHdr NodeV6.OP_APP aux].toByteArray ++ bs.extract 1 bs.size := by
        rw [← hext0]; exact (byteArray_extract_split_at bs 1 hsz1).symm
      rw [hbs] at hw
      exact ⟨_, hw, by
        unfold getNodeV6
        refine (getU8_reads _).bind ?_
        rw [hsp.1, hsp.2]; dsimp only
        exact hr.map (f := NodeV6.app),
        by simp [ByteArray.size_append]; omega⟩
    | lam ss =>
      cases hp
      simp only [nodeWF, Bool.and_eq_true, decide_eq_true_eq] at hwf
      obtain ⟨bs, aux, hw, hext0, haux, hsz1, hr⟩ := putSpineCore_spec NodeV6.OP_LAM ss hwf.1 hwf.2
      have hsp := packHdr_split NodeV6.OP_LAM aux (by decide) haux
      have hbs : bs = [packHdr NodeV6.OP_LAM aux].toByteArray ++ bs.extract 1 bs.size := by
        rw [← hext0]; exact (byteArray_extract_split_at bs 1 hsz1).symm
      rw [hbs] at hw
      exact ⟨_, hw, by
        unfold getNodeV6
        refine (getU8_reads _).bind ?_
        rw [hsp.1, hsp.2]; dsimp only
        exact hr.map (f := NodeV6.lam),
        by simp [ByteArray.size_append]; omega⟩
    | all ss =>
      cases hp
      simp only [nodeWF, Bool.and_eq_true, decide_eq_true_eq] at hwf
      obtain ⟨bs, aux, hw, hext0, haux, hsz1, hr⟩ := putSpineCore_spec NodeV6.OP_ALL ss hwf.1 hwf.2
      have hsp := packHdr_split NodeV6.OP_ALL aux (by decide) haux
      have hbs : bs = [packHdr NodeV6.OP_ALL aux].toByteArray ++ bs.extract 1 bs.size := by
        rw [← hext0]; exact (byteArray_extract_split_at bs 1 hsz1).symm
      rw [hbs] at hw
      exact ⟨_, hw, by
        unfold getNodeV6
        refine (getU8_reads _).bind ?_
        rw [hsp.1, hsp.2]; dsimp only
        exact hr.map (f := NodeV6.all),
        by simp [ByteArray.size_append]; omega⟩
    | letE nonDep ty val body =>
      cases hp
      let b0 : UInt8 := if ty.isImplicit then 1 else 0
      let b1 : UInt8 := if val.isImplicit then 2 else 0
      let b2 : UInt8 := if body.isImplicit then 4 else 0
      let b3 : UInt8 := if nonDep then 8 else 0
      have haux_lt : (b0 ||| b1 ||| b2 ||| b3).toNat < 16 := by
        have h : ∀ a b c d : Bool,
            ((if a then (1 : UInt8) else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) ||| (if d then 8 else 0)).toNat < 16 := by decide
        exact h ty.isImplicit val.isImplicit body.isImplicit nonDep
      have hsp := packHdr_split NodeV6.OP_LET (b0 ||| b1 ||| b2 ||| b3) (by decide) haux_lt
      have hw := (putU8_writes (packHdr NodeV6.OP_LET (b0 ||| b1 ||| b2 ||| b3))).bind (putExplicitDeltas_writes #[ty, val, body])
      refine ⟨_, hw, ?_, by simp [ByteArray.size_append]; omega⟩
      have hnd : (((b0 ||| b1 ||| b2 ||| b3) &&& 8) == 8) = nonDep := by
        have h : ∀ a b c d : Bool,
            ((((if a then (1 : UInt8) else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) ||| (if d then 8 else 0)) &&& 8) == 8) = d := by decide
        exact h ty.isImplicit val.isImplicit body.isImplicit nonDep
      have ht : (((b0 ||| b1 ||| b2 ||| b3) &&& 1) == 1) = ty.isImplicit := by
        have h : ∀ a b c d : Bool,
            ((((if a then (1 : UInt8) else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) ||| (if d then 8 else 0)) &&& 1) == 1) = a := by decide
        exact h ty.isImplicit val.isImplicit body.isImplicit nonDep
      have hv : (((b0 ||| b1 ||| b2 ||| b3) &&& 2) == 2) = val.isImplicit := by
        have h : ∀ a b c d : Bool,
            ((((if a then (1 : UInt8) else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) ||| (if d then 8 else 0)) &&& 2) == 2) = b := by decide
        exact h ty.isImplicit val.isImplicit body.isImplicit nonDep
      have hb : (((b0 ||| b1 ||| b2 ||| b3) &&& 4) == 4) = body.isImplicit := by
        have h : ∀ a b c d : Bool,
            ((((if a then (1 : UInt8) else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) ||| (if d then 8 else 0)) &&& 4) == 4) = c := by decide
        exact h ty.isImplicit val.isImplicit body.isImplicit nonDep
      unfold getNodeV6
      refine (getU8_reads _).bind ?_
      rw [hsp.1, hsp.2]
      simp only [NodeV6.OP_LET, hnd, ht, hv, hb]
      have hES : ∀ d : UInt64,
          Reads ((fun x => SlotRef.explicit x.value) <$> getTagN0) (tagNBytes 0 0 d) (SlotRef.explicit d) :=
        fun d => (getTagN0_reads d).map
      cases ty <;> cases val <;> cases body <;>
        simp only [SlotRef.isImplicit, explicitDeltasBytes,
          Bool.false_eq_true, ↓reduceIte, ByteArray.append_empty, pure_bind]
      · exact Reads.pure _
      · exact (hES _).bind_pure
      · exact (hES _).bind_pure
      · exact (hES _).bind ((hES _).bind_pure)
      · exact (hES _).bind_pure
      · exact (hES _).bind ((hES _).bind_pure)
      · exact (hES _).bind ((hES _).bind_pure)
      · exact (hES _).bind ((hES _).bind ((hES _).bind_pure))
    | letModed nonDep mode ty val body =>
      cases hp
      have hm_ne : (mode.toCode == 0) = false := by
        simp only [nodeWF, Bool.and_eq_true, bne_iff_ne, ne_eq] at hwf
        exact beq_false_of_ne hwf.1
      let b0 : UInt8 := if ty.isImplicit then 1 else 0
      let b1 : UInt8 := if val.isImplicit then 2 else 0
      let b2 : UInt8 := if body.isImplicit then 4 else 0
      let b3 : UInt8 := if nonDep then 8 else 0
      have haux_lt : (b0 ||| b1 ||| b2 ||| b3).toNat < 16 := by
        have h : ∀ a b c d : Bool,
            ((if a then (1 : UInt8) else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) ||| (if d then 8 else 0)).toNat < 16 := by decide
        exact h ty.isImplicit val.isImplicit body.isImplicit nonDep
      have hsp := packHdr_split NodeV6.OP_LET_MODED (b0 ||| b1 ||| b2 ||| b3) (by decide) haux_lt
      have hw := (putU8_writes (packHdr NodeV6.OP_LET_MODED (b0 ||| b1 ||| b2 ||| b3))).bind ((putExplicitDeltas_writes #[ty, val, body]).bind (putU8_writes mode.toCode))
      refine ⟨_, hw, ?_, by simp [ByteArray.size_append]; omega⟩
      have hnd : (((b0 ||| b1 ||| b2 ||| b3) &&& 8) == 8) = nonDep := by
        have h : ∀ a b c d : Bool,
            ((((if a then (1 : UInt8) else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) ||| (if d then 8 else 0)) &&& 8) == 8) = d := by decide
        exact h ty.isImplicit val.isImplicit body.isImplicit nonDep
      have ht : (((b0 ||| b1 ||| b2 ||| b3) &&& 1) == 1) = ty.isImplicit := by
        have h : ∀ a b c d : Bool,
            ((((if a then (1 : UInt8) else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) ||| (if d then 8 else 0)) &&& 1) == 1) = a := by decide
        exact h ty.isImplicit val.isImplicit body.isImplicit nonDep
      have hv : (((b0 ||| b1 ||| b2 ||| b3) &&& 2) == 2) = val.isImplicit := by
        have h : ∀ a b c d : Bool,
            ((((if a then (1 : UInt8) else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) ||| (if d then 8 else 0)) &&& 2) == 2) = b := by decide
        exact h ty.isImplicit val.isImplicit body.isImplicit nonDep
      have hb : (((b0 ||| b1 ||| b2 ||| b3) &&& 4) == 4) = body.isImplicit := by
        have h : ∀ a b c d : Bool,
            ((((if a then (1 : UInt8) else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) ||| (if d then 8 else 0)) &&& 4) == 4) = c := by decide
        exact h ty.isImplicit val.isImplicit body.isImplicit nonDep
      unfold getNodeV6
      refine (getU8_reads _).bind ?_
      rw [hsp.1, hsp.2]
      simp only [NodeV6.OP_LET_MODED, hnd, ht, hv, hb]
      have hmodeR : Reads (getU8 >>= fun code =>
          match LetMode.ofCode? code with
          | none => throw s!"NodeV6 LET_MODED: invalid LetMode code {code}"
          | some m => if code == 0 then throw "NodeV6 LET_MODED: default mode 0 must use LET (0xB)" else pure m)
          [mode.toCode].toByteArray mode := by
        rw [show [mode.toCode].toByteArray = [mode.toCode].toByteArray ++ ByteArray.empty from (ByteArray.append_empty).symm]
        refine (getU8_reads mode.toCode).bind ?_
        simp only [LetMode.ofCode?_toCode, hm_ne, Bool.false_eq_true, ↓reduceIte]
        exact Reads.pure mode
      have hmodeK : ∀ (k : LetMode → NodeV6),
          Reads (getU8 >>= fun code =>
            match LetMode.ofCode? code with
            | some m =>
              if (code == 0) = true then do
                throw "NodeV6 LET_MODED: default mode 0 must use LET (0xB)"
                pure (k m)
              else pure (k m)
            | _ => throw s!"NodeV6 LET_MODED: invalid LetMode code {code}")
          [mode.toCode].toByteArray (k mode) := fun k => by
        rw [show [mode.toCode].toByteArray = [mode.toCode].toByteArray ++ ByteArray.empty from (ByteArray.append_empty).symm]
        refine (getU8_reads mode.toCode).bind ?_
        simp only [LetMode.ofCode?_toCode, hm_ne, Bool.false_eq_true, ↓reduceIte]
        exact Reads.pure (k mode)
      have hES : ∀ d : UInt64,
          Reads ((fun x => SlotRef.explicit x.value) <$> getTagN0) (tagNBytes 0 0 d) (SlotRef.explicit d) :=
        fun d => (getTagN0_reads d).map
      cases ty <;> cases val <;> cases body <;>
        simp only [SlotRef.isImplicit, explicitDeltasBytes,
          Bool.false_eq_true, ↓reduceIte, ByteArray.append_empty, ByteArray.empty_append,
          ByteArray.append_assoc, pure_bind]
      · exact hmodeK _
      · refine (hES _).bind ?_; exact hmodeK _
      · refine (hES _).bind ?_; exact hmodeK _
      · refine (hES _).bind ?_; refine (hES _).bind ?_; exact hmodeK _
      · refine (hES _).bind ?_; exact hmodeK _
      · refine (hES _).bind ?_; refine (hES _).bind ?_; exact hmodeK _
      · refine (hES _).bind ?_; refine (hES _).bind ?_; exact hmodeK _
      · refine (hES _).bind ?_; refine (hES _).bind ?_; refine (hES _).bind ?_; exact hmodeK _
    | lamModed ss ms =>
      cases hp
      simp only [nodeWF, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwf
      rcases hwf with ⟨⟨⟨hge, hlt⟩, hmsz⟩, hsome⟩
      obtain ⟨bs, aux, hw, hext0, haux, hsz1, hr⟩ := putSpineCore_spec NodeV6.OP_LAM_MODED ss hge hlt
      have hsp := packHdr_split NodeV6.OP_LAM_MODED aux (by decide) haux
      have hbs : bs = [packHdr NodeV6.OP_LAM_MODED aux].toByteArray ++ bs.extract 1 bs.size := by
        rw [← hext0]; exact (byteArray_extract_split_at bs 1 hsz1).symm
      rw [hbs] at hw
      have hmW := arrayPut_writes (fun m : AllMode => putU8 m.toCode) (fun m => [m.toCode].toByteArray)
        (fun _ => True) ms (fun _ _ => trivial) (fun m _ => putU8_writes m.toCode)
      have hmR := arrayGet_reads (getU8 >>= fun code =>
        match AllMode.ofCode? code with
        | none => throw s!"NodeV6 LAM_MODED: invalid AllMode code {code}"
        | some m => pure m) (fun m => [m.toCode].toByteArray) (fun _ => True) ms
        (fun _ _ => trivial) (fun m _ => by
          rw [show [m.toCode].toByteArray = [m.toCode].toByteArray ++ ByteArray.empty from (ByteArray.append_empty).symm]
          refine (getU8_reads m.toCode).bind ?_
          simp only [AllMode.ofCode?_toCode]
          exact Reads.pure m)
      have hcnt : ms.size.toUInt64.toNat * 1 ≤ (listBytes (fun m : AllMode => [m.toCode].toByteArray) ms.toList).size := by
        rw [show ms.size.toUInt64.toNat = ms.size from Nat.mod_eq_of_lt (by change ms.size < 18446744073709551616; change ss.size < 18446744073709551616 at hlt; omega), Nat.mul_one, ← Array.length_toList]
        simpa using listBytes_size_ge (fun m : AllMode => [m.toCode].toByteArray) 1 (fun _ => by simp) ms.toList
      have hmR' : Reads (do
          Ixon.checkCount ms.size.toUInt64 1
          let __s ← forIn [:ms.size] (Array.mkEmpty ms.size) fun _ __s => do
            let code ← getU8
            match AllMode.ofCode? code with
            | some m => pure (ForInStep.yield (__s.push m))
            | _ => do
              throw s!"NodeV6 LAM_MODED: invalid AllMode code {code}"
              pure (ForInStep.yield __s)
          if (!__s.any fun m => !m.isDefault) = true then do
            throw "NodeV6 LAM_MODED: all default modes must use LAM (0x9)"
            pure (NodeV6.lamModed ss __s)
          else pure (NodeV6.lamModed ss __s))
          (listBytes (fun m : AllMode => [m.toCode].toByteArray) ms.toList) (NodeV6.lamModed ss ms) := by
        have hfn : (fun (_ : Nat) (s : Array AllMode) => (getU8 >>= fun code =>
            match AllMode.ofCode? code with
            | none => throw s!"NodeV6 LAM_MODED: invalid AllMode code {code}"
            | some m => pure m) >>= fun v => pure (ForInStep.yield (s.push v))) =
          (fun (_ : Nat) (__s : Array AllMode) => getU8 >>= fun code =>
            match AllMode.ofCode? code with
            | some m => pure (ForInStep.yield (__s.push m))
            | _ => do
              throw s!"NodeV6 LAM_MODED: invalid AllMode code {code}"
              pure (ForInStep.yield __s)) := by
          funext _ __s; rw [bind_assoc]; congr 1; funext code
          cases AllMode.ofCode? code with
          | none => funext st; rfl
          | some m => simp only [pure_bind]
        have hmR0 := forIn_range_push_reads (getU8 >>= fun code =>
          match AllMode.ofCode? code with
          | none => throw s!"NodeV6 LAM_MODED: invalid AllMode code {code}"
          | some m => pure m) (fun m : AllMode => [m.toCode].toByteArray) (fun _ => True)
          (fun m _ => by
            rw [show [m.toCode].toByteArray = [m.toCode].toByteArray ++ ByteArray.empty from (ByteArray.append_empty).symm]
            refine (getU8_reads m.toCode).bind ?_
            simp only [AllMode.ofCode?_toCode]; exact Reads.pure m)
          ms.toList #[] (fun _ _ => trivial)
        rw [hfn] at hmR0
        have hsz_rng : [:ms.size].size = ms.size := by simp [Std.Legacy.Range.size]
        refine Reads.checkCount ms.size.toUInt64 1 hcnt ?_
        rw [Std.Legacy.Range.forIn_eq_forIn_range', hsz_rng]
        rw [show Array.mkEmpty ms.size = #[] from rfl]
        rw [show ms.size = ms.toList.length from (Array.length_toList).symm]
        have hmR1 : Reads (forIn (m := GetM) (List.range' 0 ms.toList.length) #[]
            (fun _ __s => getU8 >>= fun code =>
              match AllMode.ofCode? code with
              | some m => pure (ForInStep.yield (__s.push m))
              | _ => do
                throw s!"NodeV6 LAM_MODED: invalid AllMode code {code}"
                pure (ForInStep.yield __s)))
            (listBytes (fun m : AllMode => [m.toCode].toByteArray) ms.toList) ms := by
          simpa only [Array.toArray_toList, Array.empty_append] using hmR0
        rw [show ([:ms.toList.length].start : Nat) = 0 from rfl,
          show ([:ms.toList.length].step : Nat) = 1 from rfl]
        rw [show listBytes (fun m : AllMode => [m.toCode].toByteArray) ms.toList =
          listBytes (fun m : AllMode => [m.toCode].toByteArray) ms.toList ++ ByteArray.empty
          from (ByteArray.append_empty).symm]
        refine hmR1.bind ?_
        simp only [hsome, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact Reads.pure _
      have hkeq : ss.size - 1 = ms.size := by omega
      exact ⟨[packHdr NodeV6.OP_LAM_MODED aux].toByteArray ++
          (bs.extract 1 bs.size ++ listBytes (fun m : AllMode => [m.toCode].toByteArray) ms.toList),
        by rw [← ByteArray.append_assoc]; exact hw.bind hmW, by
        unfold getNodeV6
        refine (getU8_reads _).bind ?_
        rw [hsp.1, hsp.2]
        simp only [NodeV6.OP_LAM_MODED]
        refine hr.bind ?_
        simp only [hkeq]
        exact hmR',
        by simp [ByteArray.size_append]; omega⟩
    | allModed ss ms =>
      cases hp
      simp only [nodeWF, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwf
      rcases hwf with ⟨⟨⟨hge, hlt⟩, hmsz⟩, hsome⟩
      obtain ⟨bs, aux, hw, hext0, haux, hsz1, hr⟩ := putSpineCore_spec NodeV6.OP_ALL_MODED ss hge hlt
      have hsp := packHdr_split NodeV6.OP_ALL_MODED aux (by decide) haux
      have hbs : bs = [packHdr NodeV6.OP_ALL_MODED aux].toByteArray ++ bs.extract 1 bs.size := by
        rw [← hext0]; exact (byteArray_extract_split_at bs 1 hsz1).symm
      rw [hbs] at hw
      have hmW := arrayPut_writes (fun m : AllMode => putU8 m.toCode) (fun m => [m.toCode].toByteArray)
        (fun _ => True) ms (fun _ _ => trivial) (fun m _ => putU8_writes m.toCode)
      have hmR := arrayGet_reads (getU8 >>= fun code =>
        match AllMode.ofCode? code with
        | none => throw s!"NodeV6 ALL_MODED: invalid AllMode code {code}"
        | some m => pure m) (fun m => [m.toCode].toByteArray) (fun _ => True) ms
        (fun _ _ => trivial) (fun m _ => by
          rw [show [m.toCode].toByteArray = [m.toCode].toByteArray ++ ByteArray.empty from (ByteArray.append_empty).symm]
          refine (getU8_reads m.toCode).bind ?_
          simp only [AllMode.ofCode?_toCode]
          exact Reads.pure m)
      have hcnt : ms.size.toUInt64.toNat * 1 ≤ (listBytes (fun m : AllMode => [m.toCode].toByteArray) ms.toList).size := by
        rw [show ms.size.toUInt64.toNat = ms.size from Nat.mod_eq_of_lt (by change ms.size < 18446744073709551616; change ss.size < 18446744073709551616 at hlt; omega), Nat.mul_one, ← Array.length_toList]
        simpa using listBytes_size_ge (fun m : AllMode => [m.toCode].toByteArray) 1 (fun _ => by simp) ms.toList
      have hmR' : Reads (do
          Ixon.checkCount ms.size.toUInt64 1
          let __s ← forIn [:ms.size] (Array.mkEmpty ms.size) fun _ __s => do
            let code ← getU8
            match AllMode.ofCode? code with
            | some m => pure (ForInStep.yield (__s.push m))
            | _ => do
              throw s!"NodeV6 ALL_MODED: invalid AllMode code {code}"
              pure (ForInStep.yield __s)
          if (!__s.any fun m => !m.isDefault) = true then do
            throw "NodeV6 ALL_MODED: all default modes must use ALL (0xA)"
            pure (NodeV6.allModed ss __s)
          else pure (NodeV6.allModed ss __s))
          (listBytes (fun m : AllMode => [m.toCode].toByteArray) ms.toList) (NodeV6.allModed ss ms) := by
        have hfn : (fun (_ : Nat) (s : Array AllMode) => (getU8 >>= fun code =>
            match AllMode.ofCode? code with
            | none => throw s!"NodeV6 ALL_MODED: invalid AllMode code {code}"
            | some m => pure m) >>= fun v => pure (ForInStep.yield (s.push v))) =
          (fun (_ : Nat) (__s : Array AllMode) => getU8 >>= fun code =>
            match AllMode.ofCode? code with
            | some m => pure (ForInStep.yield (__s.push m))
            | _ => do
              throw s!"NodeV6 ALL_MODED: invalid AllMode code {code}"
              pure (ForInStep.yield __s)) := by
          funext _ __s; rw [bind_assoc]; congr 1; funext code
          cases AllMode.ofCode? code with
          | none => funext st; rfl
          | some m => simp only [pure_bind]
        have hmR0 := forIn_range_push_reads (getU8 >>= fun code =>
          match AllMode.ofCode? code with
          | none => throw s!"NodeV6 ALL_MODED: invalid AllMode code {code}"
          | some m => pure m) (fun m : AllMode => [m.toCode].toByteArray) (fun _ => True)
          (fun m _ => by
            rw [show [m.toCode].toByteArray = [m.toCode].toByteArray ++ ByteArray.empty from (ByteArray.append_empty).symm]
            refine (getU8_reads m.toCode).bind ?_
            simp only [AllMode.ofCode?_toCode]; exact Reads.pure m)
          ms.toList #[] (fun _ _ => trivial)
        rw [hfn] at hmR0
        have hsz_rng : [:ms.size].size = ms.size := by simp [Std.Legacy.Range.size]
        refine Reads.checkCount ms.size.toUInt64 1 hcnt ?_
        rw [Std.Legacy.Range.forIn_eq_forIn_range', hsz_rng]
        rw [show Array.mkEmpty ms.size = #[] from rfl]
        rw [show ms.size = ms.toList.length from (Array.length_toList).symm]
        have hmR1 : Reads (forIn (m := GetM) (List.range' 0 ms.toList.length) #[]
            (fun _ __s => getU8 >>= fun code =>
              match AllMode.ofCode? code with
              | some m => pure (ForInStep.yield (__s.push m))
              | _ => do
                throw s!"NodeV6 ALL_MODED: invalid AllMode code {code}"
                pure (ForInStep.yield __s)))
            (listBytes (fun m : AllMode => [m.toCode].toByteArray) ms.toList) ms := by
          simpa only [Array.toArray_toList, Array.empty_append] using hmR0
        rw [show ([:ms.toList.length].start : Nat) = 0 from rfl,
          show ([:ms.toList.length].step : Nat) = 1 from rfl]
        rw [show listBytes (fun m : AllMode => [m.toCode].toByteArray) ms.toList =
          listBytes (fun m : AllMode => [m.toCode].toByteArray) ms.toList ++ ByteArray.empty
          from (ByteArray.append_empty).symm]
        refine hmR1.bind ?_
        simp only [hsome, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact Reads.pure _
      have hkeq : ss.size - 1 = ms.size := by omega
      exact ⟨[packHdr NodeV6.OP_ALL_MODED aux].toByteArray ++
          (bs.extract 1 bs.size ++ listBytes (fun m : AllMode => [m.toCode].toByteArray) ms.toList),
        by rw [← ByteArray.append_assoc]; exact hw.bind hmW, by
        unfold getNodeV6
        refine (getU8_reads _).bind ?_
        rw [hsp.1, hsp.2]
        simp only [NodeV6.OP_ALL_MODED]
        refine hr.bind ?_
        simp only [hkeq]
        exact hmR',
        by simp [ByteArray.size_append]; omega⟩
  · simp [hwf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hp

/-- Node-level forward round-trip: every accepted `putNodeV6` writes bytes that
`getNodeV6` reads back identically. -/
theorem putNodeV6_getNodeV6 {nd : NodeV6} {p : PutM Unit}
    (hp : putNodeV6 nd = .ok p) :
    deNodeV6 (runPut p) = .ok nd := by
  obtain ⟨bs, hw, hr, _⟩ := putNodeV6_getNodeV6_aux hp
  rw [hw.runPut]
  exact runGetExact_of_reads hr

/-! ### `VariantHdr` Round-Trip -/

private theorem putDefnFields_spec {k : Ix.DefKind} {s : Ix.DefinitionSafety}
    {a : DefAsserts} {lvls : UInt64} {p : PutM Unit}
    (hp : putDefnFields k s a lvls = .ok p) :
    ∃ bs, Writes p bs ∧ Reads getDefnFields bs (k, s, a, lvls) ∧ 2 ≤ bs.size := by
  unfold putDefnFields at hp
  by_cases hthm : (k == .thm && a != {}) = true
  · simp only [hthm, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hp
    cases hp
  · simp only [hthm, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hp
    subst hp
    let b : UInt8 := encodeSafety s ||| (encodeDefKind k <<< 2) ||| (a.toCode <<< 4)
    have hs_dec : decodeSafety? (b &&& 0x03) = some s := by
      have hfin : ∀ (s' : Ix.DefinitionSafety) (k' : Ix.DefKind) (c : Fin 16),
          decodeSafety? ((encodeSafety s' ||| (encodeDefKind k' <<< 2) ||| (c.val.toUInt8 <<< 4)) &&& 0x03) = some s' := by
        intro s' k' c; cases s' <;> cases k' <;> revert c <;> decide
      have heq := hfin s k ⟨a.toCode.toNat, DefAsserts.toCode_lt a⟩
      simpa [b, UInt8.ofNat_toNat] using heq
    have hk_dec : decodeDefKind? ((b >>> 2) &&& 0x03) = some k := by
      have hfin : ∀ (s' : Ix.DefinitionSafety) (k' : Ix.DefKind) (c : Fin 16),
          decodeDefKind? (((encodeSafety s' ||| (encodeDefKind k' <<< 2) ||| (c.val.toUInt8 <<< 4)) >>> 2) &&& 0x03) = some k' := by
        intro s' k' c; cases s' <;> cases k' <;> revert c <;> decide
      have heq := hfin s k ⟨a.toCode.toNat, DefAsserts.toCode_lt a⟩
      simpa [b, UInt8.ofNat_toNat] using heq
    have ha_shr : b >>> 4 = a.toCode := by
      have hfin : ∀ (s' : Ix.DefinitionSafety) (k' : Ix.DefKind) (c : Fin 16),
          ((encodeSafety s' ||| (encodeDefKind k' <<< 2) ||| (c.val.toUInt8 <<< 4)) >>> 4) = c.val.toUInt8 := by
        intro s' k' c; cases s' <;> cases k' <;> revert c <;> decide
      have heq := hfin s k ⟨a.toCode.toNat, DefAsserts.toCode_lt a⟩
      simpa [b, UInt8.ofNat_toNat] using heq
    have hbit3 := DefAsserts.toCode_ext a
    by_cases hext : (a.extCode != 0) = true
    · have h8 : ((a.toCode &&& 8) = 8) := by
        simpa [hext] using hbit3
      refine ⟨[b].toByteArray ++ ([a.extCode].toByteArray ++ tagNBytes 0 0 lvls),
        by simp only [hext, ↓reduceIte]; exact (putU8_writes b).bind ((putU8_writes a.extCode).bind (putTagN0_writes lvls)),
        by
          unfold getDefnFields
          refine (getU8_reads b).bind ?_
          simp only [hs_dec, hk_dec, ha_shr, h8]
          refine (getU8_reads a.extCode).bind ?_
          simp only [DefAsserts.ofCodes?_toCode, hthm, Bool.false_eq_true, ↓reduceIte]
          exact (getTagN0_reads lvls).bind_pure (f := fun t => (k, s, a, t.value)),
        by simp only [ByteArray.size_append, List.size_toByteArray, List.length_cons, List.length_nil]
           have := tagNBytes_size_pos 0 0 lvls; omega⟩
    · have he0 : a.extCode = 0 := by cases h : a.extCode == 0 <;> simp_all [bne]
      have hn8 : (a.toCode &&& 8 == 8) = false := by
        cases h : (a.toCode &&& 8 == 8)
        · rfl
        · simp [h, he0] at hbit3
      refine ⟨[b].toByteArray ++ tagNBytes 0 0 lvls,
        by simp only [hext, Bool.false_eq_true, ↓reduceIte]; exact (putU8_writes b).bind (putTagN0_writes lvls),
        by
          unfold getDefnFields
          refine (getU8_reads b).bind ?_
          simp only [hs_dec, hk_dec, ha_shr, hn8, pure_bind, Bool.false_eq_true, ↓reduceIte, ← he0,
            DefAsserts.ofCodes?_toCode, hthm]
          rw [show tagNBytes 0 a.extCode lvls = tagNBytes 0 0 lvls ++ ByteArray.empty by rw [he0, ByteArray.append_empty]]
          exact (getTagN0_reads lvls).bind (Reads.pure (k, s, a, lvls)),
        by simp only [ByteArray.size_append, List.size_toByteArray, List.length_cons, List.length_nil]
           have := tagNBytes_size_pos 0 0 lvls; omega⟩

private theorem putRecrFields_spec (u : Bool) (l p i m mn nr : UInt64) :
    ∃ bs, Writes (putRecrFields u l p i m mn nr) bs ∧
      Reads getRecrFields bs (u, l, p, i, m, mn, nr) ∧ 7 ≤ bs.size := by
  let fl : UInt8 := if u then 1 else 0
  have hle : ¬ (fl > 1) := by cases u <;> decide
  have heq : (fl == 1) = u := by cases u <;> decide
  have h1 := tagNBytes_size_pos 0 0 l
  have h2 := tagNBytes_size_pos 0 0 p
  have h3 := tagNBytes_size_pos 0 0 i
  have h4 := tagNBytes_size_pos 0 0 m
  have h5 := tagNBytes_size_pos 0 0 mn
  have h6 := tagNBytes_size_pos 0 0 nr
  exact ⟨[fl].toByteArray ++ (tagNBytes 0 0 l ++ (tagNBytes 0 0 p ++
      (tagNBytes 0 0 i ++ (tagNBytes 0 0 m ++ (tagNBytes 0 0 mn ++ tagNBytes 0 0 nr))))),
    (putU8_writes fl).bind ((putTagN0_writes l).bind ((putTagN0_writes p).bind
      ((putTagN0_writes i).bind ((putTagN0_writes m).bind ((putTagN0_writes mn).bind (putTagN0_writes nr)))))),
    by
      unfold getRecrFields
      refine (getU8_reads fl).bind ?_
      simp only [hle, ↓reduceIte, heq]
      refine (getTagN0_reads l).bind ?_
      refine (getTagN0_reads p).bind ?_
      refine (getTagN0_reads i).bind ?_
      refine (getTagN0_reads m).bind ?_
      refine (getTagN0_reads mn).bind ?_
      exact (getTagN0_reads nr).bind_pure (f := fun t => (u, l, p, i, m, mn, t.value)),
    by simp only [ByteArray.size_append, List.size_toByteArray, List.length_cons, List.length_nil]; omega⟩

private theorem putCtorHdr_spec {c : CtorHdr} {p : PutM Unit}
    (hp : putCtorHdr c = .ok p) :
    ∃ bs, Writes p bs ∧ Reads getCtorHdr bs c ∧ 5 ≤ bs.size := by
  cases c with
  | mk iu l ci pa fi fm =>
    unfold putCtorHdr at hp
    dsimp only at hp
    cases fm with
    | inherited =>
      simp only [FieldModes.isInherited, Bool.not_true, Bool.false_eq_true, Bool.false_and,
        ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hp
      subst hp
      let fl : UInt8 := if iu then 1 else 0
      have hfl_le : ¬ (fl > 3) := by dsimp only [fl]; cases iu <;> decide
      have hu : ((fl &&& 1) == 1) = iu := by dsimp only [fl]; cases iu <;> decide
      have hm : ((fl &&& 2) == 2) = false := by dsimp only [fl]; cases iu <;> decide
      have h1 := tagNBytes_size_pos 0 0 l
      have h2 := tagNBytes_size_pos 0 0 ci
      have h3 := tagNBytes_size_pos 0 0 pa
      have h4 := tagNBytes_size_pos 0 0 fi
      refine ⟨[fl].toByteArray ++ (tagNBytes 0 0 l ++ (tagNBytes 0 0 ci ++
          (tagNBytes 0 0 pa ++ tagNBytes 0 0 fi))),
        by
          have hw := (putU8_writes fl).bind ((putTagN0_writes l).bind
            ((putTagN0_writes ci).bind ((putTagN0_writes pa).bind ((putTagN0_writes fi).bind Writes.pure))))
          simpa only [fl, UInt8.or_zero, stateT_bind_eq, stateT_pure_eq, ByteArray.append_empty] using hw,
        by
          unfold getCtorHdr
          refine (getU8_reads fl).bind ?_
          simp only [hfl_le, ↓reduceIte, hu, hm]
          refine (getTagN0_reads l).bind ?_
          refine (getTagN0_reads ci).bind ?_
          refine (getTagN0_reads pa).bind ?_
          rw [show tagNBytes 0 0 fi = tagNBytes 0 0 fi ++ ByteArray.empty from (ByteArray.append_empty).symm]
          exact (getTagN0_reads fi).bind (Reads.pure _),
        by simp only [ByteArray.size_append, List.size_toByteArray, List.length_cons, List.length_nil]; omega⟩
    | listed vec hs =>
      have hsz : vec.toArray.size = fi.toNat := vec.size_toArray
      have hmsz : (vec.toArray.map FieldMode.toCode).size = fi.toNat := by simp [hsz]
      simp only [FieldModes.isInherited, Bool.not_false, Bool.true_and, FieldModes.toArray,
        hmsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hp
      subst hp
      let fl : UInt8 := (if iu then 1 else 0) ||| 2
      have hfl_le : ¬ (fl > 3) := by dsimp only [fl]; cases iu <;> decide
      have hu : ((fl &&& 1) == 1) = iu := by dsimp only [fl]; cases iu <;> decide
      have hm : ((fl &&& 2) == 2) = true := by dsimp only [fl]; cases iu <;> decide
      have h1 := tagNBytes_size_pos 0 0 l
      have h2 := tagNBytes_size_pos 0 0 ci
      have h3 := tagNBytes_size_pos 0 0 pa
      have h4 := tagNBytes_size_pos 0 0 fi
      have hmW := arrayPut_writes putU8 (fun b : UInt8 => [b].toByteArray) (fun _ => True)
        (vec.toArray.map FieldMode.toCode) (fun _ _ => trivial) (fun b _ => putU8_writes b)
      have hmR := forIn_range_push_reads (getU8 >>= fun mb =>
        match FieldMode.ofCode? mb with
        | none => throw s!"ConstantV6 CtorHdr: invalid FieldMode byte {mb}"
        | some fm => pure fm) (fun fm : FieldMode => [fm.toCode].toByteArray) (fun _ => True)
        (fun fm _ => by
          rw [show ([fm.toCode].toByteArray) = ([fm.toCode].toByteArray) ++ ByteArray.empty from (ByteArray.append_empty).symm]
          exact (getU8_reads fm.toCode).bind (by simp only [FieldMode.ofCode?_toCode]; exact Reads.pure fm))
        vec.toArray.toList #[] (fun _ _ => trivial)
      have hlb : listBytes (fun b : UInt8 => [b].toByteArray) (vec.toArray.map FieldMode.toCode).toList =
          listBytes (fun fm : FieldMode => [fm.toCode].toByteArray) vec.toArray.toList := by
        simp only [Array.toList_map]
        induction vec.toArray.toList with
        | nil => rfl
        | cons x xs ih => simp [listBytes, ih]
      rw [hlb] at hmW
      have hcnt : fi.toNat * 1 ≤
          (listBytes (fun fm : FieldMode => [fm.toCode].toByteArray) vec.toArray.toList).size := by
        calc fi.toNat * 1 = vec.toArray.toList.length := by rw [Nat.mul_one, Array.length_toList, hsz]
          _ ≤ _ := by simpa using listBytes_size_ge (fun fm : FieldMode => [fm.toCode].toByteArray) 1 (fun _ => by simp) vec.toArray.toList
      have hlist : FieldModes.listed? (n := fi.toNat) vec.toArray = some (.listed vec hs) := by
        unfold FieldModes.listed?; rw [dite_eq_left hsz, dite_eq_left hs]
      refine ⟨[fl].toByteArray ++ (tagNBytes 0 0 l ++ (tagNBytes 0 0 ci ++
          (tagNBytes 0 0 pa ++ (tagNBytes 0 0 fi ++
            listBytes (fun fm : FieldMode => [fm.toCode].toByteArray) vec.toArray.toList)))),
        by
          have hw := (putU8_writes fl).bind ((putTagN0_writes l).bind ((putTagN0_writes ci).bind
            ((putTagN0_writes pa).bind ((putTagN0_writes fi).bind (hmW.bind Writes.pure)))))
          rw [show (do for x in vec.toArray.map FieldMode.toCode do putU8 x) =
            forIn (m := PutM) (vec.toArray.map FieldMode.toCode) PUnit.unit (fun x __s => do
              putU8 x; pure (ForInStep.yield PUnit.unit)) from rfl] at hw
          simpa only [fl, stateT_bind_eq, stateT_pure_eq, ByteArray.append_empty] using hw,
        by
          unfold getCtorHdr
          refine (getU8_reads fl).bind ?_
          simp only [hfl_le, ↓reduceIte, hu, hm]
          refine (getTagN0_reads l).bind ?_
          refine (getTagN0_reads ci).bind ?_
          refine (getTagN0_reads pa).bind ?_
          refine (getTagN0_reads fi).bind ?_
          rw [show listBytes (fun fm : FieldMode => [fm.toCode].toByteArray) vec.toArray.toList =
            listBytes (fun fm : FieldMode => [fm.toCode].toByteArray) vec.toArray.toList ++ ByteArray.empty
            from (ByteArray.append_empty).symm]
          have hmR0 : Reads (forIn (m := GetM) (List.range' 0 fi.toNat) (Array.mkEmpty fi.toNat)
              (fun _ __s => getU8 >>= fun mb =>
                match FieldMode.ofCode? mb with
                | some fm => pure (ForInStep.yield (__s.push fm))
                | _ => do
                  throw s!"ConstantV6 CtorHdr: invalid FieldMode byte {mb}"
                  pure (ForInStep.yield __s)))
              (listBytes (fun fm : FieldMode => [fm.toCode].toByteArray) vec.toArray.toList) vec.toArray := by
            rw [show Array.mkEmpty fi.toNat = #[] from rfl]
            rw [show List.range' 0 fi.toNat = List.range' 0 vec.toArray.toList.length by rw [Array.length_toList, hsz]]
            have hfn : (fun (_ : Nat) (s : Array FieldMode) => (getU8 >>= fun mb =>
                match FieldMode.ofCode? mb with
                | none => throw s!"ConstantV6 CtorHdr: invalid FieldMode byte {mb}"
                | some fm => pure fm) >>= fun v => pure (ForInStep.yield (s.push v))) =
              (fun (_ : Nat) (__s : Array FieldMode) => getU8 >>= fun mb =>
                match FieldMode.ofCode? mb with
                | some fm => pure (ForInStep.yield (__s.push fm))
                | _ => do
                  throw s!"ConstantV6 CtorHdr: invalid FieldMode byte {mb}"
                  pure (ForInStep.yield __s)) := by
              funext _ __s
              rw [bind_assoc]
              congr 1; funext mb
              cases FieldMode.ofCode? mb with
              | none => funext st; rfl
              | some fm => simp only [pure_bind]
            rw [hfn] at hmR
            simpa only [Array.toArray_toList, Array.empty_append] using hmR
          have hsz_rng : [:fi.toNat].size = fi.toNat := by simp [Std.Legacy.Range.size]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, ByteArray.append_empty]
          refine Reads.checkCount fi 1 hcnt ?_
          rw [Std.Legacy.Range.forIn_eq_forIn_range', hsz_rng]
          rw [show listBytes (fun fm : FieldMode => [fm.toCode].toByteArray) vec.toArray.toList =
            listBytes (fun fm : FieldMode => [fm.toCode].toByteArray) vec.toArray.toList ++ ByteArray.empty
            from (ByteArray.append_empty).symm]
          refine hmR0.bind ?_
          rw [hlist]; exact Reads.pure _,
        by simp only [ByteArray.size_append, List.size_toByteArray, List.length_cons, List.length_nil]; omega⟩



private theorem putMemberHdr_spec {m : MemberHdr} {p : PutM Unit}
    (hp : putMemberHdr m = .ok p)
    (hct : match m with | .indc _ _ _ _ ctors => ctors.size < UInt64.size | _ => True) :
    ∃ bs, Writes p bs ∧ Reads getMemberHdr bs m ∧ 3 ≤ bs.size := by
  cases m with
  | defn k s a l =>
    unfold putMemberHdr at hp
    cases hd : putDefnFields k s a l with
    | error _ => simp [hd, bind, Except.bind] at hp
    | ok bp =>
      simp only [hd, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hp
      subst hp
      obtain ⟨bs, hw, hr, hsz⟩ := putDefnFields_spec hd
      exact ⟨[MemberHdr.TAG_DEFN].toByteArray ++ bs,
        (putU8_writes _).bind hw,
        by
          have hmap := hr.map (f := fun t => MemberHdr.defn t.1 t.2.1 t.2.2.1 t.2.2.2)
          simpa only [getMemberHdr, ↓reduceIte, ByteArray.append_empty] using
            (getU8_reads MemberHdr.TAG_DEFN).bind (by exact hmap),
        by simp only [ByteArray.size_append, List.size_toByteArray, List.length_cons, List.length_nil]; omega⟩
  | recr u l pa i mv mn nr =>
    cases hp
    obtain ⟨bs, hw, hr, hsz⟩ := putRecrFields_spec u l pa i mv mn nr
    have hne0 : MemberHdr.TAG_RECR ≠ MemberHdr.TAG_DEFN := by decide
    have hne1 : MemberHdr.TAG_RECR ≠ MemberHdr.TAG_IND := by decide
    exact ⟨[MemberHdr.TAG_RECR].toByteArray ++ bs,
      (putU8_writes _).bind hw,
      by
        have hmap := hr.map (f := fun t => MemberHdr.recr t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2)
        simpa only [getMemberHdr, hne0, hne1, ↓reduceIte, ByteArray.append_empty] using
          (getU8_reads MemberHdr.TAG_RECR).bind (by exact hmap),
      by simp only [ByteArray.size_append, List.size_toByteArray, List.length_cons, List.length_nil]; omega⟩
  | indc u l pa i ctors =>
    unfold putMemberHdr at hp
    simp only [← Array.forIn_toList, bind, Except.bind, pure, Except.pure] at hp
    have hmap : ∀ (xs : List CtorHdr) (acc : Array (PutM Unit)) (out : Array (PutM Unit)),
        forIn (m := Except String) xs acc (fun c __s =>
          match putCtorHdr c with
          | Except.error err => Except.error err
          | Except.ok v => Except.ok (ForInStep.yield (__s.push v))) = .ok out →
        ∃ ps : List (PutM Unit), out = acc ++ ps.toArray ∧
          RelList (fun c cp => putCtorHdr c = .ok cp) xs ps := by
      intro xs acc out hf
      induction xs generalizing acc with
      | nil =>
        simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hf
        exact ⟨[], by simpa using hf.symm, .nil⟩
      | cons c cs ih =>
        rw [List.forIn_cons] at hf
        cases hc : putCtorHdr c with
        | error _ => simp [hc, bind, Except.bind] at hf
        | ok cp =>
          simp only [hc, bind, Except.bind] at hf
          obtain ⟨ps, hout, hrel⟩ := ih (acc.push cp) hf
          exact ⟨cp :: ps, by rw [hout, push_append_toArray], .cons hc hrel⟩
    split at hp
    · simp at hp
    · rename_i cputs hf
      simp only [Except.ok.injEq] at hp
      subst hp
      have hex : ∃ ps : List (PutM Unit), cputs = Array.mkEmpty ctors.size ++ ps.toArray ∧
          RelList (fun c cp => putCtorHdr c = .ok cp) ctors.toList ps := by
        clear hct
        revert hf
        generalize ctors.toList = xs
        generalize Array.mkEmpty ctors.size = acc
        intro hf'
        induction xs generalizing acc with
        | nil =>
          simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hf'
          exact ⟨[], by simpa using hf'.symm, .nil⟩
        | cons c cs ih =>
          rw [List.forIn_cons] at hf'
          cases hc : putCtorHdr c with
          | error _ => simp [hc, bind, Except.bind] at hf'
          | ok cp =>
            simp only [hc, bind, Except.bind] at hf'
            obtain ⟨ps, hout, hrel⟩ := ih (acc.push cp) hf'
            exact ⟨cp :: ps, by rw [hout, push_append_toArray], .cons hc hrel⟩
      obtain ⟨ps, hcputs, hrel⟩ := hex
      have hcputs' : cputs.toList = ps := by rw [hcputs]; simp
      have hpw : ∀ (xs : List CtorHdr) (qs : List (PutM Unit)),
          RelList (fun c cp => putCtorHdr c = .ok cp) xs qs →
          ∃ bs, Writes (qs.foldlM (fun _ cp => cp) ()) bs ∧
            Reads (forIn (m := GetM) (List.range' 0 xs.length) (Array.mkEmpty xs.length)
              fun _ s => getCtorHdr >>= fun c => pure (ForInStep.yield (s.push c))) bs xs.toArray ∧
            xs.length * 5 ≤ bs.size := by
        intro xs qs hr
        have hgo : ∀ (xs : List CtorHdr) (qs : List (PutM Unit)),
            RelList (fun c cp => putCtorHdr c = .ok cp) xs qs →
            ∃ bs, Writes (qs.foldlM (fun _ cp => cp) ()) bs ∧
              (∀ acc, Reads (forIn (m := GetM) (List.range' 0 xs.length) acc
                fun _ s => getCtorHdr >>= fun c => pure (ForInStep.yield (s.push c))) bs (acc ++ xs.toArray)) ∧
              xs.length * 5 ≤ bs.size := by
          intro xs qs hr
          induction hr with
          | nil => exact ⟨ByteArray.empty, Writes.pure, fun acc => by simpa using Reads.pure acc, by simp⟩
          | @cons c cp cs qs hc _ ih =>
            obtain ⟨b1, hw1, hr1, hs1⟩ := putCtorHdr_spec hc
            obtain ⟨b2, hw2, hr2, hs2⟩ := ih
            refine ⟨b1 ++ b2, by simpa [List.foldlM_cons] using hw1.bind hw2, fun acc => ?_, ?_⟩
            · have htail := hr2 (acc.push c)
              rw [show acc.push c ++ cs.toArray = acc ++ (c :: cs).toArray by
                rw [push_append_toArray]] at htail
              rw [List.length_cons, List.range'_succ, List.forIn_cons]
              simp only [bind_assoc, pure_bind]
              refine hr1.bind ?_
              rw [forIn_range'_shift getCtorHdr cs.length 1]
              exact htail
            · simp only [List.length_cons, ByteArray.size_append, Nat.add_mul, Nat.one_mul]; omega
        obtain ⟨bs, hw, hr, hsz⟩ := hgo xs qs hr
        exact ⟨bs, hw, by simpa using hr (Array.mkEmpty xs.length), hsz⟩
      obtain ⟨cbs, hcw, hcr, hcsz⟩ := hpw ctors.toList ps hrel
      have hcW : Writes (do for cp in cputs do cp) cbs := by
        rw [← Array.forIn_toList, hcputs']
        have hf_eq : ∀ (qs : List (PutM Unit)),
            (forIn (m := PutM) qs PUnit.unit (fun cp __s => do cp; pure (ForInStep.yield PUnit.unit))) =
            qs.foldlM (fun _ cp => cp) () := by
          intro qs; induction qs with
          | nil => rfl
          | cons q qs ih =>
            rw [List.forIn_cons, List.foldlM_cons]
            simp only [bind_assoc, pure_bind, ih]
        rw [hf_eq]; exact hcw
      have hne0 : (MemberHdr.TAG_IND == MemberHdr.TAG_DEFN) = false := by decide
      let fl : UInt8 := if u then 1 else 0
      have hfl_le : ¬ (fl > 1) := by cases u <;> decide
      have hfl_eq : (fl == 1) = u := by cases u <;> decide
      have hcnt : ctors.size.toUInt64.toNat * 5 ≤ cbs.size := by
        rw [show ctors.size.toUInt64.toNat = ctors.size from Nat.mod_eq_of_lt hct, ← Array.length_toList]; exact hcsz
      have hcr' : Reads (do
          Ixon.checkCount ctors.size.toUInt64 5
          let mut out := Array.mkEmpty ctors.size
          for _ in [0:ctors.size] do out := out.push (← getCtorHdr)
          pure out) cbs ctors := by
        apply Reads.checkCount ctors.size.toUInt64 5 hcnt
        simpa [Std.Legacy.Range.forIn_eq_forIn_range', Array.length_toList, Array.toArray_toList] using hcr
      have h1 := tagNBytes_size_pos 0 0 l
      have h2 := tagNBytes_size_pos 0 0 pa
      have h3 := tagNBytes_size_pos 0 0 i
      have h4 := tagNBytes_size_pos 0 0 ctors.size.toUInt64
      refine ⟨[MemberHdr.TAG_IND].toByteArray ++ ([fl].toByteArray ++
          (tagNBytes 0 0 l ++ (tagNBytes 0 0 pa ++ (tagNBytes 0 0 i ++
            (tagNBytes 0 0 ctors.size.toUInt64 ++ cbs))))),
        by simpa only [stateT_bind_eq, stateT_pure_eq, Array.forIn_toList] using
          (putU8_writes _).bind ((putU8_writes fl).bind ((putTagN0_writes l).bind
            ((putTagN0_writes pa).bind ((putTagN0_writes i).bind
              ((putTagN0_writes ctors.size.toUInt64).bind hcW))))),
        by
          unfold getMemberHdr
          simp only
          refine (getU8_reads _).bind ?_
          refine (getU8_reads fl).bind ?_
          simp only [hfl_le, hfl_eq, ↓reduceIte]
          refine (getTagN0_reads l).bind ?_
          refine (getTagN0_reads pa).bind ?_
          refine (getTagN0_reads i).bind ?_
          refine (getTagN0_reads ctors.size.toUInt64).bind ?_
          rw [show ctors.size.toUInt64.toNat = ctors.size from Nat.mod_eq_of_lt hct]
          have h := hcr'.bind_pure (f := fun cs => MemberHdr.indc u l pa i cs)
          simp only [bind_assoc, pure_bind] at h ⊢
          exact h,
        by simp only [ByteArray.size_append, List.size_toByteArray, List.length_cons, List.length_nil]; omega⟩

private def hdrMutsOk : VariantHdr → Prop
  | .muts members => ∀ m ∈ members.toList, match m with
    | .indc _ _ _ _ ctors => ctors.size < UInt64.size | _ => True
  | _ => True

private theorem putVariantHdr_spec {hdr : VariantHdr} {p : PutM Unit}
    (hp : putVariantHdr hdr = .ok p) (hct : hdrMutsOk hdr) :
    ∃ bs, Writes p bs ∧ Reads getVariantHdr bs hdr := by
  cases hdr with
  | defn k s a l =>
    unfold putVariantHdr at hp
    cases hd : putDefnFields k s a l with
    | error _ => simp [hd, bind, Except.bind] at hp
    | ok bp =>
      simp only [hd, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hp; subst hp
      obtain ⟨bs, hw, hr, _⟩ := putDefnFields_spec hd
      exact ⟨_, (putTagN4_writes 0xD 0).bind hw,
        by
          have hmap := hr.map (f := fun t => VariantHdr.defn t.1 t.2.1 t.2.2.1 t.2.2.2)
          simpa only [getVariantHdr, ↓reduceIte, ByteArray.append_empty] using
            (getTagN4_reads 0xD 0 (by decide)).bind (by exact hmap)⟩
  | recr u l pa i mv mn nr =>
    cases hp
    obtain ⟨bs, hw, hr, _⟩ := putRecrFields_spec u l pa i mv mn nr
    exact ⟨_, (putTagN4_writes 0xD 1).bind hw,
      by
        have hmap := hr.map (f := fun t => VariantHdr.recr t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2)
        simpa only [getVariantHdr, ↓reduceIte, ByteArray.append_empty] using
          (getTagN4_reads 0xD 1 (by decide)).bind (by exact hmap)⟩
  | axio u l =>
    cases hp
    let fl : UInt8 := if u then 1 else 0
    have hle : ¬ (fl > 1) := by cases u <;> decide
    have heq : (fl == 1) = u := by cases u <;> decide
    exact ⟨_, (putTagN4_writes 0xD 2).bind ((putU8_writes fl).bind (putTagN0_writes l)),
      by
        unfold getVariantHdr
        refine (getTagN4_reads 0xD 2 (by decide)).bind ?_
        dsimp only
        refine (getU8_reads fl).bind ?_
        simp only [hle, ↓reduceIte, heq]
        exact (getTagN0_reads l).map⟩
  | quot qk l =>
    cases hp
    have hqd : decodeQuotKind? (encodeQuotKind qk) = some qk := by cases qk <;> rfl
    exact ⟨_, (putTagN4_writes 0xD 3).bind ((putU8_writes (encodeQuotKind qk)).bind (putTagN0_writes l)),
      by
        unfold getVariantHdr
        refine (getTagN4_reads 0xD 3 (by decide)).bind ?_
        dsimp only
        refine (getU8_reads (encodeQuotKind qk)).bind ?_
        simp only [hqd]
        exact (getTagN0_reads l).map⟩
  | cPrj mi ci blk =>
    unfold putVariantHdr at hp
    cases hb : putAddr64 blk with
    | error _ => simp [hb, bind, Except.bind] at hp
    | ok bp =>
      simp only [hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hp; subst hp
      obtain ⟨hsz, rfl⟩ := putAddr64_ok hb
      exact ⟨_, (putTagN4_writes 0xD 4).bind ((putTagN0_writes mi).bind ((putTagN0_writes ci).bind (putBytes_writes blk.hash))),
        by
          unfold getVariantHdr
          refine (getTagN4_reads 0xD 4 (by decide)).bind ?_; dsimp only
          refine (getTagN0_reads mi).bind ?_; dsimp only
          refine (getTagN0_reads ci).bind ?_; dsimp only
          exact (getAddr64_reads blk hsz).map⟩
  | rPrj mi blk =>
    unfold putVariantHdr at hp
    cases hb : putAddr64 blk with
    | error _ => simp [hb, bind, Except.bind] at hp
    | ok bp =>
      simp only [hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hp; subst hp
      obtain ⟨hsz, rfl⟩ := putAddr64_ok hb
      exact ⟨_, (putTagN4_writes 0xD 5).bind ((putTagN0_writes mi).bind (putBytes_writes blk.hash)),
        by
          unfold getVariantHdr
          refine (getTagN4_reads 0xD 5 (by decide)).bind ?_; dsimp only
          refine (getTagN0_reads mi).bind ?_; dsimp only
          exact (getAddr64_reads blk hsz).map⟩
  | iPrj mi blk =>
    unfold putVariantHdr at hp
    cases hb : putAddr64 blk with
    | error _ => simp [hb, bind, Except.bind] at hp
    | ok bp =>
      simp only [hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hp; subst hp
      obtain ⟨hsz, rfl⟩ := putAddr64_ok hb
      exact ⟨_, (putTagN4_writes 0xD 6).bind ((putTagN0_writes mi).bind (putBytes_writes blk.hash)),
        by
          unfold getVariantHdr
          refine (getTagN4_reads 0xD 6 (by decide)).bind ?_; dsimp only
          refine (getTagN0_reads mi).bind ?_; dsimp only
          exact (getAddr64_reads blk hsz).map⟩
  | dPrj mi blk =>
    unfold putVariantHdr at hp
    cases hb : putAddr64 blk with
    | error _ => simp [hb, bind, Except.bind] at hp
    | ok bp =>
      simp only [hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hp; subst hp
      obtain ⟨hsz, rfl⟩ := putAddr64_ok hb
      exact ⟨_, (putTagN4_writes 0xD 7).bind ((putTagN0_writes mi).bind (putBytes_writes blk.hash)),
        by
          unfold getVariantHdr
          refine (getTagN4_reads 0xD 7 (by decide)).bind ?_; dsimp only
          refine (getTagN0_reads mi).bind ?_; dsimp only
          exact (getAddr64_reads blk hsz).map⟩
  | muts members =>
    unfold putVariantHdr at hp
    by_cases hemp : members.isEmpty = true
    · simp only [hemp, ↓reduceIte] at hp; cases hp
    by_cases hovf : members.size ≥ UInt64.size
    · simp only [hemp, hovf, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
    simp only [hemp, hovf, Bool.false_eq_true, ↓reduceIte, ← Array.forIn_toList, bind, Except.bind, pure, Except.pure] at hp
    have hms_lt : members.size < UInt64.size := Nat.lt_of_not_ge hovf
    have hms_pos : 0 < members.size := by
      cases h : members.size with
      | zero => exact absurd (Array.isEmpty_iff_size_eq_zero.mpr h) hemp
      | succ _ => omega
    split at hp
    · simp at hp
    · rename_i mputs hf
      simp only [Except.ok.injEq] at hp; subst hp
      have hex : ∃ ps : List (PutM Unit), mputs = Array.mkEmpty members.size ++ ps.toArray ∧
          RelList (fun m mp => putMemberHdr m = .ok mp) members.toList ps := by
        revert hf
        generalize members.toList = xs
        generalize Array.mkEmpty members.size = acc
        intro hf'
        induction xs generalizing acc with
        | nil =>
          simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hf'
          exact ⟨[], by simpa using hf'.symm, .nil⟩
        | cons m ms ih =>
          rw [List.forIn_cons] at hf'
          cases hm : putMemberHdr m with
          | error _ => simp [hm, bind, Except.bind] at hf'
          | ok mp =>
            simp only [hm, bind, Except.bind] at hf'
            obtain ⟨ps, hout, hrel⟩ := ih (acc.push mp) hf'
            exact ⟨mp :: ps, by rw [hout, push_append_toArray], .cons hm hrel⟩
      obtain ⟨ps, hmputs, hrel⟩ := hex
      have hmputs' : mputs.toList = ps := by rw [hmputs]; simp
      have hpw : ∀ (xs : List MemberHdr) (qs : List (PutM Unit)),
          RelList (fun m mp => putMemberHdr m = .ok mp) xs qs →
          (∀ m ∈ xs, match m with | .indc _ _ _ _ ctors => ctors.size < UInt64.size | _ => True) →
          ∃ bs, Writes (qs.foldlM (fun _ mp => mp) ()) bs ∧
            (∀ acc, Reads (forIn (m := GetM) (List.range' 0 xs.length) acc
              fun _ s => getMemberHdr >>= fun m => pure (ForInStep.yield (s.push m))) bs (acc ++ xs.toArray)) ∧
            xs.length * 3 ≤ bs.size := by
        intro xs qs hr hcx
        induction hr with
        | nil => exact ⟨ByteArray.empty, Writes.pure, fun acc => by simpa using Reads.pure acc, by simp⟩
        | @cons m mp ms qs hm _ ih =>
          obtain ⟨b1, hw1, hr1, hs1⟩ := putMemberHdr_spec hm (by
            have := hcx m List.mem_cons_self; cases m <;> exact this)
          obtain ⟨b2, hw2, hr2, hs2⟩ := ih (fun y hy => hcx y (List.mem_cons_of_mem _ hy))
          refine ⟨b1 ++ b2, by simpa [List.foldlM_cons] using hw1.bind hw2, fun acc => ?_, ?_⟩
          · have htail := hr2 (acc.push m)
            rw [show acc.push m ++ ms.toArray = acc ++ (m :: ms).toArray by
              rw [push_append_toArray]] at htail
            rw [List.length_cons, List.range'_succ, List.forIn_cons]
            simp only [bind_assoc, pure_bind]
            refine hr1.bind ?_
            rw [forIn_range'_shift getMemberHdr ms.length 1]
            exact htail
          · simp only [List.length_cons, ByteArray.size_append, Nat.add_mul, Nat.one_mul]; omega
      obtain ⟨mbs, hmw, hmr, hmsz⟩ := hpw members.toList ps hrel hct
      have hmW : Writes (do for mp in mputs do mp) mbs := by
        rw [← Array.forIn_toList, hmputs']
        have hf_eq : ∀ (qs : List (PutM Unit)),
            (forIn (m := PutM) qs PUnit.unit (fun mp __s => do mp; pure (ForInStep.yield PUnit.unit))) =
            qs.foldlM (fun _ mp => mp) () := by
          intro qs; induction qs with
          | nil => rfl
          | cons q qs ih =>
            rw [List.forIn_cons, List.foldlM_cons]
            simp only [bind_assoc, pure_bind, ih]
        rw [hf_eq]; exact hmw
      have hcnt : members.size.toUInt64.toNat * 3 ≤ mbs.size := by
        rw [show members.size.toUInt64.toNat = members.size from Nat.mod_eq_of_lt hms_lt, ← Array.length_toList]; exact hmsz
      have hne0 : (members.size.toUInt64 == 0) = false := by
        cases hb : (members.size.toUInt64 == 0) with | false => rfl | true =>
          have := congrArg UInt64.toNat (beq_iff_eq.mp hb)
          rw [show members.size.toUInt64.toNat = members.size from Nat.mod_eq_of_lt hms_lt,
            show (0 : UInt64).toNat = 0 by decide] at this; omega
      have hne0' : ¬ (members.size.toUInt64 = 0) := fun h => by
        have := congrArg UInt64.toNat h
        rw [show members.size.toUInt64.toNat = members.size from Nat.mod_eq_of_lt hms_lt,
          show (0 : UInt64).toNat = 0 by decide] at this; omega
      have hmR : Reads (do
          Ixon.checkCount members.size.toUInt64 3
          let mut out := Array.mkEmpty members.size
          for _ in [0:members.size] do out := out.push (← getMemberHdr)
          pure out) mbs members := by
        apply Reads.checkCount members.size.toUInt64 3 hcnt
        simpa [Std.Legacy.Range.forIn_eq_forIn_range', Array.length_toList, Array.toArray_toList] using hmr (Array.mkEmpty members.size)
      exact ⟨tagNBytes 4 0xC members.size.toUInt64 ++ mbs,
        by simpa only [stateT_bind_eq, stateT_pure_eq, Array.forIn_toList] using
          (putTagN4_writes 0xC members.size.toUInt64).bind hmW,
        by
          unfold getVariantHdr
          refine (getTagN4_reads 0xC members.size.toUInt64 (by decide)).bind ?_
          simp only [show ((0xC : UInt8) == 0xD) = false by decide, beq_self_eq_true,
            hne0, Bool.false_eq_true, ↓reduceIte,
            show members.size.toUInt64.toNat = members.size from Nat.mod_eq_of_lt hms_lt]
          have h := hmR.bind_pure (f := fun ms => VariantHdr.muts ms)
          simp only [bind_assoc, pure_bind] at h ⊢
          exact h⟩

/-! ### Complete `ConstantV6` Forward Round-Trip -/

private theorem forIn_addr64_ok (xs : List Addr64) (acc out : Array (PutM Unit))
    (h : forIn (m := Except String) xs acc
      (fun a s => putAddr64 a >>= fun ap => pure (ForInStep.yield (s.push ap))) = .ok out) :
    ∃ ps : List (PutM Unit), out = acc ++ ps.toArray ∧
      RelList (fun a ap => putAddr64 a = .ok ap) xs ps := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨[], by simpa using h.symm, .nil⟩
  | cons a as ih =>
    rw [List.forIn_cons] at h
    cases ha : putAddr64 a with
    | error _ => simp [ha, bind, Except.bind] at h
    | ok ap =>
      simp only [ha, bind, Except.bind, pure, Except.pure] at h
      obtain ⟨ps, hout, hrel⟩ := ih (acc.push ap) h
      exact ⟨ap :: ps, by rw [hout, push_append_toArray], .cons ha hrel⟩

private theorem addr64_list_rw (xs : List Addr64) (ps : List (PutM Unit))
    (hrel : RelList (fun a ap => putAddr64 a = .ok ap) xs ps) :
    ∃ bs, Writes (ps.foldlM (fun _ ap => ap) ()) bs ∧
      (∀ acc, Reads (forIn (m := GetM) (List.range' 0 xs.length) acc
        fun _ s => getAddr64 >>= fun a => pure (ForInStep.yield (s.push a))) bs (acc ++ xs.toArray)) ∧
      xs.length * 64 ≤ bs.size := by
  induction hrel with
  | nil => exact ⟨ByteArray.empty, Writes.pure, fun acc => by simpa using Reads.pure acc, by simp⟩
  | @cons a ap as ps ha _ ih =>
    obtain ⟨hsz, rfl⟩ := putAddr64_ok ha
    obtain ⟨b2, hw2, hr2, hs2⟩ := ih
    refine ⟨a.hash ++ b2, by simpa [List.foldlM_cons] using (putBytes_writes a.hash).bind hw2, fun acc => ?_, ?_⟩
    · have htail := hr2 (acc.push a)
      rw [push_append_toArray] at htail
      rw [List.length_cons, List.range'_succ, List.forIn_cons]
      simp only [bind_assoc, pure_bind]
      refine (getAddr64_reads a hsz).bind ?_
      rw [forIn_range'_shift getAddr64 as.length 1]
      exact htail
    · simp only [List.length_cons, ByteArray.size_append, Nat.add_mul, Nat.one_mul]; omega

private theorem forIn_nodeV6_ok (xs : List NodeV6) (acc out : Array (PutM Unit))
    (h : forIn (m := Except String) xs acc
      (fun nd s => putNodeV6 nd >>= fun np => pure (ForInStep.yield (s.push np))) = .ok out) :
    ∃ ps : List (PutM Unit), out = acc ++ ps.toArray ∧
      RelList (fun nd np => putNodeV6 nd = .ok np) xs ps := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨[], by simpa using h.symm, .nil⟩
  | cons nd nds ih =>
    rw [List.forIn_cons] at h
    cases hn : putNodeV6 nd with
    | error _ => simp [hn, bind, Except.bind] at h
    | ok np =>
      simp only [hn, bind, Except.bind, pure, Except.pure] at h
      obtain ⟨ps, hout, hrel⟩ := ih (acc.push np) h
      exact ⟨np :: ps, by rw [hout, push_append_toArray], .cons hn hrel⟩

private theorem nodeV6_list_rw (xs : List NodeV6) (ps : List (PutM Unit))
    (hrel : RelList (fun nd np => putNodeV6 nd = .ok np) xs ps) :
    ∃ bs, Writes (ps.foldlM (fun _ np => np) ()) bs ∧
      (∀ acc, Reads (forIn (m := GetM) (List.range' 0 xs.length) acc
        fun _ s => getNodeV6 >>= fun nd => pure (ForInStep.yield (s.push nd))) bs (acc ++ xs.toArray)) ∧
      xs.length * 1 ≤ bs.size := by
  induction hrel with
  | nil => exact ⟨ByteArray.empty, Writes.pure, fun acc => by simpa using Reads.pure acc, by simp⟩
  | @cons nd np nds ps hn _ ih =>
    obtain ⟨b1, hw1, hr1, hs1⟩ := putNodeV6_getNodeV6_aux hn
    obtain ⟨b2, hw2, hr2, hs2⟩ := ih
    refine ⟨b1 ++ b2, by simpa [List.foldlM_cons] using hw1.bind hw2, fun acc => ?_, ?_⟩
    · have htail := hr2 (acc.push nd)
      rw [push_append_toArray] at htail
      rw [List.length_cons, List.range'_succ, List.forIn_cons]
      simp only [bind_assoc, pure_bind]
      refine hr1.bind ?_
      rw [forIn_range'_shift getNodeV6 nds.length 1]
      exact htail
    · simp only [List.length_cons, ByteArray.size_append, Nat.add_mul, Nat.one_mul]; omega

/-- **Forward round-trip of `ConstantV6` (`encodeConstantV6_decodeConstantV6`)**:
every checked, wire-bounded `ConstantV6` that encodes to `bs` decodes back
canonically via `decodeConstantV6Checked` to the exact same `c`. -/
theorem encodeConstantV6_decodeConstantV6 {c : ConstantV6} {bs : ByteArray}
    (hc : checkConstantV6 c = .ok ()) (hb : WireBoundsV6 c)
    (he : encodeConstantV6 c = .ok bs) :
    decodeConstantV6Checked bs = .ok c := by
  have hdec : decodeConstantV6 bs = .ok c := by
    unfold encodeConstantV6 at he
    simp only [bind, Except.bind] at he
    cases hhdr : putVariantHdr c.hdr with
    | error _ => simp [hhdr] at he
    | ok hdrPut =>
      simp only [hhdr] at he
      obtain ⟨hdrBs, hhdrW, hhdrR⟩ := putVariantHdr_spec hhdr (by
      cases hh : c.hdr with
      | muts ms => have := hb.muts_ctors_lt; simp only [hh] at this; exact this
      | _ => trivial)
      by_cases hproj : c.hdr.isProj = true
      · simp only [hproj, ↓reduceIte] at he
        by_cases hbad : (!c.constRefs.isEmpty || !c.natBlobs.isEmpty || !c.strBlobs.isEmpty ||
            !c.univs.isEmpty || !c.nodes.isEmpty || !c.roots.isEmpty) = true
        · simp [hbad, throw, throwThe, MonadExceptOf.throw] at he
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at he
          have h_all : ∀ a b c d e f : Bool,
              ¬(!a || !b || !c || !d || !e || !f) = true →
              a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true := by decide
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h_all _ _ _ _ _ _ hbad
          have hrE : c.constRefs = #[] := Array.isEmpty_iff.mp h1
          have hnE : c.natBlobs = #[] := Array.isEmpty_iff.mp h2
          have hsE : c.strBlobs = #[] := Array.isEmpty_iff.mp h3
          have huE : c.univs = #[] := Array.isEmpty_iff.mp h4
          have hndE : c.nodes = #[] := Array.isEmpty_iff.mp h5
          have hrtE : c.roots = #[] := Array.isEmpty_iff.mp h6
          rw [← he, hhdrW.runPut]
          unfold decodeConstantV6
          apply runGetExact_of_reads
          have hcEq : ConstantV6.mk c.hdr #[] #[] #[] #[] #[] #[] = c := by
            cases c; simp_all
          rw [show hdrBs = hdrBs ++ ByteArray.empty from (ByteArray.append_empty).symm]
          refine hhdrR.bind ?_
          simp only [hproj, ↓reduceIte, hcEq]
          exact Reads.pure c
      · simp only [hproj, Bool.false_eq_true, ↓reduceIte] at he
        by_cases hrc : (c.roots.size != c.hdr.nRoots) = true
        · simp [hrc, throw, throwThe, MonadExceptOf.throw] at he
        simp only [hrc, Bool.false_eq_true, ↓reduceIte] at he
        by_cases hne : c.nodes.isEmpty = true
        · simp [hne, throw, throwThe, MonadExceptOf.throw] at he
        simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Array.forIn_toList] at he
        have hroots_eq : c.roots.size = c.hdr.nRoots := by
          cases h : c.roots.size == c.hdr.nRoots <;> simp_all [bne]
        have hnodes_ne0 : (c.nodes.size.toUInt64 == 0) = false := by
          cases h : c.nodes.size.toUInt64 == 0 with
          | false => rfl
          | true =>
            have h0 := congrArg UInt64.toNat (beq_iff_eq.mp h)
            change c.nodes.size % UInt64.size = 0 at h0
            rw [Nat.mod_eq_of_lt hb.nodes_lt] at h0
            exact absurd (Array.isEmpty_iff_size_eq_zero.mpr h0) hne
        have he' := he
        split at he'
        · cases he'
        rename_i refPuts hrf
        split at he'
        · cases he'
        rename_i natPuts hnf
        split at he'
        · cases he'
        rename_i strPuts hsf
        split at he'
        · cases he'
        rename_i nodePuts hndf
        simp only [pure, Except.pure, Except.ok.injEq] at he'
        have he := he'
        have hex_r : ∃ ps : List (PutM Unit), refPuts = Array.mkEmpty c.constRefs.size ++ ps.toArray ∧
            RelList (fun a ap => putAddr64 a = .ok ap) c.constRefs.toList ps := by
          revert hrf; generalize c.constRefs.toList = xs; generalize Array.mkEmpty c.constRefs.size = acc; intro hf
          induction xs generalizing acc with
          | nil => simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hf; exact ⟨[], by simpa using hf.symm, .nil⟩
          | cons a as ih =>
            rw [List.forIn_cons] at hf
            cases ha : putAddr64 a with
            | error _ => simp [ha, bind, Except.bind] at hf
            | ok ap =>
              simp only [ha, bind, Except.bind, pure, Except.pure] at hf
              obtain ⟨ps, hout, hrel⟩ := ih (acc.push ap) hf
              exact ⟨ap :: ps, by rw [hout, push_append_toArray], .cons ha hrel⟩
        have hex_n : ∃ ps : List (PutM Unit), natPuts = Array.mkEmpty c.natBlobs.size ++ ps.toArray ∧
            RelList (fun a ap => putAddr64 a = .ok ap) c.natBlobs.toList ps := by
          revert hnf; generalize c.natBlobs.toList = xs; generalize Array.mkEmpty c.natBlobs.size = acc; intro hf
          induction xs generalizing acc with
          | nil => simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hf; exact ⟨[], by simpa using hf.symm, .nil⟩
          | cons a as ih =>
            rw [List.forIn_cons] at hf
            cases ha : putAddr64 a with
            | error _ => simp [ha, bind, Except.bind] at hf
            | ok ap =>
              simp only [ha, bind, Except.bind, pure, Except.pure] at hf
              obtain ⟨ps, hout, hrel⟩ := ih (acc.push ap) hf
              exact ⟨ap :: ps, by rw [hout, push_append_toArray], .cons ha hrel⟩
        have hex_s : ∃ ps : List (PutM Unit), strPuts = Array.mkEmpty c.strBlobs.size ++ ps.toArray ∧
            RelList (fun a ap => putAddr64 a = .ok ap) c.strBlobs.toList ps := by
          revert hsf; generalize c.strBlobs.toList = xs; generalize Array.mkEmpty c.strBlobs.size = acc; intro hf
          induction xs generalizing acc with
          | nil => simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hf; exact ⟨[], by simpa using hf.symm, .nil⟩
          | cons a as ih =>
            rw [List.forIn_cons] at hf
            cases ha : putAddr64 a with
            | error _ => simp [ha, bind, Except.bind] at hf
            | ok ap =>
              simp only [ha, bind, Except.bind, pure, Except.pure] at hf
              obtain ⟨ps, hout, hrel⟩ := ih (acc.push ap) hf
              exact ⟨ap :: ps, by rw [hout, push_append_toArray], .cons ha hrel⟩
        have hex_nd : ∃ ps : List (PutM Unit), nodePuts = Array.mkEmpty c.nodes.size ++ ps.toArray ∧
            RelList (fun nd np => putNodeV6 nd = .ok np) c.nodes.toList ps := by
          revert hndf; generalize c.nodes.toList = xs; generalize Array.mkEmpty c.nodes.size = acc; intro hf
          induction xs generalizing acc with
          | nil => simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hf; exact ⟨[], by simpa using hf.symm, .nil⟩
          | cons nd nds ih =>
            rw [List.forIn_cons] at hf
            cases hn : putNodeV6 nd with
            | error _ => simp [hn, bind, Except.bind] at hf
            | ok np =>
              simp only [hn, bind, Except.bind, pure, Except.pure] at hf
              obtain ⟨ps, hout, hrel⟩ := ih (acc.push np) hf
              exact ⟨np :: ps, by rw [hout, push_append_toArray], .cons hn hrel⟩
        obtain ⟨rps, hrps, hrrel⟩ := hex_r
        obtain ⟨nps, hnps, hnrel⟩ := hex_n
        obtain ⟨sps, hsps, hsrel⟩ := hex_s
        obtain ⟨ndps, hndps, hndrel⟩ := hex_nd
        obtain ⟨rbs, hrW, hrR, hrsz⟩ := addr64_list_rw _ _ hrrel
        obtain ⟨nbs, hnW, hnR, hnsz⟩ := addr64_list_rw _ _ hnrel
        obtain ⟨sbs, hsW, hsR, hssz⟩ := addr64_list_rw _ _ hsrel
        obtain ⟨ndbs, hndW, hndR, hndsz⟩ := nodeV6_list_rw _ _ hndrel
        have huW := arrayPut_writes Ixon.putUniv univBytes (fun _ => True) c.univs
          (fun _ _ => trivial) (fun u _ => putUniv_writes_univBytes u)
        have huR := arrayGet_reads Ixon.getUniv univBytes univWireWF c.univs
          hb.univs_wf getUniv_reads_univBytes
        have hrtW := arrayPut_writes (putTagN0 0) (tagNBytes 0 0) (fun _ => True) c.roots
          (fun _ _ => trivial) (fun d _ => putTagN0_writes d)
        have hrtR := arrayGet_reads ((fun t => t.value) <$> getTagN0) (tagNBytes 0 0) (fun _ => True) c.roots
          (fun _ _ => trivial) (fun d _ => (getTagN0_reads d).map)
        have hput_all : Writes (do
            hdrPut
            putTagN0 0 c.constRefs.size.toUInt64
            putTagN0 0 c.natBlobs.size.toUInt64
            putTagN0 0 c.strBlobs.size.toUInt64
            putTagN0 0 c.univs.size.toUInt64
            putTagN0 0 c.nodes.size.toUInt64
            for p in refPuts do p
            for p in natPuts do p
            for p in strPuts do p
            for u in c.univs do Ixon.putUniv u
            for p in nodePuts do p
            for d in c.roots do putTagN0 0 d)
          (hdrBs ++ (tagNBytes 0 0 c.constRefs.size.toUInt64 ++
            (tagNBytes 0 0 c.natBlobs.size.toUInt64 ++
              (tagNBytes 0 0 c.strBlobs.size.toUInt64 ++
                (tagNBytes 0 0 c.univs.size.toUInt64 ++
                  (tagNBytes 0 0 c.nodes.size.toUInt64 ++
                    (rbs ++ (nbs ++ (sbs ++ (listBytes univBytes c.univs.toList ++
                      (ndbs ++ listBytes (tagNBytes 0 0) c.roots.toList))))))))))) := by
          refine hhdrW.bind ((putTagN0_writes _).bind ((putTagN0_writes _).bind
            ((putTagN0_writes _).bind ((putTagN0_writes _).bind ((putTagN0_writes _).bind ?_)))))
          refine (by rw [← Array.forIn_toList]; simpa [hrps] using hrW : Writes (do for p in refPuts do p) rbs).bind ?_
          refine (by rw [← Array.forIn_toList]; simpa [hnps] using hnW : Writes (do for p in natPuts do p) nbs).bind ?_
          refine (by rw [← Array.forIn_toList]; simpa [hsps] using hsW : Writes (do for p in strPuts do p) sbs).bind ?_
          refine huW.bind ?_
          refine (by rw [← Array.forIn_toList]; simpa [hndps] using hndW : Writes (do for p in nodePuts do p) ndbs).bind hrtW
        have hrun := hput_all.runPut
        rw [← he]
        rw [show (runPut (StateT.bind hdrPut _)) = _ by
          simp only [← Array.forIn_toList] at hrun
          simpa only [stateT_bind_eq, stateT_pure_eq] using hrun]
        unfold decodeConstantV6
        apply runGetExact_of_reads
        have htoNat_lt : ∀ n, n < UInt64.size → n.toUInt64.toNat = n :=
          fun n hn => by change n % UInt64.size = n; exact Nat.mod_eq_of_lt hn
        have hcr_sz : c.constRefs.size.toUInt64.toNat * 64 ≤ rbs.size := by
          rw [htoNat_lt _ hb.refs_lt, ← Array.length_toList]; exact hrsz
        have hcn_sz : c.natBlobs.size.toUInt64.toNat * 64 ≤ nbs.size := by
          rw [htoNat_lt _ hb.nats_lt, ← Array.length_toList]; exact hnsz
        have hcs_sz : c.strBlobs.size.toUInt64.toNat * 64 ≤ sbs.size := by
          rw [htoNat_lt _ hb.strs_lt, ← Array.length_toList]; exact hssz
        have hcu_sz : c.univs.size.toUInt64.toNat * 1 ≤ (listBytes univBytes c.univs.toList).size := by
          rw [htoNat_lt _ hb.univs_lt, ← Array.length_toList]
          exact listBytes_size_ge univBytes 1 univ_wireEncode_size_pos c.univs.toList
        have hcnd_sz : c.nodes.size.toUInt64.toNat * 1 ≤ ndbs.size := by
          rw [htoNat_lt _ hb.nodes_lt, ← Array.length_toList]; exact hndsz
        have hcrt_sz : (UInt64.ofNat c.hdr.nRoots).toNat * 1 ≤ (listBytes (tagNBytes 0 0) c.roots.toList).size := by
          rw [show (UInt64.ofNat c.hdr.nRoots).toNat = c.hdr.nRoots from Nat.mod_eq_of_lt (hroots_eq ▸ hb.roots_lt),
            ← hroots_eq, ← Array.length_toList]
          exact listBytes_size_ge (tagNBytes 0 0) 1 (tagNBytes_size_pos 0 0) c.roots.toList
        have hrF : Reads (forIn [:c.constRefs.size] (Array.mkEmpty c.constRefs.size) fun _ __s => do
            let v ← getAddr64; pure (ForInStep.yield (__s.push v))) rbs c.constRefs := by
          have h := hrR (Array.mkEmpty c.constRefs.size)
          have hsz : [:c.constRefs.size].size = c.constRefs.size := by simp [Std.Legacy.Range.size]
          rw [Std.Legacy.Range.forIn_eq_forIn_range', hsz]
          simpa only [show Array.mkEmpty c.constRefs.size = #[] from rfl,
            Array.empty_append, Array.toArray_toList, Array.length_toList,
            show ([:c.constRefs.size].start : Nat) = 0 from rfl,
            show ([:c.constRefs.size].step : Nat) = 1 from rfl] using h
        have hnF : Reads (forIn [:c.natBlobs.size] (Array.mkEmpty c.natBlobs.size) fun _ __s => do
            let v ← getAddr64; pure (ForInStep.yield (__s.push v))) nbs c.natBlobs := by
          have h := hnR (Array.mkEmpty c.natBlobs.size)
          have hsz : [:c.natBlobs.size].size = c.natBlobs.size := by simp [Std.Legacy.Range.size]
          rw [Std.Legacy.Range.forIn_eq_forIn_range', hsz]
          simpa only [show Array.mkEmpty c.natBlobs.size = #[] from rfl,
            Array.empty_append, Array.toArray_toList, Array.length_toList,
            show ([:c.natBlobs.size].start : Nat) = 0 from rfl,
            show ([:c.natBlobs.size].step : Nat) = 1 from rfl] using h
        have hsF : Reads (forIn [:c.strBlobs.size] (Array.mkEmpty c.strBlobs.size) fun _ __s => do
            let v ← getAddr64; pure (ForInStep.yield (__s.push v))) sbs c.strBlobs := by
          have h := hsR (Array.mkEmpty c.strBlobs.size)
          have hsz : [:c.strBlobs.size].size = c.strBlobs.size := by simp [Std.Legacy.Range.size]
          rw [Std.Legacy.Range.forIn_eq_forIn_range', hsz]
          simpa only [show Array.mkEmpty c.strBlobs.size = #[] from rfl,
            Array.empty_append, Array.toArray_toList, Array.length_toList,
            show ([:c.strBlobs.size].start : Nat) = 0 from rfl,
            show ([:c.strBlobs.size].step : Nat) = 1 from rfl] using h
        have huF : Reads (forIn [:c.univs.size] (Array.mkEmpty c.univs.size) fun _ __s => do
            let v ← Ixon.getUniv; pure (ForInStep.yield (__s.push v)))
            (listBytes univBytes c.univs.toList) c.univs := by
          have h := forIn_range_push_reads Ixon.getUniv univBytes univWireWF getUniv_reads_univBytes
            c.univs.toList #[] hb.univs_wf
          have hsz : [:c.univs.size].size = c.univs.size := by simp [Std.Legacy.Range.size]
          rw [Std.Legacy.Range.forIn_eq_forIn_range', hsz]
          simpa only [show Array.mkEmpty c.univs.size = #[] from rfl,
            Array.empty_append, Array.toArray_toList, Array.length_toList,
            show ([:c.univs.size].start : Nat) = 0 from rfl,
            show ([:c.univs.size].step : Nat) = 1 from rfl] using h
        have hndF : Reads (forIn [:c.nodes.size] (Array.mkEmpty c.nodes.size) fun _ __s => do
            let v ← getNodeV6; pure (ForInStep.yield (__s.push v))) ndbs c.nodes := by
          have h := hndR (Array.mkEmpty c.nodes.size)
          have hsz : [:c.nodes.size].size = c.nodes.size := by simp [Std.Legacy.Range.size]
          rw [Std.Legacy.Range.forIn_eq_forIn_range', hsz]
          simpa only [show Array.mkEmpty c.nodes.size = #[] from rfl,
            Array.empty_append, Array.toArray_toList, Array.length_toList,
            show ([:c.nodes.size].start : Nat) = 0 from rfl,
            show ([:c.nodes.size].step : Nat) = 1 from rfl] using h
        have hrtF : Reads (forIn [:c.hdr.nRoots] (Array.mkEmpty c.hdr.nRoots) fun _ __s => do
            let v ← getTagN0; pure (ForInStep.yield (__s.push v.value)))
            (listBytes (tagNBytes 0 0) c.roots.toList) c.roots := by
          have h := forIn_range_push_reads ((fun t => t.value) <$> getTagN0) (tagNBytes 0 0)
            (fun _ => True) (fun d _ => (getTagN0_reads d).map) c.roots.toList #[] (fun _ _ => trivial)
          have hfn : (fun (_ : Nat) (__s : Array UInt64) =>
              ((fun t => t.value) <$> getTagN0) >>= fun v => pure (ForInStep.yield (__s.push v))) =
            (fun (_ : Nat) (__s : Array UInt64) => getTagN0 >>= fun v => pure (ForInStep.yield (__s.push v.value))) := by
            funext _ __s
            rw [show ((fun t => t.value) <$> getTagN0) = getTagN0 >>= fun t => pure t.value from rfl,
              bind_assoc]
            exact congrArg (getTagN0 >>= ·) (funext fun t => pure_bind t.value _)
          rw [hfn] at h
          have hsz : [:c.hdr.nRoots].size = c.hdr.nRoots := by simp [Std.Legacy.Range.size]
          rw [Std.Legacy.Range.forIn_eq_forIn_range', hsz, ← hroots_eq]
          simpa only [show Array.mkEmpty c.roots.size = #[] from rfl,
            Array.empty_append, Array.toArray_toList, Array.length_toList,
            show ([:c.hdr.nRoots].start : Nat) = 0 from rfl,
            show ([:c.hdr.nRoots].step : Nat) = 1 from rfl] using h
        refine hhdrR.bind ?_
        simp only [hproj, Bool.false_eq_true, ↓reduceIte]
        refine (getTagN0_reads c.constRefs.size.toUInt64).bind ?_
        refine (getTagN0_reads c.natBlobs.size.toUInt64).bind ?_
        refine (getTagN0_reads c.strBlobs.size.toUInt64).bind ?_
        refine (getTagN0_reads c.univs.size.toUInt64).bind ?_
        refine (getTagN0_reads c.nodes.size.toUInt64).bind ?_
        simp only [hnodes_ne0, Bool.false_eq_true, ↓reduceIte,
          htoNat_lt _ hb.refs_lt, htoNat_lt _ hb.nats_lt, htoNat_lt _ hb.strs_lt,
          htoNat_lt _ hb.univs_lt, htoNat_lt _ hb.nodes_lt]
        refine Reads.checkCount c.constRefs.size.toUInt64 64
          (by simp only [ByteArray.size_append]; omega) ?_
        refine Reads.checkCount c.natBlobs.size.toUInt64 64
          (by simp only [ByteArray.size_append]; omega) ?_
        refine Reads.checkCount c.strBlobs.size.toUInt64 64
          (by simp only [ByteArray.size_append]; omega) ?_
        refine Reads.checkCount c.univs.size.toUInt64 1
          (by simp only [ByteArray.size_append]; omega) ?_
        refine Reads.checkCount c.nodes.size.toUInt64 1
          (by simp only [ByteArray.size_append]; omega) ?_
        refine hrF.bind ?_
        refine hnF.bind ?_
        refine hsF.bind ?_
        refine huF.bind ?_
        refine hndF.bind ?_
        refine Reads.checkCount (UInt64.ofNat c.hdr.nRoots) 1 hcrt_sz ?_
        rw [show listBytes (tagNBytes 0 0) c.roots.toList =
          listBytes (tagNBytes 0 0) c.roots.toList ++ ByteArray.empty from (ByteArray.append_empty).symm]
        refine hrtF.bind ?_
        exact Reads.pure c
  unfold decodeConstantV6Checked
  rw [hdec]; dsimp only [bind, Except.bind]
  rw [hc]; dsimp only [bind, Except.bind]
  rw [he]; dsimp only [bind, Except.bind]
  have hbeq : (bs != bs) = false := by
    change (!(bs.data == bs.data)) = false
    simp
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **Full bidirectional `IxON v6` wire bijectivity** (for wire-bounded `ConstantV6`). -/
theorem v6Dag_bijective {c : ConstantV6} {bs : ByteArray} (hb : WireBoundsV6 c) :
    decodeConstantV6Checked bs = .ok c ↔
      checkConstantV6 c = .ok () ∧ encodeConstantV6 c = .ok bs :=
  ⟨decodeConstantV6Checked_ok_imp, fun ⟨hc, he⟩ => encodeConstantV6_decodeConstantV6 hc hb he⟩

end CodecRoundTrip

end Ixon.V6.Bijectivity
