module

public import IxCK.Ixon.Types
public import IxCK.Ixon.Types.Kinds
public import IxCK.Ixon.Types.Modes

/-!
# IxON v6 Canonical Core Types (`64 B` `B2M16` Addresses)

Additive Release 1.0 `IxON v6` data model (`wireFormatId = "ixon-v6"`):
* `Addr64`: 64-byte `BLAKE2b-512` / `B2M16` content address (parameterized so
  existing `IxCK/Address/Core.lean` stays 32-byte until the Wave 5B flip).
* `ConstantV6`: self-contained header-first grammar with NO format-version byte,
  NO `PropWhen` (`BinderBlock`), NO `Recursor.k`, and NO `RecursorRule.fields`.
* `NodeV6`: flat post-order DAG opcodes `0x0..0xE` (`0xF` reserved and rejected).
* `BigNatV6`: canonical `n >= 2^64` blob encoding (`RAW` trimmed LE vs greedy
  3-run `REPEAT` RLE64).
-/

@[expose] public section

namespace Ixon.V6

open Ix (DefKind DefinitionSafety QuotKind)

/-! ## 64-byte `B2M16` Content Address -/

/-- A 64-byte `BLAKE2b-512` / `B2M16` content address for `IxON v6`. -/
structure Addr64 where
  hash : ByteArray
  deriving BEq, DecidableEq, Hashable

namespace Addr64

instance : Repr Addr64 := ⟨fun a _ => Std.Format.text "Addr64(" ++ repr a.hash.data ++ Std.Format.text ")"⟩

/-- All-zero 64-byte address sentinel. -/
def zero : Addr64 := ⟨ByteArray.mk (Array.replicate 64 0)⟩

instance : Inhabited Addr64 := ⟨zero⟩

/-- Whether `a` carries exact width 64 bytes. -/
@[inline] def isValid (a : Addr64) : Bool := a.hash.size == 64

/-- Lexicographic byte comparison on `Addr64`. -/
def cmpBytes (a b : Addr64) : Ordering :=
  let n := min a.hash.size b.hash.size
  let rec go (i : Nat) : Ordering :=
    if h : i < n then
      let ba := a.hash[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_left _ _))
      let bb := b.hash[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _))
      if ba < bb then .lt
      else if bb < ba then .gt
      else go (i + 1)
    else
      compare a.hash.size b.hash.size
  termination_by min a.hash.size b.hash.size - i
  go 0

/-- Strict lexicographic ascending check for `Addr64` tables. -/
def strictlyAscending (xs : Array Addr64) : Bool :=
  let rec go (i : Nat) : Bool :=
    if h : i < xs.size then
      if xs[i - 1]!.cmpBytes xs[i]! == .lt then go (i + 1) else false
    else true
  termination_by xs.size - i
  if xs.size ≤ 1 then true else go 1

/-- Check that every element has exact width 64 and the array is strictly ascending. -/
def tableValid (xs : Array Addr64) : Bool :=
  xs.all isValid && strictlyAscending xs

end Addr64

/-! ## Canonical `BigNat` Blob Representation (`n >= 2^64`) -/

/-- One token in a `NAT_RLE64` (`0x02`) stream. -/
inductive BigNatToken where
  /-- A maximal segment of non-repeating limbs (`len >= 1`, no `>= 3` identical consecutive limbs). -/
  | raw (limbs : Array UInt64)
  /-- A maximal run of identical consecutive limbs (`count >= 3`). -/
  | rep (count : UInt64) (limb : UInt64)
  deriving BEq, Repr, Inhabited

/-- Canonical wire payload for a `§1` `Nat` blob representing `n >= 2^64`. -/
inductive BigNatPayload where
  /-- `0x01 || rawTrimmed` (minimal little-endian bytes, length `>= 9`, last byte `!= 0`). -/
  | rawTrimmed (bytes : ByteArray)
  /-- `0x02 || rleTokens` (strictly shorter than `rawTrimmed`). -/
  | rle64 (tokens : Array BigNatToken)
  deriving BEq, Inhabited

instance : Repr BigNatPayload := ⟨fun p _ =>
  match p with
  | .rawTrimmed bs => Std.Format.text "BigNatPayload.rawTrimmed " ++ repr bs.data
  | .rle64 ts => Std.Format.text "BigNatPayload.rle64 " ++ repr ts⟩

/-! ## Post-Order DAG Nodes (`NodeV6`, opcodes `0x0..0xE`) -/

/-- Reference to a child slot of a `NodeV6` node. -/
inductive SlotRef where
  /-- Implicit post-order slot (consumes `top - 1` and advances `top := lo[top - 1]`). -/
  | implicit
  /-- Explicit backward delta `d = i - 1 - c` (with `c != top - 1`, `d < i`, `!isInline(nodes[c])`). -/
  | explicit (delta : UInt64)
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace SlotRef

@[inline] def isImplicit : SlotRef → Bool
  | .implicit => true
  | .explicit _ => false

end SlotRef

/-- One node of the flat post-order `IxON v6` expression DAG (`0x0..0xE`; `0xF` reserved). -/
inductive NodeV6 where
  | sort (uIdx : UInt64)
  | var (bvar : UInt64)
  | ref (constRefIdx : UInt64) (univIdxs : Array UInt64)
  | recur (mutIdx : UInt64) (univIdxs : Array UInt64)
  | prj (constRefIdx : UInt64) (field : UInt64) (child : SlotRef)
  | str (strBlobIdx : UInt64)
  | natImm (val : UInt64)
  | natBlob (natBlobIdx : UInt64)
  | app (slots : Array SlotRef)
  | lam (slots : Array SlotRef)
  | all (slots : Array SlotRef)
  | letE (nonDep : Bool) (ty val body : SlotRef)
  | letModed (nonDep : Bool) (mode : LetMode) (ty val body : SlotRef)
  | lamModed (slots : Array SlotRef) (modes : Array AllMode)
  | allModed (slots : Array SlotRef) (modes : Array AllMode)
  deriving BEq, Repr, Inhabited

namespace NodeV6

def OP_SORT      : UInt8 := 0x0
def OP_VAR       : UInt8 := 0x1
def OP_REF       : UInt8 := 0x2
def OP_RECUR     : UInt8 := 0x3
def OP_PRJ       : UInt8 := 0x4
def OP_STR       : UInt8 := 0x5
def OP_NAT_IMM   : UInt8 := 0x6
def OP_NAT_BLOB  : UInt8 := 0x7
def OP_APP       : UInt8 := 0x8
def OP_LAM       : UInt8 := 0x9
def OP_ALL       : UInt8 := 0xA
def OP_LET       : UInt8 := 0xB
def OP_LET_MODED : UInt8 := 0xC
def OP_LAM_MODED : UInt8 := 0xD
def OP_ALL_MODED : UInt8 := 0xE
def OP_RESERVED  : UInt8 := 0xF

/-- Child slots in left-to-right order. -/
def childSlots : NodeV6 → Array SlotRef
  | .sort _ | .var _ | .ref _ _ | .recur _ _ | .str _ | .natImm _ | .natBlob _ => #[]
  | .prj _ _ c => #[c]
  | .app ss | .lam ss | .all ss | .lamModed ss _ | .allModed ss _ => ss
  | .letE _ t v b | .letModed _ _ t v b => #[t, v, b]

/-- Number of child slots. -/
def arity (n : NodeV6) : Nat := n.childSlots.size

/-- Whether `n` is a zero-arity leaf. -/
def isLeaf (n : NodeV6) : Bool := n.arity == 0

/-- Whether `n` is a moded binder/let opcode (`0xC..0xE`). -/
def isModed : NodeV6 → Bool
  | .letModed .. | .lamModed .. | .allModed .. => true
  | _ => false

/-- Opcode nibble `0x0..0xE`. -/
def opcode : NodeV6 → UInt8
  | .sort _       => OP_SORT
  | .var _        => OP_VAR
  | .ref _ _      => OP_REF
  | .recur _ _    => OP_RECUR
  | .prj _ _ _    => OP_PRJ
  | .str _        => OP_STR
  | .natImm _     => OP_NAT_IMM
  | .natBlob _    => OP_NAT_BLOB
  | .app _        => OP_APP
  | .lam _        => OP_LAM
  | .all _        => OP_ALL
  | .letE ..      => OP_LET
  | .letModed ..  => OP_LET_MODED
  | .lamModed ..  => OP_LAM_MODED
  | .allModed ..  => OP_ALL_MODED

end NodeV6

/-! ## Unshared Semantic `V6Expr` (for `encodeDagV6` & Bijectivity Meaning) -/

/-- Unshared `IxON v6` expression AST carrying opt-in `IxCC` modes directly on
binders/lets and inline `natImm` vs `natBlob` separation. -/
inductive V6Expr where
  | sort (uIdx : UInt64)
  | var (bvar : UInt64)
  | ref (constRefIdx : UInt64) (univIdxs : Array UInt64)
  | recur (mutIdx : UInt64) (univIdxs : Array UInt64)
  | prj (constRefIdx : UInt64) (field : UInt64) (val : V6Expr)
  | str (strBlobIdx : UInt64)
  | natImm (val : UInt64)
  | natBlob (natBlobIdx : UInt64)
  | app (fn arg : V6Expr)
  | lam (mode : AllMode) (ty body : V6Expr)
  | all (mode : AllMode) (ty body : V6Expr)
  | letE (nonDep : Bool) (mode : LetMode) (ty val body : V6Expr)
  deriving BEq, Repr, Inhabited

namespace V6Expr

/-- Whether an expression has arity 0 (leaf). -/
def isLeaf : V6Expr → Bool
  | .sort _ | .var _ | .ref _ _ | .recur _ _ | .str _ | .natImm _ | .natBlob _ => true
  | _ => false

/-- Check whether `e` contains any non-default `AllMode` or `LetMode` (for `.thm` ban). -/
def hasNonDefaultMode : V6Expr → Bool
  | .sort _ | .var _ | .ref _ _ | .recur _ _ | .str _ | .natImm _ | .natBlob _ => false
  | .prj _ _ e => e.hasNonDefaultMode
  | .app f a => f.hasNonDefaultMode || a.hasNonDefaultMode
  | .lam m ty b => !m.isDefault || ty.hasNonDefaultMode || b.hasNonDefaultMode
  | .all m ty b => !m.isDefault || ty.hasNonDefaultMode || b.hasNonDefaultMode
  | .letE _ m ty v b => m != .value .many || ty.hasNonDefaultMode || v.hasNonDefaultMode || b.hasNonDefaultMode

end V6Expr

/-! ## Header-First `ConstantV6` Declarations (No Version Byte, No `PropWhen`, No `k`, No `fields`) -/

/-- Constructor header inside a mutual inductive member. -/
structure CtorHdr where
  isUnsafe : Bool
  lvls : UInt64
  cidx : UInt64
  params : UInt64
  fields : UInt64
  fieldModes : FieldModes fields.toNat := .inherited
  deriving Repr, Inhabited

instance : BEq CtorHdr where
  beq a b :=
    a.isUnsafe == b.isUnsafe && a.lvls == b.lvls && a.cidx == b.cidx &&
    a.params == b.params && a.fields == b.fields &&
    a.fieldModes.toArray == b.fieldModes.toArray

/-- Member header inside a `Muts` block (`0xC`). -/
inductive MemberHdr where
  | defn (kind : DefKind) (safety : DefinitionSafety) (asserts : DefAsserts) (lvls : UInt64)
  | indc (isUnsafe : Bool) (lvls params indices : UInt64) (ctors : Array CtorHdr)
  | recr (isUnsafe : Bool) (lvls params indices motives minors nRules : UInt64)
  deriving BEq, Repr, Inhabited

namespace MemberHdr

def TAG_DEFN : UInt8 := 0
def TAG_IND  : UInt8 := 1
def TAG_RECR : UInt8 := 2

/-- Deterministic expression root count for this mutual member. -/
def nRoots : MemberHdr → Nat
  | .defn .. => 2
  | .indc _ _ _ _ ctors => 1 + ctors.size
  | .recr _ _ _ _ _ _ nRules => 1 + nRules.toNat

/-- Whether this member is a theorem (used to ban non-default `IxCC` modes). -/
def isThm : MemberHdr → Bool
  | .defn .thm _ _ _ => true
  | _ => false

end MemberHdr

/-- Header of a top-level `ConstantV6` record (`0xD0..0xD7` singleton / `0xC` mutual). -/
inductive VariantHdr where
  | defn (kind : DefKind) (safety : DefinitionSafety) (asserts : DefAsserts) (lvls : UInt64)
  | recr (isUnsafe : Bool) (lvls params indices motives minors nRules : UInt64)
  | axio (isUnsafe : Bool) (lvls : UInt64)
  | quot (kind : QuotKind) (lvls : UInt64)
  | cPrj (mutIdx cidx : UInt64) (block : Addr64)
  | rPrj (mutIdx : UInt64) (block : Addr64)
  | iPrj (mutIdx : UInt64) (block : Addr64)
  | dPrj (mutIdx : UInt64) (block : Addr64)
  | muts (members : Array MemberHdr)
  deriving BEq, Repr, Inhabited

namespace VariantHdr

/-- Whether the header is a projection wrapper (`D4..D7`, carrying 0 tables/nodes/roots). -/
def isProj : VariantHdr → Bool
  | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => true
  | _ => false

/-- Deterministic root count derived purely from `VariantHdr` (never stored on the wire). -/
def nRoots : VariantHdr → Nat
  | .defn .. => 2
  | .recr _ _ _ _ _ _ nRules => 1 + nRules.toNat
  | .axio .. => 1
  | .quot .. => 1
  | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => 0
  | .muts members => members.foldl (fun acc m => acc + m.nRoots) 0

/-- Whether this constant is a theorem (for `IxCC` mode prohibition). -/
def isThm : VariantHdr → Bool
  | .defn .thm _ _ _ => true
  | _ => false

/-- Per-root theorem flag (for `muts` blocks where individual members can be theorems). -/
def rootIsThm : VariantHdr → Array Bool
  | .defn kind _ _ _ => #[kind == .thm, kind == .thm]
  | .recr _ _ _ _ _ _ nRules => Array.replicate (1 + nRules.toNat) false
  | .axio .. | .quot .. => #[false]
  | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => #[]
  | .muts members =>
    members.foldl (fun acc m => acc ++ Array.replicate m.nRoots m.isThm) #[]

end VariantHdr

/-- Complete decoded `IxON v6` constant record (`64 B` `B2M16` tables, flat post-order DAG).
Contains NO format-version byte, NO `PropWhen`, NO `Recursor.k`, and NO `RecursorRule.fields`. -/
structure ConstantV6 where
  hdr : VariantHdr
  constRefs : Array Addr64
  natBlobs : Array Addr64
  strBlobs : Array Addr64
  univs : Array Ixon.Univ
  nodes : Array NodeV6
  /-- Backward deltas `nodes.size - 1 - rootId`, length strictly equal to `hdr.nRoots`. -/
  roots : Array UInt64
  deriving BEq, Repr, Inhabited

end Ixon.V6
