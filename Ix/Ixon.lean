/-
  Ixon: Alpha-invariant serialization format for Lean constants.

  This host module reexports the pure types and anonymous codecs from
  IxCK.Ixon.Codec (Ixon v5: TagN integers and binder-data sections), and adds metadata, lazy
  records, environments, and hashing.
  The pure anonymous grammar is shared with the certified codec proofs.
-/
module
public import Ix.Address
public import Ix.Address.Admission
public import Ix.Common
public import Ix.Environment
public import Ix.IxonContract
public import IxCK.Ixon.Codec
public import IxCK.Ixon.Bounded.Constant
public import IxCK.Kernel.Admission.Depth
import all IxCK.Ixon.Codec
import all Ix.Common
public import Ix.Ixon.CircuitMeta
public import Ix.Merkle

public section

namespace Ixon

open Ix (DefKind DefinitionSafety QuotKind)

/-! ## The TagN writer, inlined for the host

`putTagN` (`Ix.Ixon.Codec`) is compiled out of line with `f` as a runtime
argument, so every integer it writes evaluates its rung ends and header shift
(`2 ^ (8 - f - 1)`, ...) with `Nat.pow`. Every host caller (metadata, names,
the environment's sections, claims) passes a literal `f`. `putTagNI` is the
same body with its rung ends, header and byte writer `@[inline]`, so at each
call site the compiler folds the powers to constants. The `@[csimp]` theorem
`putTagN_eq_I` (by `rfl`) makes compiled code in this module and its importers
call it; no definition changes.

The codec module keeps the out-of-line writer: its compiled code is what the
certified checker's runtime-closure audits count (`Ix.Ixon.Audit`,
`Ix.Kernel.Audit.Roots`), and those modules do not import this one. -/

@[inline] def putU8I (x : UInt8) : PutM Unit :=
  StateT.modifyGet (fun s => ((), s.push x))
@[inline] def tagNEnd1I (f : Nat) : Nat := 2 ^ (8 - f - 1)
@[inline] def tagNEnd2I (f : Nat) : Nat := tagNEnd1I f + 2 ^ (8 - f - 2 + 8)
@[inline] def tagNEnd3I (f : Nat) : Nat := tagNEnd2I f + 2 ^ 16
@[inline] def tagNEnd4I (f : Nat) : Nat := tagNEnd3I f + 2 ^ 24
@[inline] def tagNEnd5I (f : Nat) : Nat := tagNEnd4I f + 2 ^ 32
@[inline] def tagNHeaderI (f : Nat) (flag : UInt8) (payload : Nat) : UInt8 :=
  (flag.toNat * 2 ^ (8 - f) + payload).toUInt8

/-- `putTagN` with every helper inlined (see above). -/
@[inline] def putTagNI (f : Nat) (flag : UInt8) (value : UInt64) : PutM Unit :=
  let v := value.toNat
  let lead := 2 ^ (8 - f - 1)
  let mbit := 2 ^ (8 - f - 2)
  if v < tagNEnd1I f then
    putU8I (tagNHeaderI f flag v)
  else if v < tagNEnd2I f then do
    putU8I (tagNHeaderI f flag (lead + (v - tagNEnd1I f) / 256))
    putU8I ((v - tagNEnd1I f) % 256).toUInt8
  else if v < tagNEnd3I f then do
    putU8I (tagNHeaderI f flag (lead + mbit))
    putU64TrimmedLEAux (v - tagNEnd2I f).toUInt64 2
  else if v < tagNEnd4I f then do
    putU8I (tagNHeaderI f flag (lead + mbit + 1))
    putU64TrimmedLEAux (v - tagNEnd3I f).toUInt64 3
  else if v < tagNEnd5I f then do
    putU8I (tagNHeaderI f flag (lead + mbit + 2))
    putU64TrimmedLEAux (v - tagNEnd4I f).toUInt64 4
  else do
    putU8I (tagNHeaderI f flag (lead + mbit + 3))
    putU64TrimmedLEAux (v - tagNEnd5I f).toUInt64 8

/-- Compiled host code writes TagN integers with the inlined copy. Audit root
in `Ix.CompileCert.SharingRoots`. -/
@[csimp] theorem putTagN_eq_I : @putTagN = @putTagNI := by
  funext f flag value
  rfl

@[csimp] theorem putU8_eq_I : @putU8 = @putU8I := by
  funext x
  rfl

/-- Inlined `getU8` for host decoders. -/
@[inline] def getU8I : GetM UInt8 := do
  let st ← get
  if st.idx < st.bytes.size then
    let b := st.bytes[st.idx]!
    set { st with idx := st.idx + 1 }
    return b
  else
    throw "EOF"

@[csimp] theorem getU8_eq_I : @getU8 = @getU8I := by
  funext st
  rfl

@[inline] def getU64TrimmedLEAuxI : Nat → GetM UInt64
  | 0 => pure 0
  | len + 1 => do
    let low ← getU8I
    let high ← getU64TrimmedLEAuxI len
    return low.toUInt64 ||| (high <<< 8)

@[inline] def getTagNWideI (f : Nat) (flag : UInt8) (c : Nat) : GetM TagN :=
  if c = 0 then do
    let x ← getU64TrimmedLEAuxI 2
    pure ⟨flag, (tagNEnd2I f + x.toNat).toUInt64⟩
  else if c = 1 then do
    let x ← getU64TrimmedLEAuxI 3
    pure ⟨flag, (tagNEnd3I f + x.toNat).toUInt64⟩
  else if c = 2 then do
    let x ← getU64TrimmedLEAuxI 4
    pure ⟨flag, (tagNEnd4I f + x.toNat).toUInt64⟩
  else if c = 3 then do
    let x ← getU64TrimmedLEAuxI 8
    if tagNEnd5I f + x.toNat < 2 ^ 64 then
      pure ⟨flag, (tagNEnd5I f + x.toNat).toUInt64⟩
    else
      throw "TagN value exceeds UInt64"
  else
    throw s!"invalid TagN code {c}"

/-- `getTagN` with every helper inlined so constant `f ∈ {0, 2, 4}` folds all
powers of two to constants at every host call site. -/
@[inline] def getTagNI (f : Nat) : GetM TagN := do
  let b ← getU8I
  let flag := (b.toNat / 2 ^ (8 - f)).toUInt8
  let p := b.toNat % 2 ^ (8 - f)
  if p < 2 ^ (8 - f - 1) then
    pure ⟨flag, p.toUInt64⟩
  else if p - 2 ^ (8 - f - 1) < 2 ^ (8 - f - 2) then do
    let lo ← getU8I
    pure ⟨flag, (tagNEnd1I f + (p - 2 ^ (8 - f - 1)) * 256 + lo.toNat).toUInt64⟩
  else
    getTagNWideI f flag (p - 2 ^ (8 - f - 1) - 2 ^ (8 - f - 2))

@[csimp] theorem getTagN_eq_I : @getTagN = @getTagNI := by
  funext f
  rfl

/-- Inlined `tagNByteWidth` so constant `f` folds all rung ends to constants. -/
@[inline] def tagNByteWidthI (f value : Nat) : Nat :=
  if value < tagNEnd1I f then 1
  else if value < tagNEnd2I f then 2
  else if value < tagNEnd3I f then 3
  else if value < tagNEnd4I f then 4
  else if value < tagNEnd5I f then 5
  else 9

@[csimp] theorem tagNByteWidth_eq_I : @tagNByteWidth = @tagNByteWidthI := by
  funext f value
  rfl

/-- Native C `memcmp` (`lean_sarray_dec_eq`) byte-array equality, replacing
    `Ix.Common`'s derived `BEq ByteArray` (which boxed both buffers into
    8×-larger `Array UInt8`s via `lean_byte_array_data`). -/
@[inline] def byteArrayBeqFast (a b : ByteArray) : Bool := decide (a = b)

@[inline, instance_reducible] def instBEqByteArrayFast : BEq ByteArray := ⟨byteArrayBeqFast⟩

@[csimp] theorem instBEqByteArray_ix_beq_eq_fast :
    @instBEqByteArray_ix.beq = @byteArrayBeqFast := by
  funext a b
  cases a with | mk da => cases b with | mk db =>
    simp only [instBEqByteArray_ix.beq, byteArrayBeqFast, ByteArray.mk.injEq]
    by_cases h : da = db <;> simp [h]

@[csimp] theorem instBEqByteArray_ix_eq_fast :
    @instBEqByteArray_ix = @instBEqByteArrayFast := by
  change (⟨@instBEqByteArray_ix.beq⟩ : BEq ByteArray) = ⟨@byteArrayBeqFast⟩
  rw [instBEqByteArray_ix_beq_eq_fast]

/-- Fast unboxed `TagN (f = 0, flag = 0)` writer (bit-identical to `putTagN 0 0 v`). -/
@[inline] def putTag0 (v : UInt64) : PutM Unit := fun s =>
  if v < 128 then
    ((), s.push v.toUInt8)
  else if v < 16512 then
    let d := v - 128
    ((), (s.push ((128 : UInt8) + (d >>> 8).toUInt8)).push d.toUInt8)
  else if v < 82048 then
    let d := v - 16512
    ((), ((s.push 192).push d.toUInt8).push (d >>> 8).toUInt8)
  else if v < 16859264 then
    let d := v - 82048
    ((), (((s.push 193).push d.toUInt8).push (d >>> 8).toUInt8).push (d >>> 16).toUInt8)
  else if v < 4311826560 then
    let d := v - 16859264
    ((), ((((s.push 194).push d.toUInt8).push (d >>> 8).toUInt8).push (d >>> 16).toUInt8).push (d >>> 24).toUInt8)
  else
    let d := v - 4311826560
    let s := s.push 195
    let s := (((s.push d.toUInt8).push (d >>> 8).toUInt8).push (d >>> 16).toUInt8).push (d >>> 24).toUInt8
    let s := (((s.push (d >>> 32).toUInt8).push (d >>> 40).toUInt8).push (d >>> 48).toUInt8).push (d >>> 56).toUInt8
    ((), s)

/-- Fast unboxed `TagN (f = 0)` value reader (identical to `(·.value) <$> getTagN 0`). -/
@[inline] def getTag0Val : GetM UInt64 := fun st =>
  let idx := st.idx
  let bytes := st.bytes
  let sz := bytes.size
  if idx < sz then
    let b := bytes[idx]!
    if b < 128 then
      .ok b.toUInt64 { st with idx := idx + 1 }
    else if b < 192 then
      if idx + 1 < sz then
        let lo := bytes[idx + 1]!
        .ok ((128 : UInt64) + ((b - 128).toUInt64 <<< 8) + lo.toUInt64) { st with idx := idx + 2 }
      else .error "EOF" { st with idx := idx + 1 }
    else if b == 192 then
      if idx + 2 < sz then
        let x0 := bytes[idx + 1]!.toUInt64
        let x1 := bytes[idx + 2]!.toUInt64
        .ok ((16512 : UInt64) + x0 + (x1 <<< 8)) { st with idx := idx + 3 }
      else .error "EOF" { st with idx := Nat.min sz (idx + 3) }
    else if b == 193 then
      if idx + 3 < sz then
        let x0 := bytes[idx + 1]!.toUInt64
        let x1 := bytes[idx + 2]!.toUInt64
        let x2 := bytes[idx + 3]!.toUInt64
        .ok ((82048 : UInt64) + x0 + (x1 <<< 8) + (x2 <<< 16)) { st with idx := idx + 4 }
      else .error "EOF" { st with idx := Nat.min sz (idx + 4) }
    else if b == 194 then
      if idx + 4 < sz then
        let x0 := bytes[idx + 1]!.toUInt64
        let x1 := bytes[idx + 2]!.toUInt64
        let x2 := bytes[idx + 3]!.toUInt64
        let x3 := bytes[idx + 4]!.toUInt64
        .ok ((16859264 : UInt64) + x0 + (x1 <<< 8) + (x2 <<< 16) + (x3 <<< 24)) { st with idx := idx + 5 }
      else .error "EOF" { st with idx := Nat.min sz (idx + 5) }
    else
      match (getTagNI 0).run st with
      | .ok t s' => .ok t.value s'
      | .error e s' => .error e s'
  else .error "EOF" st

-- These defaults intentionally use the host's BLAKE3-derived default address.
-- The pure data module does not import that backend or replace its value.
deriving instance Inhabited for InductiveProj
deriving instance Inhabited for ConstructorProj
deriving instance Inhabited for RecursorProj
deriving instance Inhabited for DefinitionProj

/-! ## Metadata Types -/

/-- Data values for KVMap metadata -/
inductive DataValue where
  | ofString (addr : Address)
  | ofBool (b : Bool)
  | ofName (addr : Address)
  | ofNat (addr : Address)
  | ofInt (addr : Address)
  | ofSyntax (addr : Address)
  deriving BEq, Repr, Inhabited, Hashable

/-- Key-value map for Lean.Expr.mdata -/
abbrev KVMap := Array (Address × DataValue)

/-- Arena node for per-expression metadata.
    Nodes are allocated bottom-up (children before parents) in the arena.
    Arena indices are UInt64 values pointing into `ExprMetaArena.nodes`. -/
inductive ExprMetaData where
  | leaf
  | app (fun_ : UInt64) (arg : UInt64)
  | binder (name : Address) (info : Lean.BinderInfo)
           (tyChild : UInt64) (bodyChild : UInt64)
  | letBinder (name : Address)
              (tyChild : UInt64) (valChild : UInt64) (bodyChild : UInt64)
  | ref (name : Address)
  | prj (structName : Address) (child : UInt64)
  | mdata (mdata : Array KVMap) (child : UInt64)
  deriving BEq, Repr, Inhabited

/-- Arena for expression metadata within a single constant. -/
structure ExprMetaArena where
  nodes : Array ExprMetaData := #[]
  deriving BEq, Repr, Inhabited

def ExprMetaArena.alloc (arena : ExprMetaArena) (node : ExprMetaData)
    : ExprMetaArena × UInt64 :=
  let idx := arena.nodes.size.toUInt64
  ({ nodes := arena.nodes.push node }, idx)

/-- Count ExprMetaData nodes by type:
    (leaf, app, binder, letBinder, ref, prj, mdata) -/
def ExprMetaArena.countByType (arena : ExprMetaArena)
    : Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  arena.nodes.foldl (init := (0, 0, 0, 0, 0, 0, 0))
    fun (le, ap, bi, lb, rf, pj, md) node =>
    match node with
    | .leaf => (le + 1, ap, bi, lb, rf, pj, md)
    | .app .. => (le, ap + 1, bi, lb, rf, pj, md)
    | .binder .. => (le, ap, bi + 1, lb, rf, pj, md)
    | .letBinder .. => (le, ap, bi, lb + 1, rf, pj, md)
    | .ref .. => (le, ap, bi, lb, rf + 1, pj, md)
    | .prj .. => (le, ap, bi, lb, rf, pj + 1, md)
    | .mdata .. => (le, ap, bi, lb, rf, pj, md + 1)

/-- Count mdata items in an arena. -/
def ExprMetaArena.mdataItemCount (arena : ExprMetaArena) : Nat :=
  arena.nodes.foldl (init := 0) fun acc node =>
    match node with
    | .mdata mdata _ => acc + mdata.foldl (fun a kv => a + kv.size) 0
    | _ => acc

/-- Nested-auxiliary layout info for a mutual inductive block: paired
    permutation (`perm[sourceJ] = canonicalI`) plus per-source-position aux
    constructor counts. Lives in the `muts` metadata variant (never enters
    any constant's content hash). Mirrors Rust `ixon::env::AuxLayout`
    (`Vec<usize>` fields serialized as u64). -/
structure AuxLayout where
  perm : Array UInt64 := #[]
  sourceCtorCounts : Array UInt64 := #[]
  /-- `evaporated[sourceJ] ≠ 0`: this block owns the evaporation of source
      position `sourceJ` (alias to the external head's generic recursor +
      head-rewrite call-site plan). Positions canonical in another SCC of
      the same original mutual stay `PERM_OUT_OF_SCC` in `perm` with a `0`
      here. Same length as `perm` once populated (pre-field construction
      sites decode as all-`0` via this default). Mirrors Rust
      `ixon::env::AuxLayout.evaporated` (`Vec<bool>`, carried as 0/1
      u64s across the FFI). -/
  evaporated : Array UInt64 := #[]
  deriving BEq, Repr, Inhabited

/-- Per-constant metadata variant payload with arena-based expression
    metadata. Each variant stores an ExprMetaArena covering all expressions
    in that constant, plus root indices pointing into the arena. Mirrors
    Rust `ixon::metadata::ConstantMetaInfo`; the serialized/FFI wrapper
    around it (extension tables) is [`ConstantMeta`]. -/
inductive ConstantMetaInfo where
  | empty
  | defn (name : Address) (lvls : Array Address)
         (all : Array Address) (ctx : Array Address)
         (arena : ExprMetaArena) (typeRoot : UInt64) (valueRoot : UInt64)
  | axio (name : Address) (lvls : Array Address)
         (arena : ExprMetaArena) (typeRoot : UInt64)
  | quot (name : Address) (lvls : Array Address)
         (arena : ExprMetaArena) (typeRoot : UInt64)
  | indc (name : Address) (lvls : Array Address) (ctors : Array Address)
         (all : Array Address) (ctx : Array Address)
         (arena : ExprMetaArena) (typeRoot : UInt64)
  | ctor (name : Address) (lvls : Array Address) (induct : Address)
         (arena : ExprMetaArena) (typeRoot : UInt64)
  | recr (name : Address) (lvls : Array Address) (rules : Array Address)
         (all : Array Address) (ctx : Array Address)
         (arena : ExprMetaArena) (typeRoot : UInt64)
         (ruleRoots : Array UInt64)
  | muts (all : Array (Array Address)) (auxLayout : Option AuxLayout)
  deriving Inhabited, BEq, Repr

/-- Per-occurrence original level-spelling patch (canonicity §10.6):
    keyed by the metadata-arena node index of a `sort`/`ref`/`recur`
    occurrence whose original level-index list differs from its
    canonical one, carrying the FULL original list in the VIRTUAL univ
    index space (idx < `univs.size` → primary table entry, already
    canonical; idx ≥ `univs.size` → `metaUnivs[idx - univs.size]`,
    the original spelling). `sort` occurrences carry a 1-element list.
    Presentation-only: read by the decompiler and by META kernel
    ingress (the stage-2 decoration source); anon ingress — the trust
    boundary — never reads patches. -/
structure UnivPatch where
  arenaIdx : UInt64
  univIdxs : Array UInt64
  deriving Inhabited, BEq, Repr

/-- Per-constant metadata wrapper: variant payload + extension tables.
    The extension tables (`metaSharing`/`metaRefs`/`metaUnivs`) extend the
    index spaces of the primary `Constant` tables (for a projection, the
    tables of its `muts` block), and `univPatches` holds original level
    spellings (canonicity §10.6). No compiler writes `metaSharing` or
    `metaRefs` now. Mirrors Rust `ixon::metadata::ConstantMeta`. -/
structure ConstantMeta where
  info : ConstantMetaInfo := .empty
  /-- Compiled metadata expressions, indexed DIRECTLY (no offset). No compiler
      writes them now: they held the source occurrences of the retired
      call-site metadata and decompile records.

      Extended index space for `share` (a reader rule; the bytes are
      unchanged). Let the primary table `sharing` have `p` entries and this
      table `q`. A `share i` occurring inside an expression of
      `metaSharing[j]` denotes primary entry `i` when `i < p` (expanded
      against the primary table only: shares nested in a primary entry stay
      primary) and `metaSharing[i - p]` when `p ≤ i < p + j`. Entry `j` may
      reference every primary entry and only the metadata entries before
      it; `i ≥ p + q` (out of range) and `p + j ≤ i < p + q` (a forward or
      self reference) are reader errors, so expansion is well founded. A
      `share` in a primary expression always denotes a primary entry:
      metadata never changes how primary bytes decode. Readers: the Lean
      and Rust decompilers (`Ix.DecompileM.ShareScope`, Rust
      `decompile::ShareScope`); kernel ingress never reads this table.
      The compilers emit no `share` here today. -/
  metaSharing : Array Expr := #[]
  /-- Extension refs table (addresses referenced by collapsed arg
      expressions), serialized as raw 32-byte addresses (not name-indexed). -/
  metaRefs : Array Address := #[]
  /-- Extension univs table (universe terms in collapsed arg expressions,
      and original level spellings referenced by `univPatches`). -/
  metaUnivs : Array Univ := #[]
  /-- Original level-spelling patches, keyed by metadata-arena index
      (canonicity §10.6). Empty until the stage-2 compiler emits them. -/
  univPatches : Array UnivPatch := #[]
  deriving Inhabited, BEq, Repr

/-- Wrap a `ConstantMetaInfo` payload (no extension tables). Mirrors Rust
    `ConstantMeta::new`. -/
def ConstantMeta.new (info : ConstantMetaInfo) : ConstantMeta := { info }

/-- The default (empty-variant, no extension tables) wrapper — keeps the
    pre-wrapper `.empty` construction idiom working. -/
def ConstantMeta.empty : ConstantMeta := {}

/-- Whether this metadata has any wrapper extension payload (surgery
    tables or level-spelling patches). -/
def ConstantMeta.hasExtensions (cm : ConstantMeta) : Bool :=
  !cm.metaSharing.isEmpty || !cm.metaRefs.isEmpty || !cm.metaUnivs.isEmpty
    || !cm.univPatches.isEmpty

/-- Short kind name for diagnostics (mirrors Rust `kind_name`). -/
def ConstantMetaInfo.kindName : ConstantMetaInfo → String
  | .empty => "empty"
  | .defn .. => "def"
  | .axio .. => "axio"
  | .quot .. => "quot"
  | .indc .. => "indc"
  | .ctor .. => "ctor"
  | .recr .. => "rec"
  | .muts .. => "muts"

/-- Count total arena nodes in this ConstantMetaInfo. -/
def ConstantMetaInfo.exprMetaCount : ConstantMetaInfo → Nat
  | .empty => 0
  | .defn _ _ _ _ arena _ _ => arena.nodes.size
  | .axio _ _ arena _ => arena.nodes.size
  | .quot _ _ arena _ => arena.nodes.size
  | .indc _ _ _ _ _ arena _ => arena.nodes.size
  | .ctor _ _ _ arena _ => arena.nodes.size
  | .recr _ _ _ _ _ arena _ _ => arena.nodes.size
  | .muts _ _ => 0

/-- Count total arena nodes and mdata items in this ConstantMetaInfo. -/
def ConstantMetaInfo.exprMetaStats : ConstantMetaInfo → Nat × Nat
  | .empty => (0, 0)
  | .defn _ _ _ _ arena _ _ => (arena.nodes.size, arena.mdataItemCount)
  | .axio _ _ arena _ => (arena.nodes.size, arena.mdataItemCount)
  | .quot _ _ arena _ => (arena.nodes.size, arena.mdataItemCount)
  | .indc _ _ _ _ _ arena _ => (arena.nodes.size, arena.mdataItemCount)
  | .ctor _ _ _ arena _ => (arena.nodes.size, arena.mdataItemCount)
  | .recr _ _ _ _ _ arena _ _ => (arena.nodes.size, arena.mdataItemCount)
  | .muts _ _ => (0, 0)

/-- Count ExprMetaData nodes by type: (binder, letBinder, ref, prj, mdata)
    (compatible signature with old ExprMetas.countByType for comparison) -/
def ConstantMetaInfo.exprMetaByType : ConstantMetaInfo → Nat × Nat × Nat × Nat × Nat
  | .empty => (0, 0, 0, 0, 0)
  | cm =>
    let arena := match cm with
      | .defn _ _ _ _ a _ _ => a
      | .axio _ _ a _ => a
      | .quot _ _ a _ => a
      | .indc _ _ _ _ _ a _ => a
      | .ctor _ _ _ a _ => a
      | .recr _ _ _ _ _ a _ _ => a
      | .empty => {}
      | .muts _ _ => {}
    let (_, _, bi, lb, rf, pj, md) := arena.countByType
    (bi, lb, rf, pj, md)

/-- Wrapper delegator: count total arena nodes. -/
def ConstantMeta.exprMetaCount (cm : ConstantMeta) : Nat :=
  cm.info.exprMetaCount

/-- Wrapper delegator: count arena nodes and mdata items. -/
def ConstantMeta.exprMetaStats (cm : ConstantMeta) : Nat × Nat :=
  cm.info.exprMetaStats

/-- Wrapper delegator: count nodes by type. -/
def ConstantMeta.exprMetaByType (cm : ConstantMeta) : Nat × Nat × Nat × Nat × Nat :=
  cm.info.exprMetaByType

/-- A named constant with metadata.
    For aux_gen-rewritten constants, `original` stores the pre-rewrite
    (address, metadata) pair for decompile roundtrip fidelity. -/
structure Named where
  addr : Address
  constMeta : ConstantMeta := .empty
  original : Option (Address × ConstantMeta) := none
  /-- EXACT per-name reducibility hints (`none` for constants that carry
      none, e.g. theorems). Alpha-identical definitions under different
      names share one constant address, so the per-address
      `Env.anonHints` channel only holds a min-merged advisory winner —
      this field is the faithful per-definition value, serialized in
      each §5 entry's skippable header. Mirrors Rust `Named.hints`. -/
  hints : Option Lean.ReducibilityHints := none
  deriving Inhabited, BEq, Repr

/-- A cryptographic commitment -/
structure Comm where
  secret : Address
  payload : Address
  deriving BEq, Repr, Inhabited

/-- The aggregate expanded universe-node limit for one loaded record. This is
    shared by eager loading, lazy windows, and the compiler's emitted records.
    It matches host admission and the Rust decoder. -/
def loadMaxUnivNodes : Nat := 1 <<< 26

/-- Parse the `Constant` serialized exactly in the window `buf[off, off + len)`,
    WITHOUT copying the window out. The window must lie inside `buf`, and the
    decode must end exactly at `off + len`. The decoder only reads forward, so
    a decode that ends there has read nothing outside the window: the result
    depends on the window's bytes alone. A window holding a truncated record
    (whose decode would run on into the bytes after it), or a record followed
    by other bytes, is refused. Zero-copy apart from the small interior
    string/nat reads the decoder performs regardless. Universe expansion is
    bounded across the whole record before constructing successor chains. -/
def deConstantAt (buf : ByteArray) (off len : Nat)
    (maxUnivNodes : Nat := loadMaxUnivNodes) : Except String Constant :=
  if off + len ≤ buf.size then
    match (Bounded.getConstant maxUnivNodes).run { idx := off, bytes := buf } with
    | .ok a s =>
      if s.idx = off + len then .ok a
      else .error s!"constant window: the record is {s.idx - off} bytes, the window {len}"
    | .error e _ => .error e
  else .error s!"constant window: {off} + {len} exceeds the buffer's {buf.size} bytes"

/-- Lazily-materialized constant: an offset window `(buf, off, len)` into a
    shared backing `ByteArray` plus an optional pre-materialized `Constant`.
    Mirrors the Rust kernel's `LazyConstant` (`crates/ixon/src/lazy.rs`) — the
    `ofSlice` form is the analog of its window-into-a-shared-buffer
    (`from_mmap_slice`) variant, except here the shared buffer is the resident
    `.ixe` bytes rather than an mmap.

    The lazy load path (`ofSlice`, used by `deEnvAnon`) points every constant
    at a window into the *one* `.ixe` buffer already resident in memory — no
    per-constant copy and no materialization. A freshly loaded env's
    steady-state cost is therefore just that single buffer (plus tiny per-entry
    offset records), which is what keeps loading e.g. `mathlib.ixe` from
    blowing past 100 GB when only a small closure is actually checked. Constant
    bodies are parsed on demand, and only for the closure that is visited.

    The build/compile path (`ofConstant`) serializes once into its own buffer
    and pre-populates `cache` so repeated `get`s during compilation are free. -/
structure LazyConstant where
  /-- Shared backing buffer. For `ofSlice` this is the whole `.ixe` buffer; for
      `ofConstant` it is a standalone buffer holding just this constant's
      serialized bytes. -/
  buf : ByteArray
  /-- Start offset of this constant's TagN-headed body within `buf`. -/
  off : Nat := 0
  /-- Length of this constant's TagN-headed body. -/
  len : Nat
  /-- Pre-materialized constant. `some` only for the build path; the lazy load
      path leaves this `none` and parses the window fresh on each `get`. -/
  cache : Option Constant := none
  deriving Inhabited

/-- The depth limit the loaders apply when the caller gives none: the kernel's default
    (`Ix.Kernel.Admission.Limits.maxDepth`, 16,384 levels). -/
def loadMaxDepth : Nat := 16384

/-- How a loader reports a record nested past its depth limit; a host reads an error
    that starts with it as a decline by the depth limit (exit 6), not as malformed input. -/
def depthLimitMessage : String := "Env.get: a record nests past the depth limit"

/-- The loaders' error for a record nested past `maxDepth`, found by the certified
    entry's byte scan (`Ix.Kernel.Admission.Depth.within`, which reads the bytes with a stack
    of its own and builds nothing) before the record is decoded. The decoder recurses on
    the native stack once per level, so the scan is what bounds it: without it a record
    nested deep enough overflows the loader's thread before any limit is checked. -/
def depthLimitError (maxDepth : Nat) (address : Address) : String :=
  s!"{depthLimitMessage} ({maxDepth} levels): record {address}"

/-- Whether a loader's error (possibly prefixed by a caller) is `depthLimitError`. -/
def isDepthLimitError (e : String) : Bool := (e.splitOn depthLimitMessage).length > 1

/-- `deConstantAt`, guarded by `Ix.Kernel.Admission.Depth.within maxDepth` before
    invoking the recursive decoder. -/
def deConstantAtWithin (buf : ByteArray) (off len : Nat)
    (maxDepth : Nat := loadMaxDepth) (maxUnivNodes : Nat := loadMaxUnivNodes) :
    Except String Constant :=
  if off + len ≤ buf.size then
    let slice := if off == 0 && len == buf.size then buf else buf.extract off (off + len)
    if Ix.Kernel.Admission.Depth.within maxDepth slice then
      deConstantAt buf off len maxUnivNodes
    else .error s!"{depthLimitMessage} ({maxDepth} levels)"
  else .error s!"constant window: {off} + {len} exceeds the buffer's {buf.size} bytes"

namespace LazyConstant

/-- Build from a structured constant (build/compile path). Serializes once into
    a standalone buffer and caches so `get` is free and `rawBytes` is ready. -/
def ofConstant (c : Constant) : LazyConstant :=
  let b := serConstant c
  { buf := b, off := 0, len := b.size, cache := some c }

/-- Build from an offset window into a shared buffer (zero-copy lazy load).
    `buf[off:off+len]` must be exactly `serConstant`'s output for the address
    this entry is stored under. -/
def ofSlice (buf : ByteArray) (off len : Nat) : LazyConstant :=
  { buf, off, len, cache := none }

/-- Build from a verified offset window paired with its decoded `Constant`,
    avoiding redundant re-parses when callers immediately inspect every
    constant in the environment. -/
def ofVerifiedSlice (buf : ByteArray) (off len : Nat) (c : Constant) : LazyConstant :=
  { buf, off, len, cache := some c }

/-- Materialize the constant, surfacing parse errors. Returns the cached value
    when present, otherwise checks `Depth.within loadMaxDepth` and parses the
    window (`deConstantAtWithin`). -/
def get (lc : LazyConstant) : Except String Constant :=
  match lc.cache with
  | some c => .ok c
  | none => deConstantAtWithin lc.buf lc.off lc.len loadMaxDepth

/-- Materialize the constant, discarding parse errors. -/
def get? (lc : LazyConstant) : Option Constant :=
  match lc.cache with
  | some c => some c
  | none => (deConstantAt lc.buf lc.off lc.len).toOption

/-- Raw serialized bytes (the TagN-headed constant body). Returns the backing buffer
    directly when the window spans all of it (the standalone case), and only
    copies out a sub-slice for a true window into a larger shared buffer. -/
@[inline] def rawBytes (lc : @& LazyConstant) : ByteArray :=
  if lc.off == 0 && lc.len == lc.buf.size then lc.buf
  else lc.buf.extract lc.off (lc.off + lc.len)

/-- Whether the constant is already materialized or its raw bytes nest within `maxDepth`. -/
def withinDepth (maxDepth : Nat := loadMaxDepth) (lc : LazyConstant) : Bool :=
  lc.cache.isSome || Ix.Kernel.Admission.Depth.within maxDepth lc.rawBytes

/-- `get`, after the depth scan of the record's bytes: a record nested past
    `maxDepth` is `depthLimitError`, not decoded. -/
def getWithin (maxDepth : Nat) (address : Address) (lc : LazyConstant) : Except String Constant :=
  match lc.cache with
  | some c => .ok c
  | none =>
    if Ix.Kernel.Admission.Depth.within maxDepth lc.rawBytes then
      deConstantAt lc.buf lc.off lc.len
    else .error (depthLimitError maxDepth address)

/-- `get?`, guarded by `Depth.within maxDepth` before invoking the recursive decoder. -/
def getWithin? (maxDepth : Nat := loadMaxDepth) (lc : LazyConstant) : Option Constant :=
  if lc.withinDepth maxDepth then lc.get? else none

end LazyConstant

/-- `ConstantInfo` variant tag, readable from a `LazyConstant`'s head byte
    without parsing the body. Mirrors Rust `ixon::lazy::ConstVariantTag`. -/
inductive ConstTag where
  | defn | recr | axio | quot | muts | iPrj | cPrj | rPrj | dPrj
  deriving BEq, Repr, Inhabited, DecidableEq

namespace LazyConstant

/-- Peek the `ConstantInfo` variant from the leading TagN (`f = 4`) header byte, without
    parsing the body — the cheap dispatch used by anon work enumeration
    (mirrors Rust `LazyConstant::peek_variant`). -/
def peekTag (lc : LazyConstant) : Except String ConstTag := do
  if lc.len == 0 || lc.off ≥ lc.buf.size then
    throw "LazyConstant.peekTag: empty bytes"
  let head := lc.buf[lc.off]!
  let flag := head >>> 4
  let large := head &&& 0b1000 != 0
  let small : UInt64 := (head &&& 0b0111).toUInt64
  if flag == Constant.FLAG_MUTS then
    return .muts
  if flag != Constant.FLAG then
    throw s!"LazyConstant.peekTag: unexpected constant header flag {flag} (head={head})"
  if large then
    throw s!"LazyConstant.peekTag: unexpected multi-byte header for non-Muts constant (head={head})"
  if small == ConstantInfo.CONST_DEFN then return .defn
  else if small == ConstantInfo.CONST_RECR then return .recr
  else if small == ConstantInfo.CONST_AXIO then return .axio
  else if small == ConstantInfo.CONST_QUOT then return .quot
  else if small == ConstantInfo.CONST_CPRJ then return .cPrj
  else if small == ConstantInfo.CONST_RPRJ then return .rPrj
  else if small == ConstantInfo.CONST_IPRJ then return .iPrj
  else if small == ConstantInfo.CONST_DPRJ then return .dPrj
  else throw s!"LazyConstant.peekTag: invalid ConstantInfo variant {small}"

end LazyConstant

/-! ## Metadata Serialization -/

/-- Type alias for name index (Address → u64). -/
abbrev NameIndex := Std.HashMap Address UInt64

/-- Type alias for reverse name index (position → Address). -/
abbrev NameReverseIndex := Array Address

/-- Put an address as an index. -/
def putIdx (addr : Address) (idx : NameIndex) : PutM Unit := do
  let i := idx.get? addr |>.getD 0
  putTagN 0 0 i

/-- Get an address from an index. -/
def getIdx (rev : NameReverseIndex) : GetM Address := do
  let i := (← getTagN 0).value.toNat
  match rev[i]? with
  | some addr => pure addr
  | none => throw s!"invalid name index {i}, max {rev.size}"

/-- Put a vector of addresses as indices. -/
def putIdxVec (addrs : Array Address) (idx : NameIndex) : PutM Unit := do
  putTagN 0 0 addrs.size.toUInt64
  for a in addrs do putIdx a idx

/-- Get a vector of addresses from indices. -/
def getIdxVec (rev : NameReverseIndex) : GetM (Array Address) := do
  let len := (← getTagN 0).value.toNat
  let mut v := #[]
  for _ in [0:len] do
    v := v.push (← getIdx rev)
  pure v

/-- Serialize BinderInfo. -/
def putBinderInfo : Lean.BinderInfo → PutM Unit
  | .default => putU8 0
  | .implicit => putU8 1
  | .strictImplicit => putU8 2
  | .instImplicit => putU8 3

def getBinderInfo : GetM Lean.BinderInfo := do
  match ← getU8 with
  | 0 => pure .default
  | 1 => pure .implicit
  | 2 => pure .strictImplicit
  | 3 => pure .instImplicit
  | x => throw s!"invalid BinderInfo {x}"

/-- Serialize ReducibilityHints fused into a single TagN (`f = 0`) value:
    0 = opaque, 1 = abbrev, h + 2 = regular h. The §3 wire form —
    mirrors Rust `serialize.rs::fuse_hint`. -/
def putFusedHint : Lean.ReducibilityHints → PutM Unit
  | .opaque => putTagN 0 0 0
  | .abbrev => putTagN 0 0 1
  | .regular n => putTagN 0 0 (n.toUInt64 + 2)

def getFusedHint : GetM Lean.ReducibilityHints := do
  match (← getTagN 0).value with
  | 0 => pure .opaque
  | 1 => pure .abbrev
  | v =>
    let h := v - 2
    if h > (0xFFFFFFFF : UInt64) then
      throw s!"fused hint: Regular height {h} exceeds u32::MAX"
    else pure (.regular h.toUInt32)

/-- `putFusedHint` lifted over `Option`: 0 = none, otherwise the fused
    value + 1 (some opaque = 1, some abbrev = 2, some (regular h) =
    h + 3). The §5 per-name hint form; mirrors Rust `fuse_opt_hint`. -/
def putFusedOptHint : Option Lean.ReducibilityHints → PutM Unit
  | none => putTagN 0 0 0
  | some .opaque => putTagN 0 0 1
  | some .abbrev => putTagN 0 0 2
  | some (.regular n) => putTagN 0 0 (n.toUInt64 + 3)

def getFusedOptHint : GetM (Option Lean.ReducibilityHints) := do
  match (← getTagN 0).value with
  | 0 => pure none
  | 1 => pure (some .opaque)
  | 2 => pure (some .abbrev)
  | v =>
    let h := v - 3
    if h > (0xFFFFFFFF : UInt64) then
      throw s!"fused hint: Regular height {h} exceeds u32::MAX"
    else pure (some (.regular h.toUInt32))

/-- Order-independent merge for hint registration: alpha-equivalent
    definitions share one constant address but may carry different
    reducibility hints (e.g. one alias marked `@[reducible]`), and the
    winner must not depend on registration order. Keeps the minimum
    under `(tag, height)` with `opaque < abbrev < regular h` —
    commutative, associative, idempotent. Mirrors Rust
    `Env::register_hint`. -/
def mergeHints (a b : Lean.ReducibilityHints) : Lean.ReducibilityHints :=
  let key : Lean.ReducibilityHints → Nat × Nat
    | .opaque => (0, 0)
    | .abbrev => (1, 0)
    | .regular n => (2, n.toNat)
  let (a₁, a₂) := key a
  let (b₁, b₂) := key b
  if b₁ < a₁ || (b₁ == a₁ && b₂ < a₂) then b else a

/-- Serialize DataValue with indexed addresses.
    OfString/OfNat/OfInt/OfSyntax use raw 32-byte addresses (blob addresses, not in name index). -/
def putDataValueIndexed (dv : DataValue) (idx : NameIndex) : PutM Unit := do
  match dv with
  | .ofString a => putU8 0 *> Serialize.put a
  | .ofBool b => putU8 1 *> Serialize.put b
  | .ofName a => putU8 2 *> putIdx a idx
  | .ofNat a => putU8 3 *> Serialize.put a
  | .ofInt a => putU8 4 *> Serialize.put a
  | .ofSyntax a => putU8 5 *> Serialize.put a

def getDataValueIndexed (rev : NameReverseIndex) : GetM DataValue := do
  match ← getU8 with
  | 0 => .ofString <$> Serialize.get
  | 1 => .ofBool <$> Serialize.get
  | 2 => .ofName <$> getIdx rev
  | 3 => .ofNat <$> Serialize.get
  | 4 => .ofInt <$> Serialize.get
  | 5 => .ofSyntax <$> Serialize.get
  | x => throw s!"invalid DataValue tag {x}"

/-- Serialize KVMap with indexed addresses. -/
def putKVMapIndexed (kvmap : KVMap) (idx : NameIndex) : PutM Unit := do
  putTagN 0 0 kvmap.size.toUInt64
  for (k, v) in kvmap do
    putIdx k idx
    putDataValueIndexed v idx

def getKVMapIndexed (rev : NameReverseIndex) : GetM KVMap := do
  let len := (← getTagN 0).value.toNat
  let mut kvmap := #[]
  for _ in [0:len] do
    let k ← getIdx rev
    let v ← getDataValueIndexed rev
    kvmap := kvmap.push (k, v)
  pure kvmap

/-- Serialize mdata stack (Array KVMap) with indexed addresses. -/
def putMdataStackIndexed (mdata : Array KVMap) (idx : NameIndex) : PutM Unit := do
  putTagN 0 0 mdata.size.toUInt64
  for kv in mdata do putKVMapIndexed kv idx

def getMdataStackIndexed (rev : NameReverseIndex) : GetM (Array KVMap) := do
  let len := (← getTagN 0).value.toNat
  let mut mdata := #[]
  for _ in [0:len] do
    mdata := mdata.push (← getKVMapIndexed rev)
  pure mdata

/-! ### ExprMeta arena wire format

`arena := len node₀ … node_{len-1}`; node `i` is a tag byte
`kind <<< 3 ||| mask` followed by its fields in declaration order. Kinds:
0 leaf, 1 app, 2–5 binder (2 + binder info), 6 letBinder, 7 ref, 8 prj,
9 mdata; kinds 10 and 11 (the retired callSite and etaCallSite) are
refused. Child references are never absolute:

* The *structural* slots (app fun/arg, binder type/body, let
  type/value/body, prj child, mdata child) may be **implicit**: bit `s` of
  `mask` set means slot `s` is not written and refers to the node the
  post-order cursor expects. The cursor `top` starts at `i` and visits the
  slots last to first; an implicit slot is node `top - 1`, after which `top`
  becomes `lo[top - 1]`; `lo[i]` is `top` after the last slot (the first
  index of node `i`'s contiguous post-order block; `lo[i] = i` for a node
  without structural slots). A tree allocated bottom-up in post-order writes
  no child references at all.
* Every other reference (a structural slot whose bit is clear) is
  **explicit**: TagN (`f = 0`) of the backward
  delta `i - 1 - c`. The decoder checks that children precede their parents.

The writer marks a slot implicit exactly when its child is `top - 1`, and
the reader rejects an explicit slot equal to `top - 1` and an implicit slot
with `top = 0`, so each arena has exactly one encoding. Mirrors Rust
`ixon::metadata::ExprMeta::put_with` / `get_with`. -/

/-- Number of structural (possibly implicit) child slots of a node kind;
`none` for an unknown kind. -/
def exprMetaSlotCount : Nat → Option Nat
  | 0 | 7 => some 0
  | 1 | 2 | 3 | 4 | 5 => some 2
  | 6 => some 3
  | 8 | 9 => some 1
  | _ => none

/-- The implicit-slot mask of node `i` and its block start `lo[i]`, given
the block starts `lo[0..i]` of the preceding nodes. -/
def exprMetaImplicitMask (node : ExprMetaData) (i : Nat) (lo : Array Nat) :
    UInt8 × Nat :=
  match node with
  | .leaf | .ref _ => (0, i)
  | .prj _ c | .mdata _ c =>
    if i > 0 && c.toNat == i - 1 then (1, lo[i - 1]!) else (0, i)
  | .app c0 c1 | .binder _ _ c0 c1 =>
    let (mask, top) :=
      if i > 0 && c1.toNat == i - 1 then ((2 : UInt8), lo[i - 1]!) else (0, i)
    if top > 0 && c0.toNat == top - 1 then (mask ||| 1, lo[top - 1]!) else (mask, top)
  | .letBinder _ c0 c1 c2 =>
    let (mask, top) :=
      if i > 0 && c2.toNat == i - 1 then ((4 : UInt8), lo[i - 1]!) else (0, i)
    let (mask, top) :=
      if top > 0 && c1.toNat == top - 1 then (mask ||| 2, lo[top - 1]!) else (mask, top)
    if top > 0 && c0.toNat == top - 1 then (mask ||| 1, lo[top - 1]!) else (mask, top)

/-- Explicit reference from node `i` to node `c`: TagN of `i - 1 - c`
(wrapping). -/
def putExprMetaRef (i : Nat) (c : UInt64) : PutM Unit :=
  putTagN 0 0 (i.toUInt64 - 1 - c)

def getExprMetaRef (i : Nat) : GetM UInt64 := do
  let d := (← getTagN 0).value
  if d.toNat ≥ i then
    throw s!"metadata child must precede node {i}"
  pure (i.toUInt64 - 1 - d)


/-- Node tag byte: `kind <<< 3 ||| mask`. -/
def exprMetaTag (kind mask : UInt8) : UInt8 := (kind <<< 3) ||| mask

/-- Write node `i` of an arena with its implicit-slot `mask`. -/
def putExprMetaNode (em : ExprMetaData) (i : Nat) (mask : UInt8) (idx : NameIndex) :
    PutM Unit := do
  let slot (s : UInt8) (c : UInt64) : PutM Unit :=
    if mask &&& ((1 : UInt8) <<< s) == 0 then putExprMetaRef i c else pure ()
  match em with
  | .leaf => putU8 0
  | .app f a =>
    putU8 (exprMetaTag 1 mask)
    slot 0 f
    slot 1 a
  | .binder name info tyChild bodyChild =>
    let kind : UInt8 := 2 + match info with
      | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3
    putU8 (exprMetaTag kind mask)
    putIdx name idx
    slot 0 tyChild
    slot 1 bodyChild
  | .letBinder name tyChild valChild bodyChild =>
    putU8 (exprMetaTag 6 mask)
    putIdx name idx
    slot 0 tyChild
    slot 1 valChild
    slot 2 bodyChild
  | .ref name =>
    putU8 (exprMetaTag 7 0)
    putIdx name idx
  | .prj structName child =>
    putU8 (exprMetaTag 8 mask)
    putIdx structName idx
    slot 0 child
  | .mdata mdata child =>
    putU8 (exprMetaTag 9 mask)
    putMdataStackIndexed mdata idx
    slot 0 child

/-- Resolve the implicit slots of node `i` (explicit ones are already read)
and return them with `lo[i]`; rejects an implicit slot with no preceding
node and an explicit slot at the implicit position. -/
def resolveExprMetaSlots (slots : Array UInt64) (mask : UInt8) (i : Nat)
    (lo : Array Nat) : GetM (Array UInt64 × Nat) := do
  let mut cs := slots
  let mut top := i
  for k in [0:cs.size] do
    let s := cs.size - 1 - k
    if mask &&& ((1 : UInt8) <<< s.toUInt8) != 0 then
      if top == 0 then
        throw s!"ExprMeta: node {i}: implicit child slot {s} with no preceding node"
      cs := cs.set! s (top - 1).toUInt64
      top := lo[top - 1]!
    else if top > 0 && cs[s]!.toNat == top - 1 then
      throw s!"ExprMeta: node {i}: explicit child slot {s} refers to the implicit \
        position {top - 1} (noncanonical)"
  return (cs, top)

@[inline] private def getIdxFast (rev : @& NameReverseIndex) : GetM Address := do
  let i := (← getTag0Val).toNat
  if h : i < rev.size then
    pure rev[i]
  else
    throw s!"invalid name index {i}, max {rev.size}"

@[inline] private def getIdxVecFast (rev : @& NameReverseIndex) : GetM (Array Address) := do
  let len := (← getTag0Val).toNat
  let st ← get
  let cap := Nat.min len (st.bytes.size - st.idx)
  let mut v := Array.emptyWithCapacity cap
  for _ in [0:len] do
    v := v.push (← getIdxFast rev)
  pure v

@[inline] private def getDataValueFast (rev : @& NameReverseIndex) : GetM DataValue := do
  match ← getU8I with
  | 0 => .ofString <$> Serialize.get
  | 1 => .ofBool <$> Serialize.get
  | 2 => .ofName <$> getIdxFast rev
  | 3 => .ofNat <$> Serialize.get
  | 4 => .ofInt <$> Serialize.get
  | 5 => .ofSyntax <$> Serialize.get
  | x => throw s!"invalid DataValue tag {x}"

private def getKVMapFast (rev : @& NameReverseIndex) : GetM KVMap := do
  let len := (← getTag0Val).toNat
  let st ← get
  let cap := Nat.min len ((st.bytes.size - st.idx) / 2)
  let mut kvmap := Array.emptyWithCapacity cap
  for _ in [0:len] do
    let k ← getIdxFast rev
    let v ← getDataValueFast rev
    kvmap := kvmap.push (k, v)
  pure kvmap

private def getMdataStackFast (rev : @& NameReverseIndex) : GetM (Array KVMap) := do
  let len := (← getTag0Val).toNat
  let st ← get
  let cap := Nat.min len (st.bytes.size - st.idx)
  let mut mdata := Array.emptyWithCapacity cap
  for _ in [0:len] do
    mdata := mdata.push (← getKVMapFast rev)
  pure mdata

@[inline] private def getExprMetaRefFast (i : Nat) : GetM UInt64 := do
  let d ← getTag0Val
  if d.toNat ≥ i then
    throw s!"metadata child must precede node {i}"
  pure (i.toUInt64 - 1 - d)

/-- Read node `i` of an arena, given the block starts `lo[0..i]`; returns the
node and `lo[i]`. Uses specialized zero-allocation 1/2/3-slot resolvers. -/
def getExprMetaNode (rev : NameReverseIndex) (i : Nat) (lo : Array Nat) :
    GetM (ExprMetaData × Nat) := do
  let tag ← getU8I
  let kind := (tag >>> 3).toNat
  let mask := tag &&& 7
  match kind with
  | 0 =>
    if mask != 0 then throw s!"invalid ExprMetaData tag {tag}"
    pure (.leaf, i)
  | 1 =>
    if mask ≥ 4 then throw s!"invalid ExprMetaData tag {tag}"
    let f ← if mask &&& 1 == 0 then getExprMetaRefFast i else pure 0
    let a ← if mask &&& 2 == 0 then getExprMetaRefFast i else pure 0
    let (a', top1) ←
      if mask &&& 2 != 0 then
        if i == 0 then throw s!"ExprMeta: node {i}: implicit child slot 1 with no preceding node"
        pure ((i - 1).toUInt64, lo[i - 1]!)
      else if i > 0 && a.toNat == i - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 1 refers to the implicit \
          position {i - 1} (noncanonical)"
      else pure (a, i)
    let (f', top0) ←
      if mask &&& 1 != 0 then
        if top1 == 0 then throw s!"ExprMeta: node {i}: implicit child slot 0 with no preceding node"
        pure ((top1 - 1).toUInt64, lo[top1 - 1]!)
      else if top1 > 0 && f.toNat == top1 - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 0 refers to the implicit \
          position {top1 - 1} (noncanonical)"
      else pure (f, top1)
    pure (.app f' a', top0)
  | 2 | 3 | 4 | 5 =>
    if mask ≥ 4 then throw s!"invalid ExprMetaData tag {tag}"
    let info := match kind with
      | 2 => Lean.BinderInfo.default | 3 => .implicit
      | 4 => .strictImplicit | _ => .instImplicit
    let name ← getIdxFast rev
    let t ← if mask &&& 1 == 0 then getExprMetaRefFast i else pure 0
    let b ← if mask &&& 2 == 0 then getExprMetaRefFast i else pure 0
    let (b', top1) ←
      if mask &&& 2 != 0 then
        if i == 0 then throw s!"ExprMeta: node {i}: implicit child slot 1 with no preceding node"
        pure ((i - 1).toUInt64, lo[i - 1]!)
      else if i > 0 && b.toNat == i - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 1 refers to the implicit \
          position {i - 1} (noncanonical)"
      else pure (b, i)
    let (t', top0) ←
      if mask &&& 1 != 0 then
        if top1 == 0 then throw s!"ExprMeta: node {i}: implicit child slot 0 with no preceding node"
        pure ((top1 - 1).toUInt64, lo[top1 - 1]!)
      else if top1 > 0 && t.toNat == top1 - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 0 refers to the implicit \
          position {top1 - 1} (noncanonical)"
      else pure (t, top1)
    pure (.binder name info t' b', top0)
  | 6 =>
    let name ← getIdxFast rev
    let t ← if mask &&& 1 == 0 then getExprMetaRefFast i else pure 0
    let v ← if mask &&& 2 == 0 then getExprMetaRefFast i else pure 0
    let b ← if mask &&& 4 == 0 then getExprMetaRefFast i else pure 0
    let (b', top2) ←
      if mask &&& 4 != 0 then
        if i == 0 then throw s!"ExprMeta: node {i}: implicit child slot 2 with no preceding node"
        pure ((i - 1).toUInt64, lo[i - 1]!)
      else if i > 0 && b.toNat == i - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 2 refers to the implicit \
          position {i - 1} (noncanonical)"
      else pure (b, i)
    let (v', top1) ←
      if mask &&& 2 != 0 then
        if top2 == 0 then throw s!"ExprMeta: node {i}: implicit child slot 1 with no preceding node"
        pure ((top2 - 1).toUInt64, lo[top2 - 1]!)
      else if top2 > 0 && v.toNat == top2 - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 1 refers to the implicit \
          position {top2 - 1} (noncanonical)"
      else pure (v, top2)
    let (t', top0) ←
      if mask &&& 1 != 0 then
        if top1 == 0 then throw s!"ExprMeta: node {i}: implicit child slot 0 with no preceding node"
        pure ((top1 - 1).toUInt64, lo[top1 - 1]!)
      else if top1 > 0 && t.toNat == top1 - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 0 refers to the implicit \
          position {top1 - 1} (noncanonical)"
      else pure (t, top1)
    pure (.letBinder name t' v' b', top0)
  | 7 =>
    if mask != 0 then throw s!"invalid ExprMetaData tag {tag}"
    let name ← getIdxFast rev
    pure (.ref name, i)
  | 8 =>
    if mask ≥ 2 then throw s!"invalid ExprMetaData tag {tag}"
    let structName ← getIdxFast rev
    let c ← if mask &&& 1 == 0 then getExprMetaRefFast i else pure 0
    let (c', top) ←
      if mask &&& 1 != 0 then
        if i == 0 then throw s!"ExprMeta: node {i}: implicit child slot 0 with no preceding node"
        pure ((i - 1).toUInt64, lo[i - 1]!)
      else if i > 0 && c.toNat == i - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 0 refers to the implicit \
          position {i - 1} (noncanonical)"
      else pure (c, i)
    pure (.prj structName c', top)
  | 9 =>
    if mask ≥ 2 then throw s!"invalid ExprMetaData tag {tag}"
    let mdata ← getMdataStackFast rev
    let c ← if mask &&& 1 == 0 then getExprMetaRefFast i else pure 0
    let (c', top) ←
      if mask &&& 1 != 0 then
        if i == 0 then throw s!"ExprMeta: node {i}: implicit child slot 0 with no preceding node"
        pure ((i - 1).toUInt64, lo[i - 1]!)
      else if i > 0 && c.toNat == i - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 0 refers to the implicit \
          position {i - 1} (noncanonical)"
      else pure (c, i)
    pure (.mdata mdata c', top)
  | _ => throw s!"invalid ExprMetaData tag {tag}"

/-- Serialize ExprMetaArena (length-prefixed array of nodes; see the arena
wire format above). -/
def putExprMetaArenaIndexed (arena : ExprMetaArena) (idx : NameIndex) : PutM Unit := do
  putTagN 0 0 arena.nodes.size.toUInt64
  let mut lo : Array Nat := Array.emptyWithCapacity arena.nodes.size
  let mut i := 0
  for node in arena.nodes do
    let (mask, top) := exprMetaImplicitMask node i lo
    putExprMetaNode node i mask idx
    lo := lo.push top
    i := i + 1

def getExprMetaArenaIndexed (rev : NameReverseIndex) : GetM ExprMetaArena := do
  let len := (← getTag0Val).toNat
  let st ← get
  let cap := Nat.min len (st.bytes.size - st.idx)
  let mut nodes : Array ExprMetaData := Array.emptyWithCapacity cap
  let mut lo : Array Nat := Array.emptyWithCapacity cap
  for i in [0:len] do
    let (node, top) ← getExprMetaNode rev i lo
    nodes := nodes.push node
    lo := lo.push top
  pure ⟨nodes⟩

/-- Serialize the ConstantMetaInfo variant payload with indexed addresses. -/
def putConstantMetaInfoIndexed (cm : ConstantMetaInfo) (idx : NameIndex) : PutM Unit := do
  match cm with
  | .empty => putU8 255
  | .defn name lvls all ctx arena typeRoot valueRoot =>
    putU8 0
    putIdx name idx
    putIdxVec lvls idx
    putIdxVec all idx
    putIdxVec ctx idx
    putExprMetaArenaIndexed arena idx
    putTagN 0 0 typeRoot
    putTagN 0 0 valueRoot
  | .axio name lvls arena typeRoot =>
    putU8 1
    putIdx name idx
    putIdxVec lvls idx
    putExprMetaArenaIndexed arena idx
    putTagN 0 0 typeRoot
  | .quot name lvls arena typeRoot =>
    putU8 2
    putIdx name idx
    putIdxVec lvls idx
    putExprMetaArenaIndexed arena idx
    putTagN 0 0 typeRoot
  | .indc name lvls ctors all ctx arena typeRoot =>
    putU8 3
    putIdx name idx
    putIdxVec lvls idx
    putIdxVec ctors idx
    putIdxVec all idx
    putIdxVec ctx idx
    putExprMetaArenaIndexed arena idx
    putTagN 0 0 typeRoot
  | .ctor name lvls induct arena typeRoot =>
    putU8 4
    putIdx name idx
    putIdxVec lvls idx
    putIdx induct idx
    putExprMetaArenaIndexed arena idx
    putTagN 0 0 typeRoot
  | .recr name lvls rules all ctx arena typeRoot ruleRoots =>
    putU8 5
    putIdx name idx
    putIdxVec lvls idx
    putIdxVec rules idx
    putIdxVec all idx
    putIdxVec ctx idx
    putExprMetaArenaIndexed arena idx
    putTagN 0 0 typeRoot
    putTagN 0 0 ruleRoots.size.toUInt64
    for r in ruleRoots do putTagN 0 0 r
  | .muts all auxLayout =>
    putU8 6
    putTagN 0 0 all.size.toUInt64
    for cls in all do
      putIdxVec cls idx
    -- Option AuxLayout: 0 tag = none, 1 tag = some(perm vec, ctor-count
    -- vec, evaporated flags). Vecs are TagN (`f = 0`) u64s; evaporated flags are
    -- one u8 (0/1) per entry (mirrors Rust `ConstantMetaInfo::Muts`).
    match auxLayout with
    | none => putU8 0
    | some layout =>
      putU8 1
      putTagN 0 0 layout.perm.size.toUInt64
      for p in layout.perm do putTagN 0 0 p
      putTagN 0 0 layout.sourceCtorCounts.size.toUInt64
      for c in layout.sourceCtorCounts do putTagN 0 0 c
      -- Construction sites that predate the field default
      -- `evaporated := #[]`; serialize per-position all-`0` flags for
      -- them (the FFI decode normalizes identically), so the wire form
      -- always carries `perm.size` flags and Lean/Rust bytes agree.
      let evaporated := if layout.evaporated.isEmpty && !layout.perm.isEmpty
        then Array.replicate layout.perm.size 0 else layout.evaporated
      putTagN 0 0 evaporated.size.toUInt64
      for b in evaporated do putU8 (if b != 0 then 1 else 0)

/-- Serialize ConstantMeta (wrapper) with indexed addresses: the variant
    payload, then the three extension tables — sharing exprs (`putExpr`),
    refs (raw 32-byte addresses, NOT name-indexed), univs (`putUniv`) —
    then the level-spelling patches (per entry: TagN arenaIdx, TagN len,
    TagN virtual univ indices; canonicity §10.6). Mirrors Rust
    `ConstantMeta::put_with`. -/
def putConstantMetaIndexed (cm : ConstantMeta) (idx : NameIndex) : PutM Unit := do
  putConstantMetaInfoIndexed cm.info idx
  putTagN 0 0 cm.metaSharing.size.toUInt64
  for e in cm.metaSharing do putExpr e
  putTagN 0 0 cm.metaRefs.size.toUInt64
  for a in cm.metaRefs do Serialize.put a
  putTagN 0 0 cm.metaUnivs.size.toUInt64
  for u in cm.metaUnivs do putUniv u
  putTagN 0 0 cm.univPatches.size.toUInt64
  for p in cm.univPatches do
    putTagN 0 0 p.arenaIdx
    putTagN 0 0 p.univIdxs.size.toUInt64
    for i in p.univIdxs do putTagN 0 0 i

/-- Exact byte length written by `putTagN 0 _ v`. -/
@[inline] def tag0ByteSize (v : UInt64) : Nat :=
  if v < 128 then 1
  else if v < 16512 then 2
  else if v < 82048 then 3
  else if v < 16859264 then 4
  else if v < 4311826560 then 5
  else 9

/-- Exact byte length written by `putIdx addr idx`. -/
@[inline] def idxByteSize (addr : Address) (idx : NameIndex) : Nat :=
  tag0ByteSize (idx.get? addr |>.getD 0)

/-- Exact byte length written by `putIdxVec addrs idx`. -/
def idxVecByteSize (addrs : Array Address) (idx : NameIndex) : Nat :=
  addrs.foldl (fun acc a => acc + idxByteSize a idx) (tag0ByteSize addrs.size.toUInt64)

/-- Exact byte length written by `putDataValueIndexed dv idx`. -/
@[inline] def dataValueIndexedByteSize (dv : DataValue) (idx : NameIndex) : Nat :=
  match dv with
  | .ofString _ | .ofNat _ | .ofInt _ | .ofSyntax _ => 1 + 64
  | .ofBool _ => 1 + 1
  | .ofName a => 1 + idxByteSize a idx

/-- Exact byte length written by `putKVMapIndexed kvmap idx`. -/
def kvMapIndexedByteSize (kvmap : KVMap) (idx : NameIndex) : Nat :=
  kvmap.foldl (fun acc (k, v) => acc + idxByteSize k idx + dataValueIndexedByteSize v idx)
    (tag0ByteSize kvmap.size.toUInt64)

/-- Exact byte length written by `putMdataStackIndexed mdata idx`. -/
def mdataStackIndexedByteSize (mdata : Array KVMap) (idx : NameIndex) : Nat :=
  mdata.foldl (fun acc kv => acc + kvMapIndexedByteSize kv idx)
    (tag0ByteSize mdata.size.toUInt64)

/-- Exact byte length written by `putExprMetaRef i c`. -/
@[inline] def exprMetaRefByteSize (i : Nat) (c : UInt64) : Nat :=
  tag0ByteSize (i.toUInt64 - 1 - c)

/-- Exact byte length written by `putExprMetaNode em i mask idx`. -/
def exprMetaNodeByteSize (em : ExprMetaData) (i : Nat) (mask : UInt8) (idx : NameIndex) : Nat :=
  let slot (s : UInt8) (c : UInt64) : Nat :=
    if mask &&& ((1 : UInt8) <<< s) == 0 then exprMetaRefByteSize i c else 0
  match em with
  | .leaf => 1
  | .app f a => 1 + slot 0 f + slot 1 a
  | .binder name _ tyChild bodyChild =>
    1 + idxByteSize name idx + slot 0 tyChild + slot 1 bodyChild
  | .letBinder name tyChild valChild bodyChild =>
    1 + idxByteSize name idx + slot 0 tyChild + slot 1 valChild + slot 2 bodyChild
  | .ref name => 1 + idxByteSize name idx
  | .prj structName child => 1 + idxByteSize structName idx + slot 0 child
  | .mdata mdata child => 1 + mdataStackIndexedByteSize mdata idx + slot 0 child

/-- Exact byte length written by `putUniv u`. -/
def univByteSize : Univ → Nat
  | .zero => tagNByteWidth 2 0
  | u@(.succ _) => tagNByteWidth 2 u.succCount.toNat + univByteSize u.succBase
  | .max a b => tagNByteWidth 2 0 + univByteSize a + univByteSize b
  | .imax a b => tagNByteWidth 2 0 + univByteSize a + univByteSize b
  | .var idx => tagNByteWidth 2 idx.toNat
termination_by u => sizeOf u
decreasing_by
  all_goals simp_wf
  all_goals try omega
  rename_i inner heq
  subst u
  change sizeOf inner.succBase < 1 + sizeOf inner
  have hbase := Univ.succBase_sizeOf_le inner
  omega

/-- Compute the per-node implicit-slot masks and exact byte length of
`putExprMetaArenaIndexed arena idx` in a single pass over `arena.nodes`. -/
def exprMetaArenaMasksAndByteSize (arena : ExprMetaArena) (idx : NameIndex) :
    ByteArray × Nat := Id.run do
  let n := arena.nodes.size
  if n == 0 then
    return (ByteArray.empty, 1)
  let mut total := tag0ByteSize n.toUInt64
  let mut lo : Array Nat := Array.emptyWithCapacity n
  let mut masks : ByteArray := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    let node := arena.nodes[i]!
    let (mask, top) := exprMetaImplicitMask node i lo
    total := total + exprMetaNodeByteSize node i mask idx
    lo := lo.push top
    masks := masks.push mask
  return (masks, total)

/-- Serialize `ExprMetaArena` using precomputed per-node implicit-slot `masks`
from `exprMetaArenaMasksAndByteSize`. -/
def putExprMetaArenaWithMasks (arena : ExprMetaArena) (masks : ByteArray) (idx : NameIndex) :
    PutM Unit := do
  let n := arena.nodes.size
  putTagN 0 0 n.toUInt64
  for i in [0:n] do
    putExprMetaNode arena.nodes[i]! i (masks.get! i) idx

/-- Compute the arena implicit-slot masks and exact byte length of
`putConstantMetaInfoIndexed cm idx` in a single arena pass. -/
def constantMetaInfoMasksAndByteSize (cm : ConstantMetaInfo) (idx : NameIndex) :
    ByteArray × Nat :=
  match cm with
  | .empty => (ByteArray.empty, 1)
  | .defn name lvls all ctx arena typeRoot valueRoot =>
    let (masks, arenaBytes) := exprMetaArenaMasksAndByteSize arena idx
    (masks,
      1 + idxByteSize name idx + idxVecByteSize lvls idx + idxVecByteSize all idx +
        idxVecByteSize ctx idx + arenaBytes +
        tag0ByteSize typeRoot + tag0ByteSize valueRoot)
  | .axio name lvls arena typeRoot =>
    let (masks, arenaBytes) := exprMetaArenaMasksAndByteSize arena idx
    (masks,
      1 + idxByteSize name idx + idxVecByteSize lvls idx +
        arenaBytes + tag0ByteSize typeRoot)
  | .quot name lvls arena typeRoot =>
    let (masks, arenaBytes) := exprMetaArenaMasksAndByteSize arena idx
    (masks,
      1 + idxByteSize name idx + idxVecByteSize lvls idx +
        arenaBytes + tag0ByteSize typeRoot)
  | .indc name lvls ctors all ctx arena typeRoot =>
    let (masks, arenaBytes) := exprMetaArenaMasksAndByteSize arena idx
    (masks,
      1 + idxByteSize name idx + idxVecByteSize lvls idx + idxVecByteSize ctors idx +
        idxVecByteSize all idx + idxVecByteSize ctx idx +
        arenaBytes + tag0ByteSize typeRoot)
  | .ctor name lvls induct arena typeRoot =>
    let (masks, arenaBytes) := exprMetaArenaMasksAndByteSize arena idx
    (masks,
      1 + idxByteSize name idx + idxVecByteSize lvls idx + idxByteSize induct idx +
        arenaBytes + tag0ByteSize typeRoot)
  | .recr name lvls rules all ctx arena typeRoot ruleRoots =>
    let (masks, arenaBytes) := exprMetaArenaMasksAndByteSize arena idx
    (masks,
      1 + idxByteSize name idx + idxVecByteSize lvls idx + idxVecByteSize rules idx +
        idxVecByteSize all idx + idxVecByteSize ctx idx +
        arenaBytes + tag0ByteSize typeRoot +
        ruleRoots.foldl (fun acc r => acc + tag0ByteSize r) (tag0ByteSize ruleRoots.size.toUInt64))
  | .muts all auxLayout =>
    let allBytes := all.foldl (fun acc cls => acc + idxVecByteSize cls idx)
      (1 + tag0ByteSize all.size.toUInt64)
    let total := match auxLayout with
      | none => allBytes + 1
      | some layout =>
        let permBytes := layout.perm.foldl (fun acc p => acc + tag0ByteSize p)
          (tag0ByteSize layout.perm.size.toUInt64)
        let countsBytes := layout.sourceCtorCounts.foldl (fun acc c => acc + tag0ByteSize c)
          (tag0ByteSize layout.sourceCtorCounts.size.toUInt64)
        let evapLen := if layout.evaporated.isEmpty && !layout.perm.isEmpty
          then layout.perm.size else layout.evaporated.size
        let evapBytes := tag0ByteSize evapLen.toUInt64 + evapLen
        allBytes + 1 + permBytes + countsBytes + evapBytes
    (ByteArray.empty, total)

/-- Compute the arena implicit-slot masks and exact byte length of
`putConstantMetaIndexed cm idx` in a single arena pass. -/
def constantMetaMasksAndByteSize (cm : ConstantMeta) (idx : NameIndex) :
    ByteArray × Nat :=
  let (masks, infoBytes) := constantMetaInfoMasksAndByteSize cm.info idx
  let sharingBytes := cm.metaSharing.foldl (fun acc e => acc + (runPut (putExpr e)).size)
    (tag0ByteSize cm.metaSharing.size.toUInt64)
  let refsBytes := tag0ByteSize cm.metaRefs.size.toUInt64 + cm.metaRefs.size * 64
  let univsBytes := cm.metaUnivs.foldl (fun acc u => acc + univByteSize u)
    (tag0ByteSize cm.metaUnivs.size.toUInt64)
  let patchesBytes := cm.univPatches.foldl
    (fun acc p => acc + tag0ByteSize p.arenaIdx +
      p.univIdxs.foldl (fun a i => a + tag0ByteSize i) (tag0ByteSize p.univIdxs.size.toUInt64))
    (tag0ByteSize cm.univPatches.size.toUInt64)
  (masks, infoBytes + sharingBytes + refsBytes + univsBytes + patchesBytes)

/-- Serialize `ConstantMetaInfo` using precomputed arena implicit-slot `masks`. -/
def putConstantMetaInfoWithMasks (cm : ConstantMetaInfo) (masks : ByteArray) (idx : NameIndex) :
    PutM Unit := do
  match cm with
  | .empty => putU8 255
  | .defn name lvls all ctx arena typeRoot valueRoot =>
    putU8 0
    putIdx name idx
    putIdxVec lvls idx
    putIdxVec all idx
    putIdxVec ctx idx
    putExprMetaArenaWithMasks arena masks idx
    putTagN 0 0 typeRoot
    putTagN 0 0 valueRoot
  | .axio name lvls arena typeRoot =>
    putU8 1
    putIdx name idx
    putIdxVec lvls idx
    putExprMetaArenaWithMasks arena masks idx
    putTagN 0 0 typeRoot
  | .quot name lvls arena typeRoot =>
    putU8 2
    putIdx name idx
    putIdxVec lvls idx
    putExprMetaArenaWithMasks arena masks idx
    putTagN 0 0 typeRoot
  | .indc name lvls ctors all ctx arena typeRoot =>
    putU8 3
    putIdx name idx
    putIdxVec lvls idx
    putIdxVec ctors idx
    putIdxVec all idx
    putIdxVec ctx idx
    putExprMetaArenaWithMasks arena masks idx
    putTagN 0 0 typeRoot
  | .ctor name lvls induct arena typeRoot =>
    putU8 4
    putIdx name idx
    putIdxVec lvls idx
    putIdx induct idx
    putExprMetaArenaWithMasks arena masks idx
    putTagN 0 0 typeRoot
  | .recr name lvls rules all ctx arena typeRoot ruleRoots =>
    putU8 5
    putIdx name idx
    putIdxVec lvls idx
    putIdxVec rules idx
    putIdxVec all idx
    putIdxVec ctx idx
    putExprMetaArenaWithMasks arena masks idx
    putTagN 0 0 typeRoot
    putTagN 0 0 ruleRoots.size.toUInt64
    for r in ruleRoots do putTagN 0 0 r
  | .muts all auxLayout =>
    putU8 6
    putTagN 0 0 all.size.toUInt64
    for cls in all do
      putIdxVec cls idx
    match auxLayout with
    | none => putU8 0
    | some layout =>
      putU8 1
      putTagN 0 0 layout.perm.size.toUInt64
      for p in layout.perm do putTagN 0 0 p
      putTagN 0 0 layout.sourceCtorCounts.size.toUInt64
      for c in layout.sourceCtorCounts do putTagN 0 0 c
      let evaporated := if layout.evaporated.isEmpty && !layout.perm.isEmpty
        then Array.replicate layout.perm.size 0 else layout.evaporated
      putTagN 0 0 evaporated.size.toUInt64
      for b in evaporated do putU8 (if b != 0 then 1 else 0)

/-- Serialize `ConstantMeta` using precomputed arena implicit-slot `masks`. -/
def putConstantMetaWithMasks (cm : ConstantMeta) (masks : ByteArray) (idx : NameIndex) :
    PutM Unit := do
  putConstantMetaInfoWithMasks cm.info masks idx
  putTagN 0 0 cm.metaSharing.size.toUInt64
  for e in cm.metaSharing do putExpr e
  putTagN 0 0 cm.metaRefs.size.toUInt64
  for a in cm.metaRefs do Serialize.put a
  putTagN 0 0 cm.metaUnivs.size.toUInt64
  for u in cm.metaUnivs do putUniv u
  putTagN 0 0 cm.univPatches.size.toUInt64
  for p in cm.univPatches do
    putTagN 0 0 p.arenaIdx
    putTagN 0 0 p.univIdxs.size.toUInt64
    for i in p.univIdxs do putTagN 0 0 i

def getConstantMetaInfoIndexed (rev : NameReverseIndex) : GetM ConstantMetaInfo := do
  let cm ← match ← getU8I with
    | 255 => pure .empty
    | 0 =>
      let name ← getIdxFast rev
      let lvls ← getIdxVecFast rev
      let all ← getIdxVecFast rev
      let ctx ← getIdxVecFast rev
      let arena ← getExprMetaArenaIndexed rev
      let typeRoot ← getTag0Val
      let valueRoot ← getTag0Val
      pure (.defn name lvls all ctx arena typeRoot valueRoot)
    | 1 =>
      let name ← getIdxFast rev
      let lvls ← getIdxVecFast rev
      let arena ← getExprMetaArenaIndexed rev
      let typeRoot ← getTag0Val
      pure (.axio name lvls arena typeRoot)
    | 2 =>
      let name ← getIdxFast rev
      let lvls ← getIdxVecFast rev
      let arena ← getExprMetaArenaIndexed rev
      let typeRoot ← getTag0Val
      pure (.quot name lvls arena typeRoot)
    | 3 =>
      let name ← getIdxFast rev
      let lvls ← getIdxVecFast rev
      let ctors ← getIdxVecFast rev
      let all ← getIdxVecFast rev
      let ctx ← getIdxVecFast rev
      let arena ← getExprMetaArenaIndexed rev
      let typeRoot ← getTag0Val
      pure (.indc name lvls ctors all ctx arena typeRoot)
    | 4 =>
      let name ← getIdxFast rev
      let lvls ← getIdxVecFast rev
      let induct ← getIdxFast rev
      let arena ← getExprMetaArenaIndexed rev
      let typeRoot ← getTag0Val
      pure (.ctor name lvls induct arena typeRoot)
    | 5 =>
      let name ← getIdxFast rev
      let lvls ← getIdxVecFast rev
      let rules ← getIdxVecFast rev
      let all ← getIdxVecFast rev
      let ctx ← getIdxVecFast rev
      let arena ← getExprMetaArenaIndexed rev
      let typeRoot ← getTag0Val
      let numRuleRoots := (← getTag0Val).toNat
      let st ← get
      let mut ruleRoots : Array UInt64 := Array.emptyWithCapacity (Nat.min numRuleRoots (st.bytes.size - st.idx))
      for _ in [0:numRuleRoots] do
        ruleRoots := ruleRoots.push (← getTag0Val)
      pure (.recr name lvls rules all ctx arena typeRoot ruleRoots)
    | 6 =>
      let n := (← getTag0Val).toNat
      let st ← get
      let mut all : Array (Array Address) := Array.emptyWithCapacity (Nat.min n (st.bytes.size - st.idx))
      for _ in [0:n] do
        all := all.push (← getIdxVecFast rev)
      let auxLayoutTag ← getU8I
      let auxLayout ← match auxLayoutTag with
        | 0 => pure none
        | 1 => do
          let nPerm := (← getTag0Val).toNat
          let st1 ← get
          let mut perm : Array UInt64 := Array.emptyWithCapacity (Nat.min nPerm (st1.bytes.size - st1.idx))
          for _ in [0:nPerm] do
            perm := perm.push (← getTag0Val)
          let nCounts := (← getTag0Val).toNat
          let st2 ← get
          let mut sourceCtorCounts : Array UInt64 := Array.emptyWithCapacity (Nat.min nCounts (st2.bytes.size - st2.idx))
          for _ in [0:nCounts] do
            sourceCtorCounts := sourceCtorCounts.push (← getTag0Val)
          let nEvap := (← getTag0Val).toNat
          let st3 ← get
          let mut evaporated : Array UInt64 := Array.emptyWithCapacity (Nat.min nEvap (st3.bytes.size - st3.idx))
          for _ in [0:nEvap] do
            match ← getU8I with
            | 0 => evaporated := evaporated.push 0
            | 1 => evaporated := evaporated.push 1
            | x => throw s!"invalid ConstantMeta muts evaporated flag {x}"
          pure (some { perm, sourceCtorCounts, evaporated : AuxLayout })
        | x => throw s!"invalid ConstantMeta muts aux_layout tag {x}"
      pure (.muts all auxLayout)
    | x => throw s!"invalid ConstantMeta tag {x}"
  pure cm

/-- Deserialize ConstantMeta (wrapper): variant payload + the three
    extension tables + the level-spelling patches. Mirrors Rust
    `ConstantMeta::get_with`. An old (pre-normal-levels) file first
    trips here or at the §5 framing assert — both carry the recompile
    hint. -/
def getConstantMetaIndexed (rev : NameReverseIndex) : GetM ConstantMeta := do
  let info ← getConstantMetaInfoIndexed rev
  let sharingLen := (← getTag0Val).toNat
  let stS ← get
  let mut metaSharing : Array Expr := Array.emptyWithCapacity (Nat.min sharingLen (stS.bytes.size - stS.idx))
  for _ in [0:sharingLen] do
    metaSharing := metaSharing.push (← getExpr)
  let refsLen := (← getTag0Val).toNat
  let stR ← get
  let mut metaRefs : Array Address := Array.emptyWithCapacity (Nat.min refsLen ((stR.bytes.size - stR.idx) / 64))
  for _ in [0:refsLen] do
    metaRefs := metaRefs.push (← Serialize.get (α := Address))
  let univsLen := (← getTag0Val).toNat
  let stU ← get
  let mut metaUnivs : Array Univ := Array.emptyWithCapacity (Nat.min univsLen (stU.bytes.size - stU.idx))
  for _ in [0:univsLen] do
    metaUnivs := metaUnivs.push (← getUniv)
  let patchesLen := (← getTag0Val).toNat
  let stP ← get
  let mut univPatches : Array UnivPatch := Array.emptyWithCapacity (Nat.min patchesLen ((stP.bytes.size - stP.idx) / 2))
  for _ in [0:patchesLen] do
    let arenaIdx ← getTag0Val
    let idxsLen := (← getTag0Val).toNat
    let stI ← get
    let mut univIdxs : Array UInt64 := Array.emptyWithCapacity (Nat.min idxsLen (stI.bytes.size - stI.idx))
    for _ in [0:idxsLen] do
      univIdxs := univIdxs.push (← getTag0Val)
    univPatches := univPatches.push { arenaIdx, univIdxs }
  pure { info, metaSharing, metaRefs, metaUnivs, univPatches }

/-- Serialize Comm (simple - just two addresses). -/
def putComm (c : Comm) : PutM Unit := do
  Serialize.put c.secret
  Serialize.put c.payload

def getComm : GetM Comm := do
  let secret ← Serialize.get
  let payload ← Serialize.get
  pure ⟨secret, payload⟩

instance : Serialize Comm where
  put := putComm
  get := getComm

/-- Convenience serialization for Comm (untagged). -/
def serComm (c : Comm) : ByteArray := runPut (putComm c)
def deComm (bytes : ByteArray) : Except String Comm := runGet getComm bytes

/-- Serialize Comm with TagN(4, 0xE, 1) header. -/
def putCommTagged (c : Comm) : PutM Unit := do
  putTagN 4 0xE 1
  putComm c

/-- Serialize Comm with TagN(4, 0xE, 1) header to bytes. -/
def serCommTagged (c : Comm) : ByteArray := runPut (putCommTagged c)

/-- Compute commitment address: blake3(TagN(4, 0xE, 1) + secret + payload). -/
def Comm.commit (c : Comm) : Address := Address.blake3 (serCommTagged c)

/-! ## `Ix 1.0` Commitments (`CommV1`, Single-Block `128 B` `BLAKE2b-512`) -/

/-- An `Ix 1.0` cryptographic commitment over 64-byte `B2M16` addresses.
Wire bytes: `secret[64] || payload[64]` (128 B untagged, 129 B with `0xE1`).
Digest: single-compression `BLAKE2b-512(personal = "ix/comm/v1\0\0\0\0\0\0",
secret[64] || payload[64])` — zero `0xE1` tag byte in the hash block. -/
structure CommV1 where
  secret : AddressV1
  payload : AddressV1
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

def putCommV1 (c : CommV1) : PutM Unit := do
  putBytes c.secret.hash
  putBytes c.payload.hash

def getCommV1 : GetM CommV1 := do
  let s ← getBytes 64
  let p ← getBytes 64
  pure ⟨⟨s⟩, ⟨p⟩⟩

def serCommV1 (c : CommV1) : ByteArray := runPut (putCommV1 c)

def deCommV1 (bytes : ByteArray) : Except String CommV1 :=
  runGetExact getCommV1 bytes

def putCommV1Tagged (c : CommV1) : PutM Unit := do
  putTagN 4 0xE 1
  putCommV1 c

def getCommV1Tagged : GetM CommV1 := do
  let tag ← getTagN 4
  if tag.flag != 0xE || tag.value != 1 then
    throw s!"getCommV1Tagged: expected 0xE1, got flag={tag.flag} value={tag.value}"
  getCommV1

def serCommV1Tagged (c : CommV1) : ByteArray := runPut (putCommV1Tagged c)

def deCommV1Tagged (bytes : ByteArray) : Except String CommV1 :=
  runGetExact getCommV1Tagged bytes

/-- Single-compression 128-byte `BLAKE2b-512` commitment digest matching
`crates/ixon/src/comm.rs` `CommV1::commit` bit-for-bit. -/
def CommV1.commit (c : CommV1) : AddressV1 :=
  open Ix.Crypto.Blake2b512 in
  match Digest64.ofBytes? c.secret.hash, Digest64.ofBytes? c.payload.hash with
  | some s, some p =>
    ⟨(hashPair64WithSaltPersonal ByteArray.empty DomainTag.ixComm.personal s p).toBytes⟩
  | _, _ =>
    ⟨(hashWithSaltPersonal ByteArray.empty DomainTag.ixComm.personal
      (c.secret.hash ++ c.payload.hash)).toBytes⟩

theorem CommV1.commit_size (c : CommV1) : c.commit.hash.size = 64 := by
  unfold CommV1.commit
  split <;> exact Ix.Crypto.Blake2b512.Digest64.toBytes_size _

/-! ## Ixon Environment -/

/-- Exact artifact role-binding bytes and their claimed address. This is
transport data; certified consumers admit the section through RoleTable. -/
structure RoleBinding where
  address : Address
  bytes : ByteArray
  deriving Repr, Inhabited, BEq

/-- The Ixon environment, containing all compiled constants.
    Mirrors Rust's `ix::ixon::env::Env` structure. -/
structure Env where
  /-- Alpha-invariant constants: Address → lazily-materialized constant.
      Stored as serialized bytes ([`LazyConstant`]) and parsed on demand so a
      freshly loaded env only pays for the constants it actually touches. -/
  consts : Std.HashMap Address LazyConstant := {}
  /-- Named references: Ix.Name → Named (includes address + metadata) -/
  named : Std.HashMap Ix.Name Named := {}
  /-- Raw data blobs: Address → bytes -/
  blobs : Std.HashMap Address ByteArray := {}
  /-- Hash-consed name components: Address → Ix.Name -/
  names : Std.HashMap Address Ix.Name := {}
  /-- Cryptographic commitments: Address → Comm -/
  comms : Std.HashMap Address Comm := {}
  /-- Reverse index: constant Address → Ix.Name -/
  addrToName : Std.HashMap Address Ix.Name := {}
  /-- Distinguished root constant for bundle envs; `none` for whole
      environments. A pointer, not a proof: readers check
      `main ∈ consts`, and consumers holding an externally-expected
      address must compare against it. -/
  main : Option Address := none
  /-- Explicit trust boundary for thin bundles: addresses (constants
      or blobs) the receiver is expected to already have. Serialized
      as a strictly ascending leaf list; `Ix.Merkle.merkleRootCanonical`
      over it reproduces the root a `Claim.assumptions` commits to. -/
  assumptions : Std.HashSet Address := {}
  /-- Reducibility hints, keyed by constant address — the single home
      for hints (they do not appear in `ConstantMeta`). The compiler
      populates this map; `putEnv` serializes it as the hints section
      and `getEnv` reads it back. Mirrors Rust `Env.anon_hints`. -/
  anonHints : Std.HashMap Address Lean.ReducibilityHints := {}
  /-- Anonymous artifact binding, retained independently of named metadata. -/
  roleBinding : Option RoleBinding := none
  /-- IxVM model advice (`IxVM.Model`): prover-side witness data, never
      serialized and never part of a claim or of the claimed environment.
      For each modeled (mutual or nested) inductive block, keyed by its `muts`
      record's address, the payload IxVM's modeled route reads on IO channel 7
      (`KernelModeled`'s layout). -/
  models : Std.HashMap Address ByteArray := {}
  /-- The generated model records, served to IxVM on the IO store like any
      record (channel 2, hash-checked when loaded), but not in `consts`. -/
  modelRecords : Std.HashMap Address Ixon.Constant := {}
  /-- Reducibility hints of the generated model definitions (channel 3). -/
  modelHints : Std.HashMap Address Lean.ReducibilityHints := {}
  /-- Literal blobs of the generated model records that `blobs` lacks (channel 4). -/
  modelBlobs : Std.HashMap Address ByteArray := {}
  /-- Per modeled block, the model records and the container recursors its
      payload names: the witness byte scope of a run that checks the block. -/
  modelDeps : Std.HashMap Address (Array Address) := {}
  /-- Whether `IxVM.Model.attach` has run on this environment. -/
  modelsAttached : Bool := false
  deriving Inhabited

namespace Env

/-- Clear the derived prover-side model advice maps and attachment flag so
    the next `IxVM.Model.attach` rebuilds from the current environment. -/
def clearModels (env : Env) : Env :=
  { env with models := {}, modelRecords := {}, modelHints := {}, modelBlobs := {},
             modelDeps := {}, modelsAttached := false }

/-- Store a constant at the given address. Caches the materialized value. -/
def storeConst (env : Env) (addr : Address) (const : Constant) : Env :=
  { env.clearModels with consts := env.consts.insert addr (LazyConstant.ofConstant const) }

/-- Store a constant without clearing derived prover-side model advice.
    Safe when adding a non-inductive constant whose dependencies' models are already attached. -/
def storeConstKeepModels (env : Env) (addr : Address) (const : Constant) : Env :=
  { env with consts := env.consts.insert addr (LazyConstant.ofConstant const) }

/-- Get a constant by address, materializing on demand. -/
def getConst? (env : Env) (addr : Address) : Option Constant :=
  (env.consts.get? addr).bind LazyConstant.get?

/-- Register a name with full Named metadata. -/
def registerName (env : Env) (name : Ix.Name) (named : Named) : Env :=
  { env with
    named := env.named.insert name named
    addrToName := env.addrToName.insert named.addr name }

/-- Register a name with just an address (empty metadata). -/
def registerNameAddr (env : Env) (name : Ix.Name) (addr : Address) : Env :=
  env.registerName name { addr, constMeta := .empty }

/-- Look up a name's address. -/
def getAddr? (env : Env) (name : Ix.Name) : Option Address :=
  env.named.get? name |>.map (·.addr)

/-- Look up a name's Named entry. -/
def getNamed? (env : Env) (name : Ix.Name) : Option Named :=
  env.named.get? name

/-- Look up an address's name. -/
def getName? (env : Env) (addr : Address) : Option Ix.Name :=
  env.addrToName.get? addr

/-- Store a blob and return its content address. -/
def storeBlob (env : Env) (bytes : ByteArray) : Env × Address :=
  let addr := Address.admissionHash bytes
  ({ env.clearModels with blobs := env.blobs.insert addr bytes }, addr)

/-- Store a blob without clearing derived prover-side model advice. -/
def storeBlobKeepModels (env : Env) (bytes : ByteArray) : Env × Address :=
  let addr := Address.admissionHash bytes
  ({ env with blobs := env.blobs.insert addr bytes }, addr)

/-- Get a blob by address. -/
def getBlob? (env : Env) (addr : Address) : Option ByteArray :=
  env.blobs.get? addr

/-- Store a commitment. -/
def storeComm (env : Env) (addr : Address) (comm : Comm) : Env :=
  { env with comms := env.comms.insert addr comm }

/-- Get a commitment by address. -/
def getComm? (env : Env) (addr : Address) : Option Comm :=
  env.comms.get? addr

/-- Number of constants. -/
def constCount (env : Env) : Nat := env.consts.size

/-- Number of blobs. -/
def blobCount (env : Env) : Nat := env.blobs.size

/-- Number of named constants. -/
def namedCount (env : Env) : Nat := env.named.size

/-- Number of commitments. -/
def commCount (env : Env) : Nat := env.comms.size

instance : Repr Env where
  reprPrec env _ := s!"Env({env.constCount} consts, {env.blobCount} blobs, {env.namedCount} named)"

end Env

/-! ## KVMap resolution (kernel ingress)

Mirror of `crates/ixon/src/metadata.rs::resolve_kvmap` and its `deser_*`
helpers: resolve an Ixon KVMap (address-based) to Lean-level MData
(name/value pairs) against an `Env`. Kernel meta-mode ingress uses this to
materialize `Expr.mdata` layers; it lives here (not the decompiler) because
it only needs `Env` blob/name lookups.

Rust semantics preserved exactly: entries whose names/blobs cannot be
resolved are silently DROPPED (`filter_map` + `?` in Rust — `Option` here),
never errors. -/

/-- Byte cursor for deserializing syntax blobs (`Option`-valued to mirror
    the Rust `deser_*` family). -/
structure DeserCursor where
  bytes : ByteArray
  pos : Nat := 0

namespace DeserCursor

@[inline] def u8? (c : DeserCursor) : Option (UInt8 × DeserCursor) :=
  if h : c.pos < c.bytes.size then
    some (c.bytes[c.pos], { c with pos := c.pos + 1 })
  else none

/-- A TagN (`f = 0`) integer, read directly for rungs 1–4 without `GetState` or
    `TagN` allocation, falling back to `getTagN 0` on wider/invalid tags. -/
@[inline] def tagN0? (c : DeserCursor) : Option (UInt64 × DeserCursor) :=
  let pos := c.pos
  let bytes := c.bytes
  let sz := bytes.size
  if pos < sz then
    let b := bytes[pos]!
    if b < 128 then
      some (b.toUInt64, { c with pos := pos + 1 })
    else if b < 192 then
      if pos + 1 < sz then
        let lo := bytes[pos + 1]!
        some ((128 : UInt64) + ((b - 128).toUInt64 <<< 8) + lo.toUInt64, { c with pos := pos + 2 })
      else none
    else if b == 192 then
      if pos + 2 < sz then
        let x0 := bytes[pos + 1]!.toUInt64
        let x1 := bytes[pos + 2]!.toUInt64
        some ((16512 : UInt64) + x0 + (x1 <<< 8), { c with pos := pos + 3 })
      else none
    else if b == 193 then
      if pos + 3 < sz then
        let x0 := bytes[pos + 1]!.toUInt64
        let x1 := bytes[pos + 2]!.toUInt64
        let x2 := bytes[pos + 3]!.toUInt64
        some ((82048 : UInt64) + x0 + (x1 <<< 8) + (x2 <<< 16), { c with pos := pos + 4 })
      else none
    else if b == 194 then
      if pos + 4 < sz then
        let x0 := bytes[pos + 1]!.toUInt64
        let x1 := bytes[pos + 2]!.toUInt64
        let x2 := bytes[pos + 3]!.toUInt64
        let x3 := bytes[pos + 4]!.toUInt64
        some ((16859264 : UInt64) + x0 + (x1 <<< 8) + (x2 <<< 16) + (x3 <<< 24), { c with pos := pos + 5 })
      else none
    else
      match (getTagNI 0).run { idx := pos, bytes } with
      | .ok t s => some (t.value, { c with pos := s.idx })
      | .error _ _ => none
  else none

@[inline] def addr? (c : DeserCursor) : Option (Address × DeserCursor) :=
  if c.pos + 64 ≤ c.bytes.size then
    some (⟨c.bytes.extract c.pos (c.pos + 64)⟩, { c with pos := c.pos + 64 })
  else none

end DeserCursor

/-- Mirror of `metadata.rs::deser_int` (compile-side `OfInt` blob encoding). -/
def deserIntBlob (bytes : ByteArray) : Option Ix.Int :=
  if bytes.size == 0 then none
  else
    let rest := bytes.extract 1 bytes.size
    match bytes[0]! with
    | 0 => some (.ofNat (Nat.fromBytesLE rest.data))
    | 1 => some (.negSucc (Nat.fromBytesLE rest.data))
    | _ => none

def deserSubstring (env : Env) (c : DeserCursor) :
    Option (Ix.Substring × DeserCursor) := do
  let (strAddr, c) ← c.addr?
  let s ← (← env.getBlob? strAddr) |> String.fromUTF8?
  let (startPos, c) ← c.tagN0?
  let (stopPos, c) ← c.tagN0?
  some (⟨s, startPos.toNat, stopPos.toNat⟩, c)

def deserSourceInfo (env : Env) (c : DeserCursor) :
    Option (Ix.SourceInfo × DeserCursor) := do
  let (tag, c) ← c.u8?
  match tag with
  | 0 =>
    let (leading, c) ← deserSubstring env c
    let (leadingPos, c) ← c.tagN0?
    let (trailing, c) ← deserSubstring env c
    let (trailingPos, c) ← c.tagN0?
    some (.original leading leadingPos.toNat trailing trailingPos.toNat, c)
  | 1 =>
    let (start, c) ← c.tagN0?
    let (stop, c) ← c.tagN0?
    let (canonical, c) ← c.u8?
    some (.synthetic start.toNat stop.toNat (canonical != 0), c)
  | 2 => some (.none, c)
  | _ => none

def deserPreresolved (env : Env) (c : DeserCursor) :
    Option (Ix.SyntaxPreresolved × DeserCursor) := do
  let (tag, c) ← c.u8?
  match tag with
  | 0 =>
    let (nameAddr, c) ← c.addr?
    let name ← env.names[nameAddr]?
    some (.namespace name, c)
  | 1 =>
    let (nameAddr, c) ← c.addr?
    let name ← env.names[nameAddr]?
    let (count, c) ← c.tagN0?
    let mut fields : Array String := Array.emptyWithCapacity (Nat.min count.toNat ((c.bytes.size - c.pos) / 64))
    let mut cur := c
    for _ in [0:count.toNat] do
      let (fieldAddr, c') ← cur.addr?
      let field ← (← env.getBlob? fieldAddr) |> String.fromUTF8?
      fields := fields.push field
      cur := c'
    some (.decl name fields, cur)
  | _ => none

/-- Mirror of `metadata.rs::deser_syntax` (compile-side
    `serialize_syntax_inner` encoding). -/
partial def deserSyntax (env : Env) (c : DeserCursor) :
    Option (Ix.Syntax × DeserCursor) := do
  let (tag, c) ← c.u8?
  match tag with
  | 0 => some (.missing, c)
  | 1 =>
    let (info, c) ← deserSourceInfo env c
    let (kindAddr, c) ← c.addr?
    let kind ← env.names[kindAddr]?
    let (argCount, c) ← c.tagN0?
    let mut args : Array Ix.Syntax := Array.emptyWithCapacity (Nat.min argCount.toNat (c.bytes.size - c.pos))
    let mut cur := c
    for _ in [0:argCount.toNat] do
      let (arg, c') ← deserSyntax env cur
      args := args.push arg
      cur := c'
    some (.node info kind args, cur)
  | 2 =>
    let (info, c) ← deserSourceInfo env c
    let (valAddr, c) ← c.addr?
    let val ← (← env.getBlob? valAddr) |> String.fromUTF8?
    some (.atom info val, c)
  | 3 =>
    let (info, c) ← deserSourceInfo env c
    let (rawVal, c) ← deserSubstring env c
    let (valAddr, c) ← c.addr?
    let val ← env.names[valAddr]?
    let (prCount, c) ← c.tagN0?
    let mut preresolved : Array Ix.SyntaxPreresolved := Array.emptyWithCapacity (Nat.min prCount.toNat ((c.bytes.size - c.pos) / 65))
    let mut cur := c
    for _ in [0:prCount.toNat] do
      let (pr, c') ← deserPreresolved env cur
      preresolved := preresolved.push pr
      cur := c'
    some (.ident info rawVal val preresolved, cur)
  | _ => none

/-- Resolve one address-based `DataValue` to its Lean-level form. -/
def resolveDataValue (env : Env) : DataValue → Option Ix.DataValue
  | .ofString a => do some (.ofString (← (← env.getBlob? a) |> String.fromUTF8?))
  | .ofBool b => some (.ofBool b)
  | .ofName a => do some (.ofName (← env.names[a]?))
  | .ofNat a => do some (.ofNat (Nat.fromBytesLE (← env.getBlob? a).data))
  | .ofInt a => do some (.ofInt (← deserIntBlob (← env.getBlob? a)))
  | .ofSyntax a => do
    let bytes ← env.getBlob? a
    let (syn, _) ← deserSyntax env ⟨bytes, 0⟩
    some (.ofSyntax syn)

/-- Resolve an Ixon KVMap to Lean-level MData pairs. Unresolvable entries
    are dropped (Rust `filter_map` parity). -/
def resolveKVMap (env : Env) (kvm : KVMap) : Array (Ix.Name × Ix.DataValue) :=
  kvm.filterMap fun (addr, dv) => do
    let name ← env.names[addr]?
    let resolved ← resolveDataValue env dv
    some (name, resolved)

/-! ## Raw FFI Types for Env -/

/-- Raw FFI structure for a constant: Address → Constant.
    Array-based version for FFI compatibility (no HashMap). -/
structure RawConst where
  addr : Address
  const : Constant
  deriving Repr, Inhabited, BEq

/-- Raw FFI structure for a named entry: Ix.Name → (Address, ConstantMeta).
    Array-based version for FFI compatibility (no HashMap). -/
structure RawNamed where
  name : Ix.Name
  addr : Address
  constMeta : ConstantMeta
  /-- Pre-aux_gen (address, metadata) for rewritten constants (mirrors
      `Named.original`) — without it, the FFI env value path would drop
      the §5 original edges that the pure parser preserves. -/
  original : Option (Address × ConstantMeta) := none
  /-- Per-name reducibility hints (mirrors `Named.hints`). -/
  hints : Option Lean.ReducibilityHints := none
  deriving Repr, Inhabited, BEq

/-- Raw FFI structure for a blob: Address → ByteArray.
    Array-based version for FFI compatibility (no HashMap). -/
structure RawBlob where
  addr : Address
  bytes : ByteArray
  deriving Repr, Inhabited, BEq

/-- Raw FFI structure for a commitment: Address → Comm.
    Array-based version for FFI compatibility (no HashMap). -/
structure RawComm where
  addr : Address
  comm : Comm
  deriving Repr, Inhabited, BEq

/-- Raw FFI name entry: address → Ix.Name mapping.
    Used to transfer the full names table across FFI. -/
structure RawNameEntry where
  addr : Address
  name : Ix.Name
  deriving Repr, Inhabited, BEq

/-- Raw FFI environment structure using arrays instead of HashMaps.
    This is the array-based equivalent of `Env` for FFI compatibility.
    Field order matters: the Rust mirror (`LeanIxonRawEnv`) addresses
    constructor slots positionally (0-8). -/
structure RawEnv where
  consts : Array RawConst
  named : Array RawNamed
  blobs : Array RawBlob
  comms : Array RawComm
  names : Array RawNameEntry := #[]
  /-- Bundle root (`Env.main`). -/
  main : Option Address := none
  /-- Bundle trust boundary (`Env.assumptions`), sorted ascending. -/
  assumptions : Array Address := #[]
  /-- Explicit reducibility hints (`Env.anonHints`), sorted by address. -/
  anonHints : Array (Address × Lean.ReducibilityHints) := #[]
  roleBinding : Option RoleBinding := none
  deriving Repr, Inhabited, BEq

namespace RawEnv

/-- Recursively add all name components to the names map.
    BinderContract Ix.Name.getHash for address computation. -/
partial def addNameComponents (names : Std.HashMap Address Ix.Name) (name : Ix.Name) : Std.HashMap Address Ix.Name :=
  let addr := name.getHash
  if names.contains addr then names
  else
    let names := names.insert addr name
    match name with
    | .anonymous _ => names
    | .str parent _ _ => addNameComponents names parent
    | .num parent _ _ => addNameComponents names parent

/-- Recursively add all name components to the names map AND store string components as blobs.
    This matches Rust's behavior for deduplication of string data. -/
partial def addNameComponentsWithBlobs
    (names : Std.HashMap Address Ix.Name)
    (blobs : Std.HashMap Address ByteArray)
    (name : Ix.Name)
    : Std.HashMap Address Ix.Name × Std.HashMap Address ByteArray :=
  let addr := name.getHash
  if names.contains addr then (names, blobs)
  else
    let names := names.insert addr name
    match name with
    | .anonymous _ => (names, blobs)
    | .str parent s _ =>
      -- Store string component as blob for deduplication
      let strBytes := s.toUTF8
      let strAddr := Address.admissionHash strBytes
      let blobs := blobs.insert strAddr strBytes
      addNameComponentsWithBlobs names blobs parent
    | .num parent _ _ =>
      addNameComponentsWithBlobs names blobs parent

/-- Convert RawEnv to Env with HashMaps.
    This is done on the Lean side for correct hash function usage. -/
def toEnv (raw : RawEnv) : Env := Id.run do
  let mut env : Env := {}
  for ⟨addr, const⟩ in raw.consts do
    env := env.storeConst addr const
  -- Load the full names table (includes binder names, level params, etc.)
  -- Use addNameComponents to store at canonical addresses (name.getHash)
  -- and ensure all parent components are present for topological consistency.
  for ⟨_, name⟩ in raw.names do
    env := { env with names := addNameComponents env.names name }
  for ⟨name, addr, constMeta, original, hints⟩ in raw.named do
    -- Also add name components for indexed serialization
    env := { env with names := addNameComponents env.names name }
    env := env.registerName name { addr, constMeta, original, hints }
  for ⟨addr, bytes⟩ in raw.blobs do
    env := { env with blobs := env.blobs.insert addr bytes }
  for ⟨addr, comm⟩ in raw.comms do
    env := env.storeComm addr comm
  return { env with
    main := raw.main
    assumptions := raw.assumptions.foldl (·.insert ·) {}
    anonHints := raw.anonHints.foldl (fun m (a, h) => m.insert a h) {}
    roleBinding := raw.roleBinding }

end RawEnv

/-! ## Env Serialization -/

/-- Tight recursive byte-loop comparison for `addrLt` (zero `Range` or `Ordering`
    allocation; agrees identically with `Address.cmpBytes a b == .lt`). -/
private def addrLtBytesLoop (x y : @& ByteArray) (i n : Nat) : Bool :=
  if _ : i < n then
    let xi := x[i]!
    let yi := y[i]!
    if xi < yi then true
    else if yi < xi then false
    else addrLtBytesLoop x y (i + 1) n
  else
    x.size < y.size
termination_by n - i

/-- The section order of the env writer: ascending address bytes, the order
    of `Ord Address` (lexicographic over the hash bytes). -/
@[inline] def addrLt (a b : @& Address) : Bool :=
  let x := a.hash
  let y := b.hash
  addrLtBytesLoop x y 0 (Nat.min x.size y.size)

/-- Fast total zero-filled `ByteArray` builder via `O(log n)` doubling appends
    (avoids intermediate boxed `Array UInt8` allocation). -/
private def zeroByteArray (n : Nat) : ByteArray := Id.run do
  if n == 0 then return ByteArray.empty
  let mut b := ByteArray.emptyWithCapacity n
  let initLen := Nat.min n 64
  for _ in [:initLen] do b := b.push 0
  for _ in [:32] do
    if b.size * 2 ≤ n then
      b := b ++ b
    else
      break
  if b.size < n then
    b := b ++ b.extract 0 (n - b.size)
  return b

/-- Lock-free, zero-allocation open-addressed hash table mapping 64-byte `Address`
    keys (held in an immutable backing `Array (Address × β)`) to their `UInt32`
    array index. Slots are stored as unboxed LE `UInt32` values (`0` = empty,
    `idx + 1` = entry at `idx`) inside a `ByteArray`, so parallel `Task.spawn`
    workers probe it with zero heap allocations and zero atomic RC contention. -/
structure FlatPairTable (β : Type) where
  pairs : Array (Address × β)
  slots : ByteArray
  mask : Nat
  deriving Inhabited

namespace FlatPairTable

def NOT_FOUND : UInt64 := 0xFFFFFFFFFFFFFFFF

@[inline] def readSlot (slots : @& ByteArray) (slotIdx : Nat) : UInt32 :=
  let o := slotIdx <<< 2
  (slots[o]!).toUInt32
    ||| ((slots[o + 1]!).toUInt32 <<< 8)
    ||| ((slots[o + 2]!).toUInt32 <<< 16)
    ||| ((slots[o + 3]!).toUInt32 <<< 24)

@[inline] def writeSlot (slots : ByteArray) (slotIdx : Nat) (v : UInt32) : ByteArray :=
  let o := slotIdx <<< 2
  (((slots.set! o v.toUInt8).set! (o + 1) (v >>> 8).toUInt8).set! (o + 2) (v >>> 16).toUInt8).set! (o + 3) (v >>> 24).toUInt8

@[inline] def hashSlot (a : @& Address) (mask : Nat) : Nat :=
  let h := hash a
  let folded := h ^^^ (h >>> 32)
  let mixed := folded ^^^ (folded >>> 16)
  mixed.toNat &&& mask

private def probeLoop {β : Type} (pairs : @& Array (Address × β)) (slots : @& ByteArray)
    (mask : Nat) (a : @& Address) (p : Nat) : Nat → UInt64
  | 0 => NOT_FOUND
  | fuel + 1 =>
    let cur := readSlot slots p
    if cur == 0 then NOT_FOUND
    else
      let idx := (cur - 1).toNat
      if h : idx < pairs.size then
        if pairs[idx].1 == a then idx.toUInt64
        else probeLoop pairs slots mask a ((p + 1) &&& mask) fuel
      else NOT_FOUND

@[inline] def getIdxOrMax {β : Type} (t : @& FlatPairTable β) (a : @& Address) : UInt64 :=
  if t.slots.size == 0 then NOT_FOUND
  else probeLoop t.pairs t.slots t.mask a (hashSlot a t.mask) (t.mask + 1)

def insertAt {β : Type} (pairs : @& Array (Address × β)) (slots : ByteArray) (mask : Nat)
    (addr : @& Address) (idxPlus1 : UInt32) : ByteArray := Id.run do
  let mut slots := slots
  let mut p := hashSlot addr mask
  for _ in [:mask + 1] do
    let cur := readSlot slots p
    if cur == 0 then
      slots := writeSlot slots p idxPlus1
      break
    else
      let i := (cur - 1).toNat
      if h : i < pairs.size then
        if pairs[i].1 == addr then
          slots := writeSlot slots p idxPlus1
          break
      p := (p + 1) &&& mask
  return slots

def rehash {β : Type} (pairs : @& Array (Address × β)) (newNumSlots : Nat) : ByteArray × Nat := Id.run do
  let mask := newNumSlots - 1
  let mut slots := zeroByteArray (newNumSlots * 4)
  for h : i in [:pairs.size] do
    slots := insertAt pairs slots mask pairs[i].1 (i + 1).toUInt32
  return (slots, mask)

def build {β : Type} (pairs : Array (Address × β)) : FlatPairTable β :=
  let n := pairs.size
  if n == 0 || n + 1 ≥ UInt32.size then
    { pairs := #[], slots := ByteArray.empty, mask := 0 }
  else
    let numSlots := Nat.max 16 (Nat.nextPowerOfTwo (n * 2))
    let (slots, mask) := rehash pairs numSlots
    { pairs, slots, mask }

end FlatPairTable

/-- Lock-free open-addressed hash table over a flat `Array Address` (e.g. §4 `nameRev`). -/
structure FlatAddrTable where
  addrs : Array Address
  slots : ByteArray
  mask : Nat
  deriving Inhabited

namespace FlatAddrTable

private def probeLoop (addrs : @& Array Address) (slots : @& ByteArray)
    (mask : Nat) (a : @& Address) (p : Nat) : Nat → UInt64
  | 0 => FlatPairTable.NOT_FOUND
  | fuel + 1 =>
    let cur := FlatPairTable.readSlot slots p
    if cur == 0 then FlatPairTable.NOT_FOUND
    else
      let idx := (cur - 1).toNat
      if h : idx < addrs.size then
        if addrs[idx] == a then idx.toUInt64
        else probeLoop addrs slots mask a ((p + 1) &&& mask) fuel
      else FlatPairTable.NOT_FOUND

@[inline] def getIdxOrMax (t : @& FlatAddrTable) (a : @& Address) : UInt64 :=
  if t.slots.size == 0 then FlatPairTable.NOT_FOUND
  else probeLoop t.addrs t.slots t.mask a (FlatPairTable.hashSlot a t.mask) (t.mask + 1)

def build (addrs : Array Address) : FlatAddrTable := Id.run do
  let n := addrs.size
  if n == 0 || n + 1 ≥ UInt32.size then
    return { addrs := #[], slots := ByteArray.empty, mask := 0 }
  let numSlots := Nat.max 16 (Nat.nextPowerOfTwo (n * 2))
  let mask := numSlots - 1
  let mut slots := zeroByteArray (numSlots * 4)
  for h : i in [:n] do
    let a := addrs[i]
    let mut p := FlatPairTable.hashSlot a mask
    for _ in [:numSlots] do
      let cur := FlatPairTable.readSlot slots p
      if cur == 0 then
        slots := FlatPairTable.writeSlot slots p (i + 1).toUInt32
        break
      else
        let j := (cur - 1).toNat
        if hj : j < n then
          if addrs[j] == a then
            slots := FlatPairTable.writeSlot slots p (i + 1).toUInt32
            break
        p := (p + 1) &&& mask
  return { addrs, slots, mask }

end FlatAddrTable

/-- Parallel 256-bucket sort by byte 0 of `Address.hash` across 32 tasks for
    large arrays (`size ≥ 8192`); falls back to sequential `Array.qsort` on
    smaller arrays. Since `addrLt` compares `Address.hash` lexicographically
    byte-by-byte starting at byte 0, every non-empty address in bucket `b₁` is
    strictly `<` every non-empty address in bucket `b₂` when `b₁ < b₂`. -/
@[inline] def qsortByAddrPar (arr : Array α) (addrOf : α → Address) (lt : α → α → Bool) : Array α :=
  if arr.size < 8192 then
    arr.qsort lt
  else Id.run do
    let initCap := arr.size / 224 + 8
    let mut buckets : Array (Array α) := (Array.range 256).map fun _ => Array.emptyWithCapacity initCap
    for x in arr do
      let h := (addrOf x).hash
      if h.size == 0 then
        return arr.qsort lt
      let b := (h.get! 0).toNat
      buckets := buckets.modify b (·.push x)
    let tasks := (Array.range 32).map fun t =>
      let b0 := buckets[t * 8]!
      let b1 := buckets[t * 8 + 1]!
      let b2 := buckets[t * 8 + 2]!
      let b3 := buckets[t * 8 + 3]!
      let b4 := buckets[t * 8 + 4]!
      let b5 := buckets[t * 8 + 5]!
      let b6 := buckets[t * 8 + 6]!
      let b7 := buckets[t * 8 + 7]!
      Task.spawn fun _ => Id.run do
        let cap := b0.size + b1.size + b2.size + b3.size + b4.size + b5.size + b6.size + b7.size
        let mut part := Array.emptyWithCapacity cap
        part := part ++ b0.qsort lt
        part := part ++ b1.qsort lt
        part := part ++ b2.qsort lt
        part := part ++ b3.qsort lt
        part := part ++ b4.qsort lt
        part := part ++ b5.qsort lt
        part := part ++ b6.qsort lt
        part := part ++ b7.qsort lt
        return part
    let mut out := Array.emptyWithCapacity arr.size
    for t in tasks do
      out := out ++ t.get
    return out

namespace Env

/-- Convert Env with HashMaps to RawEnv with Arrays for FFI.
    Includes the full names table for round-trip fidelity. The
    set-shaped bundle fields are sorted so the transfer is
    deterministic (matches Rust `ixon_env_to_decoded`). -/
def toRawEnv (env : Env) : RawEnv := {
  consts := env.consts.toArray.map fun (addr, lc) =>
    { addr, const := lc.get?.getD default }
  named := env.named.toArray.map fun (name, n) =>
    { name, addr := n.addr, constMeta := n.constMeta,
      original := n.original, hints := n.hints }
  blobs := env.blobs.toArray.map fun (addr, bytes) => { addr, bytes }
  comms := env.comms.toArray.map fun (addr, comm) => { addr, comm }
  names := env.names.toArray.map fun (addr, name) => { addr, name }
  main := env.main
  assumptions := env.assumptions.toArray.qsort addrLt
  anonHints := env.anonHints.toArray.qsort fun a b => addrLt a.1 b.1
  roleBinding := env.roleBinding
}

/-- TagN (`f = 4`) header flag for Env (0xE). -/
def FLAG : UInt8 := 0xE

/-- Checked object/claim/proof/catalog grammar; unchanged by unchecked data. -/
def CHECKED_FORMAT_VERSION : UInt8 := 4
def LEGACY_ENV_VERSION : UInt64 := 4
/-- The role-bound envelope: the version-4 body after a role-binding header. -/
def BINDING_ENV_VERSION : UInt64 := 5
/-- Compatibility alias for the original envelope, not the selected writer version. -/
def VERSION : UInt64 := LEGACY_ENV_VERSION
def OBJECT_FORMAT : UInt8 := CHECKED_FORMAT_VERSION

/-- An environment without a role binding keeps the version-4 envelope. -/
def envelopeVersion (env : Env) : UInt64 :=
  if env.roleBinding.isSome then BINDING_ENV_VERSION else LEGACY_ENV_VERSION

def supportedEnvelopeVersion (version : UInt64) : Bool :=
  version == LEGACY_ENV_VERSION || version == BINDING_ENV_VERSION

/-- Authenticate the raw pair without interpreting its role-table payload. -/
def checkBinding (binding : RoleBinding) : Except String Unit := do
  unless Address.admissionHash binding.bytes == binding.address do
    throw s!"role binding: bytes hash mismatch for {binding.address}"

def putBindingHeader (binding : Option RoleBinding) : PutM Unit := do
  if let some binding := binding then
    Serialize.put binding.address
    putTagN 0 0 binding.bytes.size.toUInt64
    putBytes binding.bytes

def getBindingHeader (version : UInt64) : GetM (Option RoleBinding) := do
  if version != BINDING_ENV_VERSION then return none
  let address : Address ← Serialize.get
  let length := (← getTagN 0).value.toNat
  let bytes ← getBytes length
  let binding : RoleBinding := ⟨address, bytes⟩
  if let .error e := checkBinding binding then throw e
  return some binding

/-- Serialize a name component (references parent by address).
    Format: tag (1 byte) + parent_addr (32 bytes) + data -/
def putNameComponent (name : Ix.Name) : PutM Unit := do
  match name with
  | .anonymous _ => putU8 0
  | .str parent s _ =>
    putU8 1
    Serialize.put parent.getHash
    putTagN 0 0 s.utf8ByteSize.toUInt64
    putBytes s.toUTF8
  | .num parent n _ =>
    putU8 2
    Serialize.put parent.getHash
    let bytes := ByteArray.mk (Nat.toBytesLE n)
    putTagN 0 0 bytes.size.toUInt64
    putBytes bytes

/-- Deserialize a name component using a lookup table for parents. -/
def getNameComponent (namesLookup : Std.HashMap Address Ix.Name) : GetM Ix.Name := do
  let tag ← getU8
  match tag with
  | 0 => pure Ix.Name.mkAnon
  | 1 =>
    let parentAddr ← Serialize.get
    let parent ← match namesLookup.get? parentAddr with
      | some p => pure p
      | none => throw s!"getNameComponent: missing parent address {reprStr (toString parentAddr)}"
    let len := (← getTagN 0).value.toNat
    let sBytes ← getBytes len
    match String.fromUTF8? sBytes with
    | some s => pure (Ix.Name.mkStr parent s)
    | none => throw "getNameComponent: invalid UTF-8"
  | 2 =>
    let parentAddr ← Serialize.get
    let parent ← match namesLookup.get? parentAddr with
      | some p => pure p
      | none => throw s!"getNameComponent: missing parent address {reprStr (toString parentAddr)}"
    let len := (← getTagN 0).value.toNat
    let nBytes ← getBytes len
    pure (Ix.Name.mkNat parent (Nat.fromBytesLE nBytes.data))
  | t => throw s!"getNameComponent: invalid tag {t}"

/-- DFS post-order visit for `topologicalSortNames`: visits `name`'s parent
    before inserting `name`, terminating structurally on `name`. -/
def topologicalSortVisit (name : Ix.Name) (nameIdx : NameIndex)
    (result : Array (Address × Ix.Name)) : NameIndex × Array (Address × Ix.Name) :=
  let addr := name.getHash
  if nameIdx.contains addr then (nameIdx, result)
  else
    -- Visit parent first
    let (nameIdx, result) := match name with
      | .anonymous _ => (nameIdx, result)
      | .str parent _ _ => topologicalSortVisit parent nameIdx result
      | .num parent _ _ => topologicalSortVisit parent nameIdx result
    let nameIdx := nameIdx.insert addr result.size.toUInt64
    let result := result.push (addr, name)
    (nameIdx, result)
termination_by name

/-- Topologically sort names so parents come before children, building the §4
    name address → index table (`NameIndex`) directly during the traversal. -/
def topologicalSortNames (names : Std.HashMap Address Ix.Name) :
    Array (Address × Ix.Name) × NameIndex :=
  -- DFS topological sort: visit parent before child
  -- This matches the Rust implementation
  let anonAddr := Ix.Name.mkAnon.getHash
  -- Include the anonymous name first so it gets index 0 in the name
  -- index (arena nodes frequently reference it as a binder name).
  -- Matches Rust `topological_sort_names`, which emits it explicitly —
  -- required for byte-identical writer output across the mirrors.
  let initIdx : NameIndex :=
    (Std.HashMap.emptyWithCapacity (names.size + 1)).insert anonAddr 0
  let initResult : Array (Address × Ix.Name) :=
    (Array.emptyWithCapacity (names.size + 1)).push (anonAddr, Ix.Name.mkAnon)
  -- Sort names by address before iterating to ensure deterministic DFS order
  let sortedEntries := qsortByAddrPar names.toArray (·.1) fun a b => addrLt a.1 b.1
  let (nameIdx, result) := sortedEntries.foldl (init := (initIdx, initResult)) fun (nameIdx, result) (_, name) =>
    topologicalSortVisit name nameIdx result
  (result, nameIdx)

/-- Structural DFS post-order visit directly into a flat unboxed `ByteArray`
    open-addressed table (exact same traversal order as `topologicalSortVisit`,
    avoiding 700k–2.5M `AssocList.cons` and boxed `UInt64` allocations). -/
private def topologicalSortVisitFlat (name : Ix.Name)
    (slots : ByteArray) (mask : Nat) (result : Array (Address × Ix.Name)) :
    ByteArray × Nat × Array (Address × Ix.Name) :=
  let addr := name.getHash
  if FlatPairTable.probeLoop result slots mask addr (FlatPairTable.hashSlot addr mask) (mask + 1) !=
      FlatPairTable.NOT_FOUND then
    (slots, mask, result)
  else
    let (slots, mask, result) := match name with
      | .anonymous _ => (slots, mask, result)
      | .str parent _ _ => topologicalSortVisitFlat parent slots mask result
      | .num parent _ _ => topologicalSortVisitFlat parent slots mask result
    let (slots, mask) :=
      if (result.size + 1) * 4 ≥ (mask + 1) * 3 then
        FlatPairTable.rehash result ((mask + 1) * 2)
      else
        (slots, mask)
    let idx := result.size
    let result := result.push (addr, name)
    let slots := FlatPairTable.insertAt result slots mask addr (idx + 1).toUInt32
    (slots, mask, result)
termination_by name

/-- Fast topological sort of names producing the exact same `Array (Address × Ix.Name)`
    as `topologicalSortNames` paired with a lock-free `FlatPairTable` (or falling back
    to `Std.HashMap` if `names.size` ever approached `2^32`). -/
private def topologicalSortNamesFlat (names : Std.HashMap Address Ix.Name) :
    Array (Address × Ix.Name) × Option (FlatPairTable Ix.Name) × Option NameIndex :=
  if names.size + 2 ≥ UInt32.size then
    let (res, idx) := topologicalSortNames names
    (res, none, some idx)
  else
    let anonAddr := Ix.Name.mkAnon.getHash
    let numSlots := Nat.max 16 (Nat.nextPowerOfTwo ((names.size + 1) * 2))
    let mask := numSlots - 1
    let initResult : Array (Address × Ix.Name) :=
      (Array.emptyWithCapacity (names.size + 1)).push (anonAddr, Ix.Name.mkAnon)
    let initSlots := FlatPairTable.writeSlot (zeroByteArray (numSlots * 4))
      (FlatPairTable.hashSlot anonAddr mask) 1
    let sortedEntries := qsortByAddrPar names.toArray (·.1) fun a b => addrLt a.1 b.1
    let (slots, mask, result) := sortedEntries.foldl (init := (initSlots, mask, initResult))
      fun (slots, mask, result) (_, name) =>
        topologicalSortVisitFlat name slots mask result
    if result.size + 1 ≥ UInt32.size then
      let (res, idx) := topologicalSortNames names
      (res, none, some idx)
    else
      (result, some { pairs := result, slots, mask }, none)

/-- Run a `PutM` writer on a pre-allocated buffer of capacity `cap`. -/
@[inline] def runPutWithCapacity (cap : Nat) (p : PutM Unit) : ByteArray :=
  (p.run (ByteArray.emptyWithCapacity cap)).2

@[inline] private def putIdxFlat (addr : @& Address) (tbl : @& FlatPairTable Ix.Name)
    (anonAddr : @& Address) : PutM Unit :=
  if addr == anonAddr then
    putU8I 0
  else
    let i := tbl.getIdxOrMax addr
    putTag0 (if i == FlatPairTable.NOT_FOUND then 0 else i)

@[inline] private def putIdxVecFlat (addrs : @& Array Address)
    (tbl : @& FlatPairTable Ix.Name) (anonAddr : @& Address) : PutM Unit := do
  putTag0 addrs.size.toUInt64
  for a in addrs do putIdxFlat a tbl anonAddr

@[inline] private def putDataValueFlat (dv : DataValue)
    (tbl : @& FlatPairTable Ix.Name) (anonAddr : @& Address) : PutM Unit := do
  match dv with
  | .ofString a => putU8I 0; putBytes a.hash
  | .ofBool b => putU8I 1; putU8I (if b then 1 else 0)
  | .ofName a => putU8I 2; putIdxFlat a tbl anonAddr
  | .ofNat a => putU8I 3; putBytes a.hash
  | .ofInt a => putU8I 4; putBytes a.hash
  | .ofSyntax a => putU8I 5; putBytes a.hash

private def putKVMapFlat (kvmap : @& KVMap)
    (tbl : @& FlatPairTable Ix.Name) (anonAddr : @& Address) : PutM Unit := do
  putTag0 kvmap.size.toUInt64
  for (k, v) in kvmap do
    putIdxFlat k tbl anonAddr
    putDataValueFlat v tbl anonAddr

private def putMdataStackFlat (mdata : @& Array KVMap)
    (tbl : @& FlatPairTable Ix.Name) (anonAddr : @& Address) : PutM Unit := do
  putTag0 mdata.size.toUInt64
  for kv in mdata do putKVMapFlat kv tbl anonAddr

@[inline] private def putExprMetaNodeFlat (em : ExprMetaData) (i : Nat) (mask : UInt8)
    (tbl : @& FlatPairTable Ix.Name) (anonAddr : @& Address) : PutM Unit := do
  let slot (s : UInt8) (c : UInt64) : PutM Unit :=
    if mask &&& ((1 : UInt8) <<< s) == 0 then putTag0 (i.toUInt64 - 1 - c) else pure ()
  match em with
  | .leaf => putU8I 0
  | .app f a =>
    putU8I (exprMetaTag 1 mask)
    slot 0 f
    slot 1 a
  | .binder name info tyChild bodyChild =>
    let kind : UInt8 := 2 + match info with
      | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3
    putU8I (exprMetaTag kind mask)
    putIdxFlat name tbl anonAddr
    slot 0 tyChild
    slot 1 bodyChild
  | .letBinder name tyChild valChild bodyChild =>
    putU8I (exprMetaTag 6 mask)
    putIdxFlat name tbl anonAddr
    slot 0 tyChild
    slot 1 valChild
    slot 2 bodyChild
  | .ref name =>
    putU8I (exprMetaTag 7 0)
    putIdxFlat name tbl anonAddr
  | .prj structName child =>
    putU8I (exprMetaTag 8 mask)
    putIdxFlat structName tbl anonAddr
    slot 0 child
  | .mdata mdata child =>
    putU8I (exprMetaTag 9 mask)
    putMdataStackFlat mdata tbl anonAddr
    slot 0 child

private def putExprMetaArenaFlat (arena : @& ExprMetaArena)
    (tbl : @& FlatPairTable Ix.Name) (anonAddr : @& Address) : PutM Unit := do
  let n := arena.nodes.size
  putTag0 n.toUInt64
  let mut lo : Array Nat := Array.emptyWithCapacity n
  for h : i in [:n] do
    let node := arena.nodes[i]
    let (mask, top) := exprMetaImplicitMask node i lo
    putExprMetaNodeFlat node i mask tbl anonAddr
    lo := lo.push top

private def putConstantMetaInfoFlat (cm : ConstantMetaInfo)
    (tbl : @& FlatPairTable Ix.Name) (anonAddr : @& Address) : PutM Unit := do
  match cm with
  | .empty => putU8I 255
  | .defn name lvls all ctx arena typeRoot valueRoot =>
    putU8I 0
    putIdxFlat name tbl anonAddr
    putIdxVecFlat lvls tbl anonAddr
    putIdxVecFlat all tbl anonAddr
    putIdxVecFlat ctx tbl anonAddr
    putExprMetaArenaFlat arena tbl anonAddr
    putTag0 typeRoot
    putTag0 valueRoot
  | .axio name lvls arena typeRoot =>
    putU8I 1
    putIdxFlat name tbl anonAddr
    putIdxVecFlat lvls tbl anonAddr
    putExprMetaArenaFlat arena tbl anonAddr
    putTag0 typeRoot
  | .quot name lvls arena typeRoot =>
    putU8I 2
    putIdxFlat name tbl anonAddr
    putIdxVecFlat lvls tbl anonAddr
    putExprMetaArenaFlat arena tbl anonAddr
    putTag0 typeRoot
  | .indc name lvls ctors all ctx arena typeRoot =>
    putU8I 3
    putIdxFlat name tbl anonAddr
    putIdxVecFlat lvls tbl anonAddr
    putIdxVecFlat ctors tbl anonAddr
    putIdxVecFlat all tbl anonAddr
    putIdxVecFlat ctx tbl anonAddr
    putExprMetaArenaFlat arena tbl anonAddr
    putTag0 typeRoot
  | .ctor name lvls induct arena typeRoot =>
    putU8I 4
    putIdxFlat name tbl anonAddr
    putIdxVecFlat lvls tbl anonAddr
    putIdxFlat induct tbl anonAddr
    putExprMetaArenaFlat arena tbl anonAddr
    putTag0 typeRoot
  | .recr name lvls rules all ctx arena typeRoot ruleRoots =>
    putU8I 5
    putIdxFlat name tbl anonAddr
    putIdxVecFlat lvls tbl anonAddr
    putIdxVecFlat rules tbl anonAddr
    putIdxVecFlat all tbl anonAddr
    putIdxVecFlat ctx tbl anonAddr
    putExprMetaArenaFlat arena tbl anonAddr
    putTag0 typeRoot
    putTag0 ruleRoots.size.toUInt64
    for r in ruleRoots do putTag0 r
  | .muts all auxLayout =>
    putU8I 6
    putTag0 all.size.toUInt64
    for cls in all do
      putIdxVecFlat cls tbl anonAddr
    match auxLayout with
    | none => putU8I 0
    | some layout =>
      putU8I 1
      putTag0 layout.perm.size.toUInt64
      for p in layout.perm do putTag0 p
      putTag0 layout.sourceCtorCounts.size.toUInt64
      for c in layout.sourceCtorCounts do putTag0 c
      let evaporated := if layout.evaporated.isEmpty && !layout.perm.isEmpty
        then Array.replicate layout.perm.size 0 else layout.evaporated
      putTag0 evaporated.size.toUInt64
      for b in evaporated do putU8I (if b != 0 then 1 else 0)

private def putConstantMetaFlat (cm : ConstantMeta)
    (tbl : @& FlatPairTable Ix.Name) (anonAddr : @& Address) : PutM Unit := do
  putConstantMetaInfoFlat cm.info tbl anonAddr
  putTag0 cm.metaSharing.size.toUInt64
  for e in cm.metaSharing do putExpr e
  putTag0 cm.metaRefs.size.toUInt64
  for a in cm.metaRefs do putBytes a.hash
  putTag0 cm.metaUnivs.size.toUInt64
  for u in cm.metaUnivs do putUniv u
  putTag0 cm.univPatches.size.toUInt64
  for p in cm.univPatches do
    putTag0 p.arenaIdx
    putTag0 p.univIdxs.size.toUInt64
    for i in p.univIdxs do putTag0 i

@[inline] private def estimateMetaBytes (cm : ConstantMeta) : Nat :=
  cm.info.exprMetaCount * 4 + cm.metaRefs.size * 64 + cm.metaSharing.size * 16 +
    cm.metaUnivs.size * 4 + cm.univPatches.size * 8 + 64

/-- Single-pass, lock-free §5 entry writer using `FlatPairTable` (produces
    bit-identical bytes to `putNamedEntries` while halving name-table lookups
    and eliminating atomic RC contention across worker threads). -/
private def putNamedEntriesFast (named : Array (Ix.Name × Named)) (lo hi : Nat)
    (nameTbl : FlatPairTable Ix.Name) (constTbl : FlatPairTable LazyConstant) :
    ExceptT String PutM Unit := do
  -- Per-worker unshared copy of anonymous hash avoids shared RC traffic on hot index 0.
  let anonHash := Ix.Name.mkAnon.getHash.hash
  let localAnon : Address := ⟨anonHash.extract 0 anonHash.size⟩
  let hi := Nat.min hi named.size
  for i in [lo:hi] do
    let (name, namedEntry) := named[i]!
    let nh := name.getHash
    let nIdx := nameTbl.getIdxOrMax nh
    if nIdx == FlatPairTable.NOT_FOUND then
      throw s!"putEnv: named key {reprStr (toString nh)} \
               not present in the name table"
    putTag0 nIdx
    let cRank := constTbl.getIdxOrMax namedEntry.addr
    if cRank == FlatPairTable.NOT_FOUND then
      throw s!"putEnv: named entry constant \
               {reprStr (toString namedEntry.addr)} not present in \
               consts — named entries must reference stored constants"
    putTag0 cRank
    putFusedOptHint namedEntry.hints
    let est := estimateMetaBytes namedEntry.constMeta +
      match namedEntry.original with
      | none => 1
      | some (_, om) => 65 + estimateMetaBytes om
    let blob := runPutWithCapacity est do
      putConstantMetaFlat namedEntry.constMeta nameTbl localAnon
      match namedEntry.original with
      | none => putU8I 0
      | some (origAddr, origMeta) =>
        putU8I 1
        putBytes origAddr.hash
        putConstantMetaFlat origMeta nameTbl localAnon
    putTag0 blob.size.toUInt64
    putBytes blob

/-- §5 entries `named[lo:hi]`, exactly as `putEnv` writes them one after the
    other: the entry's §4 name index, its §2 constant rank, its exact hint,
    and its length-prefixed metadata blob. -/
def putNamedEntries (named : Array (Ix.Name × Named)) (lo hi : Nat)
    (nameIdx : NameIndex) (constIdx : Std.HashMap Address UInt64) :
    ExceptT String PutM Unit := do
  for (name, namedEntry) in named[lo:hi] do
    -- The name's stored hash is bytewise its §4 component address.
    match nameIdx.get? name.getHash with
    | none => throw s!"putEnv: named key {reprStr (toString name.getHash)} \
                       not present in the name table"
    | some i => putTagN 0 0 i
    match constIdx.get? namedEntry.addr with
    | none => throw s!"putEnv: named entry constant \
                       {reprStr (toString namedEntry.addr)} not present in \
                       consts — named entries must reference stored constants"
    | some rank => putTagN 0 0 rank
    putFusedOptHint namedEntry.hints
    -- Metadata blob: ConstantMeta + original as Option (0 = none,
    -- 1 = some(addr, meta)), length-prefixed, written directly without
    -- allocating a temporary ByteArray per entry and computing the arena
    -- implicit-slot masks once for both byte-size accounting and writing.
    let (constMasks, constBytes) := constantMetaMasksAndByteSize namedEntry.constMeta nameIdx
    match namedEntry.original with
    | none =>
      let blobLen := constBytes + 1
      putTagN 0 0 blobLen.toUInt64
      putConstantMetaWithMasks namedEntry.constMeta constMasks nameIdx
      putU8 0
    | some (origAddr, origMeta) =>
      let (origMasks, origBytes) := constantMetaMasksAndByteSize origMeta nameIdx
      let blobLen := constBytes + 1 + 64 + origBytes
      putTagN 0 0 blobLen.toUInt64
      putConstantMetaWithMasks namedEntry.constMeta constMasks nameIdx
      putU8 1
      Serialize.put origAddr
      putConstantMetaWithMasks origMeta origMasks nameIdx

/-- Entries per task when §5 is written in parallel (`putEnv`). -/
def namedChunk : Nat := 2048

/-- Build the §2 constant address → rank index from the sorted constants array. -/
def buildConstIdx (consts : Array (Address × LazyConstant)) : Std.HashMap Address UInt64 := Id.run do
  let mut acc := Std.HashMap.emptyWithCapacity consts.size
  for h : i in [:consts.size] do
    acc := acc.insert consts[i].1 i.toUInt64
  return acc

/-! `putEnv` (`spawnPutTasks` and `putSections`) encodes sections 1
(`blobsSection`), 2 (`encodeConstsChunk`), 4 (`encodeNamesSection`), 5
(`putNamedEntries`) and 6 (`commsSection`) on parallel tasks and writes their
bytes in section order: `putBytes` of a section's or chunk's bytes is the
output of its writes, so the bytes are those of writing the sections one after
the other. -/

private def encodeBlobsChunk (blobs : Array (Address × ByteArray)) (lo hi : Nat) : ByteArray :=
  let hi := Nat.min hi blobs.size
  let cap := Id.run do
    let mut c := 0
    for i in [lo:hi] do
      let sz := blobs[i]!.2.size
      c := c + 64 + tag0ByteSize sz.toUInt64 + sz
    return c
  runPutWithCapacity cap do
    for i in [lo:hi] do
      let (addr, bytes) := blobs[i]!
      putBytes addr.hash
      putTag0 bytes.size.toUInt64
      putBytes bytes

/-- Section 1: Blobs (Address -> bytes). -/
def blobsSection (env : Env) : ByteArray :=
  let blobs := qsortByAddrPar env.blobs.toArray (·.1) fun a b => addrLt a.1 b.1
  if blobs.size ≤ 4096 then
    let cap := blobs.foldl (fun acc (_, bytes) =>
      acc + 64 + tag0ByteSize bytes.size.toUInt64 + bytes.size) 9
    runPutWithCapacity cap do
      putTag0 blobs.size.toUInt64
      for (addr, bytes) in blobs do
        putBytes addr.hash
        putTag0 bytes.size.toUInt64
        putBytes bytes
  else
    let chunkSize := Nat.max 1024 ((blobs.size + 15) / 16)
    let numChunks := (blobs.size + chunkSize - 1) / chunkSize
    let tasks := (Array.range numChunks).map fun c => Task.spawn fun _ =>
      encodeBlobsChunk blobs (c * chunkSize) ((c + 1) * chunkSize)
    let chunks := tasks.map (·.get)
    let bodySize := chunks.foldl (fun acc ch => acc + ch.size) 0
    let cap := tag0ByteSize blobs.size.toUInt64 + bodySize
    runPutWithCapacity cap do
      putTag0 blobs.size.toUInt64
      for ch in chunks do putBytes ch

/-- Encode `consts[lo:hi]` for Section 2 (Address -> TagN-length-prefixed
    constant bytes, sorted by address). The TagN length sidecar is added at the
    env-section level so a lazy loader can slice each constant without parsing
    its header; the content address is `Address.hash` over the constant body
    alone (`serConstant`). -/
def encodeConstsChunk (consts : Array (Address × LazyConstant)) (lo hi : Nat) : ByteArray :=
  let hi := Nat.min hi consts.size
  let cap := Id.run do
    let mut c := 0
    for i in [lo:hi] do
      let len := consts[i]!.2.len
      c := c + 64 + tag0ByteSize len.toUInt64 + len
    return c
  runPutWithCapacity cap do
    for i in [lo:hi] do
      let (addr, lc) := consts[i]!
      putBytes addr.hash
      let bytes := lc.rawBytes
      putTag0 bytes.size.toUInt64
      putBytes bytes

@[inline] private def putNameComponentFast (name : Ix.Name) : PutM Unit := do
  match name with
  | .anonymous _ => putU8I 0
  | .str parent s _ =>
    putU8I 1
    putBytes parent.getHash.hash
    putTag0 s.utf8ByteSize.toUInt64
    putBytes s.toUTF8
  | .num parent n _ =>
    putU8I 2
    putBytes parent.getHash.hash
    let bytes := ByteArray.mk (Nat.toBytesLE n)
    putTag0 bytes.size.toUInt64
    putBytes bytes

private def encodeNamesChunk (sortedNames : Array (Address × Ix.Name)) (lo hi : Nat) : ByteArray :=
  let hi := Nat.min hi sortedNames.size
  let cap := Id.run do
    let mut c := 0
    for i in [lo:hi] do
      match sortedNames[i]!.2 with
      | .anonymous _ => c := c + 65
      | .str _ s _ =>
        let slen := s.utf8ByteSize
        c := c + 129 + tag0ByteSize slen.toUInt64 + slen
      | .num _ _ _ => c := c + 144
    return c
  runPutWithCapacity cap do
    for i in [lo:hi] do
      let (addr, name) := sortedNames[i]!
      putBytes addr.hash
      putNameComponentFast name

/-- Encode Section 4 (Names: Address -> Name component) from topologically
    sorted names (parents before children, ties broken by address). -/
def encodeNamesSection (sortedNames : Array (Address × Ix.Name)) : ByteArray :=
  if sortedNames.size ≤ 2048 then
    let cap := sortedNames.size * 140 + 9
    runPutWithCapacity cap do
      putTag0 sortedNames.size.toUInt64
      for (addr, name) in sortedNames do
        putBytes addr.hash
        putNameComponentFast name
  else
    let chunkSize := Nat.max 1024 ((sortedNames.size + 31) / 32)
    let numChunks := (sortedNames.size + chunkSize - 1) / chunkSize
    let tasks := (Array.range numChunks).map fun c => Task.spawn fun _ =>
      encodeNamesChunk sortedNames (c * chunkSize) ((c + 1) * chunkSize)
    let chunks := tasks.map (·.get)
    let bodySize := chunks.foldl (fun acc ch => acc + ch.size) 0
    let cap := tag0ByteSize sortedNames.size.toUInt64 + bodySize
    runPutWithCapacity cap do
      putTag0 sortedNames.size.toUInt64
      for ch in chunks do putBytes ch

/-- Section 6: Comms (Address -> Comm). -/
def commsSection (env : Env) : ByteArray :=
  let comms := qsortByAddrPar env.comms.toArray (·.1) fun a b => addrLt a.1 b.1
  let cap := comms.size * 192 + 9
  runPutWithCapacity cap do
    putTag0 comms.size.toUInt64
    for (addr, comm) in comms do
      putBytes addr.hash
      putComm comm

/-- Background tasks spawned by `putEnv` / `serEnv`. -/
structure PutTasks where
  constsSortTask : Task (Array (Address × LazyConstant))
  constsTasksTask : Task (Nat × Array (Task ByteArray))
  rootTask : Task Address
  constIdxTask : Task (Option (FlatPairTable LazyConstant) × Option (Std.HashMap Address UInt64))
  blobsTask : Task ByteArray
  commsTask : Task ByteArray
  sortedNamesTask : Task (Array (Address × Ix.Name) × Option (FlatPairTable Ix.Name) × Option NameIndex)
  namesBytesTask : Task ByteArray
  hintsSortTask : Task (Array (Address × Lean.ReducibilityHints))
  namedSortTask : Task (Array (Ix.Name × Named))
  namedTasksTask : Task (Nat × Array (Task (Except String ByteArray)))

/-- Spawn independent section encodings, index builders, and sorts in parallel. -/
@[noinline] def spawnPutTasks (env : Env) : PutTasks :=
  let constsSortTask := Task.spawn fun _ =>
    qsortByAddrPar env.consts.toArray (·.1) fun a b => addrLt a.1 b.1
  let constsTasksTask := Task.spawn fun _ =>
    let consts := constsSortTask.get
    let chunkSize := Nat.max 2048 ((consts.size + 31) / 32)
    let chunks := (consts.size + chunkSize - 1) / chunkSize
    let tasks := (Array.range chunks).map fun c => Task.spawn fun _ =>
      encodeConstsChunk consts (c * chunkSize) ((c + 1) * chunkSize)
    (consts.size, tasks)
  -- Canonical merkle root over consts addresses (matches Rust Env::put).
  -- Always 64 bytes: for empty const sets, the sentinel
  -- `Ix.Merkle.zeroAddress` is used.
  let rootTask := Task.spawn fun _ =>
    (Ix.Merkle.merkleRootCanonical (constsSortTask.get.map (·.1))).getD
      Ix.Merkle.zeroAddress
  let constIdxTask := Task.spawn fun _ =>
    let consts := constsSortTask.get
    if consts.size + 1 ≥ UInt32.size then
      (none, some (buildConstIdx consts))
    else
      (some (FlatPairTable.build consts), none)
  let blobsTask := Task.spawn fun _ => blobsSection env
  let commsTask := Task.spawn fun _ => commsSection env
  let sortedNamesTask := Task.spawn fun _ => topologicalSortNamesFlat env.names
  let namesBytesTask := Task.spawn fun _ => encodeNamesSection sortedNamesTask.get.1
  let hintsSortTask := Task.spawn fun _ =>
    qsortByAddrPar env.anonHints.toArray (·.1) fun a b => addrLt a.1 b.1
  let namedSortTask := Task.spawn fun _ =>
    qsortByAddrPar env.named.toArray (·.1.getHash) fun a b => addrLt a.1.getHash b.1.getHash
  -- The §5 entries are independent given the §4 and §2 indices: spawn balanced
  -- lock-free chunk tasks as soon as the sort and flat index tables finish, so
  -- §5 runs in parallel while `namesBytesTask` (§4) is encoding.
  let namedTasksTask := Task.spawn fun _ =>
    let named := namedSortTask.get
    let (_, nameTbl?, nameIdx?) := sortedNamesTask.get
    let (constTbl?, constIdx?) := constIdxTask.get
    let chunkSize := Nat.max 512 ((named.size + 63) / 64)
    let chunks := (named.size + chunkSize - 1) / chunkSize
    let tasks := match nameTbl?, constTbl? with
      | some nameTbl, some constTbl =>
        (Array.range chunks).map fun c => Task.spawn fun _ =>
          match ((putNamedEntriesFast named (c * chunkSize) ((c + 1) * chunkSize)
              nameTbl constTbl).run).run (ByteArray.emptyWithCapacity (chunkSize * 768)) with
          | (.ok _, bytes) => Except.ok bytes
          | (.error e, _) => Except.error e
      | _, _ =>
        let nameIdx := nameIdx?.getD (topologicalSortNames env.names).2
        let constIdx := constIdx?.getD (buildConstIdx constsSortTask.get)
        (Array.range chunks).map fun c => Task.spawn fun _ =>
          match ((putNamedEntries named (c * chunkSize) ((c + 1) * chunkSize) nameIdx
              constIdx).run).run (ByteArray.emptyWithCapacity (chunkSize * 768)) with
          | (.ok _, bytes) => Except.ok bytes
          | (.error e, _) => Except.error e
    (named.size, tasks)
  { constsSortTask, constsTasksTask, rootTask, constIdxTask, blobsTask, commsTask,
    sortedNamesTask, namesBytesTask, hintsSortTask, namedSortTask, namedTasksTask }

/-- Sections 1 to 6 of `putEnv`, sections 1, 2, 4 and 6 and the §3/§5 tasks
    from their tasks. Not inlined, so that `putEnv` starts every task before
    the first is read. -/
@[noinline] def putSections
    (blobsTask commsTask namesBytesTask : Task ByteArray)
    (constsTasksTask : Task (Nat × Array (Task ByteArray)))
    (constIdxTask : Task (Option (FlatPairTable LazyConstant) × Option (Std.HashMap Address UInt64)))
    (hintsSortTask : Task (Array (Address × Lean.ReducibilityHints)))
    (namedTasksTask : Task (Nat × Array (Task (Except String ByteArray)))) :
    ExceptT String PutM Unit := do
  putBytes blobsTask.get
  let (constsSize, constTasks) := constsTasksTask.get
  putTag0 constsSize.toUInt64
  for t in constTasks do
    putBytes t.get

  -- Section 3: anon_hints — the canonical hint channel for the
  -- anon/lazy readers, placed before the metadata sections so they can
  -- stop right after it. Serialized straight from `env.anonHints`, the
  -- single home for hints, as delta-coded §2 ranks + fused hints (the
  -- address sort is load-bearing: it makes the ranks strictly
  -- ascending). Matches Rust `Env::put`.
  let (constTbl?, constIdx?) := constIdxTask.get
  let hintPairs := hintsSortTask.get
  putTag0 hintPairs.size.toUInt64
  let mut prevRank : UInt64 := 0 -- rank + 1 of the previous entry
  match constTbl? with
  | some constTbl =>
    for (addr, hints) in hintPairs do
      let rank := constTbl.getIdxOrMax addr
      if rank == FlatPairTable.NOT_FOUND then
        throw s!"putEnv: anon_hints key {reprStr (toString addr)} not \
                 present in consts — hints must be keyed by stored \
                 constant addresses"
      putTag0 (rank + 1 - prevRank)
      putFusedHint hints
      prevRank := rank + 1
  | none =>
    let constIdx := constIdx?.getD {}
    for (addr, hints) in hintPairs do
      match constIdx.get? addr with
      | none => throw s!"putEnv: anon_hints key {reprStr (toString addr)} not \
                         present in consts — hints must be keyed by stored \
                         constant addresses"
      | some rank =>
        putTag0 (rank + 1 - prevRank)
        putFusedHint hints
        prevRank := rank + 1

  putBytes namesBytesTask.get

  -- Section 5: Named (name §4-index -> Named with metadata; the
  -- entry's constant is a §2 rank). Entry order stays ascending name
  -- hash. Each entry carries its EXACT per-name hint in the header,
  -- then a length-prefixed metadata blob so hint scanners can skip the
  -- bodies. `original` keeps a raw address: it can reference an
  -- assumed constant that is NOT stored in §2 (prune cut bundles).
  let (namedSize, tasks) := namedTasksTask.get
  putTag0 namedSize.toUInt64
  for t in tasks do
    match t.get with
    | .ok bytes => putBytes bytes
    | .error e => throw e

  putBytes commsTask.get

/-- Serialize an Env to bytes, with an optional unhashed §7 circuit-metadata
    section appended after §6 (`comms`).

    Runs in `ExceptT String PutM`: the §3/§5 sections key their entries
    by §2/§4 indices, so hints keyed outside `consts` or named entries
    referencing unstored constants/names are unrepresentable and must
    fail at write time (mirrors Rust `Env::put`). -/
def putEnv (env : Env) (tasks? : Option PutTasks := none)
    (circuitMeta? : Option CircuitMeta := none) : ExceptT String PutM Unit := do
  if let some binding := env.roleBinding then
    if let .error e := checkBinding binding then throw e
  putTagN 4 FLAG env.envelopeVersion

  let tasks := match tasks? with
    | some t => t
    | none => spawnPutTasks env

  Serialize.put tasks.rootTask.get

  -- Bundle header fields: main (Option, 0/1-tagged) + assumptions
  -- (strictly ascending address list). Matches Rust `Env::put`.
  match env.main with
  | none => putU8 0
  | some addr => do
    putU8 1
    Serialize.put addr
  let assumptions := env.assumptions.toArray.qsort addrLt
  putTagN 0 0 assumptions.size.toUInt64
  for addr in assumptions do
    Serialize.put addr
  putBindingHeader env.roleBinding
  putSections tasks.blobsTask tasks.commsTask tasks.namesBytesTask tasks.constsTasksTask
    tasks.constIdxTask tasks.hintsSortTask tasks.namedTasksTask
  if let some cm := circuitMeta? then
    CircuitMeta.putSection cm

/-- The most universe constructors one record's universes may expand to when the
    loaders below decode it: the host admission limit
    (`artifactLimits.maxRecordUnivNodes` in `Ix/Cli/CheckLeanCmd.lean`) and the
    Rust decoder's (`MAX_UNIV_NODES`). A successor run is stored as one count,
    so the production decoder would expand a few bytes to billions of nodes. -/
abbrev loadMaxUnivNodes : Nat := Ixon.loadMaxUnivNodes

/-- A §2 record for the loaders below: exactly its bytes, decoded under
    `loadMaxUnivNodes` (`Ixon.Bounded.deConstant`). -/
def deConstantLoaded (bytes : ByteArray) : Except String Constant :=
  Bounded.deConstant bytes.size loadMaxUnivNodes bytes

@[inline] private def getIdxFastAnon (rev : @& NameReverseIndex) (anon0 : Address) : GetM Address := do
  let i := (← getTag0Val).toNat
  if i == 0 then
    if 0 < rev.size then pure anon0
    else throw s!"invalid name index {i}, max {rev.size}"
  else if h : i < rev.size then
    pure rev[i]
  else
    throw s!"invalid name index {i}, max {rev.size}"

@[inline] private def getIdxVecFastAnon (rev : @& NameReverseIndex) (anon0 : Address) : GetM (Array Address) := do
  let len := (← getTag0Val).toNat
  let st ← get
  let cap := Nat.min len (st.bytes.size - st.idx)
  let mut v := Array.emptyWithCapacity cap
  for _ in [0:len] do
    v := v.push (← getIdxFastAnon rev anon0)
  pure v

@[inline] private def getDataValueFastAnon (rev : @& NameReverseIndex) (anon0 : Address) : GetM DataValue := do
  match ← getU8I with
  | 0 => .ofString <$> Serialize.get
  | 1 => .ofBool <$> Serialize.get
  | 2 => .ofName <$> getIdxFastAnon rev anon0
  | 3 => .ofNat <$> Serialize.get
  | 4 => .ofInt <$> Serialize.get
  | 5 => .ofSyntax <$> Serialize.get
  | x => throw s!"invalid DataValue tag {x}"

private def getKVMapFastAnon (rev : @& NameReverseIndex) (anon0 : Address) : GetM KVMap := do
  let len := (← getTag0Val).toNat
  let st ← get
  let cap := Nat.min len ((st.bytes.size - st.idx) / 2)
  let mut kvmap := Array.emptyWithCapacity cap
  for _ in [0:len] do
    let k ← getIdxFastAnon rev anon0
    let v ← getDataValueFastAnon rev anon0
    kvmap := kvmap.push (k, v)
  pure kvmap

private def getMdataStackFastAnon (rev : @& NameReverseIndex) (anon0 : Address) : GetM (Array KVMap) := do
  let len := (← getTag0Val).toNat
  let st ← get
  let cap := Nat.min len (st.bytes.size - st.idx)
  let mut mdata := Array.emptyWithCapacity cap
  for _ in [0:len] do
    mdata := mdata.push (← getKVMapFastAnon rev anon0)
  pure mdata

private def getExprMetaNodeAnon (rev : @& NameReverseIndex) (anon0 : Address)
    (i : Nat) (lo : @& Array Nat) : GetM (ExprMetaData × Nat) := do
  let tag ← getU8I
  let kind := (tag >>> 3).toNat
  let mask := tag &&& 7
  match kind with
  | 0 =>
    if mask != 0 then throw s!"invalid ExprMetaData tag {tag}"
    pure (.leaf, i)
  | 1 =>
    if mask ≥ 4 then throw s!"invalid ExprMetaData tag {tag}"
    let f ← if mask &&& 1 == 0 then getExprMetaRefFast i else pure 0
    let a ← if mask &&& 2 == 0 then getExprMetaRefFast i else pure 0
    let (a', top1) ←
      if mask &&& 2 != 0 then
        if i == 0 then throw s!"ExprMeta: node {i}: implicit child slot 1 with no preceding node"
        pure ((i - 1).toUInt64, lo[i - 1]!)
      else if i > 0 && a.toNat == i - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 1 refers to the implicit \
          position {i - 1} (noncanonical)"
      else pure (a, i)
    let (f', top0) ←
      if mask &&& 1 != 0 then
        if top1 == 0 then throw s!"ExprMeta: node {i}: implicit child slot 0 with no preceding node"
        pure ((top1 - 1).toUInt64, lo[top1 - 1]!)
      else if top1 > 0 && f.toNat == top1 - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 0 refers to the implicit \
          position {top1 - 1} (noncanonical)"
      else pure (f, top1)
    pure (.app f' a', top0)
  | 2 | 3 | 4 | 5 =>
    if mask ≥ 4 then throw s!"invalid ExprMetaData tag {tag}"
    let info := match kind with
      | 2 => Lean.BinderInfo.default | 3 => .implicit
      | 4 => .strictImplicit | _ => .instImplicit
    let name ← getIdxFastAnon rev anon0
    let t ← if mask &&& 1 == 0 then getExprMetaRefFast i else pure 0
    let b ← if mask &&& 2 == 0 then getExprMetaRefFast i else pure 0
    let (b', top1) ←
      if mask &&& 2 != 0 then
        if i == 0 then throw s!"ExprMeta: node {i}: implicit child slot 1 with no preceding node"
        pure ((i - 1).toUInt64, lo[i - 1]!)
      else if i > 0 && b.toNat == i - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 1 refers to the implicit \
          position {i - 1} (noncanonical)"
      else pure (b, i)
    let (t', top0) ←
      if mask &&& 1 != 0 then
        if top1 == 0 then throw s!"ExprMeta: node {i}: implicit child slot 0 with no preceding node"
        pure ((top1 - 1).toUInt64, lo[top1 - 1]!)
      else if top1 > 0 && t.toNat == top1 - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 0 refers to the implicit \
          position {top1 - 1} (noncanonical)"
      else pure (t, top1)
    pure (.binder name info t' b', top0)
  | 6 =>
    let name ← getIdxFastAnon rev anon0
    let t ← if mask &&& 1 == 0 then getExprMetaRefFast i else pure 0
    let v ← if mask &&& 2 == 0 then getExprMetaRefFast i else pure 0
    let b ← if mask &&& 4 == 0 then getExprMetaRefFast i else pure 0
    let (b', top2) ←
      if mask &&& 4 != 0 then
        if i == 0 then throw s!"ExprMeta: node {i}: implicit child slot 2 with no preceding node"
        pure ((i - 1).toUInt64, lo[i - 1]!)
      else if i > 0 && b.toNat == i - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 2 refers to the implicit \
          position {i - 1} (noncanonical)"
      else pure (b, i)
    let (v', top1) ←
      if mask &&& 2 != 0 then
        if top2 == 0 then throw s!"ExprMeta: node {i}: implicit child slot 1 with no preceding node"
        pure ((top2 - 1).toUInt64, lo[top2 - 1]!)
      else if top2 > 0 && v.toNat == top2 - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 1 refers to the implicit \
          position {top2 - 1} (noncanonical)"
      else pure (v, top2)
    let (t', top0) ←
      if mask &&& 1 != 0 then
        if top1 == 0 then throw s!"ExprMeta: node {i}: implicit child slot 0 with no preceding node"
        pure ((top1 - 1).toUInt64, lo[top1 - 1]!)
      else if top1 > 0 && t.toNat == top1 - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 0 refers to the implicit \
          position {top1 - 1} (noncanonical)"
      else pure (t, top1)
    pure (.letBinder name t' v' b', top0)
  | 7 =>
    if mask != 0 then throw s!"invalid ExprMetaData tag {tag}"
    let name ← getIdxFastAnon rev anon0
    pure (.ref name, i)
  | 8 =>
    if mask ≥ 2 then throw s!"invalid ExprMetaData tag {tag}"
    let structName ← getIdxFastAnon rev anon0
    let c ← if mask &&& 1 == 0 then getExprMetaRefFast i else pure 0
    let (c', top) ←
      if mask &&& 1 != 0 then
        if i == 0 then throw s!"ExprMeta: node {i}: implicit child slot 0 with no preceding node"
        pure ((i - 1).toUInt64, lo[i - 1]!)
      else if i > 0 && c.toNat == i - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 0 refers to the implicit \
          position {i - 1} (noncanonical)"
      else pure (c, i)
    pure (.prj structName c', top)
  | 9 =>
    if mask ≥ 2 then throw s!"invalid ExprMetaData tag {tag}"
    let mdata ← getMdataStackFastAnon rev anon0
    let c ← if mask &&& 1 == 0 then getExprMetaRefFast i else pure 0
    let (c', top) ←
      if mask &&& 1 != 0 then
        if i == 0 then throw s!"ExprMeta: node {i}: implicit child slot 0 with no preceding node"
        pure ((i - 1).toUInt64, lo[i - 1]!)
      else if i > 0 && c.toNat == i - 1 then
        throw s!"ExprMeta: node {i}: explicit child slot 0 refers to the implicit \
          position {i - 1} (noncanonical)"
      else pure (c, i)
    pure (.mdata mdata c', top)
  | _ => throw s!"invalid ExprMetaData tag {tag}"

private def getExprMetaArenaFastAnon (rev : @& NameReverseIndex) (anon0 : Address) :
    GetM ExprMetaArena := do
  let len := (← getTag0Val).toNat
  let st ← get
  let cap := Nat.min len (st.bytes.size - st.idx)
  let mut nodes : Array ExprMetaData := Array.emptyWithCapacity cap
  let mut lo : Array Nat := Array.emptyWithCapacity cap
  for i in [0:len] do
    let (node, top) ← getExprMetaNodeAnon rev anon0 i lo
    nodes := nodes.push node
    lo := lo.push top
  pure ⟨nodes⟩

private def getConstantMetaInfoFastAnon (rev : @& NameReverseIndex) (anon0 : Address) :
    GetM ConstantMetaInfo := do
  match ← getU8I with
  | 255 => pure .empty
  | 0 =>
    let name ← getIdxFastAnon rev anon0
    let lvls ← getIdxVecFastAnon rev anon0
    let all ← getIdxVecFastAnon rev anon0
    let ctx ← getIdxVecFastAnon rev anon0
    let arena ← getExprMetaArenaFastAnon rev anon0
    let typeRoot ← getTag0Val
    let valueRoot ← getTag0Val
    pure (.defn name lvls all ctx arena typeRoot valueRoot)
  | 1 =>
    let name ← getIdxFastAnon rev anon0
    let lvls ← getIdxVecFastAnon rev anon0
    let arena ← getExprMetaArenaFastAnon rev anon0
    let typeRoot ← getTag0Val
    pure (.axio name lvls arena typeRoot)
  | 2 =>
    let name ← getIdxFastAnon rev anon0
    let lvls ← getIdxVecFastAnon rev anon0
    let arena ← getExprMetaArenaFastAnon rev anon0
    let typeRoot ← getTag0Val
    pure (.quot name lvls arena typeRoot)
  | 3 =>
    let name ← getIdxFastAnon rev anon0
    let lvls ← getIdxVecFastAnon rev anon0
    let ctors ← getIdxVecFastAnon rev anon0
    let all ← getIdxVecFastAnon rev anon0
    let ctx ← getIdxVecFastAnon rev anon0
    let arena ← getExprMetaArenaFastAnon rev anon0
    let typeRoot ← getTag0Val
    pure (.indc name lvls ctors all ctx arena typeRoot)
  | 4 =>
    let name ← getIdxFastAnon rev anon0
    let lvls ← getIdxVecFastAnon rev anon0
    let induct ← getIdxFastAnon rev anon0
    let arena ← getExprMetaArenaFastAnon rev anon0
    let typeRoot ← getTag0Val
    pure (.ctor name lvls induct arena typeRoot)
  | 5 =>
    let name ← getIdxFastAnon rev anon0
    let lvls ← getIdxVecFastAnon rev anon0
    let rules ← getIdxVecFastAnon rev anon0
    let all ← getIdxVecFastAnon rev anon0
    let ctx ← getIdxVecFastAnon rev anon0
    let arena ← getExprMetaArenaFastAnon rev anon0
    let typeRoot ← getTag0Val
    let numRuleRoots := (← getTag0Val).toNat
    let st ← get
    let mut ruleRoots : Array UInt64 := Array.emptyWithCapacity (Nat.min numRuleRoots (st.bytes.size - st.idx))
    for _ in [0:numRuleRoots] do
      ruleRoots := ruleRoots.push (← getTag0Val)
    pure (.recr name lvls rules all ctx arena typeRoot ruleRoots)
  | 6 =>
    let n := (← getTag0Val).toNat
    let st ← get
    let mut all : Array (Array Address) := Array.emptyWithCapacity (Nat.min n (st.bytes.size - st.idx))
    for _ in [0:n] do
      all := all.push (← getIdxVecFastAnon rev anon0)
    let auxLayoutTag ← getU8I
    let auxLayout ← match auxLayoutTag with
      | 0 => pure none
      | 1 => do
        let nPerm := (← getTag0Val).toNat
        let st1 ← get
        let mut perm : Array UInt64 := Array.emptyWithCapacity (Nat.min nPerm (st1.bytes.size - st1.idx))
        for _ in [0:nPerm] do
          perm := perm.push (← getTag0Val)
        let nCounts := (← getTag0Val).toNat
        let st2 ← get
        let mut sourceCtorCounts : Array UInt64 := Array.emptyWithCapacity (Nat.min nCounts (st2.bytes.size - st2.idx))
        for _ in [0:nCounts] do
          sourceCtorCounts := sourceCtorCounts.push (← getTag0Val)
        let nEvap := (← getTag0Val).toNat
        let st3 ← get
        let mut evaporated : Array UInt64 := Array.emptyWithCapacity (Nat.min nEvap (st3.bytes.size - st3.idx))
        for _ in [0:nEvap] do
          match ← getU8I with
          | 0 => evaporated := evaporated.push 0
          | 1 => evaporated := evaporated.push 1
          | x => throw s!"invalid ConstantMeta muts evaporated flag {x}"
        pure (some { perm, sourceCtorCounts, evaporated : AuxLayout })
      | x => throw s!"invalid ConstantMeta muts aux_layout tag {x}"
    pure (.muts all auxLayout)
  | x => throw s!"invalid ConstantMeta tag {x}"

private def getConstantMetaIndexedWithAnon (rev : @& NameReverseIndex) (anon0 : Address) :
    GetM ConstantMeta := do
  let info ← getConstantMetaInfoFastAnon rev anon0
  let sharingLen := (← getTag0Val).toNat
  let stS ← get
  let mut metaSharing : Array Expr := Array.emptyWithCapacity (Nat.min sharingLen (stS.bytes.size - stS.idx))
  for _ in [0:sharingLen] do
    metaSharing := metaSharing.push (← getExpr)
  let refsLen := (← getTag0Val).toNat
  let stR ← get
  let mut metaRefs : Array Address := Array.emptyWithCapacity (Nat.min refsLen ((stR.bytes.size - stR.idx) / 64))
  for _ in [0:refsLen] do
    metaRefs := metaRefs.push (← Serialize.get (α := Address))
  let univsLen := (← getTag0Val).toNat
  let stU ← get
  let mut metaUnivs : Array Univ := Array.emptyWithCapacity (Nat.min univsLen (stU.bytes.size - stU.idx))
  for _ in [0:univsLen] do
    metaUnivs := metaUnivs.push (← getUniv)
  let patchesLen := (← getTag0Val).toNat
  let stP ← get
  let mut univPatches : Array UnivPatch := Array.emptyWithCapacity (Nat.min patchesLen ((stP.bytes.size - stP.idx) / 2))
  for _ in [0:patchesLen] do
    let arenaIdx ← getTag0Val
    let idxsLen := (← getTag0Val).toNat
    let stI ← get
    let mut univIdxs : Array UInt64 := Array.emptyWithCapacity (Nat.min idxsLen (stI.bytes.size - stI.idx))
    for _ in [0:idxsLen] do
      univIdxs := univIdxs.push (← getTag0Val)
    univPatches := univPatches.push { arenaIdx, univIdxs }
  pure { info, metaSharing, metaRefs, metaUnivs, univPatches }

private structure DeBlobSpan where
  addr : Address
  bodyStart : Nat
  eEnd : Nat
  deriving Inhabited

private structure DeConstSpan where
  addr : Address
  bodyStart : Nat
  eEnd : Nat
  deriving Inhabited

private structure DeNameSpan where
  addr : Address
  tag : UInt8
  parentAddr : Address
  payloadOff : Nat
  payloadLen : Nat
  deriving Inhabited

private inductive ParsedNameItem where
  | anon (addr : Address)
  | str (addr parentAddr : Address) (s : String)
  | num (addr parentAddr : Address) (n : Nat)
  deriving Inhabited

private structure DeNamedSpan where
  name : Ix.Name
  constAddr : Address
  hints : Option Lean.ReducibilityHints
  metaOff : Nat
  metaLen : Nat
  deriving Inhabited

/-- Single-allocation B2M16 hash matching `Ix.Name.mkStr`. -/
@[inline] private def hashNameStrBytes (parentAddr : @& Address) (sBytes : @& ByteArray) : Address :=
  let ph := parentAddr.hash
  let buf := ((ByteArray.emptyWithCapacity (1 + ph.size + sBytes.size)).push Ix.TAG_NSTR) ++ ph ++ sBytes
  Address.blake3 buf

/-- Single-allocation B2M16 hash matching `Ix.Name.mkNat`. -/
@[inline] private def hashNameNatVal (parentAddr : @& Address) (n : Nat) : Address :=
  let ph := parentAddr.hash
  let nBytes := ByteArray.mk n.toBytesLE
  let buf := ((ByteArray.emptyWithCapacity (1 + ph.size + nBytes.size)).push Ix.TAG_NNUM) ++ ph ++ nBytes
  Address.blake3 buf

/-- Advance read cursor by `len` bytes without copying. -/
@[inline] private def skipBytesDe (len : Nat) : GetM Nat := do
  let st ← get
  if st.idx + len <= st.bytes.size then
    let start := st.idx
    set { st with idx := st.idx + len }
    return start
  else throw s!"EOF: need {len} bytes at index {st.idx}, but size is {st.bytes.size}"

/-- Deserialize an Env and its optional unhashed §7 circuit-metadata section
    from bytes (pure Lean, full metadata, parallelized across worker chunks for
    §1 blobs, §2 constants, §4 name hashing, and §5 metadata decoding with
    overlapped Merkle root verification). -/
def getEnvWithCircuitMeta (maxDepth : Nat := loadMaxDepth) : GetM (Env × Option CircuitMeta) := do
  -- Header
  let tag ← getTagN 4
  if tag.flag != FLAG then
    throw s!"Env.get: expected flag 0x{FLAG.toNat.toDigits 16}, got 0x{tag.flag.toNat.toDigits 16}"
  unless supportedEnvelopeVersion tag.value do
    throw s!"Env.get: unsupported .ixe envelope version {tag.value} (expected 4 or 5)"

  -- Canonical merkle root (fixed 64 bytes). For empty const sets the
  -- stored value is `Ix.Merkle.zeroAddress`. Verified at end against
  -- the recomputed root.
  let storedRoot : Address ← Serialize.get

  -- Bundle header fields: main (Option) + strictly ascending
  -- assumptions list.
  let mainTag ← getU8I
  let main : Option Address ← match mainTag with
    | 0 => pure none
    | 1 => some <$> Serialize.get
    | x => throw s!"Env.get: invalid main tag {x} in bundle header — \
                    possibly a pre-bundle-format .ixe; recompile it"
  let numAssumptions := (← getTag0Val).toNat
  let stA ← get
  let mut assumptionArr : Array Address :=
    Array.emptyWithCapacity (Nat.min numAssumptions ((stA.bytes.size - stA.idx) / 64))
  for _ in [:numAssumptions] do
    let addr : Address ← Serialize.get
    if let some prev := assumptionArr.back? then
      if !addrLt prev addr then
        throw "Env.get: assumptions not strictly ascending"
    assumptionArr := assumptionArr.push addr

  let roleBinding ← getBindingHeader tag.value
  let backing := (← get).bytes
  let workers := 32

  -- Section 1: Blobs (linear zero-copy framing scan + async parallel B2M16
  -- verification and HashMap construction overlapped with §2–§6).
  let numBlobs := (← getTag0Val).toNat
  let st1 ← get
  let mut blobSpans : Array DeBlobSpan :=
    Array.emptyWithCapacity (Nat.min numBlobs ((st1.bytes.size - st1.idx) / 65))
  for _ in [:numBlobs] do
    let addr ← Serialize.get
    let len := (← getTag0Val).toNat
    let bodyStart ← skipBytesDe len
    blobSpans := blobSpans.push { addr, bodyStart, eEnd := bodyStart + len }
  let verifyBlobChunk (lo hi : Nat) : Except String (Array (Address × ByteArray)) := do
    let mut out : Array (Address × ByteArray) := Array.emptyWithCapacity (hi - lo)
    for i in [lo:hi] do
      let s := blobSpans[i]!
      let bytes := backing.extract s.bodyStart s.eEnd
      if Address.blake3 bytes != s.addr then
        throw s!"Env.get: blob bytes hash mismatch for {reprStr (toString s.addr)}"
      out := out.push (s.addr, bytes)
    return out
  let blobsMapTask : Task (Except String (Std.HashMap Address ByteArray)) :=
    Task.spawn fun _ => do
      let mut blobs : Std.HashMap Address ByteArray :=
        Std.HashMap.emptyWithCapacity blobSpans.size
      if blobSpans.size ≤ 256 then
        let pairs ← verifyBlobChunk 0 blobSpans.size
        for (addr, bytes) in pairs do
          blobs := blobs.insert addr bytes
      else
        let chunkSize := Nat.max 256 ((blobSpans.size + 15) / 16)
        let numChunks := (blobSpans.size + chunkSize - 1) / chunkSize
        let tasks := (Array.range numChunks).map fun c =>
          let lo := c * chunkSize
          let hi := Nat.min ((c + 1) * chunkSize) blobSpans.size
          Task.spawn fun _ => verifyBlobChunk lo hi
        for t in tasks do
          let pairs ← t.get
          for (addr, bytes) in pairs do
            blobs := blobs.insert addr bytes
      return blobs

  -- Section 2: Consts (linear zero-copy framing scan + async Merkle task
  -- + async parallel B2M16, depth check, bounded decode into `ofVerifiedSlice`,
  -- and HashMap construction overlapped with §3–§6).
  let numConsts := (← getTag0Val).toNat
  let st2 ← get
  let constCap := Nat.min numConsts ((st2.bytes.size - st2.idx) / 65)
  let mut constSpans : Array DeConstSpan := Array.emptyWithCapacity constCap
  let mut constOrder : Array Address := Array.emptyWithCapacity constCap
  for _ in [:numConsts] do
    let addr ← Serialize.get
    let len := (← getTag0Val).toNat
    let bodyStart ← skipBytesDe len
    if let some prev := constOrder.back? then
      if !addrLt prev addr then
        throw "Env.get: §2 constants not in strictly ascending address order"
    constOrder := constOrder.push addr
    constSpans := constSpans.push { addr, bodyStart, eEnd := bodyStart + len }

  -- Compute canonical merkle root asynchronously while §2–§6 decode.
  let merkleTask := Task.spawn fun _ =>
    (Ix.Merkle.merkleRootCanonical constOrder).getD Ix.Merkle.zeroAddress

  let decodeConstChunk (lo hi : Nat) : Except String (Array (Address × LazyConstant)) := do
    let mut out : Array (Address × LazyConstant) := Array.emptyWithCapacity (hi - lo)
    for i in [lo:hi] do
      let s := constSpans[i]!
      let body := backing.extract s.bodyStart s.eEnd
      if Address.blake3 body != s.addr then
        throw s!"Env.get: const bytes hash mismatch for {reprStr (toString s.addr)}"
      unless Ix.Kernel.Admission.Depth.within maxDepth body do
        throw (depthLimitError maxDepth s.addr)
      match deConstantLoaded body with
      | .ok constant =>
        out := out.push (s.addr, LazyConstant.ofVerifiedSlice body 0 body.size constant)
      | .error e =>
        throw s!"Env.get: bad constant bytes for addr {reprStr (toString s.addr)}: {e}"
    return out
  let constsMapTask : Task (Except String (Std.HashMap Address LazyConstant)) :=
    Task.spawn fun _ => do
      let mut consts : Std.HashMap Address LazyConstant :=
        Std.HashMap.emptyWithCapacity constSpans.size
      if constSpans.size ≤ 64 then
        let pairs ← decodeConstChunk 0 constSpans.size
        for (addr, lc) in pairs do
          consts := consts.insert addr lc
      else
        let chunkSize := Nat.max 64 ((constSpans.size + workers - 1) / workers)
        let numChunks := (constSpans.size + chunkSize - 1) / chunkSize
        let tasks := (Array.range numChunks).map fun c =>
          let lo := c * chunkSize
          let hi := Nat.min ((c + 1) * chunkSize) constSpans.size
          Task.spawn fun _ => decodeConstChunk lo hi
        for t in tasks do
          let pairs ← t.get
          for (addr, lc) in pairs do
            consts := consts.insert addr lc
      return consts

  -- Section 3: anon_hints — delta-coded §2 ranks + fused hints (uses
  -- `constOrder` directly while §1 and §2 decode in the background).
  let numHints := (← getTag0Val).toNat
  if numHints > constOrder.size then
    throw s!"Env.get: hint count {numHints} exceeds const count \
             {constOrder.size} — possibly a pre-compact-keys .ixe; \
             recompile it"
  let st3 ← get
  let mut anonHints : Std.HashMap Address Lean.ReducibilityHints :=
    Std.HashMap.emptyWithCapacity (Nat.min numHints ((st3.bytes.size - st3.idx) / 2))
  let mut cursor : Nat := 0
  for _ in [:numHints] do
    let delta := (← getTag0Val).toNat
    if delta == 0 then
      throw "Env.get: zero hint index delta (§3 must be strictly \
             ascending) — possibly a pre-compact-keys .ixe; recompile it"
    let idx := cursor + delta - 1
    let addr ← match constOrder[idx]? with
      | some a => pure a
      | none =>
        throw s!"Env.get: hint index {idx} out of range ({constOrder.size} \
                 consts) — possibly a pre-compact-keys .ixe; recompile it"
    let hints ← getFusedHint
    anonHints := anonHints.insert addr hints
    cursor := idx + 1

  -- Section 4: Names (linear zero-copy framing scan + parallel UTF-8/B2M16
  -- verification + single-HashMap parent linking without redundant re-hashing).
  let numNames := (← getTag0Val).toNat
  let st4 ← get
  let nameCap := Nat.min numNames ((st4.bytes.size - st4.idx) / 65)
  let mut nameSpans : Array DeNameSpan := Array.emptyWithCapacity nameCap
  for _ in [:numNames] do
    let addr ← Serialize.get
    let nTag ← getU8I
    match nTag with
    | 0 =>
      nameSpans := nameSpans.push
        { addr, tag := 0, parentAddr := Address.zero, payloadOff := 0, payloadLen := 0 }
    | 1 | 2 =>
      let parentAddr ← Serialize.get
      let len := (← getTag0Val).toNat
      let payloadOff ← skipBytesDe len
      nameSpans := nameSpans.push
        { addr, tag := nTag, parentAddr, payloadOff, payloadLen := len }
    | t => throw s!"getNameComponent: invalid tag {t}"

  let anonName := Ix.Name.mkAnon
  let anonAddr := anonName.getHash
  let verifyNameChunk (lo hi : Nat) : Except String (Array ParsedNameItem) := do
    let mut out : Array ParsedNameItem := Array.emptyWithCapacity (hi - lo)
    for i in [lo:hi] do
      let s := nameSpans[i]!
      if s.tag == 0 then
        if anonAddr != s.addr then
          throw s!"Env.get: §4 name stored under {reprStr (toString s.addr)} hashes elsewhere"
        out := out.push (.anon s.addr)
      else if s.tag == 1 then
        let sBytes := backing.extract s.payloadOff (s.payloadOff + s.payloadLen)
        match String.fromUTF8? sBytes with
        | none => throw "getNameComponent: invalid UTF-8"
        | some str =>
          if hashNameStrBytes s.parentAddr sBytes != s.addr then
            throw s!"Env.get: §4 name stored under {reprStr (toString s.addr)} hashes elsewhere"
          out := out.push (.str s.addr s.parentAddr str)
      else
        let nBytes := backing.extract s.payloadOff (s.payloadOff + s.payloadLen)
        let n := Nat.fromBytesLE nBytes.data
        if hashNameNatVal s.parentAddr n != s.addr then
          throw s!"Env.get: §4 name stored under {reprStr (toString s.addr)} hashes elsewhere"
        out := out.push (.num s.addr s.parentAddr n)
    return out

  let mut envNames : Std.HashMap Address Ix.Name := Std.HashMap.emptyWithCapacity nameSpans.size
  let mut nameRev : NameReverseIndex := Array.emptyWithCapacity nameSpans.size
  let mut nameArr : Array Ix.Name := Array.emptyWithCapacity nameSpans.size
  let linkItem (envNames : Std.HashMap Address Ix.Name) (nameRev : NameReverseIndex)
      (nameArr : Array Ix.Name) (item : ParsedNameItem) :
      Except String (Std.HashMap Address Ix.Name × NameReverseIndex × Array Ix.Name) :=
    match item with
    | .anon addr =>
      .ok (envNames.insert addr anonName, nameRev.push addr, nameArr.push anonName)
    | .str addr parentAddr str =>
      let parent? := match envNames.get? parentAddr with
        | some p => some p
        | none => if parentAddr == anonAddr then some anonName else none
      match parent? with
      | some parent =>
        let nm := Ix.Name.str parent str addr
        .ok (envNames.insert addr nm, nameRev.push addr, nameArr.push nm)
      | none =>
        .error s!"getNameComponent: missing parent address {reprStr (toString parentAddr)}"
    | .num addr parentAddr n =>
      let parent? := match envNames.get? parentAddr with
        | some p => some p
        | none => if parentAddr == anonAddr then some anonName else none
      match parent? with
      | some parent =>
        let nm := Ix.Name.num parent n addr
        .ok (envNames.insert addr nm, nameRev.push addr, nameArr.push nm)
      | none =>
        .error s!"getNameComponent: missing parent address {reprStr (toString parentAddr)}"

  if nameSpans.size ≤ 256 then
    match verifyNameChunk 0 nameSpans.size with
    | .error e => throw e
    | .ok items =>
      for item in items do
        match linkItem envNames nameRev nameArr item with
        | .ok (m, r, a) => envNames := m; nameRev := r; nameArr := a
        | .error e => throw e
  else
    let chunkSize := Nat.max 512 ((nameSpans.size + workers - 1) / workers)
    let numChunks := (nameSpans.size + chunkSize - 1) / chunkSize
    let tasks := (Array.range numChunks).map fun c =>
      let lo := c * chunkSize
      let hi := Nat.min ((c + 1) * chunkSize) nameSpans.size
      Task.spawn fun _ => verifyNameChunk lo hi
    for t in tasks do
      match t.get with
      | .error e => throw e
      | .ok items =>
        for item in items do
          match linkItem envNames nameRev nameArr item with
          | .ok (m, r, a) => envNames := m; nameRev := r; nameArr := a
          | .error e => throw e

  -- Section 5: Named (linear zero-copy framing scan + ascending check +
  -- parallel metadata decode + overlapped `addrToName` HashMap build).
  let numNamed := (← getTag0Val).toNat
  let st5 ← get
  let namedCap := Nat.min numNamed ((st5.bytes.size - st5.idx) / 4)
  let mut namedSpans : Array DeNamedSpan := Array.emptyWithCapacity namedCap
  let mut prevName : Option Ix.Name := none
  let uniqueNames := envNames.size == nameArr.size
  for _ in [:numNamed] do
    let nameIdx := (← getTag0Val).toNat
    let name ←
      if h : nameIdx < nameRev.size then
        if uniqueNames then
          pure nameArr[nameIdx]!
        else
          match envNames.get? nameRev[nameIdx] with
          | some n => pure n
          | none =>
            throw s!"getEnv: named entry references unknown name address {reprStr (toString nameRev[nameIdx])}"
      else
        throw s!"Env.get: §5 name index {nameIdx} out of range \
                 ({nameRev.size} names) — possibly a pre-compact-keys .ixe; \
                 recompile it"
    let constRank := (← getTag0Val).toNat
    let constAddr ← match constOrder[constRank]? with
      | some a => pure a
      | none =>
        throw s!"Env.get: §5 constant index {constRank} out of range \
                 ({constOrder.size} consts) — possibly a pre-compact-keys \
                 .ixe; recompile it"
    let hints ← getFusedOptHint
    let metaLen := (← getTag0Val).toNat
    let stBefore ← get
    if stBefore.bytes.size - stBefore.idx < metaLen then
      throw s!"Env.get: §5 metadata blob needs {metaLen} bytes, have \
               {stBefore.bytes.size - stBefore.idx} — possibly a \
               pre-compact-keys .ixe; recompile it"
    let metaOff := stBefore.idx
    set { stBefore with idx := metaOff + metaLen }
    if let some prev := prevName then
      if !addrLt prev.getHash name.getHash then
        throw "Env.get: §5 names must be strictly ascending by hash"
    prevName := some name
    namedSpans := namedSpans.push { name, constAddr, hints, metaOff, metaLen }

  -- Build `addrToName` asynchronously from `namedSpans` while §5 metadata decodes.
  let addrToNameTask : Task (Std.HashMap Address Ix.Name) :=
    Task.spawn fun _ => Id.run do
      let mut m : Std.HashMap Address Ix.Name := Std.HashMap.emptyWithCapacity namedSpans.size
      for s in namedSpans do
        m := m.insert s.constAddr s.name
      return m

  let decodeNamedChunk (lo hi : Nat) : Except String (Array (Ix.Name × Named)) := do
    if lo ≥ hi then return #[]
    let baseOff := namedSpans[lo]!.metaOff
    let lastSpan := namedSpans[hi - 1]!
    let endOff := lastSpan.metaOff + lastSpan.metaLen
    let chunkBuf := backing.extract baseOff endOff
    let anon0 : Address :=
      if h : 0 < nameRev.size then ⟨nameRev[0].hash.extract 0 nameRev[0].hash.size⟩
      else Address.zero
    let mut out : Array (Ix.Name × Named) := Array.emptyWithCapacity (hi - lo)
    for i in [lo:hi] do
      let s := namedSpans[i]!
      let relOff := s.metaOff - baseOff
      let parseOne : GetM (ConstantMeta × Option (Address × ConstantMeta)) := do
        let constMeta ← getConstantMetaIndexedWithAnon nameRev anon0
        let origTag ← getU8I
        let original ← match origTag with
          | 0 => pure none
          | 1 => do
            let origAddr ← Serialize.get (α := Address)
            let origMeta ← getConstantMetaIndexedWithAnon nameRev anon0
            pure (some (origAddr, origMeta))
          | x => throw s!"getEnv: Named.original: invalid tag {x}"
        pure (constMeta, original)
      match parseOne.run { idx := relOff, bytes := chunkBuf } with
      | .ok (constMeta, original) stAfter =>
        if stAfter.idx - relOff != s.metaLen then
          throw s!"Env.get: §5 metadata blob length mismatch (header says \
                   {s.metaLen}, parsed {stAfter.idx - relOff}) — possibly a \
                   pre-normal-levels .ixe; recompile it"
        out := out.push (s.name, { addr := s.constAddr, constMeta, original, hints := s.hints })
      | .error e _ => throw e
    return out

  let namedMapTask : Task (Except String (Std.HashMap Ix.Name Named)) :=
    Task.spawn fun _ => do
      let mut named : Std.HashMap Ix.Name Named := Std.HashMap.emptyWithCapacity namedSpans.size
      if namedSpans.size ≤ 64 then
        let entries ← decodeNamedChunk 0 namedSpans.size
        for (name, namedEntry) in entries do
          named := named.insert name namedEntry
      else
        let chunkSize := Nat.max 128 ((namedSpans.size + workers - 1) / workers)
        let numChunks := (namedSpans.size + chunkSize - 1) / chunkSize
        let tasks := (Array.range numChunks).map fun c =>
          let lo := c * chunkSize
          let hi := Nat.min ((c + 1) * chunkSize) namedSpans.size
          Task.spawn fun _ => decodeNamedChunk lo hi
        for t in tasks do
          let entries ← t.get
          for (name, namedEntry) in entries do
            named := named.insert name namedEntry
      return named

  -- Section 6: Comms (runs while §5 metadata + `addrToName` build).
  let numComms := (← getTag0Val).toNat
  let st6 ← get
  let mut comms : Std.HashMap Address Comm :=
    Std.HashMap.emptyWithCapacity (Nat.min numComms ((st6.bytes.size - st6.idx) / 192))
  for _ in [:numComms] do
    let addr ← Serialize.get (α := Address)
    let comm ← getComm
    comms := comms.insert addr comm

  -- Optional Section 7: unhashed circuit metadata (`0xE8 0x10`).
  let circuitMeta? ← CircuitMeta.getOptSection

  -- Join all overlapped section tasks and validate `main`, Merkle root, and EOF.
  let blobs ← match blobsMapTask.get with
    | .ok m => pure m
    | .error e => throw e
  let consts ← match constsMapTask.get with
    | .ok m => pure m
    | .error e => throw e
  if let some m := main then
    if !consts.contains m then
      throw s!"Env.get: main {reprStr (toString m)} not present in consts"
  let named ← match namedMapTask.get with
    | .ok m => pure m
    | .error e => throw e
  let addrToName := addrToNameTask.get

  let computedRoot := merkleTask.get
  if computedRoot != storedRoot then
    throw "Env.get: merkle root mismatch"

  let st ← get
  if st.idx != st.bytes.size then
    throw s!"Env.get: {st.bytes.size - st.idx} trailing bytes after final section"

  let env : Env := {
    consts
    named
    blobs
    names := envNames
    comms
    addrToName
    main
    roleBinding
    assumptions := assumptionArr.foldl (·.insert ·) (Std.HashSet.emptyWithCapacity assumptionArr.size)
    anonHints
  }
  pure (env, circuitMeta?)

/-- Deserialize an Env from bytes (pure Lean, full metadata), validating any
    optional §7 circuit-metadata section and returning the `Env`. -/
def getEnv (maxDepth : Nat := loadMaxDepth) : GetM Env :=
  Prod.fst <$> getEnvWithCircuitMeta maxDepth

end Env

/-! ### Verified lazy env load (streaming serde gate)

`deEnv` + `serEnv` materialize every §2 constant and every §5 metadata
arena, then rebuild the whole 3+ GB byte image to compare — at
whole-Mathlib scale that is a >100 GiB resident spike (measured), while
the serialized format was explicitly designed for skipping (§2 bodies
and §5 metadata blobs are length-prefixed). The verified lazy load
keeps the gate's exact strength — every unit of the file is parsed with
the pure reader, re-serialized with the pure writer, and compared
byte-for-byte against its input span, with the spans covering the file
gaplessly — but transiently, one unit at a time. What it retains:
constants as zero-copy `LazyConstant.ofSlice` windows, §5 rows with
their metadata as byte windows (`NamedRow`, materialized per name on
demand), and the compact sections (blobs, names, hints, comms) eagerly.

Writer-contract checks the whole-image compare used to catch
structurally are asserted directly: §1/§2/§6 ascending key order, §5
ascending name order, §4 order equal to `topologicalSortNames` of the
parsed name set, the merkle root, and the trailing-bytes check. -/

/-- One §5 entry with its metadata deferred as a byte window into the
    backing buffer. `materialize` parses the window into a full `Named`. -/
structure NamedRow where
  name : Ix.Name
  /-- §4 position of `name` (the wire key). -/
  nameIdx : UInt64
  /-- §2 rank of `addr` (the wire key). -/
  constRank : UInt64
  addr : Address
  hints : Option Lean.ReducibilityHints := none
  /-- Offset/length of the metadata blob (ConstantMeta + original). -/
  metaOff : Nat
  metaLen : Nat
  deriving Inhabited

/-- Result of `deEnvVerifiedLazy`: a lazily-backed `Env` (constants are
    `ofSlice` windows; `named` is EMPTY — use `namedRows`), plus the §5
    rows and the §4 reverse index needed to materialize their metadata. -/
structure LazyEnvParts where
  /-- `named := {}`; everything else populated (consts lazily). -/
  env : Env
  namedRows : Array NamedRow
  /-- Row index by name. -/
  rowIdx : Std.HashMap Ix.Name Nat
  nameRev : NameReverseIndex
  /-- The full serialized image; every window points into it. -/
  backing : ByteArray
  /-- Optional unhashed §7 circuit metadata decoded and writer-checked during load. -/
  circuitMeta : Option CircuitMeta := none

/-- Parse a `NamedRow`'s metadata window into a full `Named`.
    Extracts the entry's own slice first so parallel callers never contend
    on the shared backing buffer's thread-shared reference count. -/
def NamedRow.materialize (row : NamedRow) (backing : ByteArray)
    (rev : NameReverseIndex) : Except String Named :=
  let slice := backing.extract row.metaOff (row.metaOff + row.metaLen)
  let getm : GetM Named := do
    let constMeta ← getConstantMetaIndexed rev
    let origTag ← getU8
    let original ← match origTag with
      | 0 => pure none
      | 1 => do
        let origAddr : Address ← Serialize.get
        let origMeta ← getConstantMetaIndexed rev
        pure (some (origAddr, origMeta))
      | x => throw s!"NamedRow.materialize: invalid original tag {x}"
    pure { addr := row.addr, constMeta, original, hints := row.hints }
  match getm.run { idx := 0, bytes := slice } with
  | .ok n _ => .ok n
  | .error e _ => .error e

/-- `frag == bytes[start : start + frag.size]`, no copy. -/
def fragMatchesAt (bytes : ByteArray) (start : Nat) (frag : ByteArray) : Bool := Id.run do
  if start + frag.size > bytes.size then return false
  for i in [0:frag.size] do
    if bytes[start + i]! != frag[i]! then return false
  return true

/-- Require the pure writer's bytes for the unit parsed since `start` to
    reproduce the input span exactly. Units are checked back-to-back from
    offset 0, so together with the trailing-bytes check the spans cover
    the whole image. -/
private def reserCheck (label : String) (start : Nat) (frag : ByteArray) : GetM Unit := do
  let st ← get
  if start + frag.size != st.idx then
    throw s!"serde gate ({label}): writer produced {frag.size} bytes for \
the {st.idx - start}-byte span at offset {start}"
  unless fragMatchesAt st.bytes start frag do
    throw s!"serde gate ({label}): writer bytes differ from input in span \
{start}..{st.idx}"

/-- Pure span check matching `reserCheck`: require `frag` to reproduce
    `bytes[start : endIdx]` identically. -/
private def checkSpan (label : String) (bytes : ByteArray) (start endIdx : Nat)
    (frag : ByteArray) : Except String Unit := do
  if start + frag.size != endIdx then
    throw s!"serde gate ({label}): writer produced {frag.size} bytes for \
the {endIdx - start}-byte span at offset {start}"
  unless fragMatchesAt bytes start frag do
    throw s!"serde gate ({label}): writer bytes differ from input in span \
{start}..{endIdx}"

/-- Advance the read cursor by `len` bytes without copying, returning the
    start offset or the same EOF error as `getBytes`. -/
private def skipBytes (len : Nat) : GetM Nat := do
  let st ← get
  if st.idx + len <= st.bytes.size then
    let start := st.idx
    set { st with idx := st.idx + len }
    return start
  else throw s!"EOF: need {len} bytes at index {st.idx}, but size is {st.bytes.size}"

private structure BlobEntrySpan where
  eStart : Nat
  addr : Address
  len : UInt64
  bodyStart : Nat
  eEnd : Nat
  deriving Inhabited

private structure ConstEntrySpan where
  eStart : Nat
  addr : Address
  len : UInt64
  bodyStart : Nat
  eEnd : Nat
  deriving Inhabited

private structure NamedEntrySpan where
  eStart : Nat
  nameIdx : UInt64
  constRank : UInt64
  hints : Option Lean.ReducibilityHints
  metaOff : Nat
  metaLen : Nat
  eEnd : Nat
  deriving Inhabited

private structure VerifiedPrefix where
  env : Env
  storedRoot : Address
  constOrder : Array Address
  merkleTask : Task Address
  backing : ByteArray

/-- Header + §1 (blobs) + §2 (consts) + §3 (anon_hints) verification shared by
    `getEnvVerifiedLazy` and `getEnvVerifiedForVerify`. When `retainConsts` is
    true, each verified §2 constant retains its standalone body buffer and
    decoded `Constant` in `LazyConstant.cache` so verification passes do not
    re-parse §2 or pin the full `.ixe` backing buffer. `workers` bounds the
    parallel verification task count. -/
private def getEnvVerifiedPrefix (maxDepth : Nat) (retainConsts : Bool)
    (workers : Nat := 32) : GetM VerifiedPrefix := do
  -- Header (verified as one span; the root's VALUE is verified against
  -- the recomputed merkle root after §2, exactly as `getEnv` does).
  let hdrStart := (← get).idx
  let tag ← getTagN 4
  if tag.flag != Env.FLAG then
    throw s!"Env.get: expected flag 0x{Env.FLAG.toNat.toDigits 16}, got 0x{tag.flag.toNat.toDigits 16}"
  unless Env.supportedEnvelopeVersion tag.value do
    throw s!"Env.get: unsupported .ixe envelope version {tag.value} (expected 4 or 5)"
  let storedRoot : Address ← Serialize.get
  let mainTag ← getU8
  let main : Option Address ← match mainTag with
    | 0 => pure none
    | 1 => some <$> Serialize.get
    | x => throw s!"Env.get: invalid main tag {x} in bundle header — \
                    possibly a pre-bundle-format .ixe; recompile it"
  let numAssumptions := (← getTag0Val).toNat
  let stA ← get
  let mut assumptionArr : Array Address :=
    Array.emptyWithCapacity (Nat.min numAssumptions ((stA.bytes.size - stA.idx) / 64))
  for _ in [:numAssumptions] do
    let addr : Address ← Serialize.get
    if let some prev := assumptionArr.back? then
      if !addrLt prev addr then
        throw "Env.get: assumptions not strictly ascending"
    assumptionArr := assumptionArr.push addr
  let roleBinding ← Env.getBindingHeader tag.value
  reserCheck "header" hdrStart <| runPut do
    putTagN 4 Env.FLAG tag.value
    Serialize.put storedRoot
    match main with
    | none => putU8 0
    | some addr => do putU8 1; Serialize.put addr
    putTag0 assumptionArr.size.toUInt64
    for addr in assumptionArr do Serialize.put addr
    Env.putBindingHeader roleBinding

  let mut env : Env := {
    main
    roleBinding
    assumptions := assumptionArr.foldl (·.insert ·) (Std.HashSet.emptyWithCapacity assumptionArr.size)
  }
  let backing := (← get).bytes

  -- Section 1: Blobs (hash-verified; ascending order is the writer's
  -- sort contract, asserted here since no whole-image compare runs).
  let s1Start := (← get).idx
  let numBlobs := ← getTag0Val
  reserCheck "§1 count" s1Start <| runPut (putTag0 numBlobs)
  let st1 ← get
  let mut blobEntries : Array BlobEntrySpan :=
    Array.emptyWithCapacity (Nat.min numBlobs.toNat ((st1.bytes.size - st1.idx) / 65))
  for _ in [:numBlobs.toNat] do
    let eStart := (← get).idx
    let addr ← Serialize.get
    let len ← getTag0Val
    let bodyStart ← skipBytes len.toNat
    let eEnd := bodyStart + len.toNat
    blobEntries := blobEntries.push { eStart, addr, len, bodyStart, eEnd }
  let maxTasks := Nat.max 1 workers
  let verifyBlobRange (lo hi : Nat) : Except String (Array (Address × ByteArray)) := do
    let mut out : Array (Address × ByteArray) := Array.emptyWithCapacity (hi - lo)
    for i in [lo:hi] do
      let e := blobEntries[i]!
      let bytes := backing.extract e.bodyStart e.eEnd
      if Address.blake3 bytes != e.addr then
        throw s!"Env.get: blob bytes hash mismatch for {reprStr (toString e.addr)}"
      if i > 0 then
        let prev := blobEntries[i - 1]!.addr
        if !addrLt prev e.addr then
          throw "Env.get: §1 blobs not in strictly ascending address order"
      let hdrFrag := runPut do
        putBytes e.addr.hash
        putTag0 bytes.size.toUInt64
      checkSpan "§1 blob" backing e.eStart e.bodyStart hdrFrag
      if e.bodyStart + bytes.size != e.eEnd then
        throw s!"serde gate (§1 blob): writer produced {hdrFrag.size + bytes.size} bytes for \
the {e.eEnd - e.eStart}-byte span at offset {e.eStart}"
      out := out.push (e.addr, bytes)
    return out
  let mut blobs : Std.HashMap Address ByteArray :=
    Std.HashMap.emptyWithCapacity blobEntries.size
  if maxTasks == 1 || blobEntries.size ≤ 256 then
    match verifyBlobRange 0 blobEntries.size with
    | .ok pairs =>
      for (addr, bytes) in pairs do
        blobs := blobs.insert addr bytes
    | .error err => throw err
  else
    let blobChunkSize := Nat.max 256 ((blobEntries.size + maxTasks - 1) / maxTasks)
    let numBlobChunks := (blobEntries.size + blobChunkSize - 1) / blobChunkSize
    let blobTasks := (Array.range numBlobChunks).map fun c =>
      let lo := c * blobChunkSize
      let hi := Nat.min ((c + 1) * blobChunkSize) blobEntries.size
      Task.spawn fun _ => verifyBlobRange lo hi
    for task in blobTasks do
      match task.get with
      | .ok pairs =>
        for (addr, bytes) in pairs do
          blobs := blobs.insert addr bytes
      | .error err => throw err
  env := { env with blobs }

  -- Section 2: Consts. Scan framing offsets linearly, spawn Merkle immediately,
  -- then verify B2M16, ascending order, bounded decode and exact writer
  -- roundtrip in parallel chunks.
  let s2Start := (← get).idx
  let numConsts ← getTag0Val
  reserCheck "§2 count" s2Start <| runPut (putTag0 numConsts)
  let st2 ← get
  let constCap := Nat.min numConsts.toNat ((st2.bytes.size - st2.idx) / 65)
  let mut constEntries : Array ConstEntrySpan := Array.emptyWithCapacity constCap
  let mut constOrder : Array Address := Array.emptyWithCapacity constCap
  for _ in [:numConsts.toNat] do
    let eStart := (← get).idx
    let addr ← Serialize.get
    let len ← getTag0Val
    let bodyStart ← skipBytes len.toNat
    let eEnd := bodyStart + len.toNat
    constEntries := constEntries.push { eStart, addr, len, bodyStart, eEnd }
    constOrder := constOrder.push addr
  let merkleTask := Task.spawn fun _ =>
    (Ix.Merkle.merkleRootCanonical constOrder).getD Ix.Merkle.zeroAddress
  let verifyConstRange (lo hi : Nat) :
      Except String (Array (Address × LazyConstant)) := do
    let mut out : Array (Address × LazyConstant) :=
      if retainConsts then Array.emptyWithCapacity (hi - lo) else #[]
    for i in [lo:hi] do
      let e := constEntries[i]!
      let body := backing.extract e.bodyStart e.eEnd
      if Address.blake3 body != e.addr then
        throw s!"Env.get: const bytes hash mismatch for {reprStr (toString e.addr)}"
      if i > 0 then
        let prev := constEntries[i - 1]!.addr
        if !addrLt prev e.addr then
          throw "Env.get: §2 constants not in strictly ascending address order"
      unless Ix.Kernel.Admission.Depth.within maxDepth body do throw (depthLimitError maxDepth e.addr)
      match Env.deConstantLoaded body with
      | .ok constant =>
        let hdrFrag := runPut do
          putBytes e.addr.hash
          putTag0 e.len
        checkSpan "§2 const" backing e.eStart e.bodyStart hdrFrag
        let reser := serConstant constant
        if reser.size != body.size then
          throw s!"serde gate (§2 const): writer produced {hdrFrag.size + reser.size} bytes for \
the {e.eEnd - e.eStart}-byte span at offset {e.eStart}"
        if reser != body then
          throw s!"serde gate (§2 const): writer bytes differ from input in span \
{e.eStart}..{e.eEnd}"
        if retainConsts then
          out := out.push (e.addr, LazyConstant.ofVerifiedSlice body 0 body.size constant)
      | .error err =>
        throw s!"Env.get: bad constant bytes for addr {reprStr (toString e.addr)}: {err}"
    return out
  let mut consts : Std.HashMap Address LazyConstant :=
    Std.HashMap.emptyWithCapacity constEntries.size
  if maxTasks == 1 || constEntries.size ≤ 256 then
    match verifyConstRange 0 constEntries.size with
    | .ok pairs =>
      if retainConsts then
        for (addr, lc) in pairs do
          consts := consts.insert addr lc
    | .error err => throw err
  else
    let constChunkSize := Nat.max 256 ((constEntries.size + maxTasks - 1) / maxTasks)
    let numConstChunks := (constEntries.size + constChunkSize - 1) / constChunkSize
    let constTasks := (Array.range numConstChunks).map fun c =>
      let lo := c * constChunkSize
      let hi := Nat.min ((c + 1) * constChunkSize) constEntries.size
      Task.spawn fun _ => verifyConstRange lo hi
    for task in constTasks do
      match task.get with
      | .ok pairs =>
        if retainConsts then
          for (addr, lc) in pairs do
            consts := consts.insert addr lc
      | .error err => throw err
  if !retainConsts then
    for e in constEntries do
      consts := consts.insert e.addr
        (LazyConstant.ofSlice backing e.bodyStart e.len.toNat)
  env := { env with consts }

  if let some m := main then
    if !env.consts.contains m then
      throw s!"Env.get: main {reprStr (toString m)} not present in consts"

  -- Section 3: anon_hints (delta-coded §2 ranks; ascending by design).
  let s3Start := (← get).idx
  let numHints ← getTag0Val
  reserCheck "§3 count" s3Start <| runPut (putTag0 numHints)
  if numHints.toNat > constOrder.size then
    throw s!"Env.get: hint count {numHints} exceeds const count \
             {constOrder.size} — possibly a pre-compact-keys .ixe; \
             recompile it"
  let st3 ← get
  let mut anonHints : Std.HashMap Address Lean.ReducibilityHints :=
    Std.HashMap.emptyWithCapacity (Nat.min numHints.toNat ((st3.bytes.size - st3.idx) / 2))
  let mut cursor : Nat := 0
  for _ in [:numHints.toNat] do
    let eStart := (← get).idx
    let delta ← getTag0Val
    if delta == 0 then
      throw "Env.get: zero hint index delta (§3 must be strictly \
             ascending) — possibly a pre-compact-keys .ixe; recompile it"
    let idx := cursor + delta.toNat - 1
    let addr ← match constOrder[idx]? with
      | some a => pure a
      | none =>
        throw s!"Env.get: hint index {idx} out of range ({constOrder.size} \
                 consts) — possibly a pre-compact-keys .ixe; recompile it"
    let hints ← getFusedHint
    anonHints := anonHints.insert addr hints
    cursor := idx + 1
    reserCheck "§3 hint" eStart <| runPut do
      putTag0 delta
      putFusedHint hints
  env := { env with anonHints }

  pure { env, storedRoot, constOrder, merkleTask, backing }

/-- §6 (comms) + optional §7 (circuit_meta) + merkle root + EOF verification
    shared by `getEnvVerifiedLazy` and `getEnvVerifiedForVerify`. -/
private def getEnvVerifiedTail (env : Env) (storedRoot : Address)
    (merkleTask : Task Address) : GetM (Env × Option CircuitMeta) := do
  let mut env := env
  -- Section 6: Comms.
  let s6Start := (← get).idx
  let numComms ← getTag0Val
  reserCheck "§6 count" s6Start <| runPut (putTag0 numComms)
  let st6 ← get
  let mut comms : Std.HashMap Address Comm :=
    Std.HashMap.emptyWithCapacity (Nat.min numComms.toNat ((st6.bytes.size - st6.idx) / 192))
  let mut prevCommAddr : Option Address := none
  for _ in [:numComms.toNat] do
    let eStart := (← get).idx
    let addr : Address ← Serialize.get
    let comm ← getComm
    if let some prev := prevCommAddr then
      if !addrLt prev addr then
        throw "Env.get: §6 comms not in strictly ascending address order"
    prevCommAddr := some addr
    comms := comms.insert addr comm
    reserCheck "§6 comm" eStart <| runPut do
      putBytes addr.hash
      putComm comm
  env := { env with comms }

  -- Optional Section 7: unhashed circuit metadata (`0xE8 0x10`), writer-checked.
  let circuitMeta ← if ← CircuitMeta.peekHasSection then
    let s7Start := (← get).idx
    let cm ← CircuitMeta.getSection
    match CircuitMeta.serSection cm with
    | .ok frag => reserCheck "§7 circuit_meta" s7Start frag
    | .error e => throw s!"serde gate (§7 circuit_meta): {e}"
    pure (some cm)
  else
    pure none

  let computedRoot := merkleTask.get
  if computedRoot != storedRoot then
    throw "Env.get: merkle root mismatch"

  let st ← get
  if st.idx != st.bytes.size then
    throw s!"Env.get: {st.bytes.size - st.idx} trailing bytes after final section"

  pure (env, circuitMeta)

private structure LazyPreVerify where
  env : Env
  storedRoot : Address
  merkleTask : Task Address
  backing : ByteArray
  namedRows : Array NamedRow
  namedSpans : Array NamedEntrySpan
  rowIdx : Std.HashMap Ix.Name Nat
  nameRev : NameReverseIndex
  flatNameTbl : Option (FlatPairTable Ix.Name)
  fileNameIdx : NameIndex

private def verifyNamedRangeWith (backing : ByteArray) (namedSpans : Array NamedEntrySpan)
    (nameRev : NameReverseIndex) (flatNameTbl? : Option (FlatPairTable Ix.Name))
    (fileNameIdx : NameIndex) (lo hi : Nat) :
    Except String Unit := do
  if lo ≥ hi then return ()
  let baseOff := namedSpans[lo]!.metaOff
  let endOff := namedSpans[hi - 1]!.eEnd
  let chunkBuf := backing.extract baseOff endOff
  let anon0 : Address :=
    if h : 0 < nameRev.size then ⟨nameRev[0].hash.extract 0 nameRev[0].hash.size⟩
    else Address.zero
  let anonHash := Ix.Name.mkAnon.getHash.hash
  let localAnon : Address := ⟨anonHash.extract 0 anonHash.size⟩
  for i in [lo:hi] do
    let s := namedSpans[i]!
    let relOff := s.metaOff - baseOff
    let parseOne : GetM (ConstantMeta × Option (Address × ConstantMeta)) := do
      let constMeta ← Env.getConstantMetaIndexedWithAnon nameRev anon0
      let origTag ← getU8I
      let original ← match origTag with
        | 0 => pure none
        | 1 => do
          let origAddr : Address ← Serialize.get
          let origMeta ← Env.getConstantMetaIndexedWithAnon nameRev anon0
          pure (some (origAddr, origMeta))
        | x => throw s!"getEnv: Named.original: invalid tag {x}"
      pure (constMeta, original)
    let (constMeta, original) ← match parseOne.run { idx := relOff, bytes := chunkBuf } with
      | .ok pair stAfter =>
        if stAfter.idx - relOff != s.metaLen then
          throw s!"Env.get: §5 metadata blob length mismatch (header says \
                   {s.metaLen}, parsed {stAfter.idx - relOff}) — possibly a \
                   pre-normal-levels .ixe; recompile it"
        pure pair
      | .error err _ => throw err
    let blob := match flatNameTbl? with
      | some nameTbl =>
        Env.runPutWithCapacity s.metaLen do
          Env.putConstantMetaFlat constMeta nameTbl localAnon
          match original with
          | none => putU8I 0
          | some (origAddr, origMeta) =>
            putU8I 1
            putBytes origAddr.hash
            Env.putConstantMetaFlat origMeta nameTbl localAnon
      | none =>
        Env.runPutWithCapacity s.metaLen do
          putConstantMetaIndexed constMeta fileNameIdx
          match original with
          | none => putU8I 0
          | some (origAddr, origMeta) =>
            putU8I 1
            putBytes origAddr.hash
            putConstantMetaIndexed origMeta fileNameIdx
    let hdrFrag := Env.runPutWithCapacity 32 do
      putTag0 s.nameIdx
      putTag0 s.constRank
      putFusedOptHint s.hints
      putTag0 blob.size.toUInt64
    checkSpan "§5 named" backing s.eStart s.metaOff hdrFrag
    if blob.size != s.metaLen then
      throw s!"serde gate (§5 named): writer produced {hdrFrag.size + blob.size} bytes for \
the {s.eEnd - s.eStart}-byte span at offset {s.eStart}"
    unless fragMatchesAt chunkBuf relOff blob do
      throw s!"serde gate (§5 named): writer bytes differ from input in span \
{s.eStart}..{s.eEnd}"

private def verifyAllNamedSpans (backing : ByteArray) (namedSpans : Array NamedEntrySpan)
    (nameRev : NameReverseIndex) (flatNameTbl? : Option (FlatPairTable Ix.Name))
    (fileNameIdx : NameIndex) (workers : Nat) :
    Except String Unit := do
  let maxTasks := Nat.max 1 workers
  if maxTasks == 1 || namedSpans.size ≤ 256 then
    verifyNamedRangeWith backing namedSpans nameRev flatNameTbl? fileNameIdx 0 namedSpans.size
  else
    let namedChunkSize := Nat.max 256 ((namedSpans.size + maxTasks - 1) / maxTasks)
    let numNamedChunks := (namedSpans.size + namedChunkSize - 1) / namedChunkSize
    let namedTasks := (Array.range numNamedChunks).map fun c =>
      let lo := c * namedChunkSize
      let hi := Nat.min ((c + 1) * namedChunkSize) namedSpans.size
      Task.spawn fun _ =>
        verifyNamedRangeWith backing namedSpans nameRev flatNameTbl? fileNameIdx lo hi
    for task in namedTasks do
      match task.get with
      | .ok () => pure ()
      | .error err => throw err

private structure LazyNameEntrySpan where
  eStart : Nat
  addr : Address
  tag : UInt8
  parentAddr : Address
  payloadOff : Nat
  payloadLen : Nat
  eEnd : Nat
  deriving Inhabited

private def getEnvVerifiedLazyPreVerify (maxDepth : Nat) (retainConsts : Bool)
    (workers : Nat) : GetM LazyPreVerify := do
  let p ← getEnvVerifiedPrefix maxDepth retainConsts workers
  let mut env := p.env
  let backing := p.backing
  let constOrder := p.constOrder
  let maxTasks := Nat.max 1 workers

  -- Section 4: Names. Scan framing linearly, verify UTF-8 + B2M16 + writer
  -- span round-trip in parallel chunks, link into one pre-sized HashMap, then
  -- verify order equals the writer's topological sort.
  let s4Start := (← get).idx
  let numNames ← getTag0Val
  reserCheck "§4 count" s4Start <| runPut (putTag0 numNames)
  let st4 ← get
  let nameCap := Nat.min numNames.toNat ((st4.bytes.size - st4.idx) / 65)
  let mut nameSpans : Array LazyNameEntrySpan := Array.emptyWithCapacity nameCap
  for _ in [:numNames.toNat] do
    let eStart := (← get).idx
    let addr ← Serialize.get
    let nTag ← getU8I
    match nTag with
    | 0 =>
      nameSpans := nameSpans.push
        { eStart, addr, tag := 0, parentAddr := Address.zero,
          payloadOff := 0, payloadLen := 0, eEnd := (← get).idx }
    | 1 | 2 =>
      let parentAddr ← Serialize.get
      let len := (← getTag0Val).toNat
      let payloadOff ← skipBytes len
      nameSpans := nameSpans.push
        { eStart, addr, tag := nTag, parentAddr, payloadOff, payloadLen := len,
          eEnd := payloadOff + len }
    | t => throw s!"getNameComponent: invalid tag {t}"

  let anonName := Ix.Name.mkAnon
  let anonAddr := anonName.getHash
  let verifyNameChunk (lo hi : Nat) : Except String (Array Env.ParsedNameItem) := do
    let mut out : Array Env.ParsedNameItem := Array.emptyWithCapacity (hi - lo)
    for i in [lo:hi] do
      let s := nameSpans[i]!
      if s.tag == 0 then
        if anonAddr != s.addr then
          throw s!"Env.get: §4 name stored under {reprStr (toString s.addr)} hashes elsewhere"
        let frag := Env.runPutWithCapacity 65 do
          putBytes s.addr.hash
          putU8I 0
        checkSpan "§4 name" backing s.eStart s.eEnd frag
        out := out.push (.anon s.addr)
      else if s.tag == 1 then
        let sBytes := backing.extract s.payloadOff (s.payloadOff + s.payloadLen)
        match String.fromUTF8? sBytes with
        | none => throw "getNameComponent: invalid UTF-8"
        | some str =>
          if Env.hashNameStrBytes s.parentAddr sBytes != s.addr then
            throw s!"Env.get: §4 name stored under {reprStr (toString s.addr)} hashes elsewhere"
          let frag := Env.runPutWithCapacity (129 + tag0ByteSize sBytes.size.toUInt64 + sBytes.size) do
            putBytes s.addr.hash
            putU8I 1
            putBytes s.parentAddr.hash
            putTag0 sBytes.size.toUInt64
            putBytes sBytes
          checkSpan "§4 name" backing s.eStart s.eEnd frag
          out := out.push (.str s.addr s.parentAddr str)
      else
        let nBytes := backing.extract s.payloadOff (s.payloadOff + s.payloadLen)
        let n := Nat.fromBytesLE nBytes.data
        if Env.hashNameNatVal s.parentAddr n != s.addr then
          throw s!"Env.get: §4 name stored under {reprStr (toString s.addr)} hashes elsewhere"
        let canonBytes := ByteArray.mk (Nat.toBytesLE n)
        let frag := Env.runPutWithCapacity (129 + tag0ByteSize canonBytes.size.toUInt64 + canonBytes.size) do
          putBytes s.addr.hash
          putU8I 2
          putBytes s.parentAddr.hash
          putTag0 canonBytes.size.toUInt64
          putBytes canonBytes
        checkSpan "§4 name" backing s.eStart s.eEnd frag
        out := out.push (.num s.addr s.parentAddr n)
    return out

  let mut envNames : Std.HashMap Address Ix.Name := Std.HashMap.emptyWithCapacity nameSpans.size
  let mut nameRev : NameReverseIndex := Array.emptyWithCapacity nameSpans.size
  let mut nameArr : Array Ix.Name := Array.emptyWithCapacity nameSpans.size
  let linkItem (envNames : Std.HashMap Address Ix.Name) (nameRev : NameReverseIndex)
      (nameArr : Array Ix.Name) (item : Env.ParsedNameItem) :
      Except String (Std.HashMap Address Ix.Name × NameReverseIndex × Array Ix.Name) :=
    match item with
    | .anon addr =>
      .ok (envNames.insert addr anonName, nameRev.push addr, nameArr.push anonName)
    | .str addr parentAddr str =>
      let parent? := match envNames.get? parentAddr with
        | some p => some p
        | none => if parentAddr == anonAddr then some anonName else none
      match parent? with
      | some parent =>
        let nm := Ix.Name.str parent str addr
        .ok (envNames.insert addr nm, nameRev.push addr, nameArr.push nm)
      | none =>
        .error s!"getNameComponent: missing parent address {reprStr (toString parentAddr)}"
    | .num addr parentAddr n =>
      let parent? := match envNames.get? parentAddr with
        | some p => some p
        | none => if parentAddr == anonAddr then some anonName else none
      match parent? with
      | some parent =>
        let nm := Ix.Name.num parent n addr
        .ok (envNames.insert addr nm, nameRev.push addr, nameArr.push nm)
      | none =>
        .error s!"getNameComponent: missing parent address {reprStr (toString parentAddr)}"

  if maxTasks == 1 || nameSpans.size ≤ 256 then
    match verifyNameChunk 0 nameSpans.size with
    | .error e => throw e
    | .ok items =>
      for item in items do
        match linkItem envNames nameRev nameArr item with
        | .ok (m, r, a) => envNames := m; nameRev := r; nameArr := a
        | .error e => throw e
  else
    let chunkSize := Nat.max 512 ((nameSpans.size + maxTasks - 1) / maxTasks)
    let numChunks := (nameSpans.size + chunkSize - 1) / chunkSize
    let tasks := (Array.range numChunks).map fun c =>
      let lo := c * chunkSize
      let hi := Nat.min ((c + 1) * chunkSize) nameSpans.size
      Task.spawn fun _ => verifyNameChunk lo hi
    for t in tasks do
      match t.get with
      | .error e => throw e
      | .ok items =>
        for item in items do
          match linkItem envNames nameRev nameArr item with
          | .ok (m, r, a) => envNames := m; nameRev := r; nameArr := a
          | .error e => throw e
  env := { env with names := envNames }

  let (sortedNames, flatNameTbl?, fallbackIdx?) := Env.topologicalSortNamesFlat envNames
  let orderMatches := sortedNames.size == nameRev.size && Id.run do
    for i in [:nameRev.size] do
      if sortedNames[i]!.1 != nameRev[i]! then return false
    return true
  if !orderMatches then
    throw "serde gate (§4): name order differs from the writer's \
           topological sort of the same name set"

  -- §5 metadata re-serialization resolves name references through the §4
  -- positions. Since `sortedNames.map (·.1) == nameRev`, `flatNameTbl?`
  -- already maps every §4 name address to its exact position without building
  -- an extra HashMap.
  let fileNameIdx : NameIndex := match flatNameTbl? with
    | some _ => {}
    | none => fallbackIdx?.getD (nameRev.zipIdx.foldl
        (fun acc (addr, i) => acc.insert addr i.toUInt64)
        (Std.HashMap.emptyWithCapacity nameRev.size))

  -- Section 5: Named — header fields scanned linearly, metadata parsed and
  -- writer-checked transiently in parallel chunks, retained as windows.
  let s5Start := (← get).idx
  let numNamed ← getTag0Val
  reserCheck "§5 count" s5Start <| runPut (putTag0 numNamed)
  let st5 ← get
  let namedCap := Nat.min numNamed.toNat ((st5.bytes.size - st5.idx) / 4)
  let mut namedRows : Array NamedRow := Array.emptyWithCapacity namedCap
  let mut namedSpans : Array NamedEntrySpan := Array.emptyWithCapacity namedCap
  let mut rowIdx : Std.HashMap Ix.Name Nat := Std.HashMap.emptyWithCapacity namedCap
  let mut addrToName : Std.HashMap Address Ix.Name := Std.HashMap.emptyWithCapacity namedCap
  let mut prevName : Option Ix.Name := none
  let uniqueNames := envNames.size == nameArr.size
  for _ in [:numNamed.toNat] do
    let eStart := (← get).idx
    let nameIdx ← getTag0Val
    let name ←
      if h : nameIdx.toNat < nameRev.size then
        if uniqueNames then
          pure nameArr[nameIdx.toNat]!
        else
          match envNames.get? nameRev[nameIdx.toNat] with
          | some name => pure name
          | none =>
            throw s!"getEnv: named entry references unknown name address {reprStr (toString nameRev[nameIdx.toNat])}"
      else
        throw s!"Env.get: §5 name index {nameIdx} out of range \
                 ({nameRev.size} names) — possibly a pre-compact-keys .ixe; \
                 recompile it"
    let constRank ← getTag0Val
    let constAddr ← match constOrder[constRank.toNat]? with
      | some a => pure a
      | none =>
        throw s!"Env.get: §5 constant index {constRank} out of range \
                 ({constOrder.size} consts) — possibly a pre-compact-keys \
                 .ixe; recompile it"
    let hints ← getFusedOptHint
    let metaLen := (← getTag0Val).toNat
    let stBefore ← get
    if stBefore.bytes.size - stBefore.idx < metaLen then
      throw s!"Env.get: §5 metadata blob needs {metaLen} bytes, have \
               {stBefore.bytes.size - stBefore.idx} — possibly a \
               pre-compact-keys .ixe; recompile it"
    let metaOff := stBefore.idx
    let eEnd := metaOff + metaLen
    set { stBefore with idx := eEnd }
    if let some prev := prevName then
      if !addrLt prev.getHash name.getHash then
        throw "serde gate (§5): named entries not in ascending name order"
    prevName := some name
    namedSpans := namedSpans.push { eStart, nameIdx, constRank, hints, metaOff, metaLen, eEnd }
    rowIdx := rowIdx.insert name namedRows.size
    namedRows := namedRows.push
      { name, nameIdx, constRank, addr := constAddr, hints,
        metaOff, metaLen }
    addrToName := addrToName.insert constAddr name
  env := { env with addrToName }
  pure { env, storedRoot := p.storedRoot, merkleTask := p.merkleTask,
         backing, namedRows, namedSpans, rowIdx, nameRev, flatNameTbl := flatNameTbl?, fileNameIdx }

/-- Streaming counterpart of `deEnv` + `serEnv` roundtrip verification.
    See the section comment above. -/
def getEnvVerifiedLazy (maxDepth : Nat := loadMaxDepth) (retainConsts : Bool := false)
    (workers : Nat := 32) : GetM LazyEnvParts := do
  let pre ← getEnvVerifiedLazyPreVerify maxDepth retainConsts workers
  match verifyAllNamedSpans pre.backing pre.namedSpans pre.nameRev pre.flatNameTbl pre.fileNameIdx workers with
  | .ok () => pure ()
  | .error err => throw err
  let (env', circuitMeta) ← getEnvVerifiedTail pre.env pre.storedRoot pre.merkleTask
  pure { env := env', namedRows := pre.namedRows, rowIdx := pre.rowIdx,
         nameRev := pre.nameRev, backing := pre.backing, circuitMeta }

/-- Run the streaming verified lazy load over an image. -/
def deEnvVerifiedLazy (bytes : ByteArray) (maxDepth : Nat := loadMaxDepth)
    (retainConsts : Bool := false) (workers : Nat := 32) :
    Except String LazyEnvParts :=
  match (getEnvVerifiedLazy maxDepth retainConsts workers).run { idx := 0, bytes } with
  | .ok parts _ => .ok parts
  | .error e _ => .error e

/-- IO variant of `deEnvVerifiedLazy` that optionally marks `nameRev` and
    `fileNameIdx` persistent before parallel §5 verification so multi-worker
    metadata verification avoids thread-shared RC contention on lookup tables. -/
def deEnvVerifiedLazyIO (bytes : ByteArray) (maxDepth : Nat := loadMaxDepth)
    (retainConsts : Bool := false) (workers : Nat := 32) (persistTables : Bool := false) :
    IO (Except String LazyEnvParts) := do
  match (getEnvVerifiedLazyPreVerify maxDepth retainConsts workers).run { idx := 0, bytes } with
  | .error e _ => return .error e
  | .ok pre st =>
    let maxTasks := Nat.max 1 workers
    let (nameRev, fileNameIdx) ← if persistTables && maxTasks > 1 && pre.namedSpans.size > 256 then do
        let nr ← unsafe Runtime.markPersistent pre.nameRev
        let fni ← unsafe Runtime.markPersistent pre.fileNameIdx
        pure (nr, fni)
      else pure (pre.nameRev, pre.fileNameIdx)
    match verifyAllNamedSpans pre.backing pre.namedSpans nameRev pre.flatNameTbl fileNameIdx maxTasks with
    | .error e => return .error e
    | .ok () =>
      match (getEnvVerifiedTail pre.env pre.storedRoot pre.merkleTask).run st with
      | .error e _ => return .error e
      | .ok (env', circuitMeta) _ =>
        return .ok { env := env', namedRows := pre.namedRows, rowIdx := pre.rowIdx,
                     nameRev, backing := pre.backing, circuitMeta }

/-- Verify-only streaming load: runs the full Header, §1 (blobs), §2 (consts),
    §3 (anon_hints), §6 (comms), §7 (circuit_meta), merkle-root, and EOF gates
    while retaining the decoded §2 `Constant`s in `LazyConstant.cache` and
    framing cleanly past §4 (names) and §5 (named) without building name tables
    or roundtripping per-name metadata. Leaves `names`, `named`, and `addrToName`
    empty; callers that inspect names must use `deEnvVerifiedLazy`. -/
def getEnvVerifiedForVerify (maxDepth : Nat := loadMaxDepth) (workers : Nat := 32)
    (retainConsts : Bool := false) : GetM Env := do
  let p ← getEnvVerifiedPrefix maxDepth retainConsts workers

  -- Skip Section 4 (Names): frame-check count and per-entry lengths without
  -- building name tables or running topological sort.
  let numNames := (← getTagN 0).value
  for _ in [:numNames.toNat] do
    let _ ← skipBytes 64
    let tag ← getU8
    match tag with
    | 0 => pure ()
    | 1 | 2 =>
      let _ ← skipBytes 64
      let len := (← getTagN 0).value
      let _ ← skipBytes len.toNat
    | t => throw s!"getNameComponent: invalid tag {t}"

  -- Skip Section 5 (Named): frame-check count, indices, hints, and metadata
  -- blob lengths without parsing or re-serializing per-name metadata.
  let numNamed := (← getTagN 0).value
  for _ in [:numNamed.toNat] do
    let nameIdx := (← getTagN 0).value
    if nameIdx.toNat ≥ numNames.toNat then
      throw s!"Env.get: §5 name index {nameIdx} out of range \
               ({numNames} names) — possibly a pre-compact-keys .ixe; \
               recompile it"
    let constRank := (← getTagN 0).value
    if constRank.toNat ≥ p.constOrder.size then
      throw s!"Env.get: §5 constant index {constRank} out of range \
               ({p.constOrder.size} consts) — possibly a pre-compact-keys \
               .ixe; recompile it"
    let _ ← getFusedOptHint
    let metaLen := (← getTagN 0).value
    let _ ← skipBytes metaLen.toNat

  let (env, _) ← getEnvVerifiedTail p.env p.storedRoot p.merkleTask
  pure env

/-- Run the verify-only streaming load (`getEnvVerifiedForVerify`) over an image. -/
def deEnvVerifiedForVerify (bytes : ByteArray) (maxDepth : Nat := loadMaxDepth)
    (workers : Nat := 32) : Except String Env :=
  match (getEnvVerifiedForVerify maxDepth workers).run { idx := 0, bytes } with
  | .ok env _ => .ok env
  | .error e _ => .error e

private def materializeNamedRange (parts : LazyEnvParts) (lo hi : Nat) :
    Except String (Array (Ix.Name × Named)) := do
  let mut out : Array (Ix.Name × Named) := Array.emptyWithCapacity (hi - lo)
  for i in [lo:hi] do
    let row := parts.namedRows[i]!
    let named ← row.materialize parts.backing parts.nameRev
    out := out.push (row.name, named)
  return out

private def spawnMaterializeNamedTasks (parts : LazyEnvParts) (workers : Nat := 32) :
    Array (Task (Except String (Array (Ix.Name × Named)))) :=
  let maxTasks := Nat.max 1 workers
  let rows := parts.namedRows
  let chunkSize := Nat.max 256 ((rows.size + maxTasks - 1) / maxTasks)
  let numChunks := (rows.size + chunkSize - 1) / chunkSize
  (Array.range numChunks).map fun c =>
    let lo := c * chunkSize
    let hi := Nat.min ((c + 1) * chunkSize) rows.size
    Task.spawn fun _ => materializeNamedRange parts lo hi

private def materializeConstRange (constArr : Array (Address × LazyConstant)) (lo hi : Nat) :
    Except String (Array (Address × LazyConstant)) := do
  let mut out : Array (Address × LazyConstant) := Array.emptyWithCapacity (hi - lo)
  for i in [lo:hi] do
    let (addr, lc) := constArr[i]!
    let parsed : Except String Constant := match lc.cache with
      | some c => .ok c
      | none =>
        let raw := lc.rawBytes
        deConstantAt raw 0 raw.size
    match parsed with
    | .ok c => out := out.push (addr, { lc with cache := some c })
    | .error e =>
      throw s!"materializeAll: constant {reprStr (toString addr)}: {e}"
  return out

/-- Materialize every §5 row into `env.named` — the eager `deEnv` view,
    for consumers not yet converted to per-row streaming. -/
def LazyEnvParts.materializeAllNamed (parts : LazyEnvParts) (workers : Nat := 32) :
    Except String Env := do
  let maxTasks := Nat.max 1 workers
  let mut named := parts.env.named
  if maxTasks == 1 || parts.namedRows.size ≤ 256 then
    let entries ← materializeNamedRange parts 0 parts.namedRows.size
    for (name, entry) in entries do
      named := named.insert name entry
  else
    let tasks := spawnMaterializeNamedTasks parts maxTasks
    for task in tasks do
      let entries ← task.get
      for (name, entry) in entries do
        named := named.insert name entry
  return { parts.env with named }

/-- Fully eager view: `materializeAllNamed` plus parsed-and-cached
    constants. Consumers that re-read constants repeatedly (the
    decompiler resolves its block `Muts` per projection) need the parse
    cached, or window re-parsing turns quadratic on big blocks. -/
def LazyEnvParts.materializeAll (parts : LazyEnvParts) : Except String Env := do
  let constArr := parts.env.consts.toArray
  if parts.namedRows.size ≤ 256 && constArr.size ≤ 256 then
    let env ← parts.materializeAllNamed
    let entries ← materializeConstRange constArr 0 constArr.size
    let mut consts : Std.HashMap Address LazyConstant := {}
    for (addr, lc) in entries do
      consts := consts.insert addr lc
    return { env with consts }
  else
    let namedTasks := spawnMaterializeNamedTasks parts
    let constChunkSize := Nat.max 256 ((constArr.size + 31) / 32)
    let numConstChunks := (constArr.size + constChunkSize - 1) / constChunkSize
    let constTasks := (Array.range numConstChunks).map fun c =>
      let lo := c * constChunkSize
      let hi := Nat.min ((c + 1) * constChunkSize) constArr.size
      Task.spawn fun _ => materializeConstRange constArr lo hi
    let mut named := parts.env.named
    for task in namedTasks do
      let entries ← task.get
      for (name, entry) in entries do
        named := named.insert name entry
    let mut consts : Std.HashMap Address LazyConstant := {}
    for task in constTasks do
      let entries ← task.get
      for (addr, lc) in entries do
        consts := consts.insert addr lc
    return { parts.env with named, consts }

/-- Serialize an Env to bytes with an optional unhashed §7 circuit-metadata
    section. Fails when the env is not self-contained: §3 hints and §5 named
    entries are index-keyed on the wire, so keys outside the stored
    consts/names are unrepresentable (see `Env.putEnv`). -/
def serEnvWithCircuitMeta (env : Env) (circuitMeta? : Option CircuitMeta) :
    Except String ByteArray :=
  let tasks := Env.spawnPutTasks env
  let cap := env.consts.fold (fun acc _ lc => acc + 68 + lc.len)
    (env.blobs.fold (fun acc _ b => acc + 68 + b.size)
      (env.named.size * 768 + env.names.size * 140 +
        env.anonHints.size * 8 + env.comms.size * 192 + 256))
  match (Env.putEnv env (some tasks) circuitMeta?).run.run (ByteArray.emptyWithCapacity cap) with
  | (.ok _, bytes) => .ok bytes
  | (.error e, _) => .error e

/-- Serialize an Env to bytes. Fails when the env is not
    self-contained: §3 hints and §5 named entries are index-keyed on
    the wire, so keys outside the stored consts/names are
    unrepresentable (see `Env.putEnv`). -/
def serEnv (env : Env) : Except String ByteArray :=
  serEnvWithCircuitMeta env none

/-- Deserialize an Env and its optional unhashed §7 circuit metadata from bytes
    (full metadata, pure Lean). -/
def deEnvWithCircuitMeta (bytes : ByteArray) (maxDepth : Nat := loadMaxDepth) :
    Except String (Env × Option CircuitMeta) :=
  runGet (Env.getEnvWithCircuitMeta maxDepth) bytes

/-- Deserialize an Env from bytes (full metadata, pure Lean). -/
def deEnv (bytes : ByteArray) (maxDepth : Nat := loadMaxDepth) : Except String Env :=
  runGet (Env.getEnv maxDepth) bytes

/-! ### Proved parallel wire-equality and parallel `Env` deallocation

Provides `envWireEqBPar`, `parallelDropEnv`, and `checkDecodedRoundTripPar`
with exact propositional equality theorems (`envWireEqBPar_eq`,
`parallelDropEnv_eq`, `checkDecodedRoundTripPar_eq`) ready for drop-in
`@[csimp]` wiring into `Ix.CompileM.LiveChecks`. -/

/-- Whether `lc'` preserves the wire bytes and decoded record of `lc`
    (identical to `Ix.CompileM.lazyConstantPreserved`). -/
@[expose] def lazyConstantWireEq (lc lc' : LazyConstant) : Bool :=
  if lc.off == lc'.off && lc.len == lc'.len &&
     lc.cache.isNone && lc'.cache.isNone &&
     lc.buf == lc'.buf then
    true
  else
    lc.rawBytes == lc'.rawBytes && lc.get? == lc'.get?

@[specialize] private def checkArrayRangeGo {α : Type} (arr : @& Array α) (p : α → Bool) (i : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if h : i < arr.size then
      p arr[i] && checkArrayRangeGo arr p (i + 1) fuel
    else
      true

private theorem checkArrayRangeGo_add {α : Type} (arr : Array α) (p : α → Bool) (i a b : Nat) :
    checkArrayRangeGo arr p i (a + b) =
      (checkArrayRangeGo arr p i a && checkArrayRangeGo arr p (i + a) b) := by
  induction a generalizing i with
  | zero => simp [checkArrayRangeGo]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [checkArrayRangeGo]
    by_cases h : i < arr.size
    · simp only [h, ↓reduceDIte, Bool.and_assoc]
      have hidx : i + (a + 1) = (i + 1) + a := by omega
      rw [hidx, ih (i + 1)]
    · simp only [h, ↓reduceDIte, Bool.true_and]
      have h' : ¬ (i + (a + 1) < arr.size) := by omega
      cases b with
      | zero => rfl
      | succ b' => simp [checkArrayRangeGo, h']

private theorem checkArrayRangeGo_ge {α : Type} (arr : Array α) (p : α → Bool)
    (i fuel : Nat) (hge : arr.size ≤ i + fuel) :
    checkArrayRangeGo arr p i fuel = checkArrayRangeGo arr p i (arr.size - i) := by
  induction fuel generalizing i with
  | zero =>
    have hsub : arr.size - i = 0 := by omega
    rw [hsub]
  | succ fuel ih =>
    simp only [checkArrayRangeGo]
    by_cases h : i < arr.size
    · have hsub : arr.size - i = (arr.size - (i + 1)) + 1 := by omega
      rw [hsub]
      simp only [checkArrayRangeGo, h, ↓reduceDIte]
      rw [ih (i + 1) (by omega)]
    · have hsub : arr.size - i = 0 := by omega
      rw [hsub]
      simp [checkArrayRangeGo, h]

private theorem checkArrayRangeGo_eq_list_all {α : Type} (arr : Array α) (p : α → Bool) (i : Nat) :
    checkArrayRangeGo arr p i (arr.size - i) = (arr.toList.drop i).all p := by
  have hgo : ∀ k, ∀ i, k = arr.size - i →
      checkArrayRangeGo arr p i k = (arr.toList.drop i).all p := by
    intro k
    induction k with
    | zero =>
      intro i hk
      have hge : arr.size ≤ i := by omega
      have hdrop : arr.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using hge)
      rw [hdrop]
      rfl
    | succ k ih =>
      intro i hk
      have hi : i < arr.size := by omega
      have hiL : i < arr.toList.length := by simpa using hi
      have hdrop : arr.toList.drop i = arr[i] :: arr.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons hiL]
        rfl
      rw [hdrop, List.all_cons]
      simp only [checkArrayRangeGo, hi, ↓reduceDIte]
      rw [ih (i + 1) (by omega)]
  exact hgo (arr.size - i) i rfl

@[specialize] private def spawnArrayAllTasks {α : Type} (arr : Array α) (p : α → Bool) (chunkSize : Nat) :
    Nat → Nat → List (Task Bool)
  | _, 0 => []
  | lo, k + 1 =>
    let t := Task.spawn fun _ => checkArrayRangeGo arr p lo chunkSize
    t :: spawnArrayAllTasks arr p chunkSize (lo + chunkSize) k

private theorem spawnArrayAllTasks_all {α : Type} (arr : Array α) (p : α → Bool)
    (chunkSize lo k : Nat) :
    (spawnArrayAllTasks arr p chunkSize lo k).all (·.get) =
      checkArrayRangeGo arr p lo (k * chunkSize) := by
  induction k generalizing lo with
  | zero => simp [spawnArrayAllTasks, checkArrayRangeGo]
  | succ k ih =>
    simp only [spawnArrayAllTasks, List.all_cons, ih]
    have hmul : (k + 1) * chunkSize = chunkSize + k * chunkSize := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hmul, checkArrayRangeGo_add]
    rfl

/-- Parallel `all` over an `Array` across `workers` tasks. Proved equal to
    `arr.toList.all p` (`arrayAllPar_eq`). -/
@[specialize] def arrayAllPar {α : Type} (arr : Array α) (p : α → Bool) (workers : Nat := 32) : Bool :=
  let n := arr.size
  if workers ≤ 1 || n ≤ 256 then
    checkArrayRangeGo arr p 0 n
  else
    let chunkSize := Nat.max 64 ((n + workers - 1) / workers)
    let numChunks := (n + chunkSize - 1) / chunkSize
    let tasks := spawnArrayAllTasks arr p chunkSize 0 numChunks
    tasks.all (·.get)

theorem arrayAllPar_eq {α : Type} (arr : Array α) (p : α → Bool) (workers : Nat) :
    arrayAllPar arr p workers = arr.toList.all p := by
  have hBase : checkArrayRangeGo arr p 0 arr.size = arr.toList.all p := by
    have h0 := checkArrayRangeGo_eq_list_all arr p 0
    simpa only [Nat.sub_zero, List.drop_zero] using h0
  unfold arrayAllPar
  dsimp only
  split
  · exact hBase
  · rw [spawnArrayAllTasks_all]
    let c := Nat.max 64 ((arr.size + workers - 1) / workers)
    have hc : 0 < c := Nat.lt_of_lt_of_le (by decide : 0 < 64) (Nat.le_max_left _ _)
    have hge : arr.size ≤ 0 + ((arr.size + c - 1) / c) * c := by
      have hdiv := Nat.div_add_mod (arr.size + c - 1) c
      have hmod := Nat.mod_lt (arr.size + c - 1) hc
      have hmul : ((arr.size + c - 1) / c) * c = c * ((arr.size + c - 1) / c) := Nat.mul_comm _ _
      omega
    rw [checkArrayRangeGo_ge _ _ _ _ hge, Nat.sub_zero]
    exact hBase

/-- Parallel `all` over a `Std.HashMap` via `toArray` and `arrayAllPar`.
    Proved equal to `m.toList.all p` (`hashMapAllPar_eq`). -/
@[specialize] def hashMapAllPar {α β : Type} [BEq α] [Hashable α] (m : @& Std.HashMap α β)
    (p : α × β → Bool) (workers : Nat := 32) : Bool :=
  arrayAllPar m.toArray p workers

theorem hashMapAllPar_eq {α β : Type} [BEq α] [Hashable α] (m : Std.HashMap α β)
    (p : α × β → Bool) (workers : Nat) :
    hashMapAllPar m p workers = m.toList.all p := by
  rw [hashMapAllPar, arrayAllPar_eq, Std.HashMap.toList_toArray]

/-- Reference specification matching `Ix.CompileM.LiveChecks.envWireEqB`. -/
@[expose] def envWireEqBSpec (a b : Env) : Bool :=
  a.consts.size == b.consts.size &&
  a.consts.toList.all (fun (k, lc) =>
    match b.consts.get? k with
    | some lc' => lazyConstantWireEq lc lc'
    | none => false) &&
  a.blobs.size == b.blobs.size &&
  a.blobs.toList.all (fun (k, v) => b.blobs.get? k == some v) &&
  a.anonHints.size == b.anonHints.size &&
  a.anonHints.toList.all (fun (k, v) => b.anonHints.get? k == some v) &&
  a.names.size == b.names.size &&
  a.names.toList.all (fun (k, n) =>
    match b.names.get? k with
    | some n' => Ix.Name.beqRaw n n'
    | none => false) &&
  a.named.size == b.named.size &&
  a.named.toList.all (fun (k, d) =>
    match b.named.getKey? k, b.named.get? k with
    | some k', some d' => Ix.Name.beqRaw k' k && d' == d
    | _, _ => false) &&
  a.comms.size == b.comms.size &&
  a.comms.toList.all (fun (k, v) => b.comms.get? k == some v) &&
  a.main == b.main &&
  a.assumptions.size == b.assumptions.size &&
  a.assumptions.toList.all (fun x => b.assumptions.contains x) &&
  a.roleBinding == b.roleBinding &&
  a.envelopeVersion == b.envelopeVersion

/-- Parallel, `Array`-chunked implementation of `envWireEqBSpec`.
    Proved equal via `envWireEqBPar_eq`. -/
def envWireEqBPar (a b : @& Env) (workers : Nat := 32) : Bool :=
  let scalarOk :=
    a.consts.size == b.consts.size &&
    a.blobs.size == b.blobs.size &&
    a.anonHints.size == b.anonHints.size &&
    a.names.size == b.names.size &&
    a.named.size == b.named.size &&
    a.comms.size == b.comms.size &&
    a.main == b.main &&
    a.assumptions.size == b.assumptions.size &&
    a.roleBinding == b.roleBinding &&
    a.envelopeVersion == b.envelopeVersion
  if !scalarOk then
    false
  else
    let wBig := Nat.max 1 (workers / 2)
    let wSmall := Nat.max 1 (workers / 8)
    let tConsts := Task.spawn fun _ =>
      hashMapAllPar a.consts (fun (k, lc) =>
        match b.consts.get? k with
        | some lc' => lazyConstantWireEq lc lc'
        | none => false) wBig
    let tBlobs := Task.spawn fun _ =>
      hashMapAllPar a.blobs (fun (k, v) => b.blobs.get? k == some v) wSmall
    let tHints := Task.spawn fun _ =>
      hashMapAllPar a.anonHints (fun (k, v) => b.anonHints.get? k == some v) wSmall
    let tNames := Task.spawn fun _ =>
      hashMapAllPar a.names (fun (k, n) =>
        match b.names.get? k with
        | some n' => Ix.Name.beqRaw n n'
        | none => false) wBig
    let tNamed := Task.spawn fun _ =>
      hashMapAllPar a.named (fun (k, d) =>
        match b.named.getKey? k, b.named.get? k with
        | some k', some d' => Ix.Name.beqRaw k' k && d' == d
        | _, _ => false) wBig
    let tComms := Task.spawn fun _ =>
      hashMapAllPar a.comms (fun (k, v) => b.comms.get? k == some v) wSmall
    let assumOk := a.assumptions.toList.all (fun x => b.assumptions.contains x)
    tConsts.get && tBlobs.get && tHints.get && tNames.get && tNamed.get && tComms.get && assumOk

private theorem bool_and_rearrange
    (s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    (if !(s1 && s2 && s3 && s4 && s5 && s6 && s7 && s8 && s9 && s10) then false
     else b1 && b2 && b3 && b4 && b5 && b6 && b7) =
    (s1 && b1 && s2 && b2 && s3 && b3 && s4 && b4 && s5 && b5 && s6 && b6 &&
      s7 && s8 && b7 && s9 && s10) := by
  by_cases hs : (s1 && s2 && s3 && s4 && s5 && s6 && s7 && s8 && s9 && s10) = true
  · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_true] at hs
    rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Bool.and_assoc]
  · have hsf : (s1 && s2 && s3 && s4 && s5 && s6 && s7 && s8 && s9 && s10) = false :=
      Bool.eq_false_iff.mpr hs
    simp only [hsf, Bool.not_false, ↓reduceIte]
    symm
    apply Bool.eq_false_iff.mpr
    intro htrue
    simp only [Bool.and_eq_true] at htrue
    rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, h2⟩, _⟩, h3⟩, _⟩, h4⟩, _⟩, h5⟩, _⟩, h6⟩, _⟩, h7⟩, h8⟩, _⟩, h9⟩, h10⟩
    exact hs (by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])

theorem envWireEqBPar_eq (a b : Env) (workers : Nat) :
    envWireEqBPar a b workers = envWireEqBSpec a b := by
  unfold envWireEqBPar envWireEqBSpec
  let wBig := Nat.max 1 (workers / 2)
  let wSmall := Nat.max 1 (workers / 8)
  have h1 : (Task.spawn fun _ =>
      hashMapAllPar a.consts (fun (k, lc) =>
        match b.consts.get? k with
        | some lc' => lazyConstantWireEq lc lc'
        | none => false) wBig).get =
      a.consts.toList.all (fun (k, lc) =>
        match b.consts.get? k with
        | some lc' => lazyConstantWireEq lc lc'
        | none => false) := hashMapAllPar_eq _ _ _
  have h2 : (Task.spawn fun _ =>
      hashMapAllPar a.blobs (fun (k, v) => b.blobs.get? k == some v) wSmall).get =
      a.blobs.toList.all (fun (k, v) => b.blobs.get? k == some v) := hashMapAllPar_eq _ _ _
  have h3 : (Task.spawn fun _ =>
      hashMapAllPar a.anonHints (fun (k, v) => b.anonHints.get? k == some v) wSmall).get =
      a.anonHints.toList.all (fun (k, v) => b.anonHints.get? k == some v) := hashMapAllPar_eq _ _ _
  have h4 : (Task.spawn fun _ =>
      hashMapAllPar a.names (fun (k, n) =>
        match b.names.get? k with
        | some n' => Ix.Name.beqRaw n n'
        | none => false) wBig).get =
      a.names.toList.all (fun (k, n) =>
        match b.names.get? k with
        | some n' => Ix.Name.beqRaw n n'
        | none => false) := hashMapAllPar_eq _ _ _
  have h5 : (Task.spawn fun _ =>
      hashMapAllPar a.named (fun (k, d) =>
        match b.named.getKey? k, b.named.get? k with
        | some k', some d' => Ix.Name.beqRaw k' k && d' == d
        | _, _ => false) wBig).get =
      a.named.toList.all (fun (k, d) =>
        match b.named.getKey? k, b.named.get? k with
        | some k', some d' => Ix.Name.beqRaw k' k && d' == d
        | _, _ => false) := hashMapAllPar_eq _ _ _
  have h6 : (Task.spawn fun _ =>
      hashMapAllPar a.comms (fun (k, v) => b.comms.get? k == some v) wSmall).get =
      a.comms.toList.all (fun (k, v) => b.comms.get? k == some v) := hashMapAllPar_eq _ _ _
  dsimp only
  rw [h1, h2, h3, h4, h5, h6]
  exact bool_and_rearrange _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

@[noinline] private def dropSliceCount {α : Type} (slice : Array α) : Nat :=
  slice.size

private def sliceArrayForDrop {α : Type} (arr : Array α) (workers : Nat) : List (Array α) :=
  let n := arr.size
  if n == 0 then []
  else
    let w := Nat.max 1 workers
    let chunkSize := Nat.max 64 ((n + w - 1) / w)
    let numChunks := (n + chunkSize - 1) / chunkSize
    go 0 numChunks chunkSize n []
where
  go (lo : Nat) : Nat → Nat → Nat → List (Array α) → List (Array α)
    | 0, _, _, acc => acc
    | k + 1, chunkSize, n, acc =>
      let hi := Nat.min (lo + chunkSize) n
      go hi k chunkSize n (arr.extract lo hi :: acc)

@[noinline] private def spawnDropSlices {α : Type} : List (Array α) → List (Task Nat)
  | [] => []
  | slice :: rest => Task.spawn (fun _ => dropSliceCount slice) :: spawnDropSlices rest

@[noinline] private def waitDropTasks : List (Task Nat) → Nat
  | [] => 0
  | t :: rest => t.get + waitDropTasks rest

@[noinline] private def keepBoolWithDropCount (n : Nat) (b : Bool) : Bool :=
  Nat.beq n (n + 1) || b

private theorem keepBoolWithDropCount_eq (n : Nat) (b : Bool) :
    keepBoolWithDropCount n b = b := by
  unfold keepBoolWithDropCount
  have h : Nat.beq n (n + 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro heq
    have := Nat.eq_of_beq_eq_true heq
    omega
  rw [h, Bool.false_or]

/-- Deallocate an owned `Env`'s hash-map bucket arrays in parallel across worker
    tasks before returning `b`. Propositionally equal to `b`
    (`parallelDropEnv_eq`), avoiding multi-second single-threaded teardown of
    MT-marked `deEnvWithCircuitMeta` environments. -/
@[noinline] def parallelDropEnv (env : Env) (b : Bool) (workers : Nat := 32) : Bool :=
  let { consts, named, blobs, names, comms, addrToName, main, assumptions, anonHints, roleBinding, .. } := env
  -- Phase 1: slice all bucket arrays BEFORE spawning workers so the parent maps
  -- are dropped first (decrementing bucket-head RCs 2 -> 1 in ~5 ms), giving
  -- each worker sole ownership (RC = 1) to free all interior nodes in parallel.
  let sConsts := sliceArrayForDrop consts.inner.inner.buckets workers
  let sNamed  := sliceArrayForDrop named.inner.inner.buckets workers
  let sNames  := sliceArrayForDrop names.inner.inner.buckets (Nat.max 1 (workers / 2))
  let sA2N    := sliceArrayForDrop addrToName.inner.inner.buckets (Nat.max 1 (workers / 4))
  let sBlobs  := sliceArrayForDrop blobs.inner.inner.buckets (Nat.max 1 (workers / 4))
  let tConsts := spawnDropSlices sConsts
  let tNamed  := spawnDropSlices sNamed
  let tNames  := spawnDropSlices sNames
  let tA2N    := spawnDropSlices sA2N
  let tBlobs  := spawnDropSlices sBlobs
  let tRest   := Task.spawn fun _ =>
    comms.size + assumptions.size + anonHints.size +
      (if main.isSome then 1 else 0) + (if roleBinding.isSome then 1 else 0)
  let total :=
    waitDropTasks tConsts + waitDropTasks tNamed + waitDropTasks tNames +
    waitDropTasks tA2N + waitDropTasks tBlobs + tRest.get
  keepBoolWithDropCount total b

theorem parallelDropEnv_eq (env : Env) (b : Bool) (workers : Nat) :
    parallelDropEnv env b workers = b := by
  unfold parallelDropEnv
  exact keepBoolWithDropCount_eq _ _

/-- Specification matching `Ix.CompileM.LiveChecks.checkDecodedRoundTrip`. -/
@[expose] def checkDecodedRoundTripSpec (artifact : Env) (cm? : Option CircuitMeta)
    (bytes : ByteArray) : Except String Unit := do
  let (decoded, cm?') ← deEnvWithCircuitMeta bytes
  unless envWireEqBSpec artifact decoded do
    throw "live cert check: deEnvWithCircuitMeta env mismatch after serialization"
  unless cm?' == cm? do
    throw "live cert check: deEnvWithCircuitMeta §7 circuit_meta mismatch after serialization"

/-- Parallel decoded round-trip check: decodes via `deEnvWithCircuitMeta`,
    compares via `envWireEqBPar`, and deallocates `decoded` in parallel via
    `parallelDropEnv`. Proved equal to `checkDecodedRoundTripSpec`. -/
def checkDecodedRoundTripPar (artifact : Env) (cm? : Option CircuitMeta)
    (bytes : ByteArray) (workers : Nat := 32) : Except String Unit := do
  let (decoded, cm?') ← deEnvWithCircuitMeta bytes
  let eqOk := envWireEqBPar artifact decoded workers
  let eqOk := parallelDropEnv decoded eqOk workers
  unless eqOk do
    throw "live cert check: deEnvWithCircuitMeta env mismatch after serialization"
  unless cm?' == cm? do
    throw "live cert check: deEnvWithCircuitMeta §7 circuit_meta mismatch after serialization"

theorem checkDecodedRoundTripPar_eq (artifact : Env) (cm? : Option CircuitMeta)
    (bytes : ByteArray) (workers : Nat) :
    checkDecodedRoundTripPar artifact cm? bytes workers =
      checkDecodedRoundTripSpec artifact cm? bytes := by
  unfold checkDecodedRoundTripPar checkDecodedRoundTripSpec
  cases deEnvWithCircuitMeta bytes with
  | error e => rfl
  | ok p =>
    rcases p with ⟨decoded, cm?'⟩
    dsimp only [bind, Except.bind]
    rw [parallelDropEnv_eq, envWireEqBPar_eq]

/-- Compute section sizes for debugging.
    Returns (blobs, consts, anonHints, names, named, comms). -/
def envSectionSizes (env : Env) : Nat × Nat × Nat × Nat × Nat × Nat := Id.run do
  -- Blobs section
  let blobsBytes := runPut do
    let blobs := env.blobs.toArray.qsort fun a b => addrLt a.1 b.1
    putTagN 0 0 blobs.size.toUInt64
    for (addr, bytes) in blobs do
      Serialize.put addr
      putTagN 0 0 bytes.size.toUInt64
      putBytes bytes

  -- Consts section
  let consts := env.consts.toArray.qsort fun a b => addrLt a.1 b.1
  let constsBytes := runPut do
    putTagN 0 0 consts.size.toUInt64
    for (addr, lc) in consts do
      Serialize.put addr
      let bytes := lc.rawBytes
      putTagN 0 0 bytes.size.toUInt64
      putBytes bytes

  -- anon_hints section: delta-coded §2 ranks + fused hints. The sort
  -- is load-bearing (delta widths depend on it). Sizes assume a
  -- well-formed env — an out-of-consts key falls back to rank 0 here
  -- (diagnostics only; `serEnv` is where that is a hard error).
  let constIdx : Std.HashMap Address UInt64 := consts.zipIdx.foldl
    (fun acc ((addr, _), i) => acc.insert addr i.toUInt64)
    (Std.HashMap.emptyWithCapacity consts.size)
  let hintsBytes := runPut do
    let hintPairs := env.anonHints.toArray.qsort fun a b => addrLt a.1 b.1
    putTagN 0 0 hintPairs.size.toUInt64
    let mut prevRank : UInt64 := 0
    for (addr, hints) in hintPairs do
      let rank := constIdx.get? addr |>.getD 0
      putTagN 0 0 (rank + 1 - prevRank)
      putFusedHint hints
      prevRank := rank + 1

  -- Names section
  let (sortedNames, nameIdx) := Env.topologicalSortNames env.names
  let namesBytes := runPut do
    putTagN 0 0 sortedNames.size.toUInt64
    for (addr, name) in sortedNames do
      Serialize.put addr
      Env.putNameComponent name

  -- Named section (name §4-index + const §2 rank + fused hint +
  -- length-prefixed metadata blob; absolute indices, so per-entry
  -- sizes are iteration-order independent — never delta-code here).
  -- Missing keys fall back to index 0 (diagnostics only).
  let namedBytes := runPut do
    let named := env.named.toArray.qsort fun a b => addrLt a.1.getHash b.1.getHash
    putTagN 0 0 named.size.toUInt64
    for (name, namedEntry) in named do
      putTagN 0 0 (nameIdx.get? name.getHash |>.getD 0)
      putTagN 0 0 (constIdx.get? namedEntry.addr |>.getD 0)
      putFusedOptHint namedEntry.hints
      let blob := runPut do
        putConstantMetaIndexed namedEntry.constMeta nameIdx
        match namedEntry.original with
        | none => putU8 0
        | some (origAddr, origMeta) =>
          putU8 1
          Serialize.put origAddr
          putConstantMetaIndexed origMeta nameIdx
      putTagN 0 0 blob.size.toUInt64
      putBytes blob

  -- Comms section
  let commsBytes := runPut do
    let comms := env.comms.toArray.qsort fun a b => addrLt a.1 b.1
    putTagN 0 0 comms.size.toUInt64
    for (addr, comm) in comms do
      Serialize.put addr
      putComm comm

  ( blobsBytes.size, constsBytes.size, hintsBytes.size, namesBytes.size,
    namedBytes.size, commsBytes.size )

/-! ## Rust FFI Serialization -/

@[extern "rs_ser_env"]
opaque rsSerEnvFFI : @& RawEnv → Except String ByteArray

/-- Serialize an Ixon.Env to bytes using Rust. -/
def rsSerEnv (env : Env) : Except String ByteArray :=
  rsSerEnvFFI env.toRawEnv

@[extern "rs_de_env"]
opaque rsDeEnvFFI : @& ByteArray → Except String RawEnv

/-- Deserialize bytes to an Ixon.Env using Rust (full, eager materialization). -/
def rsDeEnv (bytes : ByteArray) : Except String Env :=
  return (← rsDeEnvFFI bytes).toEnv

/-! ### Lazy/anon deserialization (zero-copy `.ixe` load for the check path)

The Rust side (`rs_de_env_lazy`) parses the env once — reusing the proven
parser, so every metadata variant (e.g. `mdata`) is handled — and returns:
constants as `(addr, offset, len)` windows into the buffer we pass in,
`name → addr`, per-`Defn` reducibility hints, and copied blobs. We then
reconstruct an `Env` whose constants are byte-window `LazyConstant`s over that
*same* buffer, so no constant body is copied across the FFI boundary and only
the checked closure is ever materialized. This is the Lean counterpart of the
Rust kernel's anon load (`get_anon`): lazy + metadata-light. (The `.ixe` is
held resident via `readBinFile` rather than mmap'd; see `get_anon_mmap` for the
mmap variant the native kernel uses.) -/

/-- A constant as an offset window `[offset, offset+len)` into the source buffer. -/
structure RawConstSlice where
  addr : Address
  offset : UInt64
  len : UInt64
  deriving Inhabited

/-- A named entry reduced to `name → addr`. -/
structure RawNamedLite where
  name : Ix.Name
  addr : Address
  /-- Per-name reducibility hints from the §5 entry header. -/
  hints : Option Lean.ReducibilityHints := none
  deriving Inhabited

/-- Metadata-light env returned by `rs_de_env_lazy`. Field order
    matters: the Rust builder addresses constructor slots 0-6. -/
structure RawEnvLazy where
  consts : Array RawConstSlice
  named : Array RawNamedLite
  blobs : Array RawBlob
  /-- Bundle root (`Env.main`) from the header. -/
  main : Option Address := none
  /-- Bundle trust boundary (`Env.assumptions`), in header order. -/
  assumptions : Array Address := #[]
  /-- Reducibility hints (`Env.anonHints`) from the hints section. -/
  anonHints : Array (Address × Lean.ReducibilityHints) := #[]
  roleBinding : Option RoleBinding := none
  deriving Inhabited

/-- Reconstruct an `Env` from a `RawEnvLazy` and the original buffer `buf`.
    Constants become `LazyConstant.ofSlice buf offset len` — zero-copy windows
    that share `buf`. `buf` MUST be the exact buffer passed to `rs_de_env_lazy`
    (offsets are relative to it). -/
def RawEnvLazy.toEnv (raw : RawEnvLazy) (buf : ByteArray) : Env := Id.run do
  let mut env : Env := { consts := Std.HashMap.emptyWithCapacity raw.consts.size
                         named := Std.HashMap.emptyWithCapacity raw.named.size
                         blobs := Std.HashMap.emptyWithCapacity raw.blobs.size
                         addrToName := Std.HashMap.emptyWithCapacity raw.named.size
                         main := raw.main
                         roleBinding := raw.roleBinding
                         assumptions := raw.assumptions.foldl (·.insert ·)
                           (Std.HashSet.emptyWithCapacity raw.assumptions.size)
                         anonHints := raw.anonHints.foldl
                           (fun m (a, h) => m.insert a h)
                           (Std.HashMap.emptyWithCapacity raw.anonHints.size) }
  for ⟨addr, offset, len⟩ in raw.consts do
    env := { env with
      consts := env.consts.insert addr
        (LazyConstant.ofSlice buf offset.toNat len.toNat) }
  for n in raw.named do
    env := env.registerName n.name
      { addr := n.addr, constMeta := .empty, hints := n.hints }
  for ⟨addr, bytes⟩ in raw.blobs do
    env := { env with blobs := env.blobs.insert addr bytes }
  return env

@[extern "rs_de_env_lazy"]
opaque rsDeEnvLazyFFI : @& ByteArray → Except String RawEnvLazy

/-- Lazy, zero-copy, metadata-light deserialization for the Aiur check path.
    Constants are byte-window `LazyConstant`s into `bytes` (parsed on demand,
    only for the checked closure); binder metadata is dropped, keeping just
    `name → addr` and per-`Defn` hints. The returned env borrows `bytes` — keep
    it reachable (the windows hold references, so it stays alive automatically).
    This is the Lean counterpart of the Rust kernel's anon load (`get_anon`):
    lazy + metadata-light, over a resident buffer. -/
def deEnvAnon (bytes : ByteArray) : Except String Env :=
  return (← rsDeEnvLazyFFI bytes).toEnv bytes

/-- Check that every uncached constant record in `env` nests within `maxDepth`
    (`Ix.Kernel.Admission.Depth.within`) before any caller decodes it. -/
def Env.checkDepthWithin (env : Env) (maxDepth : Nat := loadMaxDepth) : Except String Unit := do
  for (addr, lc) in env.consts do
    unless lc.withinDepth maxDepth do
      throw (depthLimitError maxDepth addr)

/-- Anonymous-only deserialization: keep blobs + consts + anon_hints
    and stop — the metadata sections (names/named/comms) are laid out
    after the hints and never touched. Returns a `RawEnv` whose
    `named`/`names`/`comms` arrays are empty. -/
@[extern "rs_de_env_anon"]
opaque rsDeEnvAnonFFI : @& ByteArray → Except String RawEnv

/-- Anonymous-only `rsDeEnv`. The returned `Env` has empty
    `named`/`names`/`comms` (and `addrToName`) and is suitable for
    anon-mode kernel workflows. -/
def rsDeEnvAnon (bytes : ByteArray) : Except String Env :=
  return (← rsDeEnvAnonFFI bytes).toEnv

/-! ### Env diff (`rs_diff_envs`)

The diff is computed in Rust (`ixon::diff::diff_envs`): both inputs are
parsed with the full reader (so `Named.original` participates), the
report below is marshaled back with names pre-rendered (`Name::pretty`)
and pre-sorted, addresses raw. Field order in these structures matters:
the Rust builders address constructor slots positionally (see
`crates/ffi/src/lean_ixon/diff.rs` and the `LeanIxonEnvDiff` layout in
`crates/ffi/src/lean.rs`). -/

/-- Per-env entity counts for the diff header. -/
structure EnvStats where
  consts : UInt64
  named : UInt64
  blobs : UInt64
  comms : UInt64
  deriving Inhabited, BEq

/-- One name present in both envs whose constant address changed.
    `fields` is never empty: `"kind"` marks a variant change and
    `"encoding"` an address change with no detected semantic field
    difference (table reorder / sharing-decision churn). `metaFields`
    is only populated in meta mode. `rippled` is the root-cause
    verdict: true iff the address change is fully explained by
    dependency re-addressing (re-classified under the old→new quotient
    of all changed rows, every residual label is
    `"encoding"`/`"block-siblings"`); `fields` stays the strict
    classification. -/
structure NamedDiff where
  name : String
  oldAddr : Address
  newAddr : Address
  oldKind : String
  newKind : String
  fields : Array String
  metaFields : Array String
  rippled : Bool
  deriving Inhabited, BEq

/-- Report produced by `rsDiffEnvs`. Set-difference lists are complete
    (display layers cap as needed); name-keyed arrays are sorted by
    pretty name, address arrays ascending. -/
structure EnvDiff where
  /-- `none` = unchanged, otherwise `(first env's main, second's)`. -/
  mainChanged : Option (Option Address × Option Address)
  assumptionsAdded : Array Address
  assumptionsRemoved : Array Address
  namedAdded : Array (String × Address)
  namedRemoved : Array (String × Address)
  namedChanged : Array NamedDiff
  /-- Same constant address, different metadata (meta mode only). -/
  namedMetaOnly : Array (String × Array String)
  commsAdded : Array Address
  commsRemoved : Array Address
  commsChanged : Array Address
  constsOnlyA : Array Address
  constsOnlyB : Array Address
  blobsOnlyA : Array Address
  blobsOnlyB : Array Address
  /-- Hint deltas for constants present in BOTH envs, rendered as
      `"opaque" | "abbrev" | "regular(N)" | "none"`. -/
  hintsChanged : Array (Address × String × String)
  statsA : EnvStats
  statsB : EnvStats
  /-- Binding bytes and address are compared even without metadata mode. -/
  roleBindingChanged : Option (Option Address × Option Address) := none
  deriving Inhabited, BEq

/-- True when no difference was found (ignores `statsA`/`statsB`,
    which are always populated). -/
def EnvDiff.isEmpty (d : EnvDiff) : Bool :=
  d.mainChanged.isNone
  && d.roleBindingChanged.isNone
  && d.assumptionsAdded.isEmpty && d.assumptionsRemoved.isEmpty
  && d.namedAdded.isEmpty && d.namedRemoved.isEmpty
  && d.namedChanged.isEmpty && d.namedMetaOnly.isEmpty
  && d.commsAdded.isEmpty && d.commsRemoved.isEmpty && d.commsChanged.isEmpty
  && d.constsOnlyA.isEmpty && d.constsOnlyB.isEmpty
  && d.blobsOnlyA.isEmpty && d.blobsOnlyB.isEmpty
  && d.hintsChanged.isEmpty

@[extern "rs_diff_envs"]
opaque rsDiffEnvsFFI : @& ByteArray → @& ByteArray → Bool → Except String EnvDiff

/-- Diff two serialized envs in Rust. `compareMeta := false` (the
    default) compares only anonymous structure — name→addr changes with
    per-field classification, consts/blobs sets, comms,
    `main`/`assumptions`, and reducibility hints; `compareMeta := true`
    additionally compares `Named` metadata content (`namedMetaOnly` +
    `NamedDiff.metaFields`). -/
def rsDiffEnvs (a b : ByteArray) (compareMeta : Bool := false) :
    Except String EnvDiff :=
  rsDiffEnvsFFI a b compareMeta

@[extern "rs_diff_env_files"]
opaque rsDiffEnvFilesFFI : @& String → @& String → Bool → IO EnvDiff

/-- File-path variant of `rsDiffEnvs`: memory-maps both `.ixe` files
    (constant windows stay zero-copy mmap slices backed by the OS page
    cache) and diffs via the lazy reader in both modes — `ConstantMeta`
    is never bulk-materialized; meta mode streams both §5 named
    sections in a lockstep merge-join. The leanest diff path for
    multi-GB envs. Failures surface as `IO` errors. -/
def rsDiffEnvFiles (a b : String) (compareMeta : Bool := false) :
    IO EnvDiff :=
  rsDiffEnvFilesFFI a b compareMeta

/-- Byte-equality of two files: metadata length fast path, then an
    mmap memcmp — no heap reads. -/
@[extern "rs_ixe_files_equal"]
opaque rsIxeFilesEqual : @& String → @& String → IO Bool

/-! ### Env pack (`rs_pack_env`) -/

/-- Pack a value bundle in Rust: memory-map the env at `envPath`
    (lazy reader — metadata is never bulk-materialized), resolve
    `mainName` (displayed form) to its constant address, prune to the
    self-contained closure — `main` set, reached cut-points recorded in
    `assumptions`; display metadata carried to fixpoint by re-streaming
    §5 per round, or skipped entirely when `anon` is true (value
    closure + §3 hints only, the minimal typecheck/eval artifact) —
    validate (`Env::validate_closed`), and write the bundle to
    `outPath`. `assume` entries resolve as displayed names first, else
    as 64-hex constant addresses. Failures surface as `IO` errors.
    Arg order: envPath, mainName, assume, outPath, anon, verbose. -/
@[extern "rs_pack_env"]
opaque rsPackEnv : @& String → @& String → @& Array String → @& String →
  Bool → Bool → IO Unit

/-! ## Canonical merkle root over consts -/

@[extern "rs_env_merkle_root"]
opaque rsEnvMerkleRootFFI : @& RawEnv → ByteArray

/--
Compute the canonical merkle root over an Ixon env's `consts.keys()` via
the Rust implementation. Returns `none` for an empty const set, otherwise
the 32-byte root wrapped in `some`.

The same value is stored in the env's on-disk TagN header (see
`Env::put`/`Env::get` in `crates/ixon/src/serialize.rs`).
-/
def rsEnvMerkleRoot (env : Env) : Option Address :=
  let bytes := rsEnvMerkleRootFFI env.toRawEnv
  if bytes.size == 0 then none
  else if bytes.size == 64 then some ⟨bytes⟩
  else none

/--
Pure-Lean canonical merkle root over a `RawEnv`'s consts addresses.
Used as a cross-check against the Rust FFI: both should agree.
-/
def RawEnv.merkleRoot (env : RawEnv) : Option Address :=
  Ix.Merkle.merkleRootCanonical (env.consts.map (·.addr))

/-- Pure-Lean canonical merkle root for an `Env`. -/
def Env.merkleRoot (env : Env) : Option Address :=
  env.toRawEnv.merkleRoot

end Ixon

end
