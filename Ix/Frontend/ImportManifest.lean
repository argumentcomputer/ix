/-
  Ix.Frontend.ImportManifest: Multi-Module `Mathlib.ixe` `importsAddr` Manifest,
  Sorted-Merkle Inclusion & Adjacent-Leaf Non-Membership Proofs,
  Authenticated `(global, scoped, local)` `IxParserEnv`, Canonical TC/Coe Buckets,
  `RoleTableV6` (`E8 0C`) Binding, and All 5 Pollack Defenses (Decision 3 `LOCKED`).

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
  zero `@[implemented_by]` — strictly `[propext, Classical.choice, Quot.sound]`.
-/
module

public import Ix.Version
public import Ix.Address.Pure
public import Ix.Merkle
public import Ix.IxonV6.RoleTableV6
public import Ix.Frontend.Sym
public import Ix.Frontend.Parser.Types
public import Ix.Frontend.Parser.Command
public import Ix.Frontend.Elab.CorePure

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.ImportManifest

open _root_.Ix
open _root_.Ix.Merkle
open _root_.Ix.Frontend
open _root_.Ix.Frontend.Parser
open _root_.Ix.Frontend.Elab
open _root_.Ix.IxonV6.RoleTableV6

/-! ## Section 1: Encoding & Byte-Order Helpers -/

def utf8BytesCmp (a b : String) : Ordering :=
  let xa := a.toUTF8
  let xb := b.toUTF8
  let n := min xa.size xb.size
  let rec go (i : Nat) : Ordering :=
    if h : i < n then
      let ba := xa[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_left _ _))
      let bb := xb[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _))
      if ba < bb then .lt
      else if bb < ba then .gt
      else go (i + 1)
    else
      compare xa.size xb.size
  termination_by min xa.size xb.size - i
  go 0

def pushU64LE (bs : ByteArray) (v : UInt64) : ByteArray :=
  let b := bs.push v.toUInt8
  let b := b.push (v >>> 8).toUInt8
  let b := b.push (v >>> 16).toUInt8
  let b := b.push (v >>> 24).toUInt8
  let b := b.push (v >>> 32).toUInt8
  let b := b.push (v >>> 40).toUInt8
  let b := b.push (v >>> 48).toUInt8
  b.push (v >>> 56).toUInt8

def pushLenBytes (bs : ByteArray) (data : ByteArray) : ByteArray :=
  pushU64LE bs data.size.toUInt64 ++ data

def pushLenStr (bs : ByteArray) (s : String) : ByteArray :=
  pushLenBytes bs s.toUTF8

def pushBoolByte (bs : ByteArray) (b : Bool) : ByteArray :=
  bs.push (if b then 1 else 0)

/-- Lossless, prefix-free unsigned LEB128 encoding of an arbitrary-precision `Nat`
    (never truncates mod `2^64`). -/
def pushNatLEB128 (bs : ByteArray) (n : Nat) : ByteArray :=
  let rec go (cur : Nat) (acc : ByteArray) : ByteArray :=
    let byte : UInt8 := (cur % 128).toUInt8
    let next := cur / 128
    if h : next == 0 then acc.push byte
    else go next (acc.push (byte ||| 0x80))
  termination_by cur
  decreasing_by
    have hne : cur / 128 ≠ 0 := by
      intro hz
      exact h (by simp [next, hz])
    omega
  go n bs

def hashDomain (domain : String) (payload : ByteArray) : AddressV1 :=
  AddressV1.b2m16Pure (pushLenStr ByteArray.empty domain ++ payload)

/-! ## Section 2: Sorted Symbol Directory (`ImportSymEntry`) -/

inductive SymKind where
  | defn
  | thm
  | opaq
  | axio
  | quot
  | induct
  | ctor
  | recr
  deriving BEq, DecidableEq, Repr, Inhabited

namespace SymKind

def toU8 : SymKind → UInt8
  | .defn   => 0
  | .thm    => 1
  | .opaq   => 2
  | .axio   => 3
  | .quot   => 4
  | .induct => 5
  | .ctor   => 6
  | .recr   => 7

def ofU8? : UInt8 → Option SymKind
  | 0 => some .defn
  | 1 => some .thm
  | 2 => some .opaq
  | 3 => some .axio
  | 4 => some .quot
  | 5 => some .induct
  | 6 => some .ctor
  | 7 => some .recr
  | _ => none

end SymKind

/-- Attributes carried per symbol directory leaf. -/
structure SymAttrs where
  isClass : Bool := false
  isInstance : Bool := false
  isCoe : Bool := false
  isDefaultInstance : Bool := false
  isLocal : Bool := false
  isUnsafe : Bool := false
  isPartial : Bool := false
  isInertAxiom : Bool := false
  tcPriority : Nat := 1000
  deriving BEq, DecidableEq, Repr, Inhabited

namespace SymAttrs

def flagsByte (a : SymAttrs) : UInt8 :=
  (if a.isClass then 0x01 else 0) |||
  (if a.isInstance then 0x02 else 0) |||
  (if a.isCoe then 0x04 else 0) |||
  (if a.isDefaultInstance then 0x08 else 0) |||
  (if a.isLocal then 0x10 else 0) |||
  (if a.isUnsafe then 0x20 else 0) |||
  (if a.isPartial then 0x40 else 0) |||
  (if a.isInertAxiom then 0x80 else 0)

def encode (a : SymAttrs) : ByteArray :=
  pushU64LE (ByteArray.empty.push a.flagsByte) a.tcPriority.toUInt64

def isSafeForPollack (a : SymAttrs) : Bool :=
  !a.isUnsafe && !a.isPartial && !a.isInertAxiom

end SymAttrs

/-- One leaf entry in the sorted `Mathlib.ixe` `importsAddr` symbol directory:
    `(fullName, addr, kind, lvlParamCount, typeDigest, attrs)`. -/
structure ImportSymEntry where
  fullName : String
  addr : AddressV1
  kind : SymKind
  lvlParamCount : Nat
  typeDigest : AddressV1
  attrs : SymAttrs := {}
  deriving BEq, Repr, Inhabited

def encodeImportSymEntry (e : ImportSymEntry) : ByteArray :=
  let b := pushLenStr ByteArray.empty e.fullName
  let b := b ++ e.addr.hash
  let b := b.push e.kind.toU8
  let b := pushU64LE b e.lvlParamCount.toUInt64
  let b := b ++ e.typeDigest.hash
  b ++ e.attrs.encode

def entryLeafDigest (e : ImportSymEntry) : AddressV1 :=
  hashDomain "ix/elab/sym/v1\x00\x00" (encodeImportSymEntry e)

/-! ## Section 2b: Canonical `ConstantInfo` Payload Digest & Deterministic Reconstruction (`P0-2.3`) -/

def nameOfDottedString (s : String) : Ix.Name :=
  if s.isEmpty then Name.mkAnon
  else (s.splitOn ".").foldl (fun acc part => Name.mkStr acc part) Name.mkAnon

def encodeNameCanonV1 : Ix.Name → ByteArray
  | .anonymous _ => ByteArray.empty.push 0
  | .str pre s _ => pushLenStr ((encodeNameCanonV1 pre).push 1) s
  | .num pre n _ => pushNatLEB128 ((encodeNameCanonV1 pre).push 2) n

def encodeLevelCanonV1 : Ix.Level → ByteArray
  | .zero _     => ByteArray.empty.push 0
  | .succ x _   => (ByteArray.empty.push 1) ++ encodeLevelCanonV1 x
  | .max x y _  => (ByteArray.empty.push 2) ++ encodeLevelCanonV1 x ++ encodeLevelCanonV1 y
  | .imax x y _ => (ByteArray.empty.push 3) ++ encodeLevelCanonV1 x ++ encodeLevelCanonV1 y
  | .param n _  => (ByteArray.empty.push 4) ++ encodeNameCanonV1 n
  | .mvar n _   => (ByteArray.empty.push 5) ++ encodeNameCanonV1 n

def encodeBinderInfoV1 : Lean.BinderInfo → UInt8
  | .default        => 0
  | .implicit       => 1
  | .strictImplicit => 2
  | .instImplicit   => 3

def encodeSubstringCanonV1 (sub : Ix.Substring) : ByteArray :=
  pushNatLEB128 (pushNatLEB128 (pushLenStr ByteArray.empty sub.str) sub.startPos) sub.stopPos

def encodeSourceInfoCanonV1 : Ix.SourceInfo → ByteArray
  | .original l lp t tp =>
    let b := (ByteArray.empty.push 0) ++ encodeSubstringCanonV1 l
    let b := pushNatLEB128 b lp
    let b := b ++ encodeSubstringCanonV1 t
    pushNatLEB128 b tp
  | .synthetic st sp c =>
    pushBoolByte (pushNatLEB128 (pushNatLEB128 (ByteArray.empty.push 1) st) sp) c
  | .none => ByteArray.empty.push 2

def encodeSyntaxPreresolvedCanonV1 : Ix.SyntaxPreresolved → ByteArray
  | .namespace nm => (ByteArray.empty.push 0) ++ encodeNameCanonV1 nm
  | .decl nm aliases =>
    let b := pushNatLEB128 ((ByteArray.empty.push 1) ++ encodeNameCanonV1 nm) aliases.size
    aliases.foldl (fun acc a => pushLenStr acc a) b

/-- Depth-bounded lossless canonical encoder for `Ix.Syntax` inside `Ix.DataValue.ofSyntax`
    (returns `none` on depth exhaustion so verification callers fail closed). -/
def encodeIxSyntaxCanonV1Aux? : Nat → Ix.Syntax → Option ByteArray
  | 0, _ => none
  | fuel + 1, stx =>
    match stx with
    | .missing => some (ByteArray.empty.push 0)
    | .node info kind args => do
      let mut b := (ByteArray.empty.push 1) ++ encodeSourceInfoCanonV1 info ++ encodeNameCanonV1 kind
      b := pushNatLEB128 b args.size
      for a in args do
        let ab ← encodeIxSyntaxCanonV1Aux? fuel a
        b := b ++ ab
      pure b
    | .atom info val =>
      some (pushLenStr ((ByteArray.empty.push 2) ++ encodeSourceInfoCanonV1 info) val)
    | .ident info rawVal val preres =>
      let b := (ByteArray.empty.push 3) ++ encodeSourceInfoCanonV1 info ++
        encodeSubstringCanonV1 rawVal ++ encodeNameCanonV1 val
      let b := pushNatLEB128 b preres.size
      some (preres.foldl (fun acc p => acc ++ encodeSyntaxPreresolvedCanonV1 p) b)

def encodeDataValueCanonV1Aux? (fuel : Nat) : Ix.DataValue → Option ByteArray
  | .ofString s => some (pushLenStr (ByteArray.empty.push 0) s)
  | .ofBool b   => some (pushBoolByte (ByteArray.empty.push 1) b)
  | .ofName n   => some ((ByteArray.empty.push 2) ++ encodeNameCanonV1 n)
  | .ofNat n    => some (pushNatLEB128 (ByteArray.empty.push 3) n)
  | .ofInt (.ofNat n)   => some (pushNatLEB128 (pushBoolByte (ByteArray.empty.push 4) false) n)
  | .ofInt (.negSucc n) => some (pushNatLEB128 (pushBoolByte (ByteArray.empty.push 4) true) n)
  | .ofSyntax s => do
    let sb ← encodeIxSyntaxCanonV1Aux? fuel s
    pure ((ByteArray.empty.push 5) ++ sb)

def encodeDataValueCanonV1 (dv : Ix.DataValue) : ByteArray :=
  (encodeDataValueCanonV1Aux? 4096 dv).getD (ByteArray.empty.push 0xFF)

/-- Lossless, depth-checked canonical encoder for `Ix.Expr`:
    - arbitrary-precision `Nat` / `Int` / index values encoded via lossless `pushNatLEB128`
      (never truncated mod `2^64`),
    - `DataValue.ofSyntax` encodes the full `Ix.Syntax` tree,
    - returns `none` if expression or nested metadata syntax exceeds `fuel` depth. -/
def encodeExprCanonV1Aux? : Nat → Ix.Expr → Option ByteArray
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .bvar idx _ => some (pushNatLEB128 (ByteArray.empty.push 0) idx)
    | .fvar nm _  => some ((ByteArray.empty.push 1) ++ encodeNameCanonV1 nm)
    | .mvar nm _  => some ((ByteArray.empty.push 2) ++ encodeNameCanonV1 nm)
    | .sort lvl _ => some ((ByteArray.empty.push 3) ++ encodeLevelCanonV1 lvl)
    | .const nm lvls _ =>
      let b := (ByteArray.empty.push 4) ++ encodeNameCanonV1 nm
      let b := pushNatLEB128 b lvls.size
      some (lvls.foldl (fun acc l => acc ++ encodeLevelCanonV1 l) b)
    | .app fn arg _ => do
      let fb ← encodeExprCanonV1Aux? fuel fn
      let ab ← encodeExprCanonV1Aux? fuel arg
      pure ((ByteArray.empty.push 5) ++ fb ++ ab)
    | .lam nm ty body bi _ => do
      let tb ← encodeExprCanonV1Aux? fuel ty
      let bb ← encodeExprCanonV1Aux? fuel body
      let b := (ByteArray.empty.push 6) ++ encodeNameCanonV1 nm
      let b := b.push (encodeBinderInfoV1 bi)
      pure (b ++ tb ++ bb)
    | .forallE nm ty body bi _ => do
      let tb ← encodeExprCanonV1Aux? fuel ty
      let bb ← encodeExprCanonV1Aux? fuel body
      let b := (ByteArray.empty.push 7) ++ encodeNameCanonV1 nm
      let b := b.push (encodeBinderInfoV1 bi)
      pure (b ++ tb ++ bb)
    | .letE nm ty val body nonDep _ => do
      let tb ← encodeExprCanonV1Aux? fuel ty
      let vb ← encodeExprCanonV1Aux? fuel val
      let bb ← encodeExprCanonV1Aux? fuel body
      let b := (ByteArray.empty.push 8) ++ encodeNameCanonV1 nm
      let b := pushBoolByte b nonDep
      pure (b ++ tb ++ vb ++ bb)
    | .lit (.natVal n) _ => some (pushNatLEB128 (ByteArray.empty.push 9) n)
    | .lit (.strVal s) _ => some (pushLenStr (ByteArray.empty.push 10) s)
    | .mdata data inner _ => do
      let mut b := pushNatLEB128 (ByteArray.empty.push 11) data.size
      for (nm, dv) in data do
        let dvb ← encodeDataValueCanonV1Aux? fuel dv
        b := b ++ encodeNameCanonV1 nm ++ dvb
      let ib ← encodeExprCanonV1Aux? fuel inner
      pure (b ++ ib)
    | .proj tyNm idx s _ => do
      let sb ← encodeExprCanonV1Aux? fuel s
      let b := (ByteArray.empty.push 12) ++ encodeNameCanonV1 tyNm
      let b := pushNatLEB128 b idx
      pure (b ++ sb)

def encodeExprCanonV1Aux (fuel : Nat) (e : Ix.Expr) : ByteArray :=
  (encodeExprCanonV1Aux? fuel e).getD (ByteArray.empty.push 0xFF)

def encodeExprCanonV1Checked (e : Ix.Expr) : Except String ByteArray :=
  match encodeExprCanonV1Aux? 4096 e with
  | some bs => .ok bs
  | none => .error "ImportManifest: canonical expression encoding exceeded maximum depth 4096 (fail closed)"

def encodeExprCanonV1 (e : Ix.Expr) : ByteArray :=
  encodeExprCanonV1Aux 4096 e

def encodeNameArrayCanonV1 (ns : Array Ix.Name) : ByteArray :=
  ns.foldl (fun acc n => acc ++ encodeNameCanonV1 n) (pushNatLEB128 ByteArray.empty ns.size)

def encodeConstantValCanonV1Checked (cv : Ix.ConstantVal) : Except String ByteArray := do
  let tb ← encodeExprCanonV1Checked cv.type
  pure (encodeNameCanonV1 cv.name ++ encodeNameArrayCanonV1 cv.levelParams ++ tb)

def encodeConstantValCanonV1 (cv : Ix.ConstantVal) : ByteArray :=
  encodeNameCanonV1 cv.name ++ encodeNameArrayCanonV1 cv.levelParams ++ encodeExprCanonV1 cv.type

def encodeHintsV1 : Lean.ReducibilityHints → ByteArray
  | .opaque     => ByteArray.empty.push 0
  | .abbrev     => ByteArray.empty.push 1
  | .regular h  => pushNatLEB128 (ByteArray.empty.push 2) h.toNat

def encodeSafetyV1 : Lean.DefinitionSafety → UInt8
  | .unsafe  => 0
  | .safe    => 1
  | .partial => 2

def encodeQuotKindV1 : Lean.QuotKind → UInt8
  | .type => 0
  | .ctor => 1
  | .lift => 2
  | .ind  => 3

def encodeConstInfoCanonV1Checked : Ix.ConstantInfo → Except String ByteArray
  | .axiomInfo v => do
    let cvb ← encodeConstantValCanonV1Checked v.cnst
    pure (pushBoolByte ((ByteArray.empty.push 0) ++ cvb) v.isUnsafe)
  | .defnInfo v => do
    let cvb ← encodeConstantValCanonV1Checked v.cnst
    let vb ← encodeExprCanonV1Checked v.value
    let b := (ByteArray.empty.push 1) ++ cvb ++ vb ++ encodeHintsV1 v.hints
    let b := b.push (encodeSafetyV1 v.safety)
    pure (b ++ encodeNameArrayCanonV1 v.all)
  | .thmInfo v => do
    let cvb ← encodeConstantValCanonV1Checked v.cnst
    let vb ← encodeExprCanonV1Checked v.value
    pure ((ByteArray.empty.push 2) ++ cvb ++ vb ++ encodeNameArrayCanonV1 v.all)
  | .opaqueInfo v => do
    let cvb ← encodeConstantValCanonV1Checked v.cnst
    let vb ← encodeExprCanonV1Checked v.value
    let b := (ByteArray.empty.push 3) ++ cvb ++ vb
    pure (pushBoolByte b v.isUnsafe ++ encodeNameArrayCanonV1 v.all)
  | .quotInfo v => do
    let cvb ← encodeConstantValCanonV1Checked v.cnst
    pure (((ByteArray.empty.push 4) ++ cvb).push (encodeQuotKindV1 v.kind))
  | .inductInfo v => do
    let cvb ← encodeConstantValCanonV1Checked v.cnst
    let b := (ByteArray.empty.push 5) ++ cvb
    let b := pushNatLEB128 (pushNatLEB128 b v.numParams) v.numIndices
    let b := b ++ encodeNameArrayCanonV1 v.all ++ encodeNameArrayCanonV1 v.ctors
    let b := pushNatLEB128 b v.numNested
    pure (pushBoolByte (pushBoolByte (pushBoolByte b v.isRec) v.isUnsafe) v.isReflexive)
  | .ctorInfo v => do
    let cvb ← encodeConstantValCanonV1Checked v.cnst
    let b := (ByteArray.empty.push 6) ++ cvb ++ encodeNameCanonV1 v.induct
    let b := pushNatLEB128 (pushNatLEB128 (pushNatLEB128 b v.cidx) v.numParams) v.numFields
    pure (pushBoolByte b v.isUnsafe)
  | .recInfo v => do
    let cvb ← encodeConstantValCanonV1Checked v.cnst
    let b := (ByteArray.empty.push 7) ++ cvb ++ encodeNameArrayCanonV1 v.all
    let b := pushNatLEB128 (pushNatLEB128 (pushNatLEB128 (pushNatLEB128 b v.numParams) v.numIndices)
      v.numMotives) v.numMinors
    let mut b := pushNatLEB128 b v.rules.size
    for r in v.rules do
      let rb ← encodeExprCanonV1Checked r.rhs
      b := b ++ encodeNameCanonV1 r.ctor ++ pushNatLEB128 ByteArray.empty r.nfields ++ rb
    pure (pushBoolByte (pushBoolByte b v.k) v.isUnsafe)

def encodeConstInfoCanonV1 (ci : Ix.ConstantInfo) : ByteArray :=
  match encodeConstInfoCanonV1Checked ci with
  | .ok bs => bs
  | .error _ => ByteArray.empty.push 0xFF

def constTypeDigestV1Checked (ty : Ix.Expr) : Except String AddressV1 := do
  let bs ← encodeExprCanonV1Checked ty
  pure (hashDomain "ix/elab/type/v1\x00" bs)

def constPayloadDigestV1Checked (ci : Ix.ConstantInfo) : Except String AddressV1 := do
  let bs ← encodeConstInfoCanonV1Checked ci
  pure (hashDomain "ix/elab/const/v1" bs)

def constTypeDigestV1 (ty : Ix.Expr) : AddressV1 :=
  hashDomain "ix/elab/type/v1\x00" (encodeExprCanonV1 ty)

def constPayloadDigestV1 (ci : Ix.ConstantInfo) : AddressV1 :=
  hashDomain "ix/elab/const/v1" (encodeConstInfoCanonV1 ci)

def symKindOfConstInfo : Ix.ConstantInfo → SymKind
  | .defnInfo _   => .defn
  | .thmInfo _    => .thm
  | .opaqueInfo _ => .opaq
  | .axiomInfo _  => .axio
  | .quotInfo _   => .quot
  | .inductInfo _ => .induct
  | .ctorInfo _   => .ctor
  | .recInfo _    => .recr

/-- Construct an authenticated `ImportSymEntry` directly from a `ConstantInfo`
    so `addr = constPayloadDigestV1 ci` and `typeDigest = constTypeDigestV1 ci.type`. -/
def mkImportSymEntryOfConstInfo (ci : Ix.ConstantInfo) (attrs : SymAttrs := {}) : ImportSymEntry :=
  let cnst := Expr.ConstantInfo.getCnstPure ci
  { fullName := Name.toStringTotal cnst.name
    addr := constPayloadDigestV1 ci
    kind := symKindOfConstInfo ci
    lvlParamCount := cnst.levelParams.size
    typeDigest := constTypeDigestV1 cnst.type
    attrs }

/-- Authenticated symbol inclusion witness for `ImportManifestV1.dirRoot` (`P0-2.3`).
    If `constInfo? = some ci`, the verifier cryptographically verifies `ci` against
    `entry.fullName`, `entry.kind`, `entry.lvlParamCount`, `entry.typeDigest`, `entry.addr`,
    and Defense 5 safety before inserting `ci` into the deterministically reconstructed `baseEnv`. -/
structure VerifiedSymInclusion where
  entry      : ImportSymEntry
  path       : MerklePathV1
  constInfo? : Option Ix.ConstantInfo := none
  deriving Repr, Inhabited

/-! ## Section 3: Key-Ordered `MerkleV1` Tree & Adjacent-Leaf Non-Membership -/

/-- Exact tree height (number of internal hash levels) for `n` leaves. -/
def merkleTreeDepth (n : Nat) : Nat :=
  let rec go (sz acc : Nat) : Nat :=
    if _ : sz ≤ 1 then acc
    else go ((sz + 1) / 2) (acc + 1)
  termination_by sz
  go n 0

/-- Decode the binary leaf index encoded in a `MerklePathV1`'s `isLeft` bits
    (matching `Ix.Merkle.proofStepV1`: `isLeft := pos % 2 == 1`). -/
def leafIndexOfPath (path : MerklePathV1) : Nat :=
  let rec go (i pow2 acc : Nat) : Nat :=
    if h : i < path.size then
      let bit := if (path[i]'h).2 then pow2 else 0
      go (i + 1) (pow2 * 2) (acc + bit)
    else acc
  termination_by path.size - i
  go 0 1 0

private theorem leafIndexOfPath_go_lt (path : MerklePathV1) (i pow2 acc : Nat)
    (hacc : acc < pow2) :
    leafIndexOfPath.go path i pow2 acc < pow2 * 2 ^ (path.size - i) := by
  unfold leafIndexOfPath.go
  split
  · rename_i hlt
    have hstep : acc + (if (path[i]'hlt).2 then pow2 else 0) < pow2 * 2 := by
      cases (path[i]'hlt).2 <;> simp <;> omega
    have hih := leafIndexOfPath_go_lt path (i + 1) (pow2 * 2) _ hstep
    have hexp : pow2 * 2 * 2 ^ (path.size - (i + 1)) = pow2 * 2 ^ (path.size - i) := by
      have hsub : path.size - i = (path.size - (i + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      calc pow2 * 2 * 2 ^ (path.size - (i + 1))
          = pow2 * (2 * 2 ^ (path.size - (i + 1))) := Nat.mul_assoc _ _ _
        _ = pow2 * (2 ^ (path.size - (i + 1)) * 2) := by rw [Nat.mul_comm 2]
    simpa [hexp] using hih
  · rename_i hge
    have hz : path.size - i = 0 := by omega
    simp [hz]
    exact hacc
termination_by path.size - i

theorem leafIndexOfPath_lt_pow (path : MerklePathV1) :
    leafIndexOfPath path < 2 ^ path.size := by
  unfold leafIndexOfPath
  simpa using leafIndexOfPath_go_lt path 0 1 0 (by decide)

def reduceLevelDirV1 (level : Array AddressV1) : Array AddressV1 :=
  Array.ofFn (n := (level.size + 1) / 2) fun ⟨k, hk⟩ =>
    let l := level[2 * k]'(by omega)
    let r := if h : 2 * k + 1 < level.size then level[2 * k + 1]'h else zeroAddressV1
    nodeHashV1 l r

def buildOrderedTreeV1 (level : Array AddressV1) : AddressV1 :=
  if _ : level.size ≤ 1 then level.getD 0 zeroAddressV1
  else buildOrderedTreeV1 (reduceLevelDirV1 level)
termination_by level.size
decreasing_by
  simp [reduceLevelDirV1]
  omega

/-- Root of an ordered `AddressV1` leaf list using exact `MerkleV1` single-block
    `leafHashV1` / `nodeHashV1` hashing (preserves caller's key-sorted order!). -/
def orderedMerkleRootV1 (leafDigests : Array AddressV1) : AddressV1 :=
  if leafDigests.isEmpty then zeroAddressV1
  else buildOrderedTreeV1 (leafDigests.map leafHashV1)

/-- Channel-4 `O(log N)` `MerkleV1` inclusion proof for leaf at `idx` in an ordered tree. -/
def orderedMerkleProofV1 (leafDigests : Array AddressV1) (idx : Nat) :
    Option MerklePathV1 :=
  if idx ≥ leafDigests.size then none
  else
    let rec go (level : Array AddressV1) (pos : Nat) (acc : MerklePathV1) : MerklePathV1 :=
      if _ : level.size ≤ 1 then acc
      else
        let siblingIdx := pos ^^^ 1
        let sibling := if h : siblingIdx < level.size then level[siblingIdx] else zeroAddressV1
        let isLeft := pos % 2 == 1
        go (reduceLevelDirV1 level) (pos / 2) (acc.push (sibling, isLeft))
    termination_by level.size
    decreasing_by
      simp [reduceLevelDirV1]
      omega
    some (go (leafDigests.map leafHashV1) idx #[])

/-- Strictly ascending check on `ImportSymEntry` keys by UTF-8 byte order. -/
def entriesStrictlySorted (entries : Array ImportSymEntry) : Bool :=
  let rec go (i : Nat) : Bool :=
    if h : i < entries.size then
      if utf8BytesCmp (entries[i - 1]!).fullName (entries[i]'h).fullName == .lt then go (i + 1)
      else false
    else true
  termination_by entries.size - i
  if entries.size ≤ 1 then true else go 1

/-- Sort `ImportSymEntry` array by `fullName` UTF-8 bytes and fail on duplicate names. -/
def buildSortedDir (raw : Array ImportSymEntry) : Except String (Array ImportSymEntry × AddressV1) := do
  let sorted := raw.qsort fun a b => utf8BytesCmp a.fullName b.fullName == .lt
  for e in sorted do
    unless e.addr.hash.size == 64 && e.typeDigest.hash.size == 64 do
      throw s!"ImportManifest: entry '{e.fullName}' has non-64B address or typeDigest"
  if !entriesStrictlySorted sorted then
    throw "ImportManifest: duplicate symbol name in import directory"
  let root := orderedMerkleRootV1 (sorted.map entryLeafDigest)
  pure (sorted, root)

/-- Verify a Channel-4 `MerkleV1` inclusion proof for `entry` in a sorted directory. -/
def verifySymInclusion (dirRoot : AddressV1) (entryCount : Nat)
    (entry : ImportSymEntry) (path : MerklePathV1) : Bool :=
  entryCount > 0 &&
  entry.addr.hash.size == 64 &&
  entry.typeDigest.hash.size == 64 &&
  path.size == merkleTreeDepth entryCount &&
  leafIndexOfPath path < entryCount &&
  verifyMerkleProofV1 dirRoot (entryLeafDigest entry) path

/-- Adjacent-leaf sorted-Merkle non-membership proof (`k_lo < k_query < k_hi`)
    defending against omission and shadowing attacks. -/
inductive NonMembershipProofV1 where
  | empty
  | beforeFirst (firstEntry : ImportSymEntry) (path : MerklePathV1)
  | afterLast (lastEntry : ImportSymEntry) (path : MerklePathV1)
  | between (loEntry : ImportSymEntry) (loPath : MerklePathV1)
            (hiEntry : ImportSymEntry) (hiPath : MerklePathV1)
  deriving BEq, Repr, Inhabited

/-- Strict less-than check on `Ordering` without relying on `BEq Ordering` transparency. -/
@[inline] def isOrdLt : Ordering → Bool
  | .lt => true
  | _   => false

/-- Verify an adjacent-leaf sorted-Merkle non-membership proof for `queryKey`. -/
def verifySymNonMembership (dirRoot : AddressV1) (entryCount : Nat)
    (queryKey : String) (proof : NonMembershipProofV1) : Bool :=
  match proof with
  | .empty =>
    entryCount == 0 && dirRoot == zeroAddressV1
  | .beforeFirst firstEntry path =>
    entryCount > 0 &&
    leafIndexOfPath path == 0 &&
    isOrdLt (utf8BytesCmp queryKey firstEntry.fullName) &&
    verifySymInclusion dirRoot entryCount firstEntry path
  | .afterLast lastEntry path =>
    entryCount > 0 &&
    leafIndexOfPath path + 1 == entryCount &&
    isOrdLt (utf8BytesCmp lastEntry.fullName queryKey) &&
    verifySymInclusion dirRoot entryCount lastEntry path
  | .between loEntry loPath hiEntry hiPath =>
    entryCount ≥ 2 &&
    leafIndexOfPath loPath + 1 == leafIndexOfPath hiPath &&
    leafIndexOfPath hiPath < entryCount &&
    isOrdLt (utf8BytesCmp loEntry.fullName queryKey) &&
    isOrdLt (utf8BytesCmp queryKey hiEntry.fullName) &&
    verifySymInclusion dirRoot entryCount loEntry loPath &&
    verifySymInclusion dirRoot entryCount hiEntry hiPath

/-- Construct a canonical adjacent-leaf non-membership proof for `queryKey` from a sorted dir. -/
def proveSymNonMembership (sorted : Array ImportSymEntry) (queryKey : String) :
    Option NonMembershipProofV1 :=
  if sorted.isEmpty then some .empty
  else
    let leaves := sorted.map entryLeafDigest
    let rec findPos (i : Nat) : Option Nat :=
      if h : i < sorted.size then
        match utf8BytesCmp queryKey (sorted[i]'h).fullName with
        | .eq => none
        | .lt => some i
        | .gt => findPos (i + 1)
      else some sorted.size
    termination_by sorted.size - i
    match findPos 0 with
    | none => none
    | some 0 =>
      match orderedMerkleProofV1 leaves 0 with
      | some p => some (.beforeFirst sorted[0]! p)
      | none => none
    | some pos =>
      if pos == sorted.size then
        match orderedMerkleProofV1 leaves (sorted.size - 1) with
        | some p => some (.afterLast sorted[sorted.size - 1]! p)
        | none => none
      else
        match orderedMerkleProofV1 leaves (pos - 1), orderedMerkleProofV1 leaves pos with
        | some pLo, some pHi =>
          some (.between sorted[pos - 1]! pLo sorted[pos]! pHi)
        | _, _ => none

private theorem utf8BytesCmp_go_refl (xa : ByteArray) (i : Nat) :
    utf8BytesCmp.go xa xa i = .eq := by
  unfold utf8BytesCmp.go
  dsimp only
  split
  · rename_i hlt
    have hnot : ¬ (xa[i]'(Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)) <
        xa[i]'(Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _))) :=
      fun h => Nat.lt_irrefl _ h
    simp only [hnot, ↓reduceIte]
    exact utf8BytesCmp_go_refl xa (i + 1)
  · simp
termination_by xa.size - i

theorem utf8BytesCmp_eq_refl (s : String) : utf8BytesCmp s s = .eq := by
  unfold utf8BytesCmp
  exact utf8BytesCmp_go_refl s.toUTF8 0

theorem verifySymNonMembership_between_rejects_eq_lo (dirRoot : AddressV1) (entryCount : Nat)
    (loEntry hiEntry : ImportSymEntry) (loPath hiPath : MerklePathV1) :
    verifySymNonMembership dirRoot entryCount loEntry.fullName
      (.between loEntry loPath hiEntry hiPath) = false := by
  unfold verifySymNonMembership
  simp [utf8BytesCmp_eq_refl, isOrdLt]

theorem verifySymNonMembership_between_rejects_eq_hi (dirRoot : AddressV1) (entryCount : Nat)
    (loEntry hiEntry : ImportSymEntry) (loPath hiPath : MerklePathV1) :
    verifySymNonMembership dirRoot entryCount hiEntry.fullName
      (.between loEntry loPath hiEntry hiPath) = false := by
  unfold verifySymNonMembership
  simp [utf8BytesCmp_eq_refl, isOrdLt]

/-! ## Section 4: Authenticated `targetFn`-Carrying `IxParserEnv` Reconstruction (`P0-2.3`) -/

def encodeFixity : FixityKind → UInt8
  | .infixl    => 0
  | .infixr    => 1
  | .infixn    => 2
  | .prefixOp  => 3
  | .postfixOp => 4

def encodeFNameCanon : FName → ByteArray
  | .anon => ByteArray.empty.push 0
  | .str pre s => pushLenBytes ((encodeFNameCanon pre).push 1) (Sym.toByteArray s)
  | .num pre n => pushNatLEB128 ((encodeFNameCanon pre).push 2) n

def encodeStxCanonAux? : Nat → Stx → Option ByteArray
  | 0, _ => none
  | fuel + 1, stx =>
    match stx with
    | .missing => some (ByteArray.empty.push 0)
    | .atom _ v => some (pushLenBytes (ByteArray.empty.push 1) (Sym.toByteArray v))
    | .ident _ rawVal id =>
      some (pushLenBytes (ByteArray.empty.push 2) (Sym.toByteArray rawVal) ++ encodeFNameCanon id)
    | .node _ kind args => do
      let ab ← encodeStxCanonAux? fuel args
      pure ((ByteArray.empty.push 3) ++ encodeFNameCanon kind ++ ab)
    | .snil => some (ByteArray.empty.push 4)
    | .scons h t => do
      let hb ← encodeStxCanonAux? fuel h
      let tb ← encodeStxCanonAux? fuel t
      pure ((ByteArray.empty.push 5) ++ hb ++ tb)

def encodeStxCanonAux (fuel : Nat) (stx : Stx) : ByteArray :=
  (encodeStxCanonAux? fuel stx).getD (ByteArray.empty.push 0xFF)

def encodeStxCanonChecked (stx : Stx) : Except String ByteArray :=
  match encodeStxCanonAux? 4096 stx with
  | some bs => .ok bs
  | none => .error "Pollack Defense 2: syntax tree exceeded maximum depth 4096 (fail closed)"

def encodeStxCanon (stx : Stx) : ByteArray :=
  encodeStxCanonAux 4096 stx

def encodeNotationItemCanon : NotationItem → ByteArray
  | .sym tok => pushLenBytes (ByteArray.empty.push 0) (Sym.toByteArray tok)
  | .var nm prec => pushNatLEB128 ((ByteArray.empty.push 1) ++ encodeFNameCanon nm) prec

def encodeNotationRuleCanon (r : NotationRule) : ByteArray :=
  let b := pushNatLEB128 (encodeFNameCanon r.ruleName) r.prec
  let b := pushNatLEB128 b r.items.length
  let b := r.items.foldl (fun acc it => acc ++ encodeNotationItemCanon it) b
  b ++ encodeStxCanon r.rhs

/-- Authenticated parser environment entry carrying BOTH `targetFn` (for operator dispatch)
    AND optional `notationRule?` (for mixfix/macro expansion), hashed into `parserEnvRoot`
    so syntax/operator/macro dispatch CANNOT be spoofed (`P0-2.3`, Pollack Defense 2). -/
structure AuthParserEntryV1 where
  layer         : ParserLayer
  symbol        : Sym
  kind          : ParserEntryKind
  /-- Authenticated target function bound to operator dispatch (hashed into `parserEnvRoot`!). -/
  targetFn      : Option FName := none
  /-- Optional authenticated mixfix notation/macro expansion rule (hashed into `parserEnvRoot`!). -/
  notationRule? : Option NotationRule := none
  deriving BEq, Repr, Inhabited

/-- Authenticated parser specification replacing untrusted `LayeredParserEnv.globalEnv`.
    `VerifyElabV1` NEVER accepts a prover-supplied `IxParserEnv`; it deterministically
    reconstructs `IxParserEnv` starting strictly from `defaultParserEnv` and these
    cryptographically authenticated entries alone! -/
structure AuthParserSpecV1 where
  entries : List AuthParserEntryV1 := []
  deriving BEq, Repr, Inhabited

def authParserEntryDigest (e : AuthParserEntryV1) : AddressV1 :=
  let b := ByteArray.empty.push e.layer.toU8
  let b := pushLenBytes b (Sym.toByteArray e.symbol)
  let b := match e.kind with
    | .operator fx prec => pushNatLEB128 ((b.push 0).push (encodeFixity fx)) prec
    | .notation prec    => pushNatLEB128 (b.push 1) prec
    | .macro            => b.push 2
  let b := match e.targetFn with
    | none    => b.push 0
    | some tf => (b.push 1) ++ encodeFNameCanon tf
  let b := match e.notationRule? with
    | none    => b.push 0
    | some nr => (b.push 1) ++ encodeNotationRuleCanon nr
  hashDomain "ix/elab/pentry/v1" b

def layerEntriesRoot (layer : ParserLayer) (entries : List AuthParserEntryV1) : AddressV1 :=
  let digests := (entries.filter (·.layer == layer)).toArray.map authParserEntryDigest
  orderedMerkleRootV1 digests

def authParserEnvDigest (spec : AuthParserSpecV1) : AddressV1 :=
  let gRoot := layerEntriesRoot .globalLayer spec.entries
  let sRoot := layerEntriesRoot .scopedLayer spec.entries
  let lRoot := layerEntriesRoot .localLayer spec.entries
  hashDomain "ix/elab/penv/v1\x00" (gRoot.hash ++ sRoot.hash ++ lRoot.hash)

/-- Verify `spec` against `expectedRoot` (enforcing UTF-8/bidi/invisible safety on every
    symbol, `targetFn`, and notation item, plus depth-checked canonical syntax encoding) AND
    deterministically reconstruct `IxParserEnv` starting strictly from `defaultParserEnv`
    (never trusting any prover-supplied `globalEnv`!). -/
def verifyAndReconstructParserEnv (spec : AuthParserSpecV1) (expectedRoot : AddressV1) :
    Except String IxParserEnv := do
  for e in spec.entries do
    unless Sym.validateUtf8SourceSafe e.symbol do
      throw "Pollack Defense 2: banned UTF-8/bidi/invisible character in parser environment symbol"
    if let some tf := e.targetFn then
      if FName.isAnonymous tf then
        throw "Pollack Defense 2: anonymous targetFn in authenticated parser entry"
      unless Sym.validateUtf8SourceSafe tf.toSym do
        throw "Pollack Defense 2: banned UTF-8/bidi/invisible character in parser entry targetFn"
    if let some nr := e.notationRule? then
      let _ ← encodeStxCanonChecked nr.rhs
      unless Sym.validateUtf8SourceSafe nr.ruleName.toSym do
        throw "Pollack Defense 2: banned UTF-8/bidi/invisible character in notation rule name"
      for it in nr.items do
        match it with
        | .sym tok =>
          unless Sym.validateUtf8SourceSafe tok do
            throw "Pollack Defense 2: banned UTF-8/bidi/invisible character in notation item token"
        | .var vnm _ =>
          unless Sym.validateUtf8SourceSafe vnm.toSym do
            throw "Pollack Defense 2: banned UTF-8/bidi/invisible character in notation variable name"
  let actual := authParserEnvDigest spec
  unless actual == expectedRoot do
    throw s!"Pollack Defense 2: unauthenticated IxParserEnv digest mismatch (got {actual}, expected {expectedRoot})"
  let applyLayer (env : IxParserEnv) (layer : ParserLayer) : Except String IxParserEnv := do
    let mut cur := env
    for e in spec.entries do
      if e.layer == layer then
        match e.kind with
        | .operator fx prec =>
          cur := cur.addOperator {
            symbol := e.symbol
            kind := SyntaxKindF.appTerm
            fixity := fx
            prec := prec
            targetFn := e.targetFn
          }
        | .notation prec =>
          if let some nr := e.notationRule? then
            unless nr.prec == prec do
              throw "Pollack Defense 2: notation rule precedence mismatch"
            cur := cur.addNotation nr
          else
            cur := cur.addToken e.symbol
        | .macro =>
          if let some nr := e.notationRule? then
            cur := cur.addNotation nr
          else
            cur := cur.addToken e.symbol
    pure cur
  let env1 ← applyLayer defaultParserEnv .globalLayer
  let env2 ← applyLayer env1 .scopedLayer
  applyLayer env2 .localLayer

/-- Reject any parser entry whose symbol contains bidi/invisible control chars or
    does not match the authenticated `(global, scoped, local)` layer root. -/
def verifyAuthParserEnv (spec : AuthParserSpecV1) (expectedRoot : AddressV1) :
    Except String Unit := do
  let _ ← verifyAndReconstructParserEnv spec expectedRoot
  pure ()

/-! ## Section 5: Canonical Sorted TC & `default_instance` Buckets (Pollack Defense 3) -/

/-- Canonical bucket key ordered by:
    1. `className` ascending (UTF-8 bytes)
    2. `priority` DESCENDING (higher priority comes first!)
    3. `isDefault` ascending (`false` before `true`: non-default before `default_instance`)
    4. `isLocal` descending (`true` before `false`: local before imported)
    5. `instName` ascending (UTF-8 bytes) -/
structure TcBucketKey where
  className : String
  priority : Nat
  isDefault : Bool := false
  isLocal : Bool := false
  instName : String
  deriving BEq, DecidableEq, Repr, Inhabited

def tcBucketKeyCmp (a b : TcBucketKey) : Ordering :=
  match utf8BytesCmp a.className b.className with
  | .eq =>
    if a.priority > b.priority then .lt
    else if a.priority < b.priority then .gt
    else if !a.isDefault && b.isDefault then .lt
    else if a.isDefault && !b.isDefault then .gt
    else if a.isLocal && !b.isLocal then .lt
    else if !a.isLocal && b.isLocal then .gt
    else utf8BytesCmp a.instName b.instName
  | o => o

def tcBucketKeyStrictlyPrecedes (a b : TcBucketKey) : Bool :=
  a.className == b.className && tcBucketKeyCmp a b == .lt

structure TcBucketEntry where
  key : TcBucketKey
  addr : AddressV1
  typeDigest : AddressV1
  deriving BEq, Repr, Inhabited

def encodeTcBucketEntry (e : TcBucketEntry) : ByteArray :=
  let b := pushLenStr ByteArray.empty e.key.className
  let b := pushU64LE b e.key.priority.toUInt64
  let b := pushBoolByte b e.key.isDefault
  let b := pushBoolByte b e.key.isLocal
  let b := pushLenStr b e.key.instName
  b ++ e.addr.hash ++ e.typeDigest.hash

def tcEntryLeafDigest (e : TcBucketEntry) : AddressV1 :=
  hashDomain "ix/elab/tcbkt/v1" (encodeTcBucketEntry e)

def tcEntriesStrictlySorted (entries : Array TcBucketEntry) : Bool :=
  let rec go (i : Nat) : Bool :=
    if h : i < entries.size then
      if tcBucketKeyCmp (entries[i - 1]!).key (entries[i]'h).key == .lt then go (i + 1)
      else false
    else true
  termination_by entries.size - i
  if entries.size ≤ 1 then true else go 1

def buildSortedTcBucket (raw : Array TcBucketEntry) :
    Except String (Array TcBucketEntry × AddressV1) := do
  let sorted := raw.qsort fun a b => tcBucketKeyCmp a.key b.key == .lt
  for e in sorted do
    unless e.addr.hash.size == 64 && e.typeDigest.hash.size == 64 do
      throw s!"ImportManifest: TC entry '{e.key.instName}' has non-64B digest"
  if !tcEntriesStrictlySorted sorted then
    throw "ImportManifest: duplicate TC bucket key"
  pure (sorted, orderedMerkleRootV1 (sorted.map tcEntryLeafDigest))

def verifyTcInclusion (tcRoot : AddressV1) (tcCount : Nat)
    (entry : TcBucketEntry) (path : MerklePathV1) : Bool :=
  tcCount > 0 &&
  entry.addr.hash.size == 64 &&
  entry.typeDigest.hash.size == 64 &&
  path.size == merkleTreeDepth tcCount &&
  leafIndexOfPath path < tcCount &&
  verifyMerkleProofV1 tcRoot (tcEntryLeafDigest entry) path

/-- Adjacent-leaf sorted-Merkle non-membership proof for TC/coercion bucket keys. -/
inductive TcNonMembershipProofV1 where
  | empty
  | beforeFirst (firstEntry : TcBucketEntry) (path : MerklePathV1)
  | afterLast (lastEntry : TcBucketEntry) (path : MerklePathV1)
  | between (loEntry : TcBucketEntry) (loPath : MerklePathV1)
            (hiEntry : TcBucketEntry) (hiPath : MerklePathV1)
  deriving BEq, Repr, Inhabited

def verifyTcNonMembership (tcRoot : AddressV1) (tcCount : Nat)
    (queryKey : TcBucketKey) (proof : TcNonMembershipProofV1) : Bool :=
  match proof with
  | .empty =>
    tcCount == 0 && tcRoot == zeroAddressV1
  | .beforeFirst firstEntry path =>
    tcCount > 0 &&
    leafIndexOfPath path == 0 &&
    tcBucketKeyCmp queryKey firstEntry.key == .lt &&
    verifyTcInclusion tcRoot tcCount firstEntry path
  | .afterLast lastEntry path =>
    tcCount > 0 &&
    leafIndexOfPath path + 1 == tcCount &&
    tcBucketKeyCmp lastEntry.key queryKey == .lt &&
    verifyTcInclusion tcRoot tcCount lastEntry path
  | .between loEntry loPath hiEntry hiPath =>
    tcCount ≥ 2 &&
    leafIndexOfPath loPath + 1 == leafIndexOfPath hiPath &&
    leafIndexOfPath hiPath < tcCount &&
    tcBucketKeyCmp loEntry.key queryKey == .lt &&
    tcBucketKeyCmp queryKey hiEntry.key == .lt &&
    verifyTcInclusion tcRoot tcCount loEntry loPath &&
    verifyTcInclusion tcRoot tcCount hiEntry hiPath

def proveTcNonMembership (sorted : Array TcBucketEntry) (queryKey : TcBucketKey) :
    Option TcNonMembershipProofV1 :=
  if sorted.isEmpty then some .empty
  else
    let leaves := sorted.map tcEntryLeafDigest
    let rec findPos (i : Nat) : Option Nat :=
      if h : i < sorted.size then
        match tcBucketKeyCmp queryKey (sorted[i]'h).key with
        | .eq => none
        | .lt => some i
        | .gt => findPos (i + 1)
      else some sorted.size
    termination_by sorted.size - i
    match findPos 0 with
    | none => none
    | some 0 =>
      match orderedMerkleProofV1 leaves 0 with
      | some p => some (.beforeFirst sorted[0]! p)
      | none => none
    | some pos =>
      if pos == sorted.size then
        match orderedMerkleProofV1 leaves (sorted.size - 1) with
        | some p => some (.afterLast sorted[sorted.size - 1]! p)
        | none => none
      else
        match orderedMerkleProofV1 leaves (pos - 1), orderedMerkleProofV1 leaves pos with
        | some pLo, some pHi =>
          some (.between sorted[pos - 1]! pLo sorted[pos]! pHi)
        | _, _ => none

/-- Peel leading `.forallE` binders from an instance type, returning `(numBinders, retType)`. -/
def peelInstanceBinders : Nat → Ix.Expr → Nat → Nat × Ix.Expr
  | 0, e, n => (n, e)
  | fuel + 1, e, n =>
    match stripMData e with
    | .forallE _ _ body _ _ => peelInstanceBinders fuel body (n + 1)
    | other => (n, other)

/-- All Lean 4 coercion classes recognized by Pollack Defense 3. -/
def coercionClassNames : Array String :=
  #["Coe", "CoeTC", "CoeT", "CoeHTCT", "CoeHead", "CoeTail", "CoeOut", "CoeFun", "CoeSort"]

def isCoercionClassName (clsNm : String) : Bool :=
  coercionClassNames.contains clsNm

/-- Conservative/sound structural pattern unifiability check: returns `false` ONLY when
    `pat` (with `nBinders` universally quantified binder De Bruijn variables `0 .. nBinders-1`)
    is provably non-unifiable with `goal` (e.g. disjoint constant heads like `Nat` vs `Int`).
    Returns `true` on any binder variable, higher-order pattern head, metavariable, `letE`,
    or matching structure, so a genuine higher-priority instance can NEVER be falsely dismissed! -/
def exprPatternCouldMatchAux : Nat → Nat → Ix.Expr → Ix.Expr → Bool
  | 0, _, _, _ => true
  | fuel + 1, nBinders, pat, goal =>
    let pat' := stripMData pat
    let goal' := stripMData goal
    let patHoHead : Bool := match getAppFn pat' with
      | .bvar k _ => decide (k < nBinders)
      | .mvar .. => true
      | _ => false
    if patHoHead then true
    else
      match pat', goal' with
      | .bvar k _, _ => if k < nBinders then true else false
      | _, .bvar .. => true
      | .mvar .., _ => true
      | _, .mvar .. => true
      | .letE .., _ => true
      | _, .letE .. => true
      | .const n1 _ _, .const n2 _ _ => n1 == n2
      | .app f1 a1 _, .app f2 a2 _ =>
        exprPatternCouldMatchAux fuel nBinders f1 f2 &&
        exprPatternCouldMatchAux fuel nBinders a1 a2
      | .sort .., .sort .. => true
      | .lit l1 _, .lit l2 _ => l1 == l2
      | .fvar n1 _, .fvar n2 _ => n1 == n2
      | .lam _ t1 b1 _ _, .lam _ t2 b2 _ _ =>
        exprPatternCouldMatchAux fuel nBinders t1 t2 &&
        exprPatternCouldMatchAux fuel (nBinders + 1) b1 b2
      | .forallE _ t1 b1 _ _, .forallE _ t2 b2 _ _ =>
        exprPatternCouldMatchAux fuel nBinders t1 t2 &&
        exprPatternCouldMatchAux fuel (nBinders + 1) b1 b2
      | .proj ty1 i1 s1 _, .proj ty2 i2 s2 _ =>
        ty1 == ty2 && i1 == i2 && exprPatternCouldMatchAux fuel nBinders s1 s2
      | _, _ => false

/-- Returns `true` if a higher-priority instance of type `instTy` could unify with `goalTy`. -/
def instTypeCouldMatchGoal (instTy goalTy : Ix.Expr) : Bool :=
  let (nBinders, retTy) := peelInstanceBinders 128 instTy 0
  match stripMData retTy with
  | .forallE .. => true -- binder peeling hit fuel: conservatively assume could match
  | _ => exprPatternCouldMatchAux 256 nBinders retTy goalTy

/-- One opened higher-priority TC/coercion entry in the contiguous prefix `[firstClassIdx, chosenIdx)`
    of sorted `tcRoot`, carrying its authenticated `instType` (`constTypeDigestV1 == entry.typeDigest`)
    to prove it genuinely fails unification with `goalType` (`P0-2.4`). -/
structure HigherTcOpening where
  entry    : TcBucketEntry
  path     : MerklePathV1
  instType : Ix.Expr
  deriving Repr, Inhabited

/-- Contiguous higher-priority prefix range opening witness for TC/coercion selection
    (Pollack Defense 3, `P0-2.4`).
    Eliminates prover-chosen `excludedHigher := #[]` bypasses completely:
    1. `chosen` is opened at `chosenIdx := leafIndexOfPath chosenPath` in sorted `tcRoot`.
    2. `firstClassIdx := chosenIdx - higherPrefix.size` MUST be anchored on the left:
       - If `firstClassIdx == 0`, `leftBoundary?` MUST be `none` (literally index 0 of `tcRoot`).
       - If `firstClassIdx > 0`, `leftBoundary?` MUST be `some (prev, prevPath)` at exact
         index `firstClassIdx - 1` with `prev.key.className < chosen.key.className`!
    3. Every leaf `firstClassIdx + j` (`0 ≤ j < higherPrefix.size`) MUST be opened in
       `higherPrefix[j]` in exact contiguous ascending order, share `chosen.key.className`,
       strictly precede `chosen.key`, match `constTypeDigestV1 instType == entry.typeDigest`,
       AND genuinely fail unification with `goalType?` (which MUST be `some` whenever
       `higherPrefix` is non-empty!). -/
structure TcSelectionWitness where
  chosen        : TcBucketEntry
  chosenPath    : MerklePathV1
  leftBoundary? : Option (TcBucketEntry × MerklePathV1) := none
  higherPrefix  : Array HigherTcOpening := #[]
  goalType?     : Option Ix.Expr := none
  /-- True iff this witness justifies a `Coe` coercion resolution. -/
  isCoercion    : Bool := false
  deriving Repr, Inhabited

def verifyTcSelectionWitness (tcRoot : AddressV1) (tcCount : Nat)
    (w : TcSelectionWitness) : Except String Unit := do
  if w.isCoercion && !isCoercionClassName w.chosen.key.className then
    throw s!"Pollack Defense 3: coercion witness has non-coercion class '{w.chosen.key.className}'"
  unless verifyTcInclusion tcRoot tcCount w.chosen w.chosenPath do
    throw s!"Pollack Defense 3: selected instance/coe '{w.chosen.key.instName}' failed MerkleV1 inclusion"
  let chosenIdx := leafIndexOfPath w.chosenPath
  let k := w.higherPrefix.size
  unless k ≤ chosenIdx do
    throw s!"Pollack Defense 3: higherPrefix size {k} exceeds chosen leaf index {chosenIdx}"
  let firstClassIdx := chosenIdx - k
  -- 1. Enforce left-boundary anchor proving NO leaf at index < firstClassIdx has `chosen.key.className`!
  if firstClassIdx == 0 then
    if w.leftBoundary?.isSome then
      throw "Pollack Defense 3: unexpected leftBoundary when firstClassIdx == 0"
  else
    let some (prevEntry, prevPath) := w.leftBoundary?
      | throw s!"Pollack Defense 3: missing left-boundary proof at index {firstClassIdx - 1} for class '{w.chosen.key.className}' (cannot omit higher-priority leaves!)"
    unless verifyTcInclusion tcRoot tcCount prevEntry prevPath do
      throw s!"Pollack Defense 3: invalid MerkleV1 inclusion proof for left boundary '{prevEntry.key.instName}'"
    unless leafIndexOfPath prevPath + 1 == firstClassIdx do
      throw s!"Pollack Defense 3: left boundary index {leafIndexOfPath prevPath} is not adjacent to firstClassIdx {firstClassIdx}"
    unless isOrdLt (utf8BytesCmp prevEntry.key.className w.chosen.key.className) do
      throw s!"Pollack Defense 3: left boundary class '{prevEntry.key.className}' is not strictly less than '{w.chosen.key.className}' (higher-priority instance omitted!)"
  -- 2. Enforce complete contiguous opening of `[firstClassIdx, chosenIdx)` and prove every
  --    higher-priority instance fails unification with `goalType`!
  if k > 0 then
    let some goalTy := w.goalType?
      | throw s!"Pollack Defense 3: non-empty higherPrefix ({k} higher-priority candidates) requires goalType? to verify non-unification"
    for j in [0:k] do
      let h := w.higherPrefix[j]!
      unless verifyTcInclusion tcRoot tcCount h.entry h.path do
        throw s!"Pollack Defense 3: invalid MerkleV1 inclusion proof for higher-priority candidate '{h.entry.key.instName}'"
      unless leafIndexOfPath h.path == firstClassIdx + j do
        throw s!"Pollack Defense 3: non-contiguous higher-priority index {leafIndexOfPath h.path} (expected {firstClassIdx + j})"
      unless h.entry.key.className == w.chosen.key.className do
        throw s!"Pollack Defense 3: higher-priority candidate '{h.entry.key.instName}' has class '{h.entry.key.className}', expected '{w.chosen.key.className}'"
      unless tcBucketKeyStrictlyPrecedes h.entry.key w.chosen.key do
        throw s!"Pollack Defense 3: higher-priority candidate '{h.entry.key.instName}' does not strictly precede '{w.chosen.key.instName}'"
      if j > 0 then
        let prevH := w.higherPrefix[j - 1]!
        unless tcBucketKeyCmp prevH.entry.key h.entry.key == .lt do
          throw s!"Pollack Defense 3: higher-priority prefix is not strictly sorted at index {j}"
      let hTypeDig ← constTypeDigestV1Checked h.instType
      unless hTypeDig == h.entry.typeDigest do
        throw s!"Pollack Defense 3: authenticated typeDigest mismatch for higher-priority candidate '{h.entry.key.instName}'"
      if instTypeCouldMatchGoal h.instType goalTy then
        throw s!"Pollack Defense 3: higher-priority instance '{h.entry.key.instName}' (prio {h.entry.key.priority}) matches goal type and shadows '{w.chosen.key.instName}'"
  pure ()

/-- Soundness lemma (`P0-2.4`): omitting `higherPrefix` (`#[]`) without a valid `leftBoundary?`
    whenever `leafIndexOfPath w.chosenPath > 0` ALWAYS fails `verifyTcSelectionWitness`. -/
theorem verifyTcSelectionWitness_rejects_empty_prefix_without_boundary
    (tcRoot : AddressV1) (tcCount : Nat) (chosen : TcBucketEntry) (chosenPath : MerklePathV1)
    (goalType? : Option Ix.Expr) (isCoercion : Bool)
    (hpos : leafIndexOfPath chosenPath > 0) :
    ∃ err, verifyTcSelectionWitness tcRoot tcCount
      { chosen, chosenPath, leftBoundary? := none, higherPrefix := #[], goalType?, isCoercion } = .error err := by
  unfold verifyTcSelectionWitness
  by_cases hcoe : (isCoercion && !isCoercionClassName chosen.key.className) = true
  · simp only [hcoe, ↓reduceIte, pure, Except.pure, bind, Except.bind]
    exact ⟨_, rfl⟩
  · have hcoeF : (isCoercion && !isCoercionClassName chosen.key.className) = false := by
      cases h : (isCoercion && !isCoercionClassName chosen.key.className)
      · rfl
      · exact False.elim (hcoe h)
    by_cases hinc : verifyTcInclusion tcRoot tcCount chosen chosenPath = true
    · have hne : (leafIndexOfPath chosenPath == 0) = false := by
        cases hb : (leafIndexOfPath chosenPath == 0)
        · rfl
        · have := eq_of_beq hb; omega
      simp only [hcoeF, Bool.false_eq_true, hinc, ↓reduceIte, Array.size_empty, Nat.zero_le,
        Nat.sub_zero, hne, pure, Except.pure, bind, Except.bind]
      exact ⟨_, rfl⟩
    · have hincF : verifyTcInclusion tcRoot tcCount chosen chosenPath = false := by
        cases h : verifyTcInclusion tcRoot tcCount chosen chosenPath
        · rfl
        · exact False.elim (hinc h)
      simp only [hcoeF, hincF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]
      exact ⟨_, rfl⟩

/-- Construct a contiguous higher-priority prefix range opening `TcSelectionWitness` for
    `sorted[chosenIdx]` from a sorted TC bucket array and the `Ix.Expr` types of all
    preceding entries in the same class (`[firstClassIdx, chosenIdx)`). -/
def proveTcSelectionWitness (sorted : Array TcBucketEntry) (chosenIdx : Nat)
    (higherTypes : Array Ix.Expr := #[]) (goalType? : Option Ix.Expr := none)
    (isCoercion : Bool := false) : Except String TcSelectionWitness := do
  if chosenIdx ≥ sorted.size then
    throw s!"proveTcSelectionWitness: index {chosenIdx} out of bounds (size {sorted.size})"
  let leaves := sorted.map tcEntryLeafDigest
  let chosen := sorted[chosenIdx]!
  let some chosenPath := orderedMerkleProofV1 leaves chosenIdx
    | throw "proveTcSelectionWitness: failed building chosen Merkle path"
  -- Find the first index in `sorted` with `className == chosen.key.className`.
  let rec findFirst (i : Nat) : Nat :=
    if h0 : i = 0 then 0
    else if (sorted[i - 1]!).key.className == chosen.key.className then findFirst (i - 1)
    else i
  termination_by i
  decreasing_by omega
  let firstClassIdx := findFirst chosenIdx
  let numHigher := chosenIdx - firstClassIdx
  unless higherTypes.size == numHigher do
    throw s!"proveTcSelectionWitness: expected {numHigher} higher-priority instance type(s), got {higherTypes.size}"
  let leftBoundary? ←
    if firstClassIdx == 0 then pure none
    else
      let some pPath := orderedMerkleProofV1 leaves (firstClassIdx - 1)
        | throw "proveTcSelectionWitness: failed building leftBoundary Merkle path"
      pure (some (sorted[firstClassIdx - 1]!, pPath))
  let mut higherPrefix : Array HigherTcOpening := #[]
  for j in [0:numHigher] do
    let idx := firstClassIdx + j
    let some hPath := orderedMerkleProofV1 leaves idx
      | throw s!"proveTcSelectionWitness: failed building higher-priority Merkle path at {idx}"
    higherPrefix := higherPrefix.push {
      entry := sorted[idx]!
      path := hPath
      instType := higherTypes[j]!
    }
  pure { chosen, chosenPath, leftBoundary?, higherPrefix, goalType?, isCoercion }

/-- One external TC or coercion resolution observed in the elaborated module (`P0-2.4`). -/
structure ElaboratedTcQuery where
  className      : String
  chosenInstName : String
  goalType?      : Option Ix.Expr := none
  isCoercion     : Bool := false
  deriving Repr, Inhabited

/-- Extract the head class name from a constant's return type (after peeling `.forallE` binders). -/
def extractReturnClassName (ty : Ix.Expr) : String :=
  let (_, retTy) := peelInstanceBinders 128 ty 0
  match getAppFn (stripMData retTy) with
  | .const nm _ _ => Name.toStringTotal nm
  | _ => ""

def addUniqueTcQuery (qs : Array ElaboratedTcQuery) (q : ElaboratedTcQuery) :
    Array ElaboratedTcQuery :=
  if qs.any fun x =>
      x.className == q.className && x.chosenInstName == q.chosenInstName &&
      x.isCoercion == q.isCoercion && x.goalType? == q.goalType? then
    qs
  else
    qs.push q

/-- Coercion projection metadata: `(className, instanceArgIndex)` for every Lean 4 coercion class. -/
def coercionProjInfo? (fnName : Ix.Name) : Option (String × Nat) :=
  if fnName == Name.mkStr2 "Coe" "coe" then some ("Coe", 2)
  else if fnName == Name.mkStr2 "CoeTC" "coe" then some ("CoeTC", 2)
  else if fnName == Name.mkStr2 "CoeT" "coe" then some ("CoeT", 3)
  else if fnName == Name.mkStr2 "CoeHTCT" "coe" then some ("CoeHTCT", 2)
  else if fnName == Name.mkStr2 "CoeHead" "coe" then some ("CoeHead", 2)
  else if fnName == Name.mkStr2 "CoeTail" "coe" then some ("CoeTail", 2)
  else if fnName == Name.mkStr2 "CoeOut" "coe" then some ("CoeOut", 2)
  else if fnName == Name.mkStr2 "CoeFun" "coe" then some ("CoeFun", 2)
  else if fnName == Name.mkStr2 "CoeSort" "coe" then some ("CoeSort", 2)
  else none

/-- Extract external TC/coercion resolutions from an application spine `(fn, args)`. -/
def extractAppSpineTcQueries (elabEnv : IxElabEnv) (modIdx : ModuleIndex)
    (fn : Ix.Expr) (args : Array Ix.Expr) (acc : Array ElaboratedTcQuery) :
    Array ElaboratedTcQuery :=
  match stripMData fn with
  | .const fnName fnLvls _ =>
    let accCoe :=
      match coercionProjInfo? fnName with
      | some (clsName, instIdx) =>
        if hIdx : instIdx < args.size then
          match getAppFn (stripMData (args[instIdx]'hIdx)) with
          | .const instNm _ _ =>
            if !modIdx.declByName.contains instNm then
              let goalTy := Expr.mkAppN (Expr.mkConst (Name.simple clsName) fnLvls) (args.extract 0 instIdx)
              addUniqueTcQuery acc {
                className := clsName
                chosenInstName := Name.toStringTotal instNm
                goalType? := some goalTy
                isCoercion := true
              }
            else acc
          | _ => acc
        else acc
      | none => acc
    match elabEnv.find? fnName with
    | none => accCoe
    | some ci =>
      let cnst := Expr.ConstantInfo.getCnstPure ci
      let ty0 := substExprLevelParams cnst.levelParams fnLvls cnst.type
      let rec go (i : Nat) (curTy : Ix.Expr) (curAcc : Array ElaboratedTcQuery) :
          Array ElaboratedTcQuery :=
        if h : i < args.size then
          let arg := args[i]'h
          match stripMData curTy with
          | .forallE _ dom body bi _ =>
            let nextAcc :=
              if bi == .instImplicit then
                match getAppFn (stripMData arg) with
                | .const instNm _ _ =>
                  if !modIdx.declByName.contains instNm then
                    let clsNm := match getAppFn (stripMData dom) with
                      | .const cnm _ _ => Name.toStringTotal cnm
                      | _ =>
                        match elabEnv.find? instNm with
                        | some ici => extractReturnClassName (Expr.ConstantInfo.getCnstPure ici).type
                        | none => ""
                    addUniqueTcQuery curAcc {
                      className := clsNm
                      chosenInstName := Name.toStringTotal instNm
                      goalType? := some dom
                      isCoercion := isCoercionClassName clsNm
                    }
                  else curAcc
                | _ => curAcc
              else curAcc
            go (i + 1) (instantiate1 body arg) nextAcc
          | _ => curAcc
        else curAcc
      termination_by args.size - i
      go 0 ty0 accCoe
  | _ => acc

/-- Walk an elaborated `Ix.Expr` to extract ALL external TC/coercion resolutions.
    Fails closed (`Except.error`) on fuel exhaustion so deeply nested expressions can
    never silently evade Defense 3! -/
def walkExprTcQueries (elabEnv : IxElabEnv) (modIdx : ModuleIndex)
    (importedTcNames : NameSet) : Nat → Ix.Expr → Array ElaboratedTcQuery →
    Except String (Array ElaboratedTcQuery)
  | 0, _, _ => throw "Pollack Defense 3: expression traversal fuel exhausted (fail closed)"
  | fuel + 1, e, acc => do
    match e with
    | .const nm _ _ =>
      if importedTcNames.contains nm && !modIdx.declByName.contains nm then
        let alreadyCovered := acc.any (·.chosenInstName == Name.toStringTotal nm)
        if alreadyCovered then pure acc
        else
          let clsNm := match elabEnv.find? nm with
            | some ci => extractReturnClassName (Expr.ConstantInfo.getCnstPure ci).type
            | none => ""
          pure (addUniqueTcQuery acc {
            className := clsNm
            chosenInstName := Name.toStringTotal nm
            goalType? := none
            isCoercion := isCoercionClassName clsNm
          })
      else pure acc
    | .app .. =>
      let (fn, args) := getAppFnArgs e
      let acc1 := extractAppSpineTcQueries elabEnv modIdx fn args acc
      let acc2 ← walkExprTcQueries elabEnv modIdx importedTcNames fuel fn acc1
      args.foldlM (fun a arg => walkExprTcQueries elabEnv modIdx importedTcNames fuel arg a) acc2
    | .lam _ ty body _ _ | .forallE _ ty body _ _ =>
      let acc1 ← walkExprTcQueries elabEnv modIdx importedTcNames fuel ty acc
      walkExprTcQueries elabEnv modIdx importedTcNames fuel body acc1
    | .letE _ ty val body _ _ =>
      let acc1 ← walkExprTcQueries elabEnv modIdx importedTcNames fuel ty acc
      let acc2 ← walkExprTcQueries elabEnv modIdx importedTcNames fuel val acc1
      walkExprTcQueries elabEnv modIdx importedTcNames fuel body acc2
    | .proj _ _ s _ | .mdata _ s _ =>
      walkExprTcQueries elabEnv modIdx importedTcNames fuel s acc
    | _ => pure acc

/-- Walk a single `ConstantInfo`'s type and value/rules/recursor bodies for Defense 3 TC queries. -/
def walkConstInfoTcQueries (elabEnv : IxElabEnv) (modIdx : ModuleIndex)
    (importedTcNames : NameSet) (ci : Ix.ConstantInfo)
    (acc : Array ElaboratedTcQuery) : Except String (Array ElaboratedTcQuery) := do
  let cnst := Expr.ConstantInfo.getCnstPure ci
  let mut cur ← walkExprTcQueries elabEnv modIdx importedTcNames 1024 cnst.type acc
  match ci with
  | .defnInfo d => cur ← walkExprTcQueries elabEnv modIdx importedTcNames 1024 d.value cur
  | .thmInfo t  => cur ← walkExprTcQueries elabEnv modIdx importedTcNames 1024 t.value cur
  | .opaqueInfo o => cur ← walkExprTcQueries elabEnv modIdx importedTcNames 1024 o.value cur
  | .axiomInfo _ => pure () -- `cnst.type` walked above
  | .recInfo rv =>
    for rule in rv.rules do
      cur ← walkExprTcQueries elabEnv modIdx importedTcNames 1024 rule.rhs cur
  | .inductInfo iv =>
    for ctorNm in iv.ctors do
      if let some cci := elabEnv.find? ctorNm then
        cur ← walkExprTcQueries elabEnv modIdx importedTcNames 1024 (Expr.ConstantInfo.getCnstPure cci).type cur
    for auxSuffix in #["rec", "recOn", "casesOn"] do
      let auxNm := Name.mkStr iv.cnst.name auxSuffix
      if let some aci := elabEnv.find? auxNm then
        let acnst := Expr.ConstantInfo.getCnstPure aci
        cur ← walkExprTcQueries elabEnv modIdx importedTcNames 1024 acnst.type cur
        match aci with
        | .recInfo rv =>
          for rule in rv.rules do
            cur ← walkExprTcQueries elabEnv modIdx importedTcNames 1024 rule.rhs cur
        | .defnInfo dv =>
          cur ← walkExprTcQueries elabEnv modIdx importedTcNames 1024 dv.value cur
        | _ => pure ()
  | .ctorInfo _ | .quotInfo _ => pure ()
  pure cur

/-- Extract every external TC/coercion resolution performed across all declarations of `modIdx`
    (including `.axiomInfo`, `.recInfo`, `.inductInfo` constructors & recursors) in `elabEnv`
    (`P0-2.4`). Fails closed on expression traversal fuel exhaustion. -/
def extractElaboratedTcQueries (elabEnv : IxElabEnv) (modIdx : ModuleIndex)
    (importedTcNames : NameSet) : Except String (Array ElaboratedTcQuery) := do
  let mut acc : Array ElaboratedTcQuery := #[]
  let mut visited : NameSet := NameSet.empty
  for decl in modIdx.decls do
    visited := visited.insert decl.fullName
    match elabEnv.find? decl.fullName with
    | none => pure ()
    | some ci =>
      acc ← walkConstInfoTcQueries elabEnv modIdx importedTcNames ci acc
      if let .inductInfo iv := ci then
        for ctorNm in iv.ctors do visited := visited.insert ctorNm
        for auxSuffix in #["rec", "recOn", "casesOn"] do
          visited := visited.insert (Name.mkStr iv.cnst.name auxSuffix)
        -- Also walk any generated structure/class projections or derived members under `decl.fullName`.
        for nm in elabEnv.constOrder do
          if !visited.contains nm then
            match nm with
            | .str pre _ _ =>
              if pre == decl.fullName then
                visited := visited.insert nm
                if let some subCi := elabEnv.find? nm then
                  acc ← walkConstInfoTcQueries elabEnv modIdx importedTcNames subCi acc
            | _ => pure ()
  pure acc

/-! ## Section 6: `ImportManifestV1` & `RoleTableV6` (`E8 0C`) Binding -/

structure ImportManifestV1 where
  version : IxVersion := IxVersion.current
  dirRoot : AddressV1
  entryCount : Nat
  parserEnvRoot : AddressV1
  tcRoot : AddressV1
  tcEntryCount : Nat
  roleTableDigest : AddressV1
  autoImplicitAllowed : Bool := false
  relaxedAutoImplicitAllowed : Bool := false
  deriving BEq, Repr, Inhabited

def ImportManifestV1.computeImportsAddr (m : ImportManifestV1) : AddressV1 :=
  let b := m.version.toBytes
  let b := b ++ m.dirRoot.hash
  let b := pushU64LE b m.entryCount.toUInt64
  let b := b ++ m.parserEnvRoot.hash
  let b := b ++ m.tcRoot.hash
  let b := pushU64LE b m.tcEntryCount.toUInt64
  let b := b ++ m.roleTableDigest.hash
  let b := pushBoolByte b m.autoImplicitAllowed
  let b := pushBoolByte b m.relaxedAutoImplicitAllowed
  hashDomain "ix/elab/imp/v1\x00\x00" b

def validateRoleTableV6Bytes (rtBytes : ByteArray) : Except String (RoleTableV6 × AddressV1) := do
  let rt ← RoleTableV6.decode rtBytes
  pure (rt, AddressV1.b2m16Pure rtBytes)

def validateManifestV1 (m : ImportManifestV1) (expectedImportsAddr : AddressV1) :
    Except String Unit := do
  match IxVersion.validateProduction m.version with
  | .error e => throw s!"ImportManifestV1: {e.toMessage}"
  | .ok _ => pure ()
  if m.autoImplicitAllowed || m.relaxedAutoImplicitAllowed then
    throw "Pollack Defense 1: ImportManifestV1 forbids autoImplicit/relaxedAutoImplicit"
  unless m.dirRoot.hash.size == 64 && m.parserEnvRoot.hash.size == 64 &&
         m.tcRoot.hash.size == 64 && m.roleTableDigest.hash.size == 64 do
    throw "ImportManifestV1: non-64B sub-root digest"
  if m.entryCount == 0 && m.dirRoot != zeroAddressV1 then
    throw "ImportManifestV1: empty symbol directory must have zero dirRoot"
  if m.tcEntryCount == 0 && m.tcRoot != zeroAddressV1 then
    throw "ImportManifestV1: empty TC bucket must have zero tcRoot"
  let actual := m.computeImportsAddr
  unless actual == expectedImportsAddr do
    throw s!"ImportManifestV1: importsAddr mismatch (got {actual}, expected {expectedImportsAddr})"
  pure ()

/-! ## Section 7: All 5 Pollack Defenses -/

def isLeanIdChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c.val ≥ 128

/-- Strip Lean `-- ...` line comments and nested `/- ... -/` block comments (replacing
    them with spaces), while faithfully respecting `"..."` string literals AND `'...'`
    character literals (including `\'`, `\"`, `\\`, `\xHH`, `\uHHHH` escapes) so `'"'`
    CANNOT flip `inStr := true` and hide `set_option /-c-/ autoImplicit true` (`P1-2.2`)! -/
def stripLeanComments (src : String) : String :=
  let rec go : Nat → List Char → Nat → Bool → Bool → Bool → List Char → List Char
    | 0, _, _, _, _, _, revAcc => revAcc.reverse
    | _, [], _, _, _, _, revAcc => revAcc.reverse
    | fuel + 1, c :: rest, blockDepth, inLine, inStr, prevId, revAcc =>
      if inLine then
        if c == '\n' then go fuel rest 0 false false false ('\n' :: revAcc)
        else go fuel rest 0 true false false revAcc
      else if blockDepth > 0 then
        if c == '/' then
          match rest with
          | '-' :: r2 => go fuel r2 (blockDepth + 1) false false false revAcc
          | _ => go fuel rest blockDepth false false false revAcc
        else if c == '-' then
          match rest with
          | '/' :: r2 => go fuel r2 (blockDepth - 1) false false false (' ' :: revAcc)
          | _ => go fuel rest blockDepth false false false revAcc
        else
          go fuel rest blockDepth false false false revAcc
      else if inStr then
        if c == '\\' then
          match rest with
          | c2 :: r2 => go fuel r2 0 false true false (c2 :: '\\' :: revAcc)
          | [] => ('\\' :: revAcc).reverse
        else if c == '"' then
          go fuel rest 0 false false false ('"' :: revAcc)
        else
          go fuel rest 0 false true false (c :: revAcc)
      else
        if c == '"' then
          go fuel rest 0 false true false ('"' :: revAcc)
        else if c == '\'' && !prevId then
          match rest with
          | '\\' :: 'x' :: h1 :: h2 :: '\'' :: r2 =>
            go fuel r2 0 false false false ('\'' :: h2 :: h1 :: 'x' :: '\\' :: '\'' :: revAcc)
          | '\\' :: 'u' :: h1 :: h2 :: h3 :: h4 :: '\'' :: r2 =>
            go fuel r2 0 false false false ('\'' :: h4 :: h3 :: h2 :: h1 :: 'u' :: '\\' :: '\'' :: revAcc)
          | '\\' :: c2 :: '\'' :: r2 =>
            go fuel r2 0 false false false ('\'' :: c2 :: '\\' :: '\'' :: revAcc)
          | c1 :: '\'' :: r2 =>
            if c1 != '\\' && c1 != '\'' && c1 != '\n' then
              go fuel r2 0 false false false ('\'' :: c1 :: '\'' :: revAcc)
            else
              go fuel rest 0 false false false ('\'' :: revAcc)
          | _ =>
            go fuel rest 0 false false false ('\'' :: revAcc)
        else if c == '-' then
          match rest with
          | '-' :: r2 => go fuel r2 0 true false false (' ' :: revAcc)
          | _ => go fuel rest 0 false false false (c :: revAcc)
        else if c == '/' then
          match rest with
          | '-' :: r2 => go fuel r2 1 false false false (' ' :: revAcc)
          | _ => go fuel rest 0 false false false (c :: revAcc)
        else
          go fuel rest 0 false false (isLeanIdChar c) (c :: revAcc)
  let cs := src.toList
  String.ofList (go (cs.length + 1) cs 0 false false false [])

/-- Strict comment-aware check for banned `set_option autoImplicit / relaxedAutoImplicit` (`P1-2.2`). -/
def checkNoBannedAutoImplicitOptionStrict (src : String) : Except String Unit := do
  checkNoBannedAutoImplicitOption src
  checkNoBannedAutoImplicitOption (stripLeanComments src)

/-- Defense 1: hard-ban `autoImplicit = true`, `relaxedAutoImplicit = true`, and any
    unbound auto-implicit variable candidate across ALL parsed declarations
    (`def`, `theorem`, `abbrev`, `opaque`, `axiom`, `instance`, `inductive`, `structure`, `class`). -/
def checkDefense1NoAutoImplicit (source : String) (manifest : ImportManifestV1)
    (modStx : Stx) (knownNames : NameSet := NameSet.empty) : Except String Unit := do
  if manifest.autoImplicitAllowed || manifest.relaxedAutoImplicitAllowed then
    throw "Pollack Defense 1: autoImplicit/relaxedAutoImplicit must be false"
  checkNoBannedAutoImplicitOptionStrict source
  match buildModuleIndex modStx with
  | .error e => throw s!"Pollack Defense 1: failed indexing module syntax: {e}"
  | .ok modIdx =>
    let baseEnv : IxElabEnv := knownNames.foldl (fun env nm =>
      env.addConst (.axiomInfo { cnst := { name := nm, levelParams := #[], type := Expr.mkProp }, isUnsafe := false }))
      IxElabEnv.empty
    for decl in modIdx.decls do
      let banned := findBannedAutoImplicitsInDecl decl modIdx baseEnv
      unless banned.isEmpty do
        throw s!"Pollack Defense 1: unbound auto-implicit identifier(s) forbidden in declaration '{decl.fullName}'"
  pure ()

/-- Defense 2: strict RFC 3629 UTF-8 + bidi/invisible control ban + authenticated `IxParserEnv`. -/
def checkDefense2Utf8AndParserEnv (srcBytes : ByteArray) (spec : AuthParserSpecV1)
    (manifest : ImportManifestV1) : Except String IxParserEnv := do
  let sym := Sym.ofUInt8List srcBytes.data.toList
  unless Sym.validateUtf8SourceSafe sym do
    throw "Pollack Defense 2: invalid UTF-8 or banned bidi/invisible/control character in source"
  verifyAndReconstructParserEnv spec manifest.parserEnvRoot

/-- Defense 3: witness-guided implicit/TC/coercion checking with contiguous prefix range opening. -/
def checkDefense3WitnessedTcCoe (manifest : ImportManifestV1)
    (witnesses : Array TcSelectionWitness) : Except String Unit := do
  for w in witnesses do
    verifyTcSelectionWitness manifest.tcRoot manifest.tcEntryCount w
  pure ()

/-- Verify that EVERY extracted external TC/coercion query is bound 1-to-1 to a verified
    `TcSelectionWitness` in `witnesses` (rejecting omitted/missing `tcWitnesses` or
    goal-type spoofs when `higherPrefix` is non-empty!). -/
def verifyElaboratedTcQueriesBound (queries : Array ElaboratedTcQuery)
    (manifest : ImportManifestV1) (witnesses : Array TcSelectionWitness) :
    Except String Unit := do
  -- First validate every supplied witness individually against `manifest.tcRoot`.
  for w in witnesses do
    verifyTcSelectionWitness manifest.tcRoot manifest.tcEntryCount w
  -- Then require every elaborated external TC/coercion query to have a matching witness!
  for q in queries do
    let matched := witnesses.any fun w =>
      w.chosen.key.instName == q.chosenInstName &&
      (q.className.isEmpty || w.chosen.key.className == q.className) &&
      w.isCoercion == q.isCoercion &&
      match q.goalType? with
      | none => w.higherPrefix.isEmpty
      | some qGoal =>
        if w.higherPrefix.isEmpty then true
        else w.goalType? == some qGoal
    unless matched do
      throw s!"Pollack Defense 3 (P0-2.4): missing or mismatched TcSelectionWitness for elaborated TC/coercion resolution '{q.chosenInstName}' (class '{q.className}', isCoercion={q.isCoercion})"
  pure ()

/-- Surface match arm descriptor for Defense 4 verification. -/
structure SurfaceMatchArm where
  /-- `none` = catch-all/wildcard arm; `some (ctorName, binderNames, binderTypes)` = ctor arm. -/
  ctorPat? : Option (Ix.Name × Array Ix.Name × Array Ix.Expr)
  deriving Repr

/-- Defense 4: surface `match` exhaustiveness, exact constructor arity, first-match
    overlap/shadowing rejection, AND binder-type equality checking. -/
def checkDefense4SurfaceMatch (env : IxElabEnv) (indName : Ix.Name)
    (arms : Array SurfaceMatchArm) : Except String Unit := do
  let some (.inductInfo ival) := env.find? indName
    | throw s!"Pollack Defense 4: unknown inductive type '{indName}'"
  let mut covered : Array Ix.Name := #[]
  let mut sawCatchAll := false
  for arm in arms do
    if sawCatchAll then
      throw s!"Pollack Defense 4: unreachable/overlapping match arm after catch-all on '{indName}'"
    match arm.ctorPat? with
    | none =>
      sawCatchAll := true
    | some (ctorName, binderNames, binderTypes) =>
      let some (.ctorInfo cval) := env.find? ctorName
        | throw s!"Pollack Defense 4: unknown constructor '{ctorName}' in match on '{indName}'"
      unless cval.induct == indName do
        throw s!"Pollack Defense 4: constructor '{ctorName}' does not belong to '{indName}'"
      if covered.contains ctorName then
        throw s!"Pollack Defense 4: overlapping duplicate match arm for constructor '{ctorName}'"
      unless binderNames.size == cval.numFields do
        throw s!"Pollack Defense 4: constructor '{ctorName}' expects {cval.numFields} field binder(s), got {binderNames.size}"
      unless binderTypes.size == cval.numFields do
        throw s!"Pollack Defense 4: constructor '{ctorName}' expects {cval.numFields} binder type(s), got {binderTypes.size}"
      -- Verify each binder type matches the declared constructor field type after peeling params.
      let mut curTy := Elab.IxElabEnv.peelForallBinders cval.numParams cval.cnst.type
      for i in [0:cval.numFields] do
        match stripMData curTy with
        | .forallE _ fDom fBody _ _ =>
          let bTy := binderTypes[i]!
          unless bTy == fDom do
            throw s!"Pollack Defense 4: binder type mismatch on field {i} of constructor '{ctorName}'"
          curTy := fBody
        | _ =>
          throw s!"Pollack Defense 4: malformed constructor telescope for '{ctorName}'"
      covered := covered.push ctorName
  unless sawCatchAll do
    for cname in ival.ctors do
      unless covered.contains cname do
        throw s!"Pollack Defense 4: non-exhaustive match on '{indName}' (missing constructor '{cname}')"
  pure ()

/-- Check parsed surface `match` nodes inside an `Stx` tree for duplicate/overlapping
    arms (catch-all preceding another arm, or duplicate constructor patterns). -/
def checkMatchSyntaxNoOverlap (indCtors : Array Ix.Name) (alts : Array Stx) : Except String Unit := do
  let mut seenCtors : Array Ix.Name := #[]
  let mut sawCatchAll := false
  for alt in alts do
    if sawCatchAll then
      throw "Pollack Defense 4: overlapping/unreachable match arm after wildcard/catch-all"
    let pats := Syntax.getArgs (Syntax.getArg alt 1)
    let pat0 := pats.getD 0 .missing
    if Syntax.isOfKind pat0 SyntaxKind.holeTerm || Syntax.getAtomVal pat0 == "_" then
      sawCatchAll := true
    else
      let patId := Syntax.getId pat0
      let isCtor := indCtors.contains patId || Syntax.isOfKind pat0 SyntaxKind.appTerm
      if !isCtor && indCtors.size > 0 then
        -- Bare non-constructor identifier acts as catch-all variable pattern.
        sawCatchAll := true
      else
        let ctorHead :=
          if Syntax.isOfKind pat0 SyntaxKind.appTerm then
            Syntax.getId (Syntax.getArg (Syntax.getArg pat0 0) 0)
          else patId
        if seenCtors.contains ctorHead then
          throw s!"Pollack Defense 4: overlapping duplicate match arm for '{ctorHead}'"
        seenCtors := seenCtors.push ctorHead
  pure ()

/-- True iff `stx` is a simple pattern binder (wildcard `_` or unqualified non-constructor
    bare identifier), rejecting nested constructors, literals, parenthesized patterns, and
    unrecognized syntax. -/
def isSimpleMatchBinderPat (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (elabEnv : IxElabEnv) (stx : Stx) : Bool :=
  if Syntax.isOfKind stx SyntaxKind.holeTerm || Syntax.getAtomVal stx == "_" then
    true
  else
    match stx with
    | .ident _ _ idF =>
      let id := FName.toIxName idF
      match id with
      | .str (.anonymous _) _ _ =>
        let resolved := resolveIdentInScopeMap scope modIdx elabEnv.consts id
        !elabEnv.isCtor resolved && !modIdx.isModuleCtor resolved
      | _ => false
    | _ => false

/-- Validate a single match pattern syntax node (rejecting nested non-var/wildcard constructor
    sub-patterns, non-zero numeric literals, and unrecognized pattern syntax). -/
def validatePatternAtomSyntax (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (elabEnv : IxElabEnv) (pat : Stx) : Except String Unit := do
  if isSimpleMatchBinderPat scope modIdx elabEnv pat then
    pure ()
  else if Syntax.isOfKind pat SyntaxKind.anonCtor then
    let pElems := Syntax.getArgs (Syntax.getArg pat 1)
    for elem in pElems do
      unless isSimpleMatchBinderPat scope modIdx elabEnv elem do
        throw "Pollack Defense 4: nested or non-variable sub-pattern inside anonymous constructor ⟨...⟩ is forbidden (fail closed)"
  else
    let (_, argStxs) := flattenAppSyntax 256 pat []
    match decodeConstructorPattern scope modIdx elabEnv pat with
    | some (ctorName, varNames) =>
      let some (.ctorInfo cval) := elabEnv.find? ctorName
        | throw s!"Pollack Defense 4: unknown constructor '{ctorName}' in surface match"
      for arg in argStxs do
        unless isSimpleMatchBinderPat scope modIdx elabEnv arg do
          throw s!"Pollack Defense 4: nested or non-variable constructor sub-pattern in '{ctorName}' is forbidden (fail closed)"
      unless varNames.size == cval.numFields do
        throw s!"Pollack Defense 4: constructor '{ctorName}' expects {cval.numFields} field binder(s), got {varNames.size}"
    | none =>
      throw "Pollack Defense 4: unrecognized or non-variable match pattern syntax (fail closed)"

/-- Extract the head inductive type name from a type syntax node when resolvable in `elabEnv`. -/
def resolveHeadInductiveFromTypeStx (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (elabEnv : IxElabEnv) (tyStx : Stx) : Option Ix.Name :=
  let (headStx, _) := flattenAppSyntax 64 tyStx []
  match headStx with
  | .ident _ _ idF =>
    let resolved := resolveIdentInScopeMap scope modIdx elabEnv.consts (FName.toIxName idF)
    match elabEnv.find? resolved with
    | some (.inductInfo _) => some resolved
    | _ => none
  | _ => none

/-- Extract the head inductive type name from an `Ix.Expr` when resolvable in `elabEnv`. -/
def resolveHeadInductiveFromExpr (elabEnv : IxElabEnv) (ty : Ix.Expr) : Option Ix.Name :=
  match getAppFn (stripMData ty) with
  | .const nm _ _ =>
    match elabEnv.find? nm with
    | some (.inductInfo _) => some nm
    | _ => none
  | _ => none

/-- Collect `(varName, inductiveName)` mappings from a declaration's parameter binders and
    its elaborated `.forallE` telescope. -/
def collectDeclVarInds (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (elabEnv : IxElabEnv) (decl : ModuleDecl) : List (Ix.Name × Ix.Name) := Id.run do
  let mut acc : List (Ix.Name × Ix.Name) := []
  let paramGroups := (Syntax.getArgs (Syntax.getArg decl.stx 4)).toList.map decodeBinderNode
  for g in paramGroups do
    if let some ts := g.typeStx? then
      if let some indNm := resolveHeadInductiveFromTypeStx scope modIdx elabEnv ts then
        for nm in g.names do
          acc := (nm, indNm) :: acc
  if let some ci := elabEnv.find? decl.fullName then
    let rec walkForall : Nat → Ix.Expr → List (Ix.Name × Ix.Name) → List (Ix.Name × Ix.Name)
      | 0, _, a => a
      | fuel + 1, e, a =>
        match stripMData e with
        | .forallE nm dom body _ _ =>
          let a' := match resolveHeadInductiveFromExpr elabEnv dom with
            | some indNm => (nm, indNm) :: a
            | none => a
          walkForall fuel body a'
        | _ => a
    acc := walkForall 64 (Expr.ConstantInfo.getCnstPure ci).type acc
  acc

/-- Infer the inductive type of a match discriminant syntax node when statically known from
    local binder annotations, type ascriptions `(v : T)`, or constant return types. -/
def inferDiscrInductiveNameAux? (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (elabEnv : IxElabEnv) (varInds : List (Ix.Name × Ix.Name)) : Nat → Stx → Option Ix.Name
  | 0, _ => none
  | fuel + 1, discrStx =>
    if Syntax.isOfKind discrStx SyntaxKind.typeAscription then
      resolveHeadInductiveFromTypeStx scope modIdx elabEnv (Syntax.getArg discrStx 3)
    else if Syntax.isOfKind discrStx SyntaxKind.parenTerm then
      inferDiscrInductiveNameAux? scope modIdx elabEnv varInds fuel (Syntax.getArg discrStx 1)
    else
      let (headStx, _) := flattenAppSyntax 64 discrStx []
      match headStx with
      | .ident _ _ idF =>
        let id := FName.toIxName idF
        match varInds.find? (fun p => p.1 == id) with
        | some (_, indNm) => some indNm
        | none =>
          let resolved := resolveIdentInScopeMap scope modIdx elabEnv.consts id
          match elabEnv.find? resolved with
          | some ci =>
            let (_, retTy) := peelInstanceBinders 128 (Expr.ConstantInfo.getCnstPure ci).type 0
            resolveHeadInductiveFromExpr elabEnv retTy
          | none => none
      | _ => none

def inferDiscrInductiveName? (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (elabEnv : IxElabEnv) (varInds : List (Ix.Name × Ix.Name)) (discrStx : Stx) :
    Option Ix.Name :=
  inferDiscrInductiveNameAux? scope modIdx elabEnv varInds 64 discrStx

/-- Check one list of parsed `matchAlt`s directly against `elabEnv` for Defense 4 (`P0-2.5`):
    - inspects ALL pattern discriminants (fails closed on empty or multi-discriminant matches
      or pattern/discriminant count mismatch),
    - rejects nested/non-variable constructor sub-patterns fail-closed,
    - rejects unrecognized syntax fail-closed (NEVER sets `sawCatchAll := true` on unknown syntax!),
    - verifies single-constructor inductive and exact field arity before accepting `anonCtor`,
    - enforces zero unreachable arms after catch-all, zero duplicate constructor arms,
      exact constructor field arity, single-inductive consistency, AND exhaustiveness! -/
def checkParsedMatchAltsDefense4 (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (elabEnv : IxElabEnv) (alts : Array Stx)
    (expectedDiscrCount? : Option Nat := none)
    (expectedIndName? : Option Ix.Name := none) : Except String Unit := do
  if alts.isEmpty then
    throw "Pollack Defense 4: empty match expression is non-exhaustive"
  let mut indName? : Option Ix.Name := expectedIndName?
  let mut covered : Array Ix.Name := #[]
  let mut sawCatchAll := false
  let mut sawAnonCtor := false
  let mut expectedPats? : Option Nat := expectedDiscrCount?
  for alt in alts do
    let pats := Syntax.getArgs (Syntax.getArg alt 1)
    if pats.isEmpty then
      throw "Pollack Defense 4: match arm has empty pattern list"
    match expectedPats? with
    | none => expectedPats? := some pats.size
    | some n =>
      unless pats.size == n do
        throw s!"Pollack Defense 4: match arm has {pats.size} pattern(s), expected {n}"
    if pats.size > 1 then
      -- Inspect ALL pattern discriminants and fail closed (single-discriminant elaborator).
      for p in pats do
        validatePatternAtomSyntax scope modIdx elabEnv p
      throw s!"Pollack Defense 4: multi-discriminant match ({pats.size} patterns) is unsupported (fail closed)"
    if sawCatchAll || sawAnonCtor then
      throw "Pollack Defense 4: unreachable/overlapping match arm after wildcard/catch-all"
    let pat0 := pats[0]!
    if Syntax.isOfKind pat0 SyntaxKind.holeTerm || Syntax.getAtomVal pat0 == "_" then
      sawCatchAll := true
    else if Syntax.isOfKind pat0 SyntaxKind.anonCtor then
      let pElems := Syntax.getArgs (Syntax.getArg pat0 1)
      for elem in pElems do
        unless isSimpleMatchBinderPat scope modIdx elabEnv elem do
          throw "Pollack Defense 4: nested or non-variable sub-pattern inside anonymous constructor ⟨...⟩ is forbidden (fail closed)"
      let some indName := indName?
        | throw "Pollack Defense 4: anonymous constructor pattern ⟨...⟩ requires a known single-constructor inductive type (fail closed)"
      let some (.inductInfo ival) := elabEnv.find? indName
        | throw s!"Pollack Defense 4: unknown inductive '{indName}' for anonymous constructor pattern ⟨...⟩"
      unless ival.ctors.size == 1 do
        throw s!"Pollack Defense 4: anonymous constructor pattern ⟨...⟩ forbidden on multi-constructor inductive '{indName}' ({ival.ctors.size} constructors)"
      if !covered.isEmpty then
        throw s!"Pollack Defense 4: overlapping anonymous constructor arm on single-constructor inductive '{indName}'"
      let ctorName := ival.ctors[0]!
      let some (.ctorInfo cval) := elabEnv.find? ctorName
        | throw s!"Pollack Defense 4: missing constructor '{ctorName}' for '{indName}'"
      unless pElems.size == cval.numFields do
        throw s!"Pollack Defense 4: anonymous constructor ⟨...⟩ on '{indName}' expects {cval.numFields} field(s), got {pElems.size}"
      sawAnonCtor := true
    else
      let (_, argStxs) := flattenAppSyntax 256 pat0 []
      match decodeConstructorPattern scope modIdx elabEnv pat0 with
      | some (ctorName, varNames) =>
        let some (.ctorInfo cval) := elabEnv.find? ctorName
          | throw s!"Pollack Defense 4: unknown constructor '{ctorName}' in surface match"
        for arg in argStxs do
          unless isSimpleMatchBinderPat scope modIdx elabEnv arg do
            throw s!"Pollack Defense 4: nested or non-variable constructor sub-pattern in '{ctorName}' is forbidden (fail closed)"
        match indName? with
        | none => indName? := some cval.induct
        | some prevInd =>
          unless prevInd == cval.induct do
            throw s!"Pollack Defense 4: constructor '{ctorName}' belongs to '{cval.induct}', expected '{prevInd}'"
        if covered.contains ctorName then
          throw s!"Pollack Defense 4: overlapping duplicate match arm for constructor '{ctorName}'"
        unless varNames.size == cval.numFields do
          throw s!"Pollack Defense 4: constructor '{ctorName}' expects {cval.numFields} field binder(s), got {varNames.size}"
        covered := covered.push ctorName
      | none =>
        -- ONLY a simple unqualified non-constructor identifier acts as a catch-all variable pattern.
        -- Unrecognized syntax (and non-zero numeric literals) MUST fail closed!
        if isSimpleMatchBinderPat scope modIdx elabEnv pat0 then
          sawCatchAll := true
        else
          throw "Pollack Defense 4: unrecognized or unsupported match pattern syntax (fail closed)"
  if !sawCatchAll && !sawAnonCtor then
    match indName? with
    | some indName =>
      let some (.inductInfo ival) := elabEnv.find? indName
        | throw s!"Pollack Defense 4: unknown inductive '{indName}'"
      for cname in ival.ctors do
        unless covered.contains cname do
          throw s!"Pollack Defense 4: non-exhaustive match on '{indName}' (missing constructor '{cname}')"
    | none =>
      throw "Pollack Defense 4: non-exhaustive literal/pattern match without catch-all arm"
  pure ()

def checkStxDefense4Aux (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (elabEnv : IxElabEnv) (varInds : List (Ix.Name × Ix.Name) := []) :
    Nat → Stx → Except String Unit
  | 0, _ => throw "Pollack Defense 4: syntax traversal fuel exhausted (fail closed)"
  | fuel + 1, stx => do
    match stx with
    | .node _ kF args =>
      let k := FName.toIxName kF
      if k == SyntaxKind.matchTerm then
        let discrs := Syntax.getArgs (args.getD 1 .missing)
        if discrs.isEmpty then
          throw "Pollack Defense 4: match expression has empty discriminant list"
        let alts := Syntax.getArgs (args.getD 3 .missing)
        let expInd? :=
          if discrs.size == 1 then
            inferDiscrInductiveName? scope modIdx elabEnv varInds discrs[0]!
          else none
        checkParsedMatchAltsDefense4 scope modIdx elabEnv alts (some discrs.size) expInd?
        checkStxDefense4Aux scope modIdx elabEnv varInds fuel args
      else if k == SyntaxKind.defDecl || k == SyntaxKind.theoremDecl || k == SyntaxKind.abbrevDecl then
        let bodyOrAlts := args.getD 7 .missing
        let altChildren := Syntax.getArgs bodyOrAlts
        if let some c0 := altChildren[0]? then
          if Syntax.isOfKind c0 SyntaxKind.matchAlt then
            let expInd? := match varInds.head? with
              | some (_, indNm) => some indNm
              | none => none
            checkParsedMatchAltsDefense4 scope modIdx elabEnv altChildren none expInd?
        checkStxDefense4Aux scope modIdx elabEnv varInds fuel args
      else if k == SyntaxKind.funTerm then
        let mut nextVarInds := varInds
        for b in Syntax.getArgs (args.getD 1 .missing) do
          let g := decodeBinderNode b
          if let some ts := g.typeStx? then
            if let some indNm := resolveHeadInductiveFromTypeStx scope modIdx elabEnv ts then
              for nm in g.names do
                nextVarInds := (nm, indNm) :: nextVarInds
        checkStxDefense4Aux scope modIdx elabEnv nextVarInds fuel args
      else if k == SyntaxKind.letTerm || k == SyntaxKind.letBorrowTerm || k == SyntaxKind.letRecTerm then
        let isLong := k != SyntaxKind.letTerm
        let idStx := if isLong then args.getD 3 .missing else args.getD 2 .missing
        let optTy := if isLong then args.getD 5 .missing else args.getD 4 .missing
        let letId := Syntax.getId idStx
        let nextVarInds :=
          if !Name.isAnonymous letId then
            let tyStx := Syntax.getArg optTy 2
            match resolveHeadInductiveFromTypeStx scope modIdx elabEnv tyStx with
            | some indNm => (letId, indNm) :: varInds
            | none => varInds
          else varInds
        checkStxDefense4Aux scope modIdx elabEnv nextVarInds fuel args
      else
        checkStxDefense4Aux scope modIdx elabEnv varInds fuel args
    | .scons h t =>
      checkStxDefense4Aux scope modIdx elabEnv varInds fuel h
      checkStxDefense4Aux scope modIdx elabEnv varInds fuel t
    | _ => pure ()

/-- Non-bypassable Defense 4 (`P0-2.5`): automatically extracts and verifies EVERY `match`
    expression and pattern-matching declaration directly from parsed `modStx`! -/
def checkDefense4ModuleSyntax (elabEnv : IxElabEnv) (modStx : Stx) : Except String Unit := do
  match buildModuleIndex modStx with
  | .error e => throw s!"Pollack Defense 4: failed indexing module syntax: {e}"
  | .ok modIdx =>
    for decl in modIdx.decls do
      let varInds := collectDeclVarInds decl.scope modIdx elabEnv decl
      checkStxDefense4Aux decl.scope modIdx elabEnv varInds (Stx.totalNodes decl.stx + 16) decl.stx
  pure ()

/-- Banned inert/unsound axiom names (Pollack Defense 5). -/
def isBannedAxiomName (nm : Ix.Name) : Bool :=
  nm == Name.simple "sorryAx" ||
  nm == Name.mkStr2 "Lean" "trustCompiler" ||
  nm == Name.mkStr2 "Lean" "ofReduceBool" ||
  nm == Name.mkStr2 "Lean" "ofReduceNat" ||
  nm == Name.mkStr2 "_Ix" "decideCert"

def exprMentionsBannedAxiom : Ix.Expr → Bool
  | .const nm _ _ => isBannedAxiomName nm
  | .app f a _ => exprMentionsBannedAxiom f || exprMentionsBannedAxiom a
  | .lam _ t b _ _ => exprMentionsBannedAxiom t || exprMentionsBannedAxiom b
  | .forallE _ t b _ _ => exprMentionsBannedAxiom t || exprMentionsBannedAxiom b
  | .letE _ t v b _ _ =>
    exprMentionsBannedAxiom t || exprMentionsBannedAxiom v || exprMentionsBannedAxiom b
  | .proj _ _ s _ => exprMentionsBannedAxiom s
  | .mdata _ x _ => exprMentionsBannedAxiom x
  | _ => false

/-- Defense 5: reject any `sorryAx`, `Lean.trustCompiler`, `Lean.ofReduceBool`,
    `Lean.ofReduceNat`, `_Ix.decideCert`, `unsafe`, or `partial` declaration. -/
def checkDefense5NoSorryUnsafePartial (env : IxElabEnv) : Except String Unit := do
  for nm in env.constOrder do
    match env.find? nm with
    | none => pure ()
    | some ci =>
      if isBannedAxiomName nm then
        throw s!"Pollack Defense 5: banned axiom '{nm}' present in elaborated environment"
      match ci with
      | .axiomInfo a =>
        if a.isUnsafe then
          throw s!"Pollack Defense 5: unsafe axiom '{nm}' forbidden"
        if exprMentionsBannedAxiom a.cnst.type then
          throw s!"Pollack Defense 5: axiom '{nm}' references banned axiom"
      | .defnInfo d =>
        match d.safety with
        | .safe => pure ()
        | .unsafe => throw s!"Pollack Defense 5: unsafe def '{nm}' forbidden"
        | .partial => throw s!"Pollack Defense 5: partial def '{nm}' forbidden"
        if exprMentionsBannedAxiom d.cnst.type || exprMentionsBannedAxiom d.value then
          throw s!"Pollack Defense 5: def '{nm}' references sorryAx/inert/oracle axiom"
      | .thmInfo t =>
        if exprMentionsBannedAxiom t.cnst.type || exprMentionsBannedAxiom t.value then
          throw s!"Pollack Defense 5: theorem '{nm}' references sorryAx/inert/oracle axiom"
      | .opaqueInfo o =>
        if o.isUnsafe then
          throw s!"Pollack Defense 5: unsafe opaque '{nm}' forbidden"
        if exprMentionsBannedAxiom o.cnst.type || exprMentionsBannedAxiom o.value then
          throw s!"Pollack Defense 5: opaque '{nm}' references sorryAx/inert/oracle axiom"
      | .inductInfo ind =>
        if ind.isUnsafe then
          throw s!"Pollack Defense 5: unsafe inductive '{nm}' forbidden"
        if exprMentionsBannedAxiom ind.cnst.type then
          throw s!"Pollack Defense 5: inductive '{nm}' references banned axiom"
      | .ctorInfo c =>
        if c.isUnsafe then
          throw s!"Pollack Defense 5: unsafe constructor '{nm}' forbidden"
        if exprMentionsBannedAxiom c.cnst.type then
          throw s!"Pollack Defense 5: constructor '{nm}' references banned axiom"
      | .recInfo r =>
        if r.isUnsafe then
          throw s!"Pollack Defense 5: unsafe recursor '{nm}' forbidden"
        if exprMentionsBannedAxiom r.cnst.type then
          throw s!"Pollack Defense 5: recursor '{nm}' references banned axiom"
      | .quotInfo q =>
        if exprMentionsBannedAxiom q.cnst.type then
          throw s!"Pollack Defense 5: quotient '{nm}' references banned axiom"
  pure ()

/-- Defense 5 check on a single `ConstantInfo` (used during deterministic import reconstruction). -/
def checkConstInfoDefense5Safe (ci : Ix.ConstantInfo) : Except String Unit := do
  let nm := (Expr.ConstantInfo.getCnstPure ci).name
  if isBannedAxiomName nm then
    throw s!"Pollack Defense 5: banned axiom '{nm}' present in imported constant"
  match ci with
  | .axiomInfo a =>
    if a.isUnsafe then throw s!"Pollack Defense 5: unsafe imported axiom '{nm}' forbidden"
    if exprMentionsBannedAxiom a.cnst.type then
      throw s!"Pollack Defense 5: imported axiom '{nm}' references banned axiom"
  | .defnInfo d =>
    match d.safety with
    | .safe => pure ()
    | .unsafe => throw s!"Pollack Defense 5: unsafe imported def '{nm}' forbidden"
    | .partial => throw s!"Pollack Defense 5: partial imported def '{nm}' forbidden"
    if exprMentionsBannedAxiom d.cnst.type || exprMentionsBannedAxiom d.value then
      throw s!"Pollack Defense 5: imported def '{nm}' references banned axiom"
  | .thmInfo t =>
    if exprMentionsBannedAxiom t.cnst.type || exprMentionsBannedAxiom t.value then
      throw s!"Pollack Defense 5: imported theorem '{nm}' references banned axiom"
  | .opaqueInfo o =>
    if o.isUnsafe then throw s!"Pollack Defense 5: unsafe imported opaque '{nm}' forbidden"
    if exprMentionsBannedAxiom o.cnst.type || exprMentionsBannedAxiom o.value then
      throw s!"Pollack Defense 5: imported opaque '{nm}' references banned axiom"
  | .inductInfo ind =>
    if ind.isUnsafe then throw s!"Pollack Defense 5: unsafe imported inductive '{nm}' forbidden"
    if exprMentionsBannedAxiom ind.cnst.type then
      throw s!"Pollack Defense 5: imported inductive '{nm}' references banned axiom"
  | .ctorInfo c =>
    if c.isUnsafe then throw s!"Pollack Defense 5: unsafe imported constructor '{nm}' forbidden"
    if exprMentionsBannedAxiom c.cnst.type then
      throw s!"Pollack Defense 5: imported constructor '{nm}' references banned axiom"
  | .recInfo r =>
    if r.isUnsafe then throw s!"Pollack Defense 5: unsafe imported recursor '{nm}' forbidden"
    if exprMentionsBannedAxiom r.cnst.type then
      throw s!"Pollack Defense 5: imported recursor '{nm}' references banned axiom"
  | .quotInfo q =>
    if exprMentionsBannedAxiom q.cnst.type then
      throw s!"Pollack Defense 5: imported quotient '{nm}' references banned axiom"
  pure ()

/-- Deterministically reconstruct `(baseEnv, knownNames, importedTcNames)` SOLELY from
    Merkle-verified `symInclusions` against `manifest.dirRoot` (`P0-2.3`).
    NEVER trusts any caller-supplied `baseEnv` or `knownNames`, and ONLY inserts `nm` into
    `knownNames` when `inc.constInfo? = some ci` is actually verified and installed into
    `baseEnv` (preventing Defense 1 auto-implicit bypass via missing `constInfo?`!). -/
def reconstructBaseEnvFromInclusions (manifest : ImportManifestV1)
    (incs : Array VerifiedSymInclusion) : Except String (IxElabEnv × NameSet × NameSet) := do
  let mut baseEnv : IxElabEnv := IxElabEnv.empty
  let mut knownNames : NameSet := NameSet.empty
  let mut importedTcNames : NameSet := NameSet.empty
  let mut seenLeafIdxs : Array Nat := #[]
  let mut seenSymNames : NameSet := NameSet.empty
  for inc in incs do
    unless Sym.validateUtf8SourceSafe (Sym.ofString inc.entry.fullName) do
      throw s!"Pollack Defense 2: banned UTF-8/bidi/invisible character in imported symbol name '{inc.entry.fullName}'"
    unless verifySymInclusion manifest.dirRoot manifest.entryCount inc.entry inc.path do
      throw s!"VerifyElabV1 (P0-2.3): invalid MerkleV1 inclusion proof for imported symbol '{inc.entry.fullName}'"
    unless inc.entry.attrs.isSafeForPollack do
      throw s!"Pollack Defense 5: imported symbol '{inc.entry.fullName}' is unsafe, partial, or inert"
    let leafIdx := leafIndexOfPath inc.path
    if seenLeafIdxs.contains leafIdx then
      throw s!"VerifyElabV1 (P0-2.3): duplicate symInclusion leaf index {leafIdx} ('{inc.entry.fullName}')"
    seenLeafIdxs := seenLeafIdxs.push leafIdx
    let nm := nameOfDottedString inc.entry.fullName
    if seenSymNames.contains nm then
      throw s!"VerifyElabV1 (P0-2.3): duplicate imported symbol '{inc.entry.fullName}'"
    seenSymNames := seenSymNames.insert nm
    if inc.entry.attrs.isInstance || inc.entry.attrs.isCoe then
      importedTcNames := importedTcNames.insert nm
    if let some ci := inc.constInfo? then
      let cnst := Expr.ConstantInfo.getCnstPure ci
      unless Name.toStringTotal cnst.name == inc.entry.fullName do
        throw s!"VerifyElabV1 (P0-2.3): ConstantInfo name '{cnst.name}' does not match Merkle entry '{inc.entry.fullName}'"
      unless symKindOfConstInfo ci == inc.entry.kind do
        throw s!"VerifyElabV1 (P0-2.3): ConstantInfo kind mismatch for '{inc.entry.fullName}'"
      unless cnst.levelParams.size == inc.entry.lvlParamCount do
        throw s!"VerifyElabV1 (P0-2.3): ConstantInfo levelParamCount mismatch for '{inc.entry.fullName}'"
      let tyDig ← constTypeDigestV1Checked cnst.type
      unless tyDig == inc.entry.typeDigest do
        throw s!"VerifyElabV1 (P0-2.3): ConstantInfo typeDigest mismatch for '{inc.entry.fullName}' (forged type rejected!)"
      let payDig ← constPayloadDigestV1Checked ci
      unless payDig == inc.entry.addr do
        throw s!"VerifyElabV1 (P0-2.3): ConstantInfo payload digest mismatch for '{inc.entry.fullName}' (forged body/definition rejected!)"
      checkConstInfoDefense5Safe ci
      knownNames := knownNames.insert nm
      baseEnv := baseEnv.addConst ci
      if inc.entry.attrs.isInstance then
        let clsStr := extractReturnClassName cnst.type
        if !clsStr.isEmpty then
          baseEnv := baseEnv.addInstance {
            instName := cnst.name
            className := nameOfDottedString clsStr
            prio := inc.entry.attrs.tcPriority
          }
  pure (baseEnv, knownNames, importedTcNames)

/-- Defense 5 check on `ImportSymEntry` manifest directory leaves. -/
def checkManifestEntriesSafe (entries : Array ImportSymEntry) : Except String Unit := do
  for e in entries do
    unless e.attrs.isSafeForPollack do
      throw s!"Pollack Defense 5: imported symbol '{e.fullName}' is unsafe, partial, or inert"
  pure ()

/-- Run all 5 Pollack defenses in fail-closed sequence. -/
def validateAll5PollackDefenses
    (srcBytes : ByteArray)
    (modStx : Stx)
    (elabEnv : IxElabEnv)
    (manifest : ImportManifestV1)
    (expectedImportsAddr : AddressV1)
    (parserSpec : AuthParserSpecV1)
    (tcWitnesses : Array TcSelectionWitness)
    (surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm) := #[])
    (knownNames : NameSet := NameSet.empty) : Except String Unit := do
  validateManifestV1 manifest expectedImportsAddr
  checkDefense1NoAutoImplicit (Sym.toString (Sym.ofUInt8List srcBytes.data.toList)) manifest modStx knownNames
  let _ ← checkDefense2Utf8AndParserEnv srcBytes parserSpec manifest
  checkDefense3WitnessedTcCoe manifest tcWitnesses
  checkDefense4ModuleSyntax elabEnv modStx
  for (indName, arms) in surfaceMatches do
    checkDefense4SurfaceMatch elabEnv indName arms
  checkDefense5NoSorryUnsafePartial elabEnv
  pure ()

end Ix.Frontend.ImportManifest
