/-
  Ix.Frontend.Circuit.IxonLite: Self-Contained First-Order `E12-lite` Compiler
  (`Ix.ConstantInfo → Ixon.Constant` v5 Wire Serializer + Canonical `AssumptionTree` Root).

  Compiles closed, non-mutual elaborated `IxElabEnv` modules produced by
  `Ix.Frontend.Elab.elabModuleSyntaxCorePure` directly into canonical `Ixon` v5
  `Constant` wire byte streams (`IxCK/Ixon/Codec.lean`), matching
  `Ix.CompileM.compileCertified (binderData := false)` / `Ixon.serConstant`
  byte-for-byte, and computes the canonical `Ix.AssumptionTree` Merkle root
  (`Ix.Merkle.merkleRootCanonical` / `IxVM.ClaimHarness.envCanonicalTree`),
  composable directly with `IxVM` `Check` and `CheckEnv` claims.

  100% pure, total, first-order, zero `Std.HashMap`, zero `partial`/`unsafe`,
  zero `IO`, parameterized over `hashWords : Wire.ByteList → DigestWords`.
-/
module

public import Ix.Frontend.Circuit.Wire
public import Ix.Frontend.Elab.CorePure
public import Ix.SemanticContract

@[expose] public section

set_option autoImplicit false

namespace Ix.Frontend.Circuit.IxonLite

open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.Elab
open Ix.Frontend.Circuit.Wire

/-! ## Section 1: Exact `Ixon` v5 `TagN` & Byte-Order Primitives -/

/-- Write the low `len` bytes of `x` in little-endian order. -/
def encodeTrimmedLEAcc (x : Nat) : Nat → Wire.ByteList → Wire.ByteList
  | 0, tail => tail
  | len + 1, tail => .cons (x % 256) (encodeTrimmedLEAcc (x / 256) len tail)

/-- End of `TagN` rung 1 for an `f`-bit flag (`f ∈ {0, 2, 4}`). -/
@[inline] def tagNEnd1 (f : Nat) : Nat :=
  if Nat.beq f 0 then 128
  else if Nat.beq f 2 then 32
  else 8

/-- End of `TagN` rung 2 (1 trailing byte). -/
@[inline] def tagNEnd2 (f : Nat) : Nat :=
  if Nat.beq f 0 then 16512
  else if Nat.beq f 2 then 4128
  else 1032

/-- End of `TagN` rung 3 (2 trailing bytes). -/
@[inline] def tagNEnd3 (f : Nat) : Nat := tagNEnd2 f + 65536

/-- End of `TagN` rung 4 (3 trailing bytes). -/
@[inline] def tagNEnd4 (f : Nat) : Nat := tagNEnd3 f + 16777216

/-- End of `TagN` rung 5 (4 trailing bytes). -/
@[inline] def tagNEnd5 (f : Nat) : Nat := tagNEnd4 f + 4294967296

/-- Canonical `Ixon` v5 `TagN(f, flag, value)` encoder matching `Ixon.putTagN`. -/
def encodeTagNAcc (f flag v : Nat) (tail : Wire.ByteList) : Wire.ByteList :=
  let shift := if Nat.beq f 0 then 256 else if Nat.beq f 2 then 64 else 16
  let lead  := if Nat.beq f 0 then 128 else if Nat.beq f 2 then 32 else 8
  let mbit  := if Nat.beq f 0 then 64  else if Nat.beq f 2 then 16 else 4
  let r1 := tagNEnd1 f
  let r2 := tagNEnd2 f
  let r3 := tagNEnd3 f
  let r4 := tagNEnd4 f
  let r5 := tagNEnd5 f
  let hdr (payload : Nat) : Nat := (flag * shift + payload) % 256
  if v < r1 then
    .cons (hdr v) tail
  else if v < r2 then
    let d := v - r1
    .cons (hdr (lead + d / 256)) (.cons (d % 256) tail)
  else if v < r3 then
    .cons (hdr (lead + mbit)) (encodeTrimmedLEAcc (v - r2) 2 tail)
  else if v < r4 then
    .cons (hdr (lead + mbit + 1)) (encodeTrimmedLEAcc (v - r3) 3 tail)
  else if v < r5 then
    .cons (hdr (lead + mbit + 2)) (encodeTrimmedLEAcc (v - r4) 4 tail)
  else
    .cons (hdr (lead + mbit + 3)) (encodeTrimmedLEAcc (v - r5) 8 tail)

@[inline] def encodeTagN0Acc (v : Nat) (tail : Wire.ByteList) : Wire.ByteList :=
  encodeTagNAcc 0 0 v tail

@[inline] def encodeTagN2Acc (flag v : Nat) (tail : Wire.ByteList) : Wire.ByteList :=
  encodeTagNAcc 2 flag v tail

@[inline] def encodeTagN4Acc (flag v : Nat) (tail : Wire.ByteList) : Wire.ByteList :=
  encodeTagNAcc 4 flag v tail

/-- Compare two 32-bit little-endian words by their 4 bytes in wire order (byte 0..3). -/
def u32WireCmp (a b : Nat) : Ordering :=
  let a0 := a % 256; let b0 := b % 256
  if a0 < b0 then .lt else if b0 < a0 then .gt else
  let a1 := (a / 256) % 256; let b1 := (b / 256) % 256
  if a1 < b1 then .lt else if b1 < a1 then .gt else
  let a2 := (a / 65536) % 256; let b2 := (b / 65536) % 256
  if a2 < b2 then .lt else if b2 < a2 then .gt else
  let a3 := (a / 16777216) % 256; let b3 := (b / 16777216) % 256
  if a3 < b3 then .lt else if b3 < a3 then .gt else .eq

/-- Lexicographic 32-byte wire comparison on `DigestWords`, matching `Address.cmpBytes`. -/
def digestWordsWireCmp (a b : DigestWords) : Ordering :=
  match u32WireCmp a.w0 b.w0 with
  | .eq => match u32WireCmp a.w1 b.w1 with
    | .eq => match u32WireCmp a.w2 b.w2 with
      | .eq => match u32WireCmp a.w3 b.w3 with
        | .eq => match u32WireCmp a.w4 b.w4 with
          | .eq => match u32WireCmp a.w5 b.w5 with
            | .eq => match u32WireCmp a.w6 b.w6 with
              | .eq => u32WireCmp a.w7 b.w7
              | o => o
            | o => o
          | o => o
        | o => o
      | o => o
    | o => o
  | o => o

def digestWordsWireLt (a b : DigestWords) : Bool :=
  match digestWordsWireCmp a b with
  | .lt => true
  | _   => false

/-- Lexicographic byte comparison on `Wire.ByteList`, matching `Ix.CompileM.byteArrayCmp`. -/
def byteListWireCmp : Wire.ByteList → Wire.ByteList → Ordering
  | .nil, .nil => .eq
  | .nil, .cons _ _ => .lt
  | .cons _ _, .nil => .gt
  | .cons a as, .cons b bs =>
    if a < b then .lt
    else if b < a then .gt
    else byteListWireCmp as bs

def byteListWireLt (a b : Wire.ByteList) : Bool :=
  match byteListWireCmp a b with
  | .lt => true
  | _   => false

/-- Encode a `Nat` as minimal little-endian bytes (`Nat.toBytesLE` matching `Ix.CompileM`:
    `0 ↦ [0x00]`, positive `n` ↦ minimal non-empty LE byte list). -/
def natToBytesLEFuel : Nat → Nat → Wire.ByteList
  | 0, _ => .nil
  | fuel + 1, n =>
    if n < 256 then .cons n .nil
    else .cons (n % 256) (natToBytesLEFuel fuel (n / 256))

def natToBytesLE (n : Nat) : Wire.ByteList :=
  natToBytesLEFuel (n + 1) n

def symToWire : Sym → Wire.ByteList
  | .nil => .nil
  | .cons b rest => .cons b (symToWire rest)

/-- Convert 8 little-endian `u32` `DigestWords` back to a 32-byte `Address`. -/
def addressOfDigestWords (d : DigestWords) : Address :=
  ⟨byteListToByteArray (encodeDigestWordsAcc d .nil)⟩

/-! ## Section 2: First-Order `LiteUniv` & Canonical Serialization -/

/-- First-order `Ixon.Univ` IR (using `Nat` instead of `UInt64`). -/
inductive LiteUniv where
  | zero
  | succ (u : LiteUniv)
  | max  (a b : LiteUniv)
  | imax (a b : LiteUniv)
  | var  (idx : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

def LiteUniv.succCount : LiteUniv → Nat
  | .succ u => 1 + u.succCount
  | _       => 0

def LiteUniv.succBase : LiteUniv → LiteUniv
  | .succ u => u.succBase
  | u       => u

def LiteUniv.addSuccs : Nat → LiteUniv → LiteUniv
  | 0, u     => u
  | k + 1, u => .succ (addSuccs k u)

/-- Exact `Ixon` v5 `putUniv` wire encoder (matching `IxCK/Ixon/Codec.lean:441-454`). -/
def encodeLiteUnivFuel : Nat → LiteUniv → Wire.ByteList → Wire.ByteList
  | 0, _, tail => tail
  | _ + 1, .zero, tail => encodeTagN2Acc 0 0 tail
  | fuel + 1, .succ inner, tail =>
    let u := LiteUniv.succ inner
    encodeTagN2Acc 0 u.succCount (encodeLiteUnivFuel fuel u.succBase tail)
  | fuel + 1, .max a b, tail =>
    encodeTagN2Acc 1 0 (encodeLiteUnivFuel fuel a (encodeLiteUnivFuel fuel b tail))
  | fuel + 1, .imax a b, tail =>
    encodeTagN2Acc 2 0 (encodeLiteUnivFuel fuel a (encodeLiteUnivFuel fuel b tail))
  | _ + 1, .var idx, tail => encodeTagN2Acc 3 idx tail

def liteUnivDepth : LiteUniv → Nat
  | .zero     => 1
  | .var _    => 1
  | .succ u   => 1 + liteUnivDepth u
  | .max a b  => 1 + Nat.max (liteUnivDepth a) (liteUnivDepth b)
  | .imax a b => 1 + Nat.max (liteUnivDepth a) (liteUnivDepth b)

def encodeLiteUnivAcc (u : LiteUniv) (tail : Wire.ByteList) : Wire.ByteList :=
  encodeLiteUnivFuel (liteUnivDepth u + 1) u tail

/-- First-order structural canonicalizer for `LiteUniv` matching `Ixon.canonUniv` on all
    standard Lean universe expressions (`zero`, `succ^k`, `var`, `max`, `imax`). -/
def canonLiteUnivMax : LiteUniv → LiteUniv → LiteUniv
  | .zero, b => b
  | a, .zero => a
  | .succ a, .succ b => .succ (canonLiteUnivMax a b)
  | a, b =>
    if a == b then a
    else
      let ka := encodeLiteUnivAcc a .nil
      let kb := encodeLiteUnivAcc b .nil
      if byteListWireLt kb ka then .max b a else .max a b

def canonLiteUniv : LiteUniv → LiteUniv
  | .zero     => .zero
  | .var i    => .var i
  | .succ u   => .succ (canonLiteUniv u)
  | .max a b  => canonLiteUnivMax (canonLiteUniv a) (canonLiteUniv b)
  | .imax a b =>
    let b' := canonLiteUniv b
    match b' with
    | .zero   => .zero
    | .succ _ => canonLiteUnivMax (canonLiteUniv a) b'
    | _       =>
      let a' := canonLiteUniv a
      if a' == b' then b'
      else match a' with
      | .zero => b'
      | _     => .imax a' b'

/-- Convert an `Ix.Level` to a canonical `LiteUniv` relative to `lvlParams`. -/
def indexOfName (target : Ix.Name) (idx : Nat) : List Ix.Name → Option Nat
  | [] => none
  | nm :: rest => if nm == target then some idx else indexOfName target (idx + 1) rest

def levelToLiteUniv (lvlParams : List Ix.Name) : Ix.Level → Option LiteUniv
  | .zero _     => some .zero
  | .succ u _   => (levelToLiteUniv lvlParams u).map .succ
  | .max a b _  => do
    let la ← levelToLiteUniv lvlParams a
    let lb ← levelToLiteUniv lvlParams b
    pure (canonLiteUniv (.max la lb))
  | .imax a b _ => do
    let la ← levelToLiteUniv lvlParams a
    let lb ← levelToLiteUniv lvlParams b
    pure (canonLiteUniv (.imax la lb))
  | .param nm _ => (indexOfName nm 0 lvlParams).map .var
  | .mvar _ _   => none

/-! ## Section 3: First-Order `LiteExpr` & Exact `Ixon` v5 Spine Serialization -/

/-- First-order `Ixon.Expr` IR (zero `UInt64`, zero `Array`, zero sharing). -/
inductive LiteExpr where
  | sort  (uIdx : Nat)
  | var   (idx : Nat)
  | ref   (rIdx : Nat) (uIdxs : List Nat)
  | recur (recIdx : Nat) (uIdxs : List Nat)
  | prj   (tRefIdx fieldIdx : Nat) (val : LiteExpr)
  | str   (rIdx : Nat)
  | nat   (rIdx : Nat)
  | app   (fn arg : LiteExpr)
  | lam   (ty body : LiteExpr)
  | all   (ty body : LiteExpr)
  | letE  (nonDep : Bool) (modeCode : Nat) (ty val body : LiteExpr)
  deriving BEq, Repr, Inhabited

def collectLiteAppArgs : LiteExpr → List LiteExpr → LiteExpr × List LiteExpr
  | .app f a, acc => collectLiteAppArgs f (a :: acc)
  | head, acc     => (head, acc)

def collectLiteLamBinders : LiteExpr → List LiteExpr → List LiteExpr × LiteExpr
  | .lam ty body, revTys => collectLiteLamBinders body (ty :: revTys)
  | body, revTys         => (revTys.reverse, body)

def collectLiteAllBinders : LiteExpr → List LiteExpr → List LiteExpr × LiteExpr
  | .all ty body, revTys => collectLiteAllBinders body (ty :: revTys)
  | body, revTys         => (revTys.reverse, body)

def encodeTagN0ListAcc : List Nat → Wire.ByteList → Wire.ByteList
  | [], tail      => tail
  | x :: xs, tail => encodeTagN0Acc x (encodeTagN0ListAcc xs tail)

def liteExprNodes : LiteExpr → Nat
  | .sort _ | .var _ | .ref _ _ | .recur _ _ | .str _ | .nat _ => 1
  | .prj _ _ v => 1 + liteExprNodes v
  | .app f a | .lam f a | .all f a => 1 + liteExprNodes f + liteExprNodes a
  | .letE _ _ t v b => 1 + liteExprNodes t + liteExprNodes v + liteExprNodes b

def encodeLiteExprListStep (step : LiteExpr → Wire.ByteList → Wire.ByteList) :
    List LiteExpr → Wire.ByteList → Wire.ByteList
  | [], tail      => tail
  | e :: es, tail => step e (encodeLiteExprListStep step es tail)

/-- Exact `Ixon` v5 `putExpr` wire encoder (matching `IxCK/Ixon/Codec.lean:680-719`). -/
def encodeLiteExprFuel : Nat → LiteExpr → Wire.ByteList → Wire.ByteList
  | 0, _, tail => tail
  | _ + 1, .sort idx, tail => encodeTagN4Acc 0x0 idx tail
  | _ + 1, .var idx, tail  => encodeTagN4Acc 0x1 idx tail
  | _ + 1, .ref rIdx uIdxs, tail =>
    encodeTagN4Acc 0x2 uIdxs.length (encodeTagN0Acc rIdx (encodeTagN0ListAcc uIdxs tail))
  | _ + 1, .recur recIdx uIdxs, tail =>
    encodeTagN4Acc 0x3 uIdxs.length (encodeTagN0Acc recIdx (encodeTagN0ListAcc uIdxs tail))
  | fuel + 1, .prj tRefIdx fieldIdx val, tail =>
    encodeTagN4Acc 0x4 fieldIdx (encodeTagN0Acc tRefIdx (encodeLiteExprFuel fuel val tail))
  | _ + 1, .str rIdx, tail => encodeTagN4Acc 0x5 rIdx tail
  | _ + 1, .nat rIdx, tail => encodeTagN4Acc 0x6 rIdx tail
  | fuel + 1, .app f a, tail =>
    let (head, args) := collectLiteAppArgs (.app f a) []
    let step := encodeLiteExprFuel fuel
    encodeTagN4Acc 0x7 args.length (step head (encodeLiteExprListStep step args tail))
  | fuel + 1, .lam ty body, tail =>
    let (tys, inner) := collectLiteLamBinders (.lam ty body) []
    let step := encodeLiteExprFuel fuel
    encodeTagN4Acc 0x8 tys.length (encodeLiteExprListStep step tys (step inner tail))
  | fuel + 1, .all ty body, tail =>
    let (tys, inner) := collectLiteAllBinders (.all ty body) []
    let step := encodeLiteExprFuel fuel
    encodeTagN4Acc 0x9 tys.length (encodeLiteExprListStep step tys (step inner tail))
  | fuel + 1, .letE nonDep modeCode ty val body, tail =>
    let hdr := (if nonDep then 1 else 0) + 2 * modeCode
    let step := encodeLiteExprFuel fuel
    encodeTagN4Acc 0xA hdr (step ty (step val (step body tail)))

def encodeLiteExprAcc (e : LiteExpr) (tail : Wire.ByteList) : Wire.ByteList :=
  encodeLiteExprFuel (liteExprNodes e + 1) e tail

/-! ## Section 4: First-Order Table Preseeding & `Ix.Expr → LiteExpr` Lowering -/

def lookupNameAddr (target : Ix.Name) : List (Ix.Name × DigestWords) → Option DigestWords
  | [] => none
  | (nm, a) :: rest => if nm == target then some a else lookupNameAddr target rest

def lookupMutIdx (target : Ix.Name) : List (Ix.Name × Nat) → Option Nat
  | [] => none
  | (nm, i) :: rest => if nm == target then some i else lookupMutIdx target rest

/-- Insert a `DigestWords` into a canonically wire-sorted, deduplicated list. -/
def insertSortedDigest (a : DigestWords) : List DigestWords → List DigestWords
  | [] => [a]
  | x :: xs =>
    match digestWordsWireCmp a x with
    | .lt => a :: x :: xs
    | .eq => x :: xs
    | .gt => x :: insertSortedDigest a xs

/-- Insert a `(wireBytes, LiteUniv)` pair into a wire-sorted, deduplicated table. -/
def insertSortedUniv (key : Wire.ByteList) (u : LiteUniv) :
    List (Wire.ByteList × LiteUniv) → List (Wire.ByteList × LiteUniv)
  | [] => [(key, u)]
  | (kx, ux) :: xs =>
    match byteListWireCmp key kx with
    | .lt => (key, u) :: (kx, ux) :: xs
    | .eq => (kx, ux) :: xs
    | .gt => (kx, ux) :: insertSortedUniv key u xs

def lookupDigestIdx (target : DigestWords) (idx : Nat) : List DigestWords → Option Nat
  | [] => none
  | x :: xs => if digestWordsEq target x then some idx else lookupDigestIdx target (idx + 1) xs

def lookupUnivIdx (target : LiteUniv) (idx : Nat) : List (Wire.ByteList × LiteUniv) → Option Nat
  | [] => none
  | (_, u) :: xs => if u == target then some idx else lookupUnivIdx target (idx + 1) xs

structure LiteTables where
  refs  : List DigestWords
  univs : List (Wire.ByteList × LiteUniv)
  blobs : List (DigestWords × Wire.ByteList)

def LiteTables.empty : LiteTables := { refs := [], univs := [], blobs := [] }

def insertBlobUnique (addr : DigestWords) (bs : Wire.ByteList) :
    List (DigestWords × Wire.ByteList) → List (DigestWords × Wire.ByteList)
  | [] => [(addr, bs)]
  | (a, b) :: rest =>
    if digestWordsEq addr a then (a, b) :: rest
    else (a, b) :: insertBlobUnique addr bs rest

def addLevelListToTables (lvlParams : List Ix.Name) :
    List Ix.Level → LiteTables → Except String LiteTables
  | [], tbl => .ok tbl
  | l :: ls, tbl =>
    match levelToLiteUniv lvlParams l with
    | none => .error "IxonLite: unresolved universe parameter or level mvar"
    | some lu =>
      let cu := canonLiteUniv lu
      let key := encodeLiteUnivAcc cu .nil
      addLevelListToTables lvlParams ls { tbl with univs := insertSortedUniv key cu tbl.univs }

/-- Pass 1: collect canonically sorted `refs` and `univs` tables across an `Ix.Expr`. -/
def collectExprTablesLite (hashWords : Wire.ByteList → DigestWords)
    (addrEnv : List (Ix.Name × DigestWords)) (mutCtx : List (Ix.Name × Nat))
    (lvlParams : List Ix.Name) : Ix.Expr → LiteTables → Except String LiteTables
  | .bvar _ _, tbl => .ok tbl
  | .sort lvl _, tbl => addLevelListToTables lvlParams [lvl] tbl
  | .const nm lvls _, tbl =>
    match addLevelListToTables lvlParams lvls.toList tbl with
    | .error e => .error e
    | .ok tbl1 =>
      match lookupMutIdx nm mutCtx with
      | some _ => .ok tbl1
      | none =>
        match lookupNameAddr nm addrEnv with
        | some a => .ok { tbl1 with refs := insertSortedDigest a tbl1.refs }
        | none   => .error "IxonLite: unresolved constant reference"
  | .app fn arg _, tbl =>
    match collectExprTablesLite hashWords addrEnv mutCtx lvlParams fn tbl with
    | .error e => .error e
    | .ok tbl1 => collectExprTablesLite hashWords addrEnv mutCtx lvlParams arg tbl1
  | .lam _ ty body _ _, tbl =>
    match collectExprTablesLite hashWords addrEnv mutCtx lvlParams ty tbl with
    | .error e => .error e
    | .ok tbl1 => collectExprTablesLite hashWords addrEnv mutCtx lvlParams body tbl1
  | .forallE _ ty body _ _, tbl =>
    match collectExprTablesLite hashWords addrEnv mutCtx lvlParams ty tbl with
    | .error e => .error e
    | .ok tbl1 => collectExprTablesLite hashWords addrEnv mutCtx lvlParams body tbl1
  | .letE _ ty val body _ _, tbl =>
    match collectExprTablesLite hashWords addrEnv mutCtx lvlParams ty tbl with
    | .error e => .error e
    | .ok tbl1 =>
      match collectExprTablesLite hashWords addrEnv mutCtx lvlParams val tbl1 with
      | .error e => .error e
      | .ok tbl2 => collectExprTablesLite hashWords addrEnv mutCtx lvlParams body tbl2
  | .lit (.natVal n) _, tbl =>
    let bs := natToBytesLE n
    let a := hashWords bs
    .ok { tbl with refs := insertSortedDigest a tbl.refs, blobs := insertBlobUnique a bs tbl.blobs }
  | .lit (.strVal s) _, tbl =>
    let bs := symToWire (Sym.ofString s)
    let a := hashWords bs
    .ok { tbl with refs := insertSortedDigest a tbl.refs, blobs := insertBlobUnique a bs tbl.blobs }
  | .proj typeName _ struct _, tbl =>
    match lookupNameAddr typeName addrEnv with
    | none => .error "IxonLite: unresolved projection type"
    | some a =>
      let tbl1 := { tbl with refs := insertSortedDigest a tbl.refs }
      collectExprTablesLite hashWords addrEnv mutCtx lvlParams struct tbl1
  | .mdata _ inner _, tbl =>
    collectExprTablesLite hashWords addrEnv mutCtx lvlParams inner tbl
  | .fvar _ _, _ => .error "IxonLite: free variable in constant"
  | .mvar _ _, _ => .error "IxonLite: metavariable in constant"

/-- Lower a list of `Ix.Level`s into `univs` table indices. -/
def lowerLevelsLite (lvlParams : List Ix.Name) (univs : List (Wire.ByteList × LiteUniv)) :
    List Ix.Level → Except String (List Nat)
  | [] => .ok []
  | l :: ls =>
    match levelToLiteUniv lvlParams l with
    | none => .error "IxonLite: unresolved universe level"
    | some lu =>
      let cu := canonLiteUniv lu
      match lookupUnivIdx cu 0 univs with
      | none => .error "IxonLite: missing universe table entry"
      | some i =>
        match lowerLevelsLite lvlParams univs ls with
        | .error e => .error e
        | .ok rest => .ok (i :: rest)

/-- Pass 2: lower `Ix.Expr` into `LiteExpr` against preseeded `(refs, univs)`. -/
def lowerExprLite (hashWords : Wire.ByteList → DigestWords)
    (addrEnv : List (Ix.Name × DigestWords)) (mutCtx : List (Ix.Name × Nat))
    (lvlParams : List Ix.Name) (tbl : LiteTables) : Ix.Expr → Except String LiteExpr
  | .bvar idx _ => .ok (.var idx)
  | .sort lvl _ =>
    match lowerLevelsLite lvlParams tbl.univs [lvl] with
    | .ok [uIdx] => .ok (.sort uIdx)
    | .error e   => .error e
    | _          => .error "IxonLite: unexpected sort level list"
  | .const nm lvls _ =>
    match lowerLevelsLite lvlParams tbl.univs lvls.toList with
    | .error e => .error e
    | .ok uIdxs =>
      match lookupMutIdx nm mutCtx with
      | some recIdx => .ok (.recur recIdx uIdxs)
      | none =>
        match lookupNameAddr nm addrEnv with
        | none => .error "IxonLite: unresolved constant reference"
        | some a =>
          match lookupDigestIdx a 0 tbl.refs with
          | none => .error "IxonLite: missing ref table entry"
          | some rIdx => .ok (.ref rIdx uIdxs)
  | .app fn arg _ =>
    match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl fn with
    | .error e => .error e
    | .ok lf =>
      match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl arg with
      | .error e => .error e
      | .ok la => .ok (.app lf la)
  | .lam _ ty body _ _ =>
    match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl ty with
    | .error e => .error e
    | .ok lt =>
      match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl body with
      | .error e => .error e
      | .ok lb => .ok (.lam lt lb)
  | .forallE _ ty body _ _ =>
    match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl ty with
    | .error e => .error e
    | .ok lt =>
      match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl body with
      | .error e => .error e
      | .ok lb => .ok (.all lt lb)
  | .letE _ ty val body nonDep _ =>
    match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl ty with
    | .error e => .error e
    | .ok lt =>
      match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl val with
      | .error e => .error e
      | .ok lv =>
        match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl body with
        | .error e => .error e
        | .ok lb => .ok (.letE nonDep 0 lt lv lb)
  | .lit (.natVal n) _ =>
    let a := hashWords (natToBytesLE n)
    match lookupDigestIdx a 0 tbl.refs with
    | none => .error "IxonLite: missing nat literal ref"
    | some rIdx => .ok (.nat rIdx)
  | .lit (.strVal s) _ =>
    let a := hashWords (symToWire (Sym.ofString s))
    match lookupDigestIdx a 0 tbl.refs with
    | none => .error "IxonLite: missing string literal ref"
    | some rIdx => .ok (.str rIdx)
  | .proj typeName fieldIdx struct _ =>
    match lookupNameAddr typeName addrEnv with
    | none => .error "IxonLite: unresolved projection type"
    | some a =>
      match lookupDigestIdx a 0 tbl.refs with
      | none => .error "IxonLite: missing projection type ref"
      | some rIdx =>
        match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl struct with
        | .error e => .error e
        | .ok ls => .ok (.prj rIdx fieldIdx ls)
  | .mdata kvData inner _ =>
    if Ix.SemanticContract.hasMetadata kvData then
      match Ix.SemanticContract.read kvData with
      | .error msg => .error msg
      | .ok contract =>
        match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl inner with
        | .error e => .error e
        | .ok lowered =>
          match contract, lowered with
          | .letE mode, .letE nonDep _ lt lv lb => .ok (.letE nonDep mode.toCode.toNat lt lv lb)
          | _, other => .ok other
    else
      lowerExprLite hashWords addrEnv mutCtx lvlParams tbl inner
  | .fvar _ _ => .error "IxonLite: free variable in constant"
  | .mvar _ _ => .error "IxonLite: metavariable in constant"

/-! ## Section 5: Canonical `Ixon.Constant` Wire Assembly -/

def encodeDigestListAcc : List DigestWords → Wire.ByteList → Wire.ByteList
  | [], tail      => tail
  | d :: ds, tail => encodeDigestWordsAcc d (encodeDigestListAcc ds tail)

def encodeUnivTableAcc : List (Wire.ByteList × LiteUniv) → Wire.ByteList → Wire.ByteList
  | [], tail           => tail
  | (_, u) :: us, tail => encodeLiteUnivAcc u (encodeUnivTableAcc us tail)

/-- Wrap an already-encoded `ConstantInfo` payload with canonical `sharing = []`, `refs`, `univs`,
    and `binders = []` (matching `Ixon.putConstant` with `binderData := false`, `sharing := #[]`). -/
def encodeConstantTrailer (tbl : LiteTables) : Wire.ByteList :=
  encodeTagN0Acc 0                                           -- sharing.size = 0
    (encodeTagN0Acc tbl.refs.length                          -- refs.size
      (encodeDigestListAcc tbl.refs                          -- refs[..]
        (encodeTagN0Acc tbl.univs.length                     -- univs.size
          (encodeUnivTableAcc tbl.univs                      -- univs[..]
            (encodeTagN0Acc 0 .nil)))))                      -- binders.size = 0

/-- Append `b` onto `a` (small helper for constant trailers). -/
def byteListAppend : Wire.ByteList → Wire.ByteList → Wire.ByteList
  | .nil, b      => b
  | .cons x a, b => .cons x (byteListAppend a b)

/-- Pack `DefKind` + `DefinitionSafety` + `asserts = 0` into the definition flags byte
    (matching `IxCK/Ixon/Codec.lean:916-929`). -/
def packDefFlagsLite (kindCode : Nat) (safety : Lean.DefinitionSafety) : Nat :=
  let s : Nat := match safety with | .unsafe => 0 | .safe => 1 | .partial => 2
  kindCode * 4 + s

def encodeDefInfoAcc (flags lvls : Nat) (typ val : LiteExpr) (tail : Wire.ByteList) :
    Wire.ByteList :=
  encodeTagN4Acc 0xD 0
    (.cons flags (encodeTagN0Acc lvls (encodeLiteExprAcc typ (encodeLiteExprAcc val tail))))

def encodeAxiomInfoAcc (isUnsafe : Bool) (lvls : Nat) (typ : LiteExpr) (tail : Wire.ByteList) :
    Wire.ByteList :=
  encodeTagN4Acc 0xD 2
    (.cons (if isUnsafe then 1 else 0) (encodeTagN0Acc lvls (encodeLiteExprAcc typ tail)))

def encodeQuotInfoAcc (kind : Lean.QuotKind) (lvls : Nat) (typ : LiteExpr) (tail : Wire.ByteList) :
    Wire.ByteList :=
  let k : Nat := match kind with | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3
  encodeTagN4Acc 0xD 3 (.cons k (encodeTagN0Acc lvls (encodeLiteExprAcc typ tail)))

structure LiteCtor where
  isUnsafe : Bool
  lvls     : Nat
  cidx     : Nat
  params   : Nat
  fields   : Nat
  typ      : LiteExpr

def encodeLiteCtorAcc (c : LiteCtor) (tail : Wire.ByteList) : Wire.ByteList :=
  let flags : Nat := if c.isUnsafe then 1 else 0
  .cons flags
    (encodeTagN0Acc c.lvls
      (encodeTagN0Acc c.cidx
        (encodeTagN0Acc c.params
          (encodeTagN0Acc c.fields
            (encodeLiteExprAcc c.typ tail)))))

def encodeLiteCtorListAcc : List LiteCtor → Wire.ByteList → Wire.ByteList
  | [], tail      => tail
  | c :: cs, tail => encodeLiteCtorAcc c (encodeLiteCtorListAcc cs tail)

/-- Encode a standalone non-mutual inductive block `.muts #[.indc ind]` matching `Ix.CompileM`. -/
def encodeMutInductiveInfoAcc (isUnsafe : Bool) (lvls params indices : Nat)
    (typ : LiteExpr) (ctors : List LiteCtor) (tail : Wire.ByteList) : Wire.ByteList :=
  encodeTagN4Acc 0xC 1                        -- FLAG_MUTS, 1 member
    (.cons 1                                  -- MutConst.indc tag = 1
      (.cons (if isUnsafe then 1 else 0)
        (encodeTagN0Acc lvls
          (encodeTagN0Acc params
            (encodeTagN0Acc indices
              (encodeLiteExprAcc typ
                (encodeTagN0Acc ctors.length
                  (encodeLiteCtorListAcc ctors tail))))))))

/-- Empty-table trailer for projection constants (`.iPrj` / `.cPrj` / `.rPrj` / `.dPrj`). -/
def emptyConstTrailer : Wire.ByteList :=
  .cons 0 (.cons 0 (.cons 0 (.cons 0 .nil)))

/-- Encode `.iPrj ⟨idx, block⟩` full `Ixon.Constant`. -/
def encodeIndProjConst (idx : Nat) (block : DigestWords) : Wire.ByteList :=
  encodeTagN4Acc 0xD 6 (encodeTagN0Acc idx (encodeDigestWordsAcc block emptyConstTrailer))

/-- Encode `.cPrj ⟨idx, cidx, block⟩` full `Ixon.Constant`. -/
def encodeCtorProjConst (idx cidx : Nat) (block : DigestWords) : Wire.ByteList :=
  encodeTagN4Acc 0xD 4
    (encodeTagN0Acc idx (encodeTagN0Acc cidx (encodeDigestWordsAcc block emptyConstTrailer)))

structure LiteRecRule where
  fields : Nat
  rhs    : LiteExpr

def encodeLiteRecRulesAcc : List LiteRecRule → Wire.ByteList → Wire.ByteList
  | [], tail      => tail
  | r :: rs, tail => encodeTagN0Acc r.fields (encodeLiteExprAcc r.rhs (encodeLiteRecRulesAcc rs tail))

def encodeRecursorInfoAcc (k isUnsafe : Bool) (lvls params indices motives minors : Nat)
    (typ : LiteExpr) (rules : List LiteRecRule) (tail : Wire.ByteList) : Wire.ByteList :=
  let flags : Nat := (if k then 1 else 0) + (if isUnsafe then 2 else 0)
  encodeTagN4Acc 0xD 1
    (.cons flags
      (encodeTagN0Acc lvls
        (encodeTagN0Acc params
          (encodeTagN0Acc indices
            (encodeTagN0Acc motives
              (encodeTagN0Acc minors
                (encodeLiteExprAcc typ
                  (encodeTagN0Acc rules.length (encodeLiteRecRulesAcc rules tail)))))))))

/-! ## Section 6: Closed Module Compiler (`IxElabEnv → IxonLiteEnv`) -/

/-- Output of `E12-lite` compilation: canonical `Ixon` v5 constant bytes, name bindings,
    and literal blobs — ready to decode via `Ixon.deConstantExact` or check in `IxVM`. -/
structure IxonLiteEnv where
  /-- Emitted `(addr, rawIxonConstantBytes)` pairs in compilation order. -/
  consts   : List (DigestWords × Wire.ByteList)
  /-- Safe/non-partial constant addresses eligible for `Ix.Claim.checkEnv` (`AssumptionTree`). -/
  claimable : List DigestWords
  /-- Named declaration bindings `(name, addr)` in elaboration order. -/
  named    : List (Ix.Name × DigestWords)
  /-- Literal blobs `(addr, rawBytes)` referenced by `.nat` / `.str` expressions. -/
  blobs    : List (DigestWords × Wire.ByteList)

def IxonLiteEnv.empty : IxonLiteEnv :=
  { consts := [], claimable := [], named := [], blobs := [] }

def mergeBlobs (src dst : List (DigestWords × Wire.ByteList)) :
    List (DigestWords × Wire.ByteList) :=
  match src with
  | [] => dst
  | (a, b) :: rest => mergeBlobs rest (insertBlobUnique a b dst)

def collectIndCtors (env : IxElabEnv) : List Ix.Name → Except String (List Ix.ConstructorVal)
  | [] => .ok []
  | nm :: rest =>
    match env.find? nm with
    | some (.ctorInfo cval) =>
      match collectIndCtors env rest with
      | .error e => .error e
      | .ok cs   => .ok (cval :: cs)
    | _ => .error "IxonLite: missing constructor for inductive"

def buildIndMutCtx (indName : Ix.Name) (ctors : List Ix.ConstructorVal) : List (Ix.Name × Nat) :=
  let rec go (idx : Nat) : List Ix.ConstructorVal → List (Ix.Name × Nat)
    | [] => []
    | c :: rest => (c.cnst.name, idx) :: go (idx + 1) rest
  (indName, 0) :: go 1 ctors

def collectCtorTablesLite (hashWords : Wire.ByteList → DigestWords)
    (addrEnv : List (Ix.Name × DigestWords)) (mutCtx : List (Ix.Name × Nat))
    (lvlParams : List Ix.Name) : List Ix.ConstructorVal → LiteTables → Except String LiteTables
  | [], tbl => .ok tbl
  | c :: rest, tbl =>
    match collectExprTablesLite hashWords addrEnv mutCtx lvlParams c.cnst.type tbl with
    | .error e => .error e
    | .ok tbl1 => collectCtorTablesLite hashWords addrEnv mutCtx lvlParams rest tbl1

def lowerCtorsLite (hashWords : Wire.ByteList → DigestWords)
    (addrEnv : List (Ix.Name × DigestWords)) (mutCtx : List (Ix.Name × Nat))
    (lvlParams : List Ix.Name) (tbl : LiteTables) :
    List Ix.ConstructorVal → Except String (List LiteCtor)
  | [] => .ok []
  | c :: rest =>
    match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl c.cnst.type with
    | .error e => .error e
    | .ok lt =>
      match lowerCtorsLite hashWords addrEnv mutCtx lvlParams tbl rest with
      | .error e => .error e
      | .ok ls =>
        .ok ({ isUnsafe := c.isUnsafe
               lvls := c.cnst.levelParams.size
               cidx := c.cidx
               params := c.numParams
               fields := c.numFields
               typ := lt } :: ls)

def addCtorProjsLite (hashWords : Wire.ByteList → DigestWords) (blockAddr : DigestWords)
    (isSafe : Bool) (cidx : Nat) :
    List Ix.ConstructorVal → IxonLiteEnv → IxonLiteEnv
  | [], acc => acc
  | c :: rest, acc =>
    let pBytes := encodeCtorProjConst 0 cidx blockAddr
    let pAddr := hashWords pBytes
    let acc1 : IxonLiteEnv := {
      consts := (pAddr, pBytes) :: acc.consts
      claimable := if isSafe then pAddr :: acc.claimable else acc.claimable
      named := (c.cnst.name, pAddr) :: acc.named
      blobs := acc.blobs
    }
    addCtorProjsLite hashWords blockAddr isSafe (cidx + 1) rest acc1

def collectRecRuleTablesLite (hashWords : Wire.ByteList → DigestWords)
    (addrEnv : List (Ix.Name × DigestWords)) (mutCtx : List (Ix.Name × Nat))
    (lvlParams : List Ix.Name) : List Ix.RecursorRule → LiteTables → Except String LiteTables
  | [], tbl => .ok tbl
  | r :: rest, tbl =>
    match collectExprTablesLite hashWords addrEnv mutCtx lvlParams r.rhs tbl with
    | .error e => .error e
    | .ok tbl1 => collectRecRuleTablesLite hashWords addrEnv mutCtx lvlParams rest tbl1

def lowerRecRulesLite (hashWords : Wire.ByteList → DigestWords)
    (addrEnv : List (Ix.Name × DigestWords)) (mutCtx : List (Ix.Name × Nat))
    (lvlParams : List Ix.Name) (tbl : LiteTables) :
    List Ix.RecursorRule → Except String (List LiteRecRule)
  | [] => .ok []
  | r :: rest =>
    match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl r.rhs with
    | .error e => .error e
    | .ok lr =>
      match lowerRecRulesLite hashWords addrEnv mutCtx lvlParams tbl rest with
      | .error e => .error e
      | .ok ls   => .ok ({ fields := r.nfields, rhs := lr } :: ls)

/-- Compile one `Ix.ConstantInfo` in topological order into canonical `Ixon` v5 constant bytes. -/
def compileOneConstLiteWith (hashWords : Wire.ByteList → DigestWords)
    (env : IxElabEnv) (acc : IxonLiteEnv) (ci : Ix.ConstantInfo) : Except String IxonLiteEnv :=
  let nm := ci.getCnst.name
  match lookupNameAddr nm acc.named with
  | some _ => .ok acc   -- already emitted (e.g. constructor projection of an inductive)
  | none =>
    match ci with
    | .axiomInfo a =>
      let lvls := a.cnst.levelParams.toList
      let mutCtx := [(nm, 0)]
      match collectExprTablesLite hashWords acc.named mutCtx lvls a.cnst.type LiteTables.empty with
      | .error e => .error e
      | .ok tbl =>
        match lowerExprLite hashWords acc.named mutCtx lvls tbl a.cnst.type with
        | .error e => .error e
        | .ok lt =>
          let bytes := encodeAxiomInfoAcc a.isUnsafe lvls.length lt (encodeConstantTrailer tbl)
          let addr := hashWords bytes
          .ok {
            consts := (addr, bytes) :: acc.consts
            claimable := if !a.isUnsafe then addr :: acc.claimable else acc.claimable
            named := (nm, addr) :: acc.named
            blobs := mergeBlobs tbl.blobs acc.blobs
          }
    | .defnInfo d =>
      let lvls := d.cnst.levelParams.toList
      let mutCtx := [(nm, 0)]
      match collectExprTablesLite hashWords acc.named mutCtx lvls d.cnst.type LiteTables.empty with
      | .error e => .error e
      | .ok tbl0 =>
        match collectExprTablesLite hashWords acc.named mutCtx lvls d.value tbl0 with
        | .error e => .error e
        | .ok tbl =>
          match lowerExprLite hashWords acc.named mutCtx lvls tbl d.cnst.type with
          | .error e => .error e
          | .ok lt =>
            match lowerExprLite hashWords acc.named mutCtx lvls tbl d.value with
            | .error e => .error e
            | .ok lv =>
              let flags := packDefFlagsLite 0 d.safety
              let bytes := encodeDefInfoAcc flags lvls.length lt lv (encodeConstantTrailer tbl)
              let addr := hashWords bytes
              let isSafe := match d.safety with | .safe => true | _ => false
              .ok {
                consts := (addr, bytes) :: acc.consts
                claimable := if isSafe then addr :: acc.claimable else acc.claimable
                named := (nm, addr) :: acc.named
                blobs := mergeBlobs tbl.blobs acc.blobs
              }
    | .thmInfo t =>
      let lvls := t.cnst.levelParams.toList
      let mutCtx := [(nm, 0)]
      match collectExprTablesLite hashWords acc.named mutCtx lvls t.cnst.type LiteTables.empty with
      | .error e => .error e
      | .ok tbl0 =>
        match collectExprTablesLite hashWords acc.named mutCtx lvls t.value tbl0 with
        | .error e => .error e
        | .ok tbl =>
          match lowerExprLite hashWords acc.named mutCtx lvls tbl t.cnst.type with
          | .error e => .error e
          | .ok lt =>
            match lowerExprLite hashWords acc.named mutCtx lvls tbl t.value with
            | .error e => .error e
            | .ok lv =>
              let flags := packDefFlagsLite 2 .safe
              let bytes := encodeDefInfoAcc flags lvls.length lt lv (encodeConstantTrailer tbl)
              let addr := hashWords bytes
              .ok {
                consts := (addr, bytes) :: acc.consts
                claimable := addr :: acc.claimable
                named := (nm, addr) :: acc.named
                blobs := mergeBlobs tbl.blobs acc.blobs
              }
    | .opaqueInfo o =>
      let lvls := o.cnst.levelParams.toList
      let mutCtx := [(nm, 0)]
      match collectExprTablesLite hashWords acc.named mutCtx lvls o.cnst.type LiteTables.empty with
      | .error e => .error e
      | .ok tbl0 =>
        match collectExprTablesLite hashWords acc.named mutCtx lvls o.value tbl0 with
        | .error e => .error e
        | .ok tbl =>
          match lowerExprLite hashWords acc.named mutCtx lvls tbl o.cnst.type with
          | .error e => .error e
          | .ok lt =>
            match lowerExprLite hashWords acc.named mutCtx lvls tbl o.value with
            | .error e => .error e
            | .ok lv =>
              let safety : Lean.DefinitionSafety := if o.isUnsafe then .unsafe else .safe
              let flags := packDefFlagsLite 1 safety
              let bytes := encodeDefInfoAcc flags lvls.length lt lv (encodeConstantTrailer tbl)
              let addr := hashWords bytes
              .ok {
                consts := (addr, bytes) :: acc.consts
                claimable := if !o.isUnsafe then addr :: acc.claimable else acc.claimable
                named := (nm, addr) :: acc.named
                blobs := mergeBlobs tbl.blobs acc.blobs
              }
    | .quotInfo q =>
      let lvls := q.cnst.levelParams.toList
      let mutCtx := [(nm, 0)]
      match collectExprTablesLite hashWords acc.named mutCtx lvls q.cnst.type LiteTables.empty with
      | .error e => .error e
      | .ok tbl =>
        match lowerExprLite hashWords acc.named mutCtx lvls tbl q.cnst.type with
        | .error e => .error e
        | .ok lt =>
          let bytes := encodeQuotInfoAcc q.kind lvls.length lt (encodeConstantTrailer tbl)
          let addr := hashWords bytes
          .ok {
            consts := (addr, bytes) :: acc.consts
            claimable := addr :: acc.claimable
            named := (nm, addr) :: acc.named
            blobs := mergeBlobs tbl.blobs acc.blobs
          }
    | .inductInfo ind =>
      if ind.all.size > 1 then
        .error "IxonLite: mutual inductive blocks are outside E12-lite"
      else
        match collectIndCtors env ind.ctors.toList with
        | .error e => .error e
        | .ok ctorVals =>
          let lvls := ind.cnst.levelParams.toList
          let mutCtx := buildIndMutCtx nm ctorVals
          match collectExprTablesLite hashWords acc.named mutCtx lvls ind.cnst.type LiteTables.empty with
          | .error e => .error e
          | .ok tbl0 =>
            match collectCtorTablesLite hashWords acc.named mutCtx lvls ctorVals tbl0 with
            | .error e => .error e
            | .ok tbl =>
              match lowerExprLite hashWords acc.named mutCtx lvls tbl ind.cnst.type with
              | .error e => .error e
              | .ok lIndTy =>
                match lowerCtorsLite hashWords acc.named mutCtx lvls tbl ctorVals with
                | .error e => .error e
                | .ok lCtors =>
                  let blockBytes :=
                    encodeMutInductiveInfoAcc ind.isUnsafe lvls.length ind.numParams ind.numIndices
                      lIndTy lCtors (encodeConstantTrailer tbl)
                  let blockAddr := hashWords blockBytes
                  let indProjBytes := encodeIndProjConst 0 blockAddr
                  let indProjAddr := hashWords indProjBytes
                  let isSafe := !ind.isUnsafe
                  let acc1 : IxonLiteEnv := {
                    consts := (indProjAddr, indProjBytes) :: (blockAddr, blockBytes) :: acc.consts
                    claimable :=
                      if isSafe then indProjAddr :: blockAddr :: acc.claimable else acc.claimable
                    named := (nm, indProjAddr) :: acc.named
                    blobs := mergeBlobs tbl.blobs acc.blobs
                  }
                  .ok (addCtorProjsLite hashWords blockAddr isSafe 0 ctorVals acc1)
    | .ctorInfo _ =>
      .error "IxonLite: orphaned constructor without parent inductive"
    | .recInfo r =>
      let lvls := r.cnst.levelParams.toList
      let mutCtx := [(nm, 0)]
      match collectExprTablesLite hashWords acc.named mutCtx lvls r.cnst.type LiteTables.empty with
      | .error e => .error e
      | .ok tbl0 =>
        match collectRecRuleTablesLite hashWords acc.named mutCtx lvls r.rules.toList tbl0 with
        | .error e => .error e
        | .ok tbl =>
          match lowerExprLite hashWords acc.named mutCtx lvls tbl r.cnst.type with
          | .error e => .error e
          | .ok lt =>
            match lowerRecRulesLite hashWords acc.named mutCtx lvls tbl r.rules.toList with
            | .error e => .error e
            | .ok lRules =>
              let bytes :=
                encodeRecursorInfoAcc r.k r.isUnsafe lvls.length r.numParams r.numIndices
                  r.numMotives r.numMinors lt lRules (encodeConstantTrailer tbl)
              let addr := hashWords bytes
              .ok {
                consts := (addr, bytes) :: acc.consts
                claimable := if !r.isUnsafe then addr :: acc.claimable else acc.claimable
                named := (nm, addr) :: acc.named
                blobs := mergeBlobs tbl.blobs acc.blobs
              }

def compileConstOrderLiteLoop (hashWords : Wire.ByteList → DigestWords)
    (env : IxElabEnv) : List Ix.Name → IxonLiteEnv → Except String IxonLiteEnv
  | [], acc => .ok acc
  | nm :: rest, acc =>
    match env.find? nm with
    | none => .error "IxonLite: missing constant in constOrder"
    | some ci =>
      match compileOneConstLiteWith hashWords env acc ci with
      | .error e => .error e
      | .ok acc1 => compileConstOrderLiteLoop hashWords env rest acc1

/-- Compile a closed, non-mutual `IxElabEnv` into canonical `Ixon` v5 constants (`E12-lite`).
    `env.constOrder` is prepended on `addConst`, so `env.constOrder.reverse` is topological order. -/
def compileClosedEnvLiteWith (hashWords : Wire.ByteList → DigestWords)
    (env : IxElabEnv) : Except String IxonLiteEnv :=
  match compileConstOrderLiteLoop hashWords env env.constOrder.reverse IxonLiteEnv.empty with
  | .error e => .error e
  | .ok res =>
    .ok { consts := res.consts.reverse
          claimable := res.claimable.reverse
          named := res.named.reverse
          blobs := res.blobs.reverse }

/-- Host-convenience `E12-lite` compiler using real pure BLAKE3 (`blake3HashWords`). -/
def compileClosedEnvLite (env : IxElabEnv) : Except String IxonLiteEnv :=
  compileClosedEnvLiteWith blake3HashWords env

/-! ## Section 7: Canonical `AssumptionTree` Merkle Root (`Ix.Merkle.merkleRootCanonical`) -/

def sortDedupDigests : List DigestWords → List DigestWords
  | [] => []
  | a :: rest => insertSortedDigest a (sortDedupDigests rest)

def hashMerkleLeaf (hashWords : Wire.ByteList → DigestWords) (a : DigestWords) : DigestWords :=
  hashWords (.cons 0x00 (encodeDigestWordsAcc a .nil))

def hashMerkleNode (hashWords : Wire.ByteList → DigestWords) (l r : DigestWords) : DigestWords :=
  hashWords (.cons 0x01 (encodeDigestWordsAcc l (encodeDigestWordsAcc r .nil)))

def mapMerkleLeaves (hashWords : Wire.ByteList → DigestWords) :
    List DigestWords → List DigestWords
  | [] => []
  | a :: rest => hashMerkleLeaf hashWords a :: mapMerkleLeaves hashWords rest

def reduceMerklePairLevel (hashWords : Wire.ByteList → DigestWords) :
    List DigestWords → List DigestWords
  | [] => []
  | [l] => [hashMerkleNode hashWords l zeroDigestWords]
  | l :: r :: rest => hashMerkleNode hashWords l r :: reduceMerklePairLevel hashWords rest

def reduceMerkleFuel (hashWords : Wire.ByteList → DigestWords) :
    Nat → List DigestWords → Option DigestWords
  | _, [] => none
  | _, [root] => some root
  | 0, _ => none
  | fuel + 1, level => reduceMerkleFuel hashWords fuel (reduceMerklePairLevel hashWords level)

/-- Canonical `Ix.AssumptionTree` Merkle root over `addrs`, matching
    `Ix.Merkle.merkleRootCanonical` and `IxVM.ClaimHarness.envCanonicalTree`. -/
def canonicalMerkleRootWith (hashWords : Wire.ByteList → DigestWords)
    (addrs : List DigestWords) : Option DigestWords :=
  let sorted := sortDedupDigests addrs
  match sorted with
  | [] => none
  | _  =>
    let leaves := mapMerkleLeaves hashWords sorted
    reduceMerkleFuel hashWords (leaves.length + 1) leaves

def canonicalMerkleRoot (addrs : List DigestWords) : Option DigestWords :=
  canonicalMerkleRootWith blake3HashWords addrs

/-! ## Section 8: First-Order `E12-lite` `ElabClaim` Verifiers (`kind = 2` & `kind = 3`) -/

/-- Find the last element of a list. -/
def lastElem? {α : Type} : List α → Option α
  | [] => none
  | [x] => some x
  | _ :: rest => lastElem? rest

/-- **Closed-module `Ixon.Env` (`kind = 2`, `.ixonEnv`) verifier (`E12-lite`):**
    Parses UTF-8 source bytes, elaborates via `elabModuleSyntaxCorePure`, compiles all
    declarations via `compileClosedEnvLiteWith` into canonical `Ixon` v5 constants,
    computes the canonical `AssumptionTree` Merkle root matching `Ix.Claim.checkEnv`,
    and checks `outputAddr` (plus optional `syntaxAddr` and `exportsAddr`). -/
def verifyElabIxonLiteWith (hashWords : Wire.ByteList → DigestWords)
    (claimBytes srcBytes : Wire.ByteList) : Nat :=
  let claim := parseElabClaim claimBytes
  if !claim.ok || !Nat.beq claim.kind 2 || claim.hasImports then 0
  else if !digestWordsEq (hashWords srcBytes) claim.sourceAddr then 0
  else
    let srcSym := wireToSym srcBytes
    if !Sym.validateUtf8 srcSym then 0
    else
      match parseModuleBytesRaw srcSym defaultParserEnv with
      | none => 0
      | some (stx, _) =>
        let stxOk :=
          if claim.hasSyntax then
            digestWordsEq (hashWords (encodeSyntaxAcc stx .nil)) claim.syntaxAddr
          else true
        if !stxOk then 0
        else
          match elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude with
          | .error _ => 0
          | .ok elabEnv =>
            match compileClosedEnvLiteWith hashWords elabEnv with
            | .error _ => 0
            | .ok liteEnv =>
              match canonicalMerkleRootWith hashWords liteEnv.claimable with
              | none => 0
              | some rootDig =>
                if !digestWordsEq rootDig claim.outputAddr then 0
                else if claim.hasExports then
                  if digestWordsEq (hashWords (encodeExportsWith hashWords elabEnv)) claim.exportsAddr then 1 else 0
                else 1

/-- **Single-constant (`kind = 3`, `.singleConst`) verifier (`E12-lite`):**
    Parses UTF-8 source bytes, elaborates via `elabModuleSyntaxCorePure`, compiles via
    `compileClosedEnvLiteWith`, and checks that the final named declaration's canonical
    `Ixon.Constant` content address equals `claim.outputAddr` (directly composable with
    `Ix.Claim.check`). Fails closed on `hasImports`, `hasExports`, or unknown flags. -/
def verifyElabSingleConstLiteWith (hashWords : Wire.ByteList → DigestWords)
    (claimBytes srcBytes : Wire.ByteList) : Nat :=
  let claim := parseElabClaim claimBytes
  if !claim.ok || !Nat.beq claim.kind 3 || claim.hasImports || claim.hasExports then 0
  else if !digestWordsEq (hashWords srcBytes) claim.sourceAddr then 0
  else
    let srcSym := wireToSym srcBytes
    if !Sym.validateUtf8 srcSym then 0
    else
      match parseModuleBytesRaw srcSym defaultParserEnv with
      | none => 0
      | some (stx, _) =>
        let stxOk :=
          if claim.hasSyntax then
            digestWordsEq (hashWords (encodeSyntaxAcc stx .nil)) claim.syntaxAddr
          else true
        if !stxOk then 0
        else
          match elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude with
          | .error _ => 0
          | .ok elabEnv =>
            match compileClosedEnvLiteWith hashWords elabEnv with
            | .error _ => 0
            | .ok liteEnv =>
              match lastElem? liteEnv.named with
              | none => 0
              | some (_, targetAddr) =>
                if digestWordsEq targetAddr claim.outputAddr then 1 else 0

def verifyElabIxonLite (claimBytes srcBytes : Wire.ByteList) : Nat :=
  verifyElabIxonLiteWith blake3HashWords claimBytes srcBytes

def verifyElabSingleConstLite (claimBytes srcBytes : Wire.ByteList) : Nat :=
  verifyElabSingleConstLiteWith blake3HashWords claimBytes srcBytes

end Ix.Frontend.Circuit.IxonLite

end
