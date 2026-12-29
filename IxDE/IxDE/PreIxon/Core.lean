import Ix.Address
import Ix.Version

/-!
# `IxDE.PreIxon.Core` — `64 B` `B2M16` Content-Addressed Pre-Elaboration IR (`E9 1D`)

Port of Gabriel Barreto's `IxOS.PreIxon` upgraded onto `Ix 0.7` ("Gauss"):
1. **Canonical `64 B` `B2M16` Content Addressing (`Ix.Address` / `Address.b2m16Pure`):**
   All `PreRef.hash`, `hashPreExpr`, `hashPreDecl`, and `hashPreModule` digests use
   canonical `64 B` `B2M16` (`BLAKE2b-512` 16 KiB streaming Merkle root), matching
   `Ix.Address.b2m16Pure`, `IxCC.Crypto.B2M16`, and Rust `ix_common::address::Address`.
2. **TagRegistry Bank `0xE9` Wire Envelopes (`E9 1D` `preIxon`):**
   Every canonical binary `.ixp` envelope begins with the 4-byte versioned `Ix.TagRegistry`
   header `[0xE9, 0x1D, major, minor]` (default `IxVersion.current = [0x00, 0x06]`)
   followed by a 1-byte sub-kind discriminant:
   - `0x00`: `PreModule`
   - `0x01`: `PreDecl`
   - `0x02`: `PreExpr`
   Legacy `"IXPR"` magics, `0xFF.*` dev versions, version mismatches, and trailing bytes
   are rejected fail-closed.
3. **Minimal 12-Constructor `PreExpr` + Extensible `PreExpr.form` + α-Invariance:**
   Local variables use de Bruijn indices (`PreExpr.var idx`). Binder display names stay
   attached for readable S-expr rendering (`printPreModule` / `parsePreModule` with
   128-hex `#<B2M16>` refs), while `stripPreExpr` / `stripPreDecl` strip local binder
   names (preserving public `structure`/`class` field names) so α-equivalent terms hash
   bit-for-bit identically.
4. **Zero JSON, Zero `sorry`, Zero `unsafe`, Zero `partial`.**
-/

set_option autoImplicit false

namespace IxDE.PreIxon

/-! ## 1. Wire Constants (`E9 1D` `preIxon`) -/

/-- `Ix.TagRegistry` Bank `0xE9` lead byte. -/
def PREIXON_TAG_B0 : UInt8 := 0xE9

/-- `Ix.TagRegistry` `preIxon` slot (`E9 1D`, per IxDE 0.7 §4.2). -/
def PREIXON_TAG_B1 : UInt8 := 0x1D

/-- Envelope sub-kind byte for a `PreModule`. -/
def PREIXON_SUBKIND_MODULE : UInt8 := 0x00

/-- Envelope sub-kind byte for a single `PreDecl`. -/
def PREIXON_SUBKIND_DECL : UInt8 := 0x01

/-- Envelope sub-kind byte for a single `PreExpr`. -/
def PREIXON_SUBKIND_EXPR : UInt8 := 0x02

/-- 5-byte `E9 1D` versioned envelope header: `[0xE9, 0x1D, major, minor, subKind]`. -/
def preIxonHeader (subKind : UInt8) (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  [PREIXON_TAG_B0, PREIXON_TAG_B1, ver.major, ver.minor, subKind]

/-- Validate and strip a 5-byte `E9 1D` header, rejecting wrong tags, wrong sub-kinds,
    `0xFF.*` dev versions, and incompatible `IxVersion`s fail-closed. -/
def stripPreIxonHeader (expectedSubKind : UInt8) (bs : List UInt8) : Option (List UInt8) :=
  match bs with
  | b0 :: b1 :: maj :: min :: sk :: rest =>
    if b0 == PREIXON_TAG_B0 && b1 == PREIXON_TAG_B1 && sk == expectedSubKind then
      match Ix.IxVersion.validateProduction ⟨maj, min⟩ with
      | .ok _ => some rest
      | .error _ => none
    else
      none
  | _ => none

/-! ## 2. Core `PreIxon` Abstract Syntax -/

inductive BinderInfo where
  | default
  | implicit
  | strictImplicit
  | instImplicit
  deriving BEq, DecidableEq, Repr, Inhabited

inductive PreLevel where
  | zero
  | succ (l : PreLevel)
  | max  (a b : PreLevel)
  | imax (a b : PreLevel)
  | param (name : String)
  | hole
  deriving BEq, DecidableEq, Repr, Inhabited

inductive PreLit where
  | nat  (n : Nat)
  | str  (s : String)
  | char (c : UInt32)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Reference to a declaration, elaborator, or tactic: symbolic name or `64 B` `B2M16` `Address`. -/
inductive PreRef where
  | name (n : String)
  | hash (h : Address)
  deriving BEq, DecidableEq, Repr, Inhabited

inductive FieldRef where
  | named (s : String)
  | idx   (i : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

inductive ArgKind where
  | explicit
  | named (key : String)
  deriving BEq, DecidableEq, Repr, Inhabited

mutual
  /-- A typed or untyped binder (`name` is presentation metadata stripped during α-hashing). -/
  inductive PreBinder where
    | mk (name : String) (info : BinderInfo) (ty? : Option PreExpr)

  inductive PreArg where
    | mk (kind : ArgKind) (expr : PreExpr)

  /-- Uniform argument tree for extensible elaborator and tactic `form` invocations. -/
  inductive FormArg where
    | expr (e : PreExpr)
    | bind (binders : List PreBinder) (body : FormArg)
    | seq  (items : List FormArg)
    | kv   (key : String) (val : FormArg)
    | tag  (name : String)

  /-- Minimal 12-constructor pre-elaboration term language. -/
  inductive PreExpr where
    | var  (idx : Nat)
    | ref  (target : PreRef) (univs : List PreLevel)
    | sort (lvl : PreLevel)
    | lit  (v : PreLit)
    | hole (name? : Option String)
    | app  (explicitAt : Bool) (fn : PreExpr) (args : List PreArg)
    | lam  (binders : List PreBinder) (body : PreExpr)
    | pi   (binders : List PreBinder) (ret : PreExpr)
    | letE (binder : PreBinder) (val body : PreExpr)
    | ann  (expr ty : PreExpr)
    | proj (expr : PreExpr) (field : FieldRef)
    | form (head : PreRef) (args : List FormArg)
end

instance : Inhabited PreExpr   := ⟨.hole none⟩
instance : Inhabited PreBinder := ⟨.mk "" .default none⟩
instance : Inhabited PreArg    := ⟨.mk .explicit (.hole none)⟩
instance : Inhabited FormArg   := ⟨.tag ""⟩

def PreBinder.name : PreBinder → String | .mk n _ _ => n
def PreBinder.info : PreBinder → BinderInfo | .mk _ i _ => i
def PreBinder.ty?  : PreBinder → Option PreExpr | .mk _ _ t => t

def PreArg.kind : PreArg → ArgKind | .mk k _ => k
def PreArg.expr : PreArg → PreExpr | .mk _ e => e

inductive PreDefKind where
  | defn
  | abbrev
  | theorem
  | opaque
  | instance
  deriving BEq, DecidableEq, Repr, Inhabited

inductive PreIndKind where
  | inductive
  | structure
  | class
  deriving BEq, DecidableEq, Repr, Inhabited

structure PreCtor where
  name    : String
  binders : List PreBinder
  retTy?  : Option PreExpr
  deriving Inhabited

inductive PreDecl where
  | defn   (kind : PreDefKind) (name : String) (univs : List String)
           (binders : List PreBinder) (retTy? : Option PreExpr) (body : PreExpr)
           (attrs : List String)
  | axio   (name : String) (univs : List String)
           (binders : List PreBinder) (retTy : PreExpr) (attrs : List String)
  | induct (kind : PreIndKind) (name : String) (univs : List String)
           (params : List PreBinder) (retTy? : Option PreExpr)
           (ctors : List PreCtor) (attrs : List String)
  | mutual (decls : List PreDecl)
  deriving Inhabited

structure PreModule where
  imports : List PreRef := []
  decls   : List PreDecl := []
  deriving Inhabited

/-- Primary qualified declaration name of a `PreDecl`. -/
def preDeclName : PreDecl → String
  | .defn _ nm _ _ _ _ _ => nm
  | .axio nm _ _ _ _ => nm
  | .induct _ nm _ _ _ _ _ => nm
  | .mutual (d :: _) => preDeclName d
  | .mutual [] => ""

/-! ## 3. Structural Equality -/

mutual
  def beqOptExpr : Option PreExpr → Option PreExpr → Bool
    | none, none => true
    | some a, some b => beqPreExpr a b
    | _, _ => false

  def beqPreBinder : PreBinder → PreBinder → Bool
    | .mk n1 i1 t1, .mk n2 i2 t2 => n1 == n2 && i1 == i2 && beqOptExpr t1 t2

  def beqBinders : List PreBinder → List PreBinder → Bool
    | [], [] => true
    | a :: as, b :: bs => beqPreBinder a b && beqBinders as bs
    | _, _ => false

  def beqPreArg : PreArg → PreArg → Bool
    | .mk k1 e1, .mk k2 e2 => k1 == k2 && beqPreExpr e1 e2

  def beqPreArgs : List PreArg → List PreArg → Bool
    | [], [] => true
    | a :: as, b :: bs => beqPreArg a b && beqPreArgs as bs
    | _, _ => false

  def beqFormArg : FormArg → FormArg → Bool
    | .expr a, .expr b => beqPreExpr a b
    | .bind bs1 b1, .bind bs2 b2 => beqBinders bs1 bs2 && beqFormArg b1 b2
    | .seq xs, .seq ys => beqFormArgs xs ys
    | .kv k1 v1, .kv k2 v2 => k1 == k2 && beqFormArg v1 v2
    | .tag a, .tag b => a == b
    | _, _ => false

  def beqFormArgs : List FormArg → List FormArg → Bool
    | [], [] => true
    | a :: as, b :: bs => beqFormArg a b && beqFormArgs as bs
    | _, _ => false

  def beqPreExpr : PreExpr → PreExpr → Bool
    | .var a, .var b => a == b
    | .ref r1 us1, .ref r2 us2 => r1 == r2 && us1 == us2
    | .sort l1, .sort l2 => l1 == l2
    | .lit v1, .lit v2 => v1 == v2
    | .hole h1, .hole h2 => h1 == h2
    | .app at1 f1 as1, .app at2 f2 as2 => at1 == at2 && beqPreExpr f1 f2 && beqPreArgs as1 as2
    | .lam bs1 b1, .lam bs2 b2 => beqBinders bs1 bs2 && beqPreExpr b1 b2
    | .pi bs1 r1, .pi bs2 r2 => beqBinders bs1 bs2 && beqPreExpr r1 r2
    | .letE b1 v1 bd1, .letE b2 v2 bd2 =>
      beqPreBinder b1 b2 && beqPreExpr v1 v2 && beqPreExpr bd1 bd2
    | .ann e1 t1, .ann e2 t2 => beqPreExpr e1 e2 && beqPreExpr t1 t2
    | .proj e1 f1, .proj e2 f2 => beqPreExpr e1 e2 && f1 == f2
    | .form h1 as1, .form h2 as2 => h1 == h2 && beqFormArgs as1 as2
    | _, _ => false
end

instance : BEq PreBinder := ⟨beqPreBinder⟩
instance : BEq PreArg    := ⟨beqPreArg⟩
instance : BEq FormArg   := ⟨beqFormArg⟩
instance : BEq PreExpr   := ⟨beqPreExpr⟩

def beqPreCtor (a b : PreCtor) : Bool :=
  a.name == b.name && beqBinders a.binders b.binders && beqOptExpr a.retTy? b.retTy?

def beqPreCtors : List PreCtor → List PreCtor → Bool
  | [], [] => true
  | a :: as, b :: bs => beqPreCtor a b && beqPreCtors as bs
  | _, _ => false

mutual
  def beqPreDecl : PreDecl → PreDecl → Bool
    | .defn k1 n1 u1 b1 rt1 bd1 a1, .defn k2 n2 u2 b2 rt2 bd2 a2 =>
      k1 == k2 && n1 == n2 && u1 == u2 && beqBinders b1 b2 &&
      beqOptExpr rt1 rt2 && beqPreExpr bd1 bd2 && a1 == a2
    | .axio n1 u1 b1 rt1 a1, .axio n2 u2 b2 rt2 a2 =>
      n1 == n2 && u1 == u2 && beqBinders b1 b2 && beqPreExpr rt1 rt2 && a1 == a2
    | .induct k1 n1 u1 p1 rt1 cs1 a1, .induct k2 n2 u2 p2 rt2 cs2 a2 =>
      k1 == k2 && n1 == n2 && u1 == u2 && beqBinders p1 p2 &&
      beqOptExpr rt1 rt2 && beqPreCtors cs1 cs2 && a1 == a2
    | .mutual ds1, .mutual ds2 => beqPreDecls ds1 ds2
    | _, _ => false

  def beqPreDecls : List PreDecl → List PreDecl → Bool
    | [], [] => true
    | a :: as, b :: bs => beqPreDecl a b && beqPreDecls as bs
    | _, _ => false
end

instance : BEq PreCtor := ⟨beqPreCtor⟩
instance : BEq PreDecl := ⟨beqPreDecl⟩

def beqPreModule (a b : PreModule) : Bool :=
  a.imports == b.imports && beqPreDecls a.decls b.decls

instance : BEq PreModule := ⟨beqPreModule⟩

/-! ## 4. α-Normalization (Strip Local Binder Names for Content Hashing) -/

mutual
  def stripOptExpr : Option PreExpr → Option PreExpr
    | none => none
    | some e => some (stripPreExpr e)

  def stripPreBinder : PreBinder → PreBinder
    | .mk _ info ty? => .mk "" info (stripOptExpr ty?)

  def stripBinders : List PreBinder → List PreBinder
    | [] => []
    | b :: bs => stripPreBinder b :: stripBinders bs

  def stripPreArgs : List PreArg → List PreArg
    | [] => []
    | .mk k e :: rest => .mk k (stripPreExpr e) :: stripPreArgs rest

  def stripFormArg : FormArg → FormArg
    | .expr e => .expr (stripPreExpr e)
    | .bind bs b => .bind (stripBinders bs) (stripFormArg b)
    | .seq xs => .seq (stripFormArgs xs)
    | .kv k v => .kv k (stripFormArg v)
    | .tag s => .tag s

  def stripFormArgs : List FormArg → List FormArg
    | [] => []
    | a :: rest => stripFormArg a :: stripFormArgs rest

  def stripPreExpr : PreExpr → PreExpr
    | .var i => .var i
    | .ref r us => .ref r us
    | .sort l => .sort l
    | .lit v => .lit v
    | .hole h => .hole h
    | .app atF fn args => .app atF (stripPreExpr fn) (stripPreArgs args)
    | .lam bs body => .lam (stripBinders bs) (stripPreExpr body)
    | .pi bs ret => .pi (stripBinders bs) (stripPreExpr ret)
    | .letE b val body => .letE (stripPreBinder b) (stripPreExpr val) (stripPreExpr body)
    | .ann e ty => .ann (stripPreExpr e) (stripPreExpr ty)
    | .proj e f => .proj (stripPreExpr e) f
    | .form h args => .form h (stripFormArgs args)
end

def stripPreCtor (c : PreCtor) : PreCtor :=
  { name := c.name, binders := stripBinders c.binders, retTy? := stripOptExpr c.retTy? }

def stripPreCtors : List PreCtor → List PreCtor
  | [] => []
  | c :: cs => stripPreCtor c :: stripPreCtors cs

/-- For `structure`/`class` declarations, field names are public projection names (not
    α-renamable local binders), so preserve each field's name while α-stripping its type. -/
def stripStructFieldBinders : List PreBinder → List PreBinder
  | [] => []
  | .mk nm info ty? :: bs => .mk nm info (stripOptExpr ty?) :: stripStructFieldBinders bs

def stripStructCtor (c : PreCtor) : PreCtor :=
  { name := c.name, binders := stripStructFieldBinders c.binders, retTy? := stripOptExpr c.retTy? }

def stripStructCtors : List PreCtor → List PreCtor
  | [] => []
  | c :: cs => stripStructCtor c :: stripStructCtors cs

mutual
  def stripPreDecl : PreDecl → PreDecl
    | .defn k nm us bs rt bd attrs =>
      .defn k nm us (stripBinders bs) (stripOptExpr rt) (stripPreExpr bd) attrs
    | .axio nm us bs rt attrs =>
      .axio nm us (stripBinders bs) (stripPreExpr rt) attrs
    | .induct k nm us ps rt cs attrs =>
      let cs' := match k with
        | .inductive => stripPreCtors cs
        | .structure | .class => stripStructCtors cs
      .induct k nm us (stripBinders ps) (stripOptExpr rt) cs' attrs
    | .mutual ds => .mutual (stripPreDecls ds)

  def stripPreDecls : List PreDecl → List PreDecl
    | [] => []
    | d :: ds => stripPreDecl d :: stripPreDecls ds
end

/-! ## 5. Canonical Binary Wire Primitives & `E9 1D` Codec -/

/-- Maximum `Nat` encodable by the 17-byte canonical LEB128 codec (`128^17 - 1`). -/
def MAX_CANONICAL_LEB128 : Nat := 128 ^ 17 - 1

/-- Checked little-endian unsigned LEB128 varint encoder returning `none` on overflow (`> 128^17 - 1`). -/
def encNatAuxOpt : Nat → Nat → Option (List UInt8)
  | 0, n => if n < 128 then some [UInt8.ofNat n] else none
  | fuel + 1, n =>
    if n < 128 then some [UInt8.ofNat n]
    else (encNatAuxOpt fuel (n / 128)).map (UInt8.ofNat (128 + n % 128) :: ·)

/-- Checked LEB128 encoder failing closed with `.error` when `n > MAX_CANONICAL_LEB128`. -/
def encNatChecked (n : Nat) : Except String (List UInt8) :=
  match encNatAuxOpt 16 n with
  | some bs => .ok bs
  | none => .error s!"preixon: LEB128 Nat overflow ({n} > {MAX_CANONICAL_LEB128})"

/-- Exact little-endian unsigned LEB128 varint encoder for arbitrary `Nat` (never silently
    truncates high bits; values `> MAX_CANONICAL_LEB128` emit >17 bytes and are rejected
    fail-closed by `decNat`). -/
def encNatAux : Nat → Nat → List UInt8
  | 0, n =>
    if n < 128 then [UInt8.ofNat n]
    else [UInt8.ofNat (128 + n % 128), UInt8.ofNat ((n / 128) % 128)]
  | fuel + 1, n =>
    if n < 128 then [UInt8.ofNat n]
    else UInt8.ofNat (128 + n % 128) :: encNatAux fuel (n / 128)

def encNat (n : Nat) : List UInt8 :=
  encNatAux 16 n

/-- Canonical LEB128 varint decoder failing closed on:
    - fuel exhaustion (> 17 bytes / overflow),
    - truncation, AND
    - overlong non-canonical encodings (continuation byte followed by final `0` byte, e.g. `[0x80, 0x00]`). -/
def decNatAux : Nat → List UInt8 → Nat → Nat → Option (Nat × List UInt8)
  | 0, _, _, _ => none
  | _, [], _, _ => none
  | fuel + 1, b :: rest, acc, mult =>
    let v := b.toNat
    if v < 128 then
      if mult > 1 && v == 0 then none
      else some (acc + v * mult, rest)
    else
      decNatAux fuel rest (acc + (v - 128) * mult) (mult * 128)

def decNat (bs : List UInt8) : Option (Nat × List UInt8) :=
  decNatAux 17 bs 0 1

def encU32LE (w : UInt32) : List UInt8 :=
  [ (w &&& 0xFF).toUInt8,
    ((w >>> 8) &&& 0xFF).toUInt8,
    ((w >>> 16) &&& 0xFF).toUInt8,
    ((w >>> 24) &&& 0xFF).toUInt8 ]

def decU32LE : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let w : UInt32 :=
      b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    some (w, rest)
  | _ => none

def encU64LE (w : UInt64) : List UInt8 :=
  [ (w &&& 0xFF).toUInt8,
    ((w >>> 8) &&& 0xFF).toUInt8,
    ((w >>> 16) &&& 0xFF).toUInt8,
    ((w >>> 24) &&& 0xFF).toUInt8,
    ((w >>> 32) &&& 0xFF).toUInt8,
    ((w >>> 40) &&& 0xFF).toUInt8,
    ((w >>> 48) &&& 0xFF).toUInt8,
    ((w >>> 56) &&& 0xFF).toUInt8 ]

def decU64LE : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    let w : UInt64 :=
      b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
      (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
    some (w, rest)
  | _ => none

def encString (s : String) : List UInt8 :=
  let bs := s.toUTF8.data.toList
  encNat bs.length ++ bs

def takeBytesAux : Nat → List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | _ + 1, [], _ => none
  | n + 1, b :: rest, acc => takeBytesAux n rest (b :: acc)

def decString (bs : List UInt8) : Option (String × List UInt8) :=
  match decNat bs with
  | none => none
  | some (len, bs1) =>
    match takeBytesAux len bs1 [] with
    | none => none
    | some (raw, rest) =>
      match String.fromUTF8? (ByteArray.mk raw.toArray) with
      | some s => some (s, rest)
      | none => none

/-- True iff `a` carries an exact 64-byte `B2M16` digest. -/
def isValidAddr64 (a : Address) : Bool :=
  a.hash.size == 64

/-- Fail-closed `64 B` `B2M16` `Address` encoder rejecting malformed widths (`hash.size ≠ 64`). -/
def encAddr64Checked (a : Address) : Except String (List UInt8) :=
  if a.hash.size == 64 then .ok a.hash.data.toList
  else .error s!"address: expected 64-byte B2M16 digest, got {a.hash.size} bytes"

/-- Encode a `64 B` `B2M16` `Address` as exact 64 canonical bytes. -/
def encAddr64 (a : Address) : List UInt8 :=
  let bs := a.hash.data.toList
  if bs.length == 64 then bs
  else (bs ++ List.replicate 64 0).take 64

/-- Decode an exact `64 B` `B2M16` `Address` from a byte list. -/
def decAddr64 (bs : List UInt8) : Option (Address × List UInt8) :=
  match takeBytesAux 64 bs [] with
  | none => none
  | some (raw, rest) => some (⟨ByteArray.mk raw.toArray⟩, rest)

def encList {α : Type} (f : α → List UInt8) (xs : List α) : List UInt8 :=
  let rec go : List α → List UInt8
    | [] => []
    | a :: rest => f a ++ go rest
  encNat xs.length ++ go xs

def decListN {α : Type} (f : List UInt8 → Option (α × List UInt8)) :
    Nat → List UInt8 → List α → Option (List α × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | n + 1, bs, acc =>
    match f bs with
    | none => none
    | some (a, bs1) => decListN f n bs1 (a :: acc)

def decList {α : Type} (f : List UInt8 → Option (α × List UInt8))
    (bs : List UInt8) : Option (List α × List UInt8) :=
  match decNat bs with
  | none => none
  | some (n, bs1) => decListN f n bs1 []

def encOpt {α : Type} (f : α → List UInt8) : Option α → List UInt8
  | none => [0]
  | some a => 1 :: f a

def decOpt {α : Type} (f : List UInt8 → Option (α × List UInt8)) :
    List UInt8 → Option (Option α × List UInt8)
  | 0 :: rest => some (none, rest)
  | 1 :: rest => (f rest).map fun (a, r) => (some a, r)
  | _ => none

def encBinderInfo : BinderInfo → UInt8
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

def decBinderInfo : UInt8 → Option BinderInfo
  | 0 => some .default
  | 1 => some .implicit
  | 2 => some .strictImplicit
  | 3 => some .instImplicit
  | _ => none

def encPreLevel : PreLevel → List UInt8
  | .zero => [0]
  | .succ l => 1 :: encPreLevel l
  | .max a b => 2 :: (encPreLevel a ++ encPreLevel b)
  | .imax a b => 3 :: (encPreLevel a ++ encPreLevel b)
  | .param s => 4 :: encString s
  | .hole => [5]

def decPreLevelAux : Nat → List UInt8 → Option (PreLevel × List UInt8)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, tag :: rest =>
    match tag with
    | 0 => some (.zero, rest)
    | 1 =>
      match decPreLevelAux fuel rest with
      | some (l, rest1) => some (.succ l, rest1)
      | none => none
    | 2 =>
      match decPreLevelAux fuel rest with
      | some (a, rest1) =>
        match decPreLevelAux fuel rest1 with
        | some (b, rest2) => some (.max a b, rest2)
        | none => none
      | none => none
    | 3 =>
      match decPreLevelAux fuel rest with
      | some (a, rest1) =>
        match decPreLevelAux fuel rest1 with
        | some (b, rest2) => some (.imax a b, rest2)
        | none => none
      | none => none
    | 4 =>
      match decString rest with
      | some (s, rest1) => some (.param s, rest1)
      | none => none
    | 5 => some (.hole, rest)
    | _ => none

def decPreLevel (bs : List UInt8) : Option (PreLevel × List UInt8) :=
  decPreLevelAux (bs.length + 1) bs

def encPreLit : PreLit → List UInt8
  | .nat n => 0 :: encNat n
  | .str s => 1 :: encString s
  | .char c => 2 :: encU32LE c

def decPreLit : List UInt8 → Option (PreLit × List UInt8)
  | 0 :: rest => (decNat rest).map fun (n, r) => (.nat n, r)
  | 1 :: rest => (decString rest).map fun (s, r) => (.str s, r)
  | 2 :: rest => (decU32LE rest).map fun (c, r) => (.char c, r)
  | _ => none

def encPreRef : PreRef → List UInt8
  | .name s => 0 :: encString s
  | .hash h => 1 :: encAddr64 h

def decPreRef : List UInt8 → Option (PreRef × List UInt8)
  | 0 :: rest => (decString rest).map fun (s, r) => (.name s, r)
  | 1 :: rest => (decAddr64 rest).map fun (h, r) => (.hash h, r)
  | _ => none

def encFieldRef : FieldRef → List UInt8
  | .named s => 0 :: encString s
  | .idx i => 1 :: encNat i

def decFieldRef : List UInt8 → Option (FieldRef × List UInt8)
  | 0 :: rest => (decString rest).map fun (s, r) => (.named s, r)
  | 1 :: rest => (decNat rest).map fun (i, r) => (.idx i, r)
  | _ => none

def encArgKind : ArgKind → List UInt8
  | .explicit => [0]
  | .named k => 1 :: encString k

def decArgKind : List UInt8 → Option (ArgKind × List UInt8)
  | 0 :: rest => some (.explicit, rest)
  | 1 :: rest => (decString rest).map fun (k, r) => (.named k, r)
  | _ => none

mutual
  def encOptExpr : Option PreExpr → List UInt8
    | none => [0]
    | some e => 1 :: encPreExpr e

  def encPreBinder : PreBinder → List UInt8
    | .mk nm bi ty? => encString nm ++ [encBinderInfo bi] ++ encOptExpr ty?

  def encBinders : List PreBinder → List UInt8
    | bs => encNat bs.length ++ encBindersItems bs

  def encBindersItems : List PreBinder → List UInt8
    | [] => []
    | b :: rest => encPreBinder b ++ encBindersItems rest

  def encPreArg : PreArg → List UInt8
    | .mk k e => encArgKind k ++ encPreExpr e

  def encPreArgs : List PreArg → List UInt8
    | xs => encNat xs.length ++ encPreArgsItems xs

  def encPreArgsItems : List PreArg → List UInt8
    | [] => []
    | a :: rest => encPreArg a ++ encPreArgsItems rest

  def encFormArg : FormArg → List UInt8
    | .expr e => 0 :: encPreExpr e
    | .bind bs b => 1 :: (encBinders bs ++ encFormArg b)
    | .seq xs => 2 :: (encNat xs.length ++ encFormArgsItems xs)
    | .kv k v => 3 :: (encString k ++ encFormArg v)
    | .tag s => 4 :: encString s

  def encFormArgs : List FormArg → List UInt8
    | xs => encNat xs.length ++ encFormArgsItems xs

  def encFormArgsItems : List FormArg → List UInt8
    | [] => []
    | a :: rest => encFormArg a ++ encFormArgsItems rest

  def encPreExpr : PreExpr → List UInt8
    | .var i => 0 :: encNat i
    | .ref r us => 1 :: (encPreRef r ++ encList encPreLevel us)
    | .sort l => 2 :: encPreLevel l
    | .lit v => 3 :: encPreLit v
    | .hole none => [4, 0]
    | .hole (some s) => 4 :: 1 :: encString s
    | .app atF fn args => 5 :: (if atF then 1 else 0) :: (encPreExpr fn ++ encPreArgs args)
    | .lam bs body => 6 :: (encBinders bs ++ encPreExpr body)
    | .pi bs ret => 7 :: (encBinders bs ++ encPreExpr ret)
    | .letE b val body => 8 :: (encPreBinder b ++ encPreExpr val ++ encPreExpr body)
    | .ann e ty => 9 :: (encPreExpr e ++ encPreExpr ty)
    | .proj e f => 10 :: (encPreExpr e ++ encFieldRef f)
    | .form h args => 11 :: (encPreRef h ++ encFormArgs args)
end

private def decOptExprWith (decE : List UInt8 → Option (PreExpr × List UInt8)) :
    List UInt8 → Option (Option PreExpr × List UInt8)
  | 0 :: rest => some (none, rest)
  | 1 :: rest =>
    match decE rest with
    | some (e, rest1) => some (some e, rest1)
    | none => none
  | _ => none

private def decPreBinderWith (decE : List UInt8 → Option (PreExpr × List UInt8))
    (bs : List UInt8) : Option (PreBinder × List UInt8) :=
  match decString bs with
  | none => none
  | some (nm, bs1) =>
    match bs1 with
    | [] => none
    | biB :: bs2 =>
      match decBinderInfo biB with
      | none => none
      | some bi =>
        match decOptExprWith decE bs2 with
        | none => none
        | some (ty?, bs3) => some (.mk nm bi ty?, bs3)

private def decBindersNWith (decE : List UInt8 → Option (PreExpr × List UInt8)) :
    Nat → List UInt8 → List PreBinder → Option (List PreBinder × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | n + 1, bs, acc =>
    match decPreBinderWith decE bs with
    | none => none
    | some (b, bs1) => decBindersNWith decE n bs1 (b :: acc)

private def decBindersWith (decE : List UInt8 → Option (PreExpr × List UInt8))
    (bs : List UInt8) : Option (List PreBinder × List UInt8) :=
  match decNat bs with
  | none => none
  | some (n, bs1) => decBindersNWith decE n bs1 []

private def decPreArgsNWith (decE : List UInt8 → Option (PreExpr × List UInt8)) :
    Nat → List UInt8 → List PreArg → Option (List PreArg × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | n + 1, bs, acc =>
    match decArgKind bs with
    | none => none
    | some (k, bs1) =>
      match decE bs1 with
      | none => none
      | some (e, bs2) => decPreArgsNWith decE n bs2 (.mk k e :: acc)

private def decFormArgsNWith (decFA : List UInt8 → Option (FormArg × List UInt8)) :
    Nat → List UInt8 → List FormArg → Option (List FormArg × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | n + 1, bs, acc =>
    match decFA bs with
    | none => none
    | some (a, bs1) => decFormArgsNWith decFA n bs1 (a :: acc)

private def decFormArgWith (decE : List UInt8 → Option (PreExpr × List UInt8)) :
    Nat → List UInt8 → Option (FormArg × List UInt8)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, tag :: rest =>
    match tag with
    | 0 =>
      match decE rest with
      | some (e, r) => some (.expr e, r)
      | none => none
    | 1 =>
      match decBindersWith decE rest with
      | none => none
      | some (bs, r1) =>
        match decFormArgWith decE fuel r1 with
        | some (b, r2) => some (.bind bs b, r2)
        | none => none
    | 2 =>
      match decNat rest with
      | none => none
      | some (n, r1) =>
        match decFormArgsNWith (decFormArgWith decE fuel) n r1 [] with
        | some (xs, r2) => some (.seq xs, r2)
        | none => none
    | 3 =>
      match decString rest with
      | none => none
      | some (k, r1) =>
        match decFormArgWith decE fuel r1 with
        | some (v, r2) => some (.kv k v, r2)
        | none => none
    | 4 =>
      match decString rest with
      | some (s, r) => some (.tag s, r)
      | none => none
    | _ => none

def decPreExprAux : Nat → List UInt8 → Option (PreExpr × List UInt8)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, tag :: rest =>
    let decE := decPreExprAux fuel
    match tag with
    | 0 =>
      match decNat rest with
      | some (i, r) => some (.var i, r)
      | none => none
    | 1 =>
      match decPreRef rest with
      | none => none
      | some (target, r1) =>
        match decList decPreLevel r1 with
        | some (us, r2) => some (.ref target us, r2)
        | none => none
    | 2 =>
      match decPreLevel rest with
      | some (l, r) => some (.sort l, r)
      | none => none
    | 3 =>
      match decPreLit rest with
      | some (v, r) => some (.lit v, r)
      | none => none
    | 4 =>
      match rest with
      | 0 :: r => some (.hole none, r)
      | 1 :: r =>
        match decString r with
        | some (s, r1) => some (.hole (some s), r1)
        | none => none
      | _ => none
    | 5 =>
      match rest with
      | atB :: r0 =>
        if atB > 1 then none
        else
          match decE r0 with
          | none => none
          | some (fn, r1) =>
            match decNat r1 with
            | none => none
            | some (n, r2) =>
              match decPreArgsNWith decE n r2 [] with
              | some (args, r3) => some (.app (atB == 1) fn args, r3)
              | none => none
      | [] => none
    | 6 =>
      match decBindersWith decE rest with
      | none => none
      | some (bs, r1) =>
        match decE r1 with
        | some (body, r2) => some (.lam bs body, r2)
        | none => none
    | 7 =>
      match decBindersWith decE rest with
      | none => none
      | some (bs, r1) =>
        match decE r1 with
        | some (ret, r2) => some (.pi bs ret, r2)
        | none => none
    | 8 =>
      match decPreBinderWith decE rest with
      | none => none
      | some (b, r1) =>
        match decE r1 with
        | none => none
        | some (val, r2) =>
          match decE r2 with
          | some (body, r3) => some (.letE b val body, r3)
          | none => none
    | 9 =>
      match decE rest with
      | none => none
      | some (e, r1) =>
        match decE r1 with
        | some (ty, r2) => some (.ann e ty, r2)
        | none => none
    | 10 =>
      match decE rest with
      | none => none
      | some (e, r1) =>
        match decFieldRef r1 with
        | some (f, r2) => some (.proj e f, r2)
        | none => none
    | 11 =>
      match decPreRef rest with
      | none => none
      | some (head, r1) =>
        match decNat r1 with
        | none => none
        | some (n, r2) =>
          match decFormArgsNWith (decFormArgWith decE (fuel + 1)) n r2 [] with
          | some (args, r3) => some (.form head args, r3)
          | none => none
    | _ => none

def decPreExpr (bs : List UInt8) : Option (PreExpr × List UInt8) :=
  decPreExprAux (bs.length * 4 + 16) bs

def encPreDefKind : PreDefKind → UInt8
  | .defn => 0
  | .abbrev => 1
  | .theorem => 2
  | .opaque => 3
  | .instance => 4

def decPreDefKind : UInt8 → Option PreDefKind
  | 0 => some .defn
  | 1 => some .abbrev
  | 2 => some .theorem
  | 3 => some .opaque
  | 4 => some .instance
  | _ => none

def encPreIndKind : PreIndKind → UInt8
  | .inductive => 0
  | .structure => 1
  | .class => 2

def decPreIndKind : UInt8 → Option PreIndKind
  | 0 => some .inductive
  | 1 => some .structure
  | 2 => some .class
  | _ => none

def encPreCtor (c : PreCtor) : List UInt8 :=
  encString c.name ++ encBinders c.binders ++ encOptExpr c.retTy?

def decPreCtor (fuel : Nat) (bs : List UInt8) : Option (PreCtor × List UInt8) :=
  let decE := decPreExprAux fuel
  match decString bs with
  | none => none
  | some (nm, bs1) =>
    match decBindersWith decE bs1 with
    | none => none
    | some (binders, bs2) =>
      match decOptExprWith decE bs2 with
      | none => none
      | some (retTy?, bs3) => some ({ name := nm, binders, retTy? }, bs3)

mutual
  def encPreDecl : PreDecl → List UInt8
    | .defn k nm us bs rt bd attrs =>
      0 :: encPreDefKind k ::
        (encString nm ++ encList encString us ++ encBinders bs ++
         encOptExpr rt ++ encPreExpr bd ++ encList encString attrs)
    | .axio nm us bs rt attrs =>
      1 :: (encString nm ++ encList encString us ++ encBinders bs ++
            encPreExpr rt ++ encList encString attrs)
    | .induct k nm us ps rt cs attrs =>
      2 :: encPreIndKind k ::
        (encString nm ++ encList encString us ++ encBinders ps ++
         encOptExpr rt ++ encList encPreCtor cs ++ encList encString attrs)
    | .mutual ds =>
      3 :: (encNat ds.length ++ encPreDeclsItems ds)

  def encPreDeclsItems : List PreDecl → List UInt8
    | [] => []
    | d :: rest => encPreDecl d ++ encPreDeclsItems rest
end

private def decPreDeclsNWith (decD : List UInt8 → Option (PreDecl × List UInt8)) :
    Nat → List UInt8 → List PreDecl → Option (List PreDecl × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | n + 1, bs, acc =>
    match decD bs with
    | none => none
    | some (d, bs1) => decPreDeclsNWith decD n bs1 (d :: acc)

def decPreDeclAux : Nat → List UInt8 → Option (PreDecl × List UInt8)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, tag :: rest =>
    let eFuel := rest.length * 4 + 16
    let decE := decPreExprAux eFuel
    match tag with
    | 0 =>
      match rest with
      | [] => none
      | kb :: r0 =>
        match decPreDefKind kb with
        | none => none
        | some k =>
          match decString r0 with
          | none => none
          | some (nm, r1) =>
            match decList decString r1 with
            | none => none
            | some (us, r2) =>
              match decBindersWith decE r2 with
              | none => none
              | some (bs, r3) =>
                match decOptExprWith decE r3 with
                | none => none
                | some (rt, r4) =>
                  match decE r4 with
                  | none => none
                  | some (bd, r5) =>
                    match decList decString r5 with
                    | none => none
                    | some (attrs, r6) => some (.defn k nm us bs rt bd attrs, r6)
    | 1 =>
      match decString rest with
      | none => none
      | some (nm, r1) =>
        match decList decString r1 with
        | none => none
        | some (us, r2) =>
          match decBindersWith decE r2 with
          | none => none
          | some (bs, r3) =>
            match decE r3 with
            | none => none
            | some (rt, r4) =>
              match decList decString r4 with
              | none => none
              | some (attrs, r5) => some (.axio nm us bs rt attrs, r5)
    | 2 =>
      match rest with
      | [] => none
      | kb :: r0 =>
        match decPreIndKind kb with
        | none => none
        | some k =>
          match decString r0 with
          | none => none
          | some (nm, r1) =>
            match decList decString r1 with
            | none => none
            | some (us, r2) =>
              match decBindersWith decE r2 with
              | none => none
              | some (ps, r3) =>
                match decOptExprWith decE r3 with
                | none => none
                | some (rt, r4) =>
                  match decList (decPreCtor eFuel) r4 with
                  | none => none
                  | some (cs, r5) =>
                    match decList decString r5 with
                    | none => none
                    | some (attrs, r6) => some (.induct k nm us ps rt cs attrs, r6)
    | 3 =>
      match decNat rest with
      | none => none
      | some (n, r1) =>
        match decPreDeclsNWith (decPreDeclAux fuel) n r1 [] with
        | some (ds, r2) => some (.mutual ds, r2)
        | none => none
    | _ => none

def decPreDecl (bs : List UInt8) : Option (PreDecl × List UInt8) :=
  decPreDeclAux (bs.length + 16) bs

/-- Canonical `E9 1D` binary encoding of a `PreModule`. -/
def encodePreModuleBytes (m : PreModule) (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  preIxonHeader PREIXON_SUBKIND_MODULE ver ++
    encList encPreRef m.imports ++ encNat m.decls.length ++ encPreDeclsItems m.decls

def decodePreModuleBytes (bs : List UInt8) : Option PreModule :=
  match stripPreIxonHeader PREIXON_SUBKIND_MODULE bs with
  | none => none
  | some rest =>
    match decList decPreRef rest with
    | none => none
    | some (imports, r1) =>
      match decNat r1 with
      | none => none
      | some (nDecls, r2) =>
        match decPreDeclsNWith (decPreDeclAux (r2.length + 16)) nDecls r2 [] with
        | some (decls, []) => some { imports, decls }
        | _ => none

def encodePreModule (m : PreModule) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  ByteArray.mk (encodePreModuleBytes m ver).toArray

def decodePreModule (b : ByteArray) : Option PreModule :=
  decodePreModuleBytes b.data.toList

/-- Canonical `E9 1D` binary envelope for a single `PreDecl`. -/
def encodePreDeclBytes (d : PreDecl) (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  preIxonHeader PREIXON_SUBKIND_DECL ver ++ encPreDecl d

def decodePreDeclBytes (bs : List UInt8) : Option PreDecl :=
  match stripPreIxonHeader PREIXON_SUBKIND_DECL bs with
  | none => none
  | some rest =>
    match decPreDecl rest with
    | some (d, []) => some d
    | _ => none

def encodePreDeclEnvelope (d : PreDecl) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  ByteArray.mk (encodePreDeclBytes d ver).toArray

def decodePreDeclEnvelope (b : ByteArray) : Option PreDecl :=
  decodePreDeclBytes b.data.toList

/-- Canonical `E9 1D` binary envelope for a single `PreExpr`. -/
def encodePreExprBytes (e : PreExpr) (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  preIxonHeader PREIXON_SUBKIND_EXPR ver ++ encPreExpr e

def decodePreExprBytes (bs : List UInt8) : Option PreExpr :=
  match stripPreIxonHeader PREIXON_SUBKIND_EXPR bs with
  | none => none
  | some rest =>
    match decPreExpr rest with
    | some (e, []) => some e
    | _ => none

def encodePreExprEnvelope (e : PreExpr) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  ByteArray.mk (encodePreExprBytes e ver).toArray

def decodePreExprEnvelope (b : ByteArray) : Option PreExpr :=
  decodePreExprBytes b.data.toList

/-! ## 6. α-Invariant `64 B` `B2M16` Content Hashing (`Address.b2m16Pure`) -/

/-- α-invariant `64 B` `B2M16` content address of a `PreExpr` (domain-tagged `E9 1D 00 06 02`). -/
def hashPreExpr (e : PreExpr) : Address :=
  Address.b2m16Pure (encodePreExprEnvelope (stripPreExpr e))

/-- α-invariant `64 B` `B2M16` content address of a `PreDecl` (domain-tagged `E9 1D 00 06 01`). -/
def hashPreDecl (d : PreDecl) : Address :=
  Address.b2m16Pure (encodePreDeclEnvelope (stripPreDecl d))

/-- α-invariant `64 B` `B2M16` content address of a `PreModule` (domain-tagged `E9 1D 00 06 00`). -/
def hashPreModule (m : PreModule) : Address :=
  Address.b2m16Pure (encodePreModule { imports := m.imports, decls := stripPreDecls m.decls })

/-! ## 7. Semantic Dependency Extraction & Cascading Reference Rewrite -/

def insertSortedUniqueStr (s : String) : List String → List String
  | [] => [s]
  | x :: rest =>
    if s == x then x :: rest
    else if s < x then s :: x :: rest
    else x :: insertSortedUniqueStr s rest

mutual
  def collectOptExprDeps (acc : List String) : Option PreExpr → List String
    | none => acc
    | some e => collectExprDeps acc e

  def collectBindersDeps (acc : List String) : List PreBinder → List String
    | [] => acc
    | .mk _ _ ty? :: rest => collectBindersDeps (collectOptExprDeps acc ty?) rest

  def collectArgsDeps (acc : List String) : List PreArg → List String
    | [] => acc
    | .mk _ e :: rest => collectArgsDeps (collectExprDeps acc e) rest

  def collectFormArgDeps (acc : List String) : FormArg → List String
    | .expr e => collectExprDeps acc e
    | .bind bs b => collectFormArgDeps (collectBindersDeps acc bs) b
    | .seq xs => collectFormArgsDeps acc xs
    | .kv _ v => collectFormArgDeps acc v
    | .tag _ => acc

  def collectFormArgsDeps (acc : List String) : List FormArg → List String
    | [] => acc
    | a :: rest => collectFormArgsDeps (collectFormArgDeps acc a) rest

  def collectExprDeps (acc : List String) : PreExpr → List String
    | .var _ => acc
    | .ref (.name nm) _ => insertSortedUniqueStr nm acc
    | .ref (.hash _) _ => acc
    | .sort _ => acc
    | .lit _ => acc
    | .hole _ => acc
    | .app _ fn args => collectArgsDeps (collectExprDeps acc fn) args
    | .lam bs body => collectExprDeps (collectBindersDeps acc bs) body
    | .pi bs ret => collectExprDeps (collectBindersDeps acc bs) ret
    | .letE (.mk _ _ ty?) val body =>
      collectExprDeps (collectExprDeps (collectOptExprDeps acc ty?) val) body
    | .ann e ty => collectExprDeps (collectExprDeps acc e) ty
    | .proj e _ => collectExprDeps acc e
    | .form (.name head) args =>
      collectFormArgsDeps (insertSortedUniqueStr head acc) args
    | .form (.hash _) args =>
      collectFormArgsDeps acc args
end

def collectCtorsDeps (acc : List String) : List PreCtor → List String
  | [] => acc
  | c :: rest =>
    collectCtorsDeps (collectOptExprDeps (collectBindersDeps acc c.binders) c.retTy?) rest

mutual
  def collectDeclDeps (acc : List String) : PreDecl → List String
    | .defn _ _ _ bs rt? bd _ =>
      collectExprDeps (collectOptExprDeps (collectBindersDeps acc bs) rt?) bd
    | .axio _ _ bs rt _ =>
      collectExprDeps (collectBindersDeps acc bs) rt
    | .induct _ _ _ ps rt? cs _ =>
      collectCtorsDeps (collectOptExprDeps (collectBindersDeps acc ps) rt?) cs
    | .mutual ds => collectDeclsDeps acc ds

  def collectDeclsDeps (acc : List String) : List PreDecl → List String
    | [] => acc
    | d :: rest => collectDeclsDeps (collectDeclDeps acc d) rest
end

/-- Extract sorted deduplicated symbolic references from a `PreDecl`. -/
def extractPreDeclDeps (d : PreDecl) : List String :=
  collectDeclDeps [] d

/-- Rewrite symbolic reference `oldName` → `newName` throughout a `PreRef`. -/
def renamePreRef (oldName newName : String) : PreRef → PreRef
  | .name s => if s == oldName then .name newName else .name s
  | .hash h => .hash h

mutual
  def renameOptExpr (oldName newName : String) : Option PreExpr → Option PreExpr
    | none => none
    | some e => some (renamePreExpr oldName newName e)

  def renameBinder (oldName newName : String) : PreBinder → PreBinder
    | .mk nm bi ty? => .mk nm bi (renameOptExpr oldName newName ty?)

  def renameBinders (oldName newName : String) : List PreBinder → List PreBinder
    | [] => []
    | b :: rest => renameBinder oldName newName b :: renameBinders oldName newName rest

  def renamePreArgs (oldName newName : String) : List PreArg → List PreArg
    | [] => []
    | .mk k e :: rest => .mk k (renamePreExpr oldName newName e) :: renamePreArgs oldName newName rest

  def renameFormArg (oldName newName : String) : FormArg → FormArg
    | .expr e => .expr (renamePreExpr oldName newName e)
    | .bind bs b => .bind (renameBinders oldName newName bs) (renameFormArg oldName newName b)
    | .seq xs => .seq (renameFormArgs oldName newName xs)
    | .kv k v => .kv k (renameFormArg oldName newName v)
    | .tag s => .tag (if s == oldName then newName else s)

  def renameFormArgs (oldName newName : String) : List FormArg → List FormArg
    | [] => []
    | a :: rest => renameFormArg oldName newName a :: renameFormArgs oldName newName rest

  def renamePreExpr (oldName newName : String) : PreExpr → PreExpr
    | .var i => .var i
    | .ref r us => .ref (renamePreRef oldName newName r) us
    | .sort l => .sort l
    | .lit v => .lit v
    | .hole h => .hole h
    | .app atF fn args =>
      .app atF (renamePreExpr oldName newName fn) (renamePreArgs oldName newName args)
    | .lam bs body =>
      .lam (renameBinders oldName newName bs) (renamePreExpr oldName newName body)
    | .pi bs ret =>
      .pi (renameBinders oldName newName bs) (renamePreExpr oldName newName ret)
    | .letE b val body =>
      .letE (renameBinder oldName newName b)
        (renamePreExpr oldName newName val) (renamePreExpr oldName newName body)
    | .ann e ty => .ann (renamePreExpr oldName newName e) (renamePreExpr oldName newName ty)
    | .proj e f => .proj (renamePreExpr oldName newName e) f
    | .form h args => .form (renamePreRef oldName newName h) (renameFormArgs oldName newName args)
end

def renamePreCtors (oldName newName : String) : List PreCtor → List PreCtor
  | [] => []
  | c :: rest =>
    { name := c.name
      binders := renameBinders oldName newName c.binders
      retTy? := renameOptExpr oldName newName c.retTy? } ::
    renamePreCtors oldName newName rest

mutual
  /-- Rewrite all references to `oldName` → `newName` inside a `PreDecl` (and optionally
      rename its own declaration name when `renameSelf = true`). -/
  def renamePreDecl (oldName newName : String) (renameSelf : Bool) : PreDecl → PreDecl
    | .defn k nm us bs rt? bd attrs =>
      let nm' := if renameSelf && nm == oldName then newName else nm
      .defn k nm' us (renameBinders oldName newName bs)
        (renameOptExpr oldName newName rt?) (renamePreExpr oldName newName bd) attrs
    | .axio nm us bs rt attrs =>
      let nm' := if renameSelf && nm == oldName then newName else nm
      .axio nm' us (renameBinders oldName newName bs)
        (renamePreExpr oldName newName rt) attrs
    | .induct k nm us ps rt? cs attrs =>
      let nm' := if renameSelf && nm == oldName then newName else nm
      .induct k nm' us (renameBinders oldName newName ps)
        (renameOptExpr oldName newName rt?) (renamePreCtors oldName newName cs) attrs
    | .mutual ds => .mutual (renamePreDecls oldName newName renameSelf ds)

  def renamePreDecls (oldName newName : String) (renameSelf : Bool) : List PreDecl → List PreDecl
    | [] => []
    | d :: rest =>
      renamePreDecl oldName newName renameSelf d ::
      renamePreDecls oldName newName renameSelf rest
end

/-! ## 8. Compact Human/Agent-Readable S-Expr Pretty Printer (`128`-Hex `B2M16` Refs) -/

private def escapeStrChars : List Char → List Char
  | [] => []
  | '"' :: cs => '\\' :: '"' :: escapeStrChars cs
  | '\\' :: cs => '\\' :: '\\' :: escapeStrChars cs
  | '\n' :: cs => '\\' :: 'n' :: escapeStrChars cs
  | '\t' :: cs => '\\' :: 't' :: escapeStrChars cs
  | c :: cs => c :: escapeStrChars cs

private def quoteString (s : String) : String :=
  "\"" ++ String.ofList (escapeStrChars s.toList) ++ "\""

def printPreRef : PreRef → String
  | .name s => s
  | .hash h => "#" ++ hexOfBytes h.hash

def printPreLevel : PreLevel → String
  | .zero => "0"
  | .succ .zero => "1"
  | .succ l => s!"(+ {printPreLevel l} 1)"
  | .max a b => s!"(max {printPreLevel a} {printPreLevel b})"
  | .imax a b => s!"(imax {printPreLevel a} {printPreLevel b})"
  | .param s => s
  | .hole => "_"

private def lookupLocalName : List String → Nat → String
  | [], idx => s!"#{idx}"
  | nm :: _, 0 => if nm.isEmpty then "#0" else nm
  | _ :: rest, idx + 1 => lookupLocalName rest idx

private def binderBracket : BinderInfo → String × String
  | .default => ("(", ")")
  | .implicit => ("{", "}")
  | .strictImplicit => ("{{", "}}")
  | .instImplicit => ("[", "]")

private def joinSpaces : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ " " ++ joinSpaces xs

mutual
  def printBinder (env : List String) : PreBinder → String
    | .mk nm bi ty? =>
      let (l, r) := binderBracket bi
      let disp := if nm.isEmpty then "_" else nm
      match ty? with
      | none => s!"{l}{disp}{r}"
      | some ty => s!"{l}{disp} : {printPreExpr env ty}{r}"

  def printBindersGo (env : List String) : List PreBinder → List String × List String
    | [] => (env, [])
    | b :: rest =>
      let s := printBinder env b
      let env' := (if b.name.isEmpty then "_" else b.name) :: env
      let (envFinal, restS) := printBindersGo env' rest
      (envFinal, s :: restS)

  def printBinders (env : List String) : List PreBinder → List String × String
    | [] => (env, "()")
    | b :: rest =>
      let (env', parts) := printBindersGo env (b :: rest)
      (env', "(" ++ joinSpaces parts ++ ")")

  def printPreArgs (env : List String) : List PreArg → List String
    | [] => []
    | .mk .explicit e :: rest => printPreExpr env e :: printPreArgs env rest
    | .mk (.named k) e :: rest => s!"(:= {k} {printPreExpr env e})" :: printPreArgs env rest

  def printFormArg (env : List String) : FormArg → String
    | .expr e => printPreExpr env e
    | .bind bs b =>
      let (env', bsStr) := printBinders env bs
      s!"(bind {bsStr} {printFormArg env' b})"
    | .seq xs => "(seq" ++ (if xs.isEmpty then ")" else " " ++ joinSpaces (printFormArgs env xs) ++ ")")
    | .kv k v => s!"(kv {k} {printFormArg env v})"
    | .tag s => s!"(tag {s})"

  def printFormArgs (env : List String) : List FormArg → List String
    | [] => []
    | a :: rest => printFormArg env a :: printFormArgs env rest

  def printPreExpr (env : List String) : PreExpr → String
    | .var i => lookupLocalName env i
    | .ref r [] => printPreRef r
    | .ref r us => s!"(ref {printPreRef r} ({joinSpaces (us.map printPreLevel)}))"
    | .sort .zero => "Prop"
    | .sort (.succ .zero) => "Type"
    | .sort .hole => "(Sort _)"
    | .sort l => s!"(Sort {printPreLevel l})"
    | .lit (.nat n) => toString n
    | .lit (.str s) => quoteString s
    | .lit (.char c) => s!"(char {c.toNat})"
    | .hole none => "_"
    | .hole (some s) => "?" ++ s
    | .app atF fn args =>
      let fnStr := printPreExpr env fn
      let headStr := if atF then "@" ++ fnStr else fnStr
      let argsStr := printPreArgs env args
      if argsStr.isEmpty then headStr else "(" ++ headStr ++ " " ++ joinSpaces argsStr ++ ")"
    | .lam bs body =>
      let (env', bsStr) := printBinders env bs
      s!"(lam {bsStr} {printPreExpr env' body})"
    | .pi bs ret =>
      let (env', bsStr) := printBinders env bs
      s!"(pi {bsStr} {printPreExpr env' ret})"
    | .letE (.mk rawNm _ ty?) val body =>
      let valStr := printPreExpr env val
      let nm := if rawNm.isEmpty then "_" else rawNm
      let env' := nm :: env
      match ty? with
      | none => s!"(let {nm} {valStr} {printPreExpr env' body})"
      | some ty => s!"(let ({nm} : {printPreExpr env ty}) {valStr} {printPreExpr env' body})"
    | .ann e ty => s!"(: {printPreExpr env e} {printPreExpr env ty})"
    | .proj e (.named f) => s!"(. {printPreExpr env e} {f})"
    | .proj e (.idx i) => s!"(. {printPreExpr env e} {i})"
    | .form h args =>
      let argsStr := printFormArgs env args
      if argsStr.isEmpty then s!"(form {printPreRef h})"
      else s!"(form {printPreRef h} {joinSpaces argsStr})"
end

private def defKindStr : PreDefKind → String
  | .defn => "def"
  | .abbrev => "abbrev"
  | .theorem => "theorem"
  | .opaque => "opaque"
  | .instance => "instance"

private def indKindStr : PreIndKind → String
  | .inductive => "inductive"
  | .structure => "structure"
  | .class => "class"

private def printCtor (env : List String) (c : PreCtor) : String :=
  let (env', bsStr) := printBinders env c.binders
  match c.retTy? with
  | none => s!"  ({c.name} {bsStr})"
  | some rt => s!"  ({c.name} {bsStr} : {printPreExpr env' rt})"

mutual
  def printPreDecl : PreDecl → String
    | .defn k nm us bs rt? body attrs =>
      let (env', bsStr) := printBinders [] bs
      let uStr := if us.isEmpty then "" else s!" .({joinSpaces us})"
      let rtStr := match rt? with | none => "" | some rt => s!" : {printPreExpr env' rt}"
      let aStr := if attrs.isEmpty then "" else s!" @({joinSpaces attrs})"
      s!"({defKindStr k} {nm}{uStr} {bsStr}{rtStr}{aStr}\n  {printPreExpr env' body})"
    | .axio nm us bs rt attrs =>
      let (env', bsStr) := printBinders [] bs
      let uStr := if us.isEmpty then "" else s!" .({joinSpaces us})"
      let aStr := if attrs.isEmpty then "" else s!" @({joinSpaces attrs})"
      s!"(axiom {nm}{uStr} {bsStr} : {printPreExpr env' rt}{aStr})"
    | .induct k nm us ps rt? cs attrs =>
      let (env', psStr) := printBinders [] ps
      let uStr := if us.isEmpty then "" else s!" .({joinSpaces us})"
      let rtStr := match rt? with | none => "" | some rt => s!" : {printPreExpr env' rt}"
      let aStr := if attrs.isEmpty then "" else s!" @({joinSpaces attrs})"
      let cLines := cs.map (printCtor env')
      let cBlock := if cLines.isEmpty then "" else "\n" ++ "\n".intercalate cLines
      s!"({indKindStr k} {nm}{uStr} {psStr}{rtStr}{aStr}{cBlock})"
    | .mutual ds =>
      "(mutual\n" ++ "\n".intercalate (printPreDecls ds) ++ ")"

  def printPreDecls : List PreDecl → List String
    | [] => []
    | d :: rest => printPreDecl d :: printPreDecls rest
end

def printPreModule (m : PreModule) : String :=
  let impLines := m.imports.map fun r => s!"(import {printPreRef r})"
  let declLines := printPreDecls m.decls
  "\n\n".intercalate (impLines ++ declLines)

/-! ## 9. Direct S-Expr Reader (`parsePreModule`, `128`-Hex `B2M16` Refs) -/

private inductive STok where
  | lparen | rparen | lbrace | rbrace | lbrack | rbrack
  | colon
  | str (s : String)
  | atom (s : String)
  deriving BEq, Inhabited

private def isSpaceChar (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '\r' || c == '\t'

private def isDelimChar (c : Char) : Bool :=
  isSpaceChar c || c == '(' || c == ')' || c == '{' || c == '}' ||
  c == '[' || c == ']' || c == '"' || c == ';'

private def skipLineComment : List Char → List Char
  | [] => []
  | '\n' :: cs => cs
  | _ :: cs => skipLineComment cs

private def readStrTok : Nat → List Char → List Char → Option (String × List Char)
  | 0, _, _ => none
  | _, [], _ => none
  | _ + 1, '"' :: rest, acc => some (String.ofList acc.reverse, rest)
  | fuel + 1, '\\' :: 'n' :: rest, acc => readStrTok fuel rest ('\n' :: acc)
  | fuel + 1, '\\' :: 't' :: rest, acc => readStrTok fuel rest ('\t' :: acc)
  | fuel + 1, '\\' :: '"' :: rest, acc => readStrTok fuel rest ('"' :: acc)
  | fuel + 1, '\\' :: '\\' :: rest, acc => readStrTok fuel rest ('\\' :: acc)
  | fuel + 1, c :: rest, acc => readStrTok fuel rest (c :: acc)

private def readAtomChars : List Char → List Char → String × List Char
  | [], acc => (String.ofList acc.reverse, [])
  | c :: rest, acc =>
    if isDelimChar c then (String.ofList acc.reverse, c :: rest)
    else readAtomChars rest (c :: acc)

private def tokenizeSexprAux : Nat → List Char → List STok → Except String (List STok)
  | 0, _, _ => .error "PreIxon S-expr: tokenizer fuel exhausted"
  | _, [], acc => .ok acc.reverse
  | fuel + 1, c :: rest, acc =>
    if isSpaceChar c then tokenizeSexprAux fuel rest acc
    else if c == ';' then tokenizeSexprAux fuel (skipLineComment rest) acc
    else if c == '(' then tokenizeSexprAux fuel rest (.lparen :: acc)
    else if c == ')' then tokenizeSexprAux fuel rest (.rparen :: acc)
    else if c == '{' then tokenizeSexprAux fuel rest (.lbrace :: acc)
    else if c == '}' then tokenizeSexprAux fuel rest (.rbrace :: acc)
    else if c == '[' then tokenizeSexprAux fuel rest (.lbrack :: acc)
    else if c == ']' then tokenizeSexprAux fuel rest (.rbrack :: acc)
    else if c == '"' then
      match readStrTok (rest.length + 1) rest [] with
      | some (s, rest1) => tokenizeSexprAux fuel rest1 (.str s :: acc)
      | none => .error "PreIxon S-expr: unterminated string literal"
    else
      let (a, rest1) := readAtomChars (c :: rest) []
      let tok := if a == ":" then .colon else .atom a
      tokenizeSexprAux fuel rest1 (tok :: acc)

private def isAllDigitsList : List Char → Bool
  | [] => false
  | [c] => '0' ≤ c && c ≤ '9'
  | c :: cs => ('0' ≤ c && c ≤ '9') && isAllDigitsList cs

private def parseNatList (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0

private def parseNatOpt (s : String) : Option Nat :=
  let cs := s.toList
  if isAllDigitsList cs then some (parseNatList cs) else none

private def findLocalIdx : List String → String → Nat → Option Nat
  | [], _, _ => none
  | nm :: rest, target, idx =>
    if nm == target then some idx else findLocalIdx rest target (idx + 1)

private def parsePreRefAtom (s : String) : PreRef :=
  match s.toList with
  | '#' :: rest =>
    match Address.fromString (String.ofList rest) with
    | some h => .hash h
    | none => .name s
  | _ => .name s

private def parseLevelAtom (s : String) : PreLevel :=
  if s == "_" then .hole
  else match parseNatOpt s with
    | some 0 => .zero
    | some 1 => .succ .zero
    | some (n + 1) =>
      let rec mkSucc : Nat → PreLevel | 0 => .zero | k + 1 => .succ (mkSucc k)
      mkSucc (n + 1)
    | none => .param s

private def parseLevelS : Nat → List STok → Except String (PreLevel × List STok)
  | 0, _ => .error "PreIxon S-expr: level fuel exhausted"
  | _, .atom s :: rest => .ok (parseLevelAtom s, rest)
  | fuel + 1, .lparen :: .atom "+" :: rest =>
    match parseLevelS fuel rest with
    | .error e => .error e
    | .ok (l, .atom nStr :: .rparen :: rest1) =>
      match parseNatOpt nStr with
      | some k =>
        let rec addSucc : Nat → PreLevel → PreLevel
          | 0, acc => acc
          | m + 1, acc => addSucc m (.succ acc)
        .ok (addSucc k l, rest1)
      | none => .error "PreIxon S-expr: expected nat offset in (+ l k)"
    | .ok _ => .error "PreIxon S-expr: invalid (+ l k) level"
  | fuel + 1, .lparen :: .atom "max" :: rest =>
    match parseLevelS fuel rest with
    | .error e => .error e
    | .ok (a, rest1) =>
      match parseLevelS fuel rest1 with
      | .error e => .error e
      | .ok (b, .rparen :: rest2) => .ok (.max a b, rest2)
      | .ok _ => .error "PreIxon S-expr: expected ')' closing (max ...)"
  | fuel + 1, .lparen :: .atom "imax" :: rest =>
    match parseLevelS fuel rest with
    | .error e => .error e
    | .ok (a, rest1) =>
      match parseLevelS fuel rest1 with
      | .error e => .error e
      | .ok (b, .rparen :: rest2) => .ok (.imax a b, rest2)
      | .ok _ => .error "PreIxon S-expr: expected ')' closing (imax ...)"
  | _, _ => .error "PreIxon S-expr: invalid universe level"

private def parseLevelListUntilRParen :
    Nat → List STok → List PreLevel → Except String (List PreLevel × List STok)
  | _, .rparen :: rest, acc => .ok (acc.reverse, rest)
  | 0, _, _ => .error "PreIxon S-expr: level list fuel exhausted"
  | fuel + 1, toks, acc =>
    match parseLevelS fuel toks with
    | .error e => .error e
    | .ok (l, rest1) => parseLevelListUntilRParen fuel rest1 (l :: acc)

mutual
  private def parseBinder (fuel : Nat) (env : List String) :
      List STok → Except String (PreBinder × List STok)
    | .lparen :: .atom nm :: .colon :: rest =>
      match parseExprS fuel env rest with
      | .error e => .error e
      | .ok (ty, .rparen :: rest1) => .ok (.mk nm .default (some ty), rest1)
      | .ok _ => .error "PreIxon S-expr: expected ')' after binder type"
    | .lparen :: .atom nm :: .rparen :: rest =>
      .ok (.mk nm .default none, rest)
    | .lbrace :: .lbrace :: .atom nm :: .colon :: rest =>
      match parseExprS fuel env rest with
      | .error e => .error e
      | .ok (ty, .rbrace :: .rbrace :: rest1) => .ok (.mk nm .strictImplicit (some ty), rest1)
      | .ok _ => .error "PreIxon S-expr: expected '}}' after strict-implicit binder type"
    | .lbrace :: .lbrace :: .atom nm :: .rbrace :: .rbrace :: rest =>
      .ok (.mk nm .strictImplicit none, rest)
    | .lbrace :: .atom nm :: .colon :: rest =>
      match parseExprS fuel env rest with
      | .error e => .error e
      | .ok (ty, .rbrace :: rest1) => .ok (.mk nm .implicit (some ty), rest1)
      | .ok _ => .error "PreIxon S-expr: expected '}' after implicit binder type"
    | .lbrace :: .atom nm :: .rbrace :: rest =>
      .ok (.mk nm .implicit none, rest)
    | .lbrack :: .atom nm :: .colon :: rest =>
      match parseExprS fuel env rest with
      | .error e => .error e
      | .ok (ty, .rbrack :: rest1) => .ok (.mk nm .instImplicit (some ty), rest1)
      | .ok _ => .error "PreIxon S-expr: expected ']' after instance binder type"
    | .lbrack :: .atom nm :: .rbrack :: rest =>
      .ok (.mk nm .instImplicit none, rest)
    | .atom nm :: rest =>
      .ok (.mk nm .default none, rest)
    | _ => .error "PreIxon S-expr: invalid binder"

  private def parseBinderList (fuel : Nat) (env : List String) :
      List STok → List PreBinder → Except String (List PreBinder × List String × List STok)
    | .rparen :: rest, acc => .ok (acc.reverse, env, rest)
    | toks, acc =>
      match fuel with
      | 0 => .error "PreIxon S-expr: binder list fuel exhausted"
      | f + 1 =>
        match parseBinder f env toks with
        | .error e => .error e
        | .ok (b, rest1) =>
          let env' := (if b.name.isEmpty then "_" else b.name) :: env
          parseBinderList f env' rest1 (b :: acc)

  private def parseBinderGroup (fuel : Nat) (env : List String) :
      List STok → Except String (List PreBinder × List String × List STok)
    | .lparen :: rest => parseBinderList fuel env rest []
    | _ => .error "PreIxon S-expr: expected '(' starting binder group"

  private def parseFormArgS (fuel : Nat) (env : List String) :
      List STok → Except String (FormArg × List STok)
    | .lparen :: .atom "bind" :: rest =>
      match fuel with
      | 0 => .error "PreIxon S-expr: form fuel exhausted"
      | f + 1 =>
        match parseBinderGroup f env rest with
        | .error e => .error e
        | .ok (bs, env', rest1) =>
          match parseFormArgS f env' rest1 with
          | .error e => .error e
          | .ok (body, .rparen :: rest2) => .ok (.bind bs body, rest2)
          | .ok _ => .error "PreIxon S-expr: expected ')' closing (bind ...)"
    | .lparen :: .atom "seq" :: rest =>
      match fuel with
      | 0 => .error "PreIxon S-expr: seq fuel exhausted"
      | f + 1 =>
        match parseFormArgsUntilRParen f env rest [] with
        | .error e => .error e
        | .ok (items, rest1) => .ok (.seq items, rest1)
    | .lparen :: .atom "kv" :: .atom k :: rest =>
      match fuel with
      | 0 => .error "PreIxon S-expr: kv fuel exhausted"
      | f + 1 =>
        match parseFormArgS f env rest with
        | .error e => .error e
        | .ok (v, .rparen :: rest1) => .ok (.kv k v, rest1)
        | .ok _ => .error "PreIxon S-expr: expected ')' closing (kv ...)"
    | .lparen :: .atom "tag" :: .atom s :: .rparen :: rest =>
      .ok (.tag s, rest)
    | toks =>
      match fuel with
      | 0 => .error "PreIxon S-expr: form expr fuel exhausted"
      | f + 1 =>
        match parseExprS f env toks with
        | .error e => .error e
        | .ok (e, rest1) => .ok (.expr e, rest1)

  private def parseFormArgsUntilRParen (fuel : Nat) (env : List String) :
      List STok → List FormArg → Except String (List FormArg × List STok)
    | .rparen :: rest, acc => .ok (acc.reverse, rest)
    | [], _ => .error "PreIxon S-expr: unexpected EOF in form arguments"
    | toks, acc =>
      match fuel with
      | 0 => .error "PreIxon S-expr: form args fuel exhausted"
      | f + 1 =>
        match parseFormArgS f env toks with
        | .error e => .error e
        | .ok (a, rest1) => parseFormArgsUntilRParen f env rest1 (a :: acc)

  private def parseAppArgsUntilRParen (fuel : Nat) (env : List String) :
      List STok → List PreArg → Except String (List PreArg × List STok)
    | .rparen :: rest, acc => .ok (acc.reverse, rest)
    | [], _ => .error "PreIxon S-expr: unexpected EOF in application"
    | .lparen :: .atom ":=" :: .atom k :: rest, acc =>
      match fuel with
      | 0 => .error "PreIxon S-expr: app fuel exhausted"
      | f + 1 =>
        match parseExprS f env rest with
        | .error e => .error e
        | .ok (e, .rparen :: rest1) =>
          parseAppArgsUntilRParen f env rest1 (.mk (.named k) e :: acc)
        | .ok _ => .error "PreIxon S-expr: expected ')' closing named arg"
    | toks, acc =>
      match fuel with
      | 0 => .error "PreIxon S-expr: app fuel exhausted"
      | f + 1 =>
        match parseExprS f env toks with
        | .error e => .error e
        | .ok (e, rest1) => parseAppArgsUntilRParen f env rest1 (.mk .explicit e :: acc)

  private def parseExprS : Nat → List String → List STok → Except String (PreExpr × List STok)
    | 0, _, _ => .error "PreIxon S-expr: expression fuel exhausted"
    | _, _, [] => .error "PreIxon S-expr: unexpected EOF in expression"
    | _, _, .str s :: rest => .ok (.lit (.str s), rest)
    | _, env, .atom s :: rest =>
      if s == "_" then .ok (.hole none, rest)
      else if s == "Prop" then .ok (.sort .zero, rest)
      else if s == "Type" then .ok (.sort (.succ .zero), rest)
      else match parseNatOpt s with
        | some n => .ok (.lit (.nat n), rest)
        | none =>
          match s.toList with
          | '?' :: nm => .ok (.hole (some (String.ofList nm)), rest)
          | '@' :: restCs =>
            let inner := String.ofList restCs
            let base := match findLocalIdx env inner 0 with
              | some idx => PreExpr.var idx
              | none => PreExpr.ref (parsePreRefAtom inner) []
            .ok (.app true base [], rest)
          | '#' :: restCs =>
            match parseNatOpt (String.ofList restCs) with
            | some idx => .ok (.var idx, rest)
            | none => .ok (.ref (parsePreRefAtom s) [], rest)
          | _ =>
            match findLocalIdx env s 0 with
            | some idx => .ok (.var idx, rest)
            | none => .ok (.ref (parsePreRefAtom s) [], rest)
    | fuel + 1, env, .lparen :: inner =>
      match inner with
      | .atom "Sort" :: rest =>
        match parseLevelS fuel rest with
        | .error e => .error e
        | .ok (lvl, .rparen :: rest1) => .ok (.sort lvl, rest1)
        | .ok _ => .error "PreIxon S-expr: expected ')' closing (Sort ...)"
      | .atom "ref" :: .atom target :: .lparen :: rest =>
        match parseLevelListUntilRParen fuel rest [] with
        | .error e => .error e
        | .ok (lvls, .rparen :: rest1) => .ok (.ref (parsePreRefAtom target) lvls, rest1)
        | .ok _ => .error "PreIxon S-expr: expected ')' closing (ref ...)"
      | .atom "char" :: .atom nStr :: .rparen :: rest =>
        match parseNatOpt nStr with
        | some n => .ok (.lit (.char (UInt32.ofNat n)), rest)
        | none => .error "PreIxon S-expr: invalid char code"
      | .atom "lam" :: rest =>
        match parseBinderGroup fuel env rest with
        | .error e => .error e
        | .ok (bs, env', rest1) =>
          match parseExprS fuel env' rest1 with
          | .error e => .error e
          | .ok (body, .rparen :: rest2) => .ok (.lam bs body, rest2)
          | .ok _ => .error "PreIxon S-expr: expected ')' closing (lam ...)"
      | .atom "pi" :: rest =>
        match parseBinderGroup fuel env rest with
        | .error e => .error e
        | .ok (bs, env', rest1) =>
          match parseExprS fuel env' rest1 with
          | .error e => .error e
          | .ok (ret, .rparen :: rest2) => .ok (.pi bs ret, rest2)
          | .ok _ => .error "PreIxon S-expr: expected ')' closing (pi ...)"
      | .atom "let" :: rest =>
        match parseBinder fuel env rest with
        | .error e => .error e
        | .ok (b, rest1) =>
          match parseExprS fuel env rest1 with
          | .error e => .error e
          | .ok (val, rest2) =>
            let env' := (if b.name.isEmpty then "_" else b.name) :: env
            match parseExprS fuel env' rest2 with
            | .error e => .error e
            | .ok (body, .rparen :: rest3) => .ok (.letE b val body, rest3)
            | .ok _ => .error "PreIxon S-expr: expected ')' closing (let ...)"
      | .colon :: rest =>
        match parseExprS fuel env rest with
        | .error e => .error e
        | .ok (e, rest1) =>
          match parseExprS fuel env rest1 with
          | .error e => .error e
          | .ok (ty, .rparen :: rest2) => .ok (.ann e ty, rest2)
          | .ok _ => .error "PreIxon S-expr: expected ')' closing (: ...)"
      | .atom "." :: rest =>
        match parseExprS fuel env rest with
        | .error e => .error e
        | .ok (e, .atom fld :: .rparen :: rest1) =>
          let fr := match parseNatOpt fld with | some i => .idx i | none => .named fld
          .ok (.proj e fr, rest1)
        | .ok _ => .error "PreIxon S-expr: invalid (. expr field)"
      | .atom "form" :: .atom head :: rest =>
        match parseFormArgsUntilRParen fuel env rest [] with
        | .error e => .error e
        | .ok (args, rest1) => .ok (.form (parsePreRefAtom head) args, rest1)
      | toks =>
        let (isAt, toks1) :=
          match toks with
          | .atom s :: r =>
            match s.toList with
            | '@' :: restCs => (true, .atom (String.ofList restCs) :: r)
            | _ => (false, toks)
          | _ => (false, toks)
        match parseExprS fuel env toks1 with
        | .error e => .error e
        | .ok (fn, rest1) =>
          match parseAppArgsUntilRParen fuel env rest1 [] with
          | .error e => .error e
          | .ok (args, rest2) =>
            if args.isEmpty && !isAt then .ok (fn, rest2)
            else .ok (.app isAt fn args, rest2)
    | _, _, _ => .error "PreIxon S-expr: unexpected token in expression"
end

private def parseAtomListUntilRParen :
    List STok → List String → Except String (List String × List STok)
  | .rparen :: rest, acc => .ok (acc.reverse, rest)
  | .atom s :: rest, acc => parseAtomListUntilRParen rest (s :: acc)
  | _, _ => .error "PreIxon S-expr: expected atom list ending with ')'"

private def parseOptUnivs : List STok → Except String (List String × List STok)
  | .atom "." :: .lparen :: rest => parseAtomListUntilRParen rest []
  | toks => .ok ([], toks)

private def parseOptAttrs : List STok → Except String (List String × List STok)
  | .atom "@" :: .lparen :: rest => parseAtomListUntilRParen rest []
  | toks => .ok ([], toks)

private def parseCtorS (fuel : Nat) (env : List String) :
    List STok → Except String (PreCtor × List STok)
  | .lparen :: .atom nm :: rest =>
    match parseBinderGroup fuel env rest with
    | .error e => .error e
    | .ok (bs, env', rest1) =>
      match rest1 with
      | .colon :: rest2 =>
        match parseExprS fuel env' rest2 with
        | .error e => .error e
        | .ok (rt, .rparen :: rest3) => .ok ({ name := nm, binders := bs, retTy? := some rt }, rest3)
        | .ok _ => .error "PreIxon S-expr: expected ')' closing ctor"
      | .rparen :: rest2 => .ok ({ name := nm, binders := bs, retTy? := none }, rest2)
      | _ => .error "PreIxon S-expr: expected ':' or ')' in ctor"
  | _ => .error "PreIxon S-expr: expected '(' starting ctor"

private def parseCtorsUntilRParen (fuel : Nat) (env : List String) :
    List STok → List PreCtor → Except String (List PreCtor × List STok)
  | .rparen :: rest, acc => .ok (acc.reverse, rest)
  | [], _ => .error "PreIxon S-expr: unexpected EOF in inductive ctors"
  | toks, acc =>
    match fuel with
    | 0 => .error "PreIxon S-expr: ctor list fuel exhausted"
    | f + 1 =>
      match parseCtorS f env toks with
      | .error e => .error e
      | .ok (c, rest1) => parseCtorsUntilRParen f env rest1 (c :: acc)

private def parseDefKindAtom? : String → Option PreDefKind
  | "def" => some .defn
  | "abbrev" => some .abbrev
  | "theorem" => some .theorem
  | "opaque" => some .opaque
  | "instance" => some .instance
  | _ => none

private def parseIndKindAtom? : String → Option PreIndKind
  | "inductive" => some .inductive
  | "structure" => some .structure
  | "class" => some .class
  | _ => none

mutual
  private def parseDeclS : Nat → List STok → Except String (PreDecl × List STok)
    | 0, _ => .error "PreIxon S-expr: decl fuel exhausted"
    | fuel + 1, .lparen :: .atom kw :: rest =>
      match parseDefKindAtom? kw with
      | some dk =>
        match rest with
        | .atom nm :: rest0 =>
          match parseOptUnivs rest0 with
          | .error e => .error e
          | .ok (us, rest1) =>
            match parseBinderGroup fuel [] rest1 with
            | .error e => .error e
            | .ok (bs, env', rest2) =>
              let retRes : Except String (Option PreExpr × List STok) :=
                match rest2 with
                | .colon :: r =>
                  match parseExprS fuel env' r with
                  | .error e => .error e
                  | .ok (rt, r1) => .ok (some rt, r1)
                | r => .ok (none, r)
              match retRes with
              | .error e => .error e
              | .ok (rt?, rest3) =>
                match parseOptAttrs rest3 with
                | .error e => .error e
                | .ok (attrs, rest4) =>
                  match parseExprS fuel env' rest4 with
                  | .error e => .error e
                  | .ok (body, .rparen :: rest5) =>
                    .ok (.defn dk nm us bs rt? body attrs, rest5)
                  | .ok _ => .error "PreIxon S-expr: expected ')' closing def"
        | _ => .error "PreIxon S-expr: expected declaration name"
      | none =>
        if kw == "axiom" then
          match rest with
          | .atom nm :: rest0 =>
            match parseOptUnivs rest0 with
            | .error e => .error e
            | .ok (us, rest1) =>
              match parseBinderGroup fuel [] rest1 with
              | .error e => .error e
              | .ok (bs, env', .colon :: rest2) =>
                match parseExprS fuel env' rest2 with
                | .error e => .error e
                | .ok (rt, rest3) =>
                  match parseOptAttrs rest3 with
                  | .error e => .error e
                  | .ok (attrs, .rparen :: rest4) => .ok (.axio nm us bs rt attrs, rest4)
                  | .ok _ => .error "PreIxon S-expr: expected ')' closing axiom"
              | .ok _ => .error "PreIxon S-expr: expected ':' in axiom"
          | _ => .error "PreIxon S-expr: expected axiom name"
        else if kw == "mutual" then
          match parseDeclsUntilRParen fuel rest [] with
          | .error e => .error e
          | .ok (ds, rest1) => .ok (.mutual ds, rest1)
        else match parseIndKindAtom? kw with
          | some ik =>
            match rest with
            | .atom nm :: rest0 =>
              match parseOptUnivs rest0 with
              | .error e => .error e
              | .ok (us, rest1) =>
                match parseBinderGroup fuel [] rest1 with
                | .error e => .error e
                | .ok (ps, env', rest2) =>
                  let retRes : Except String (Option PreExpr × List STok) :=
                    match rest2 with
                    | .colon :: r =>
                      match parseExprS fuel env' r with
                      | .error e => .error e
                      | .ok (rt, r1) => .ok (some rt, r1)
                    | r => .ok (none, r)
                  match retRes with
                  | .error e => .error e
                  | .ok (rt?, rest3) =>
                    match parseOptAttrs rest3 with
                    | .error e => .error e
                    | .ok (attrs, rest4) =>
                      match parseCtorsUntilRParen fuel env' rest4 [] with
                      | .error e => .error e
                      | .ok (cs, rest5) => .ok (.induct ik nm us ps rt? cs attrs, rest5)
            | _ => .error "PreIxon S-expr: expected inductive name"
          | none => .error s!"PreIxon S-expr: unknown declaration keyword '{kw}'"
    | _, _ => .error "PreIxon S-expr: expected '(' starting declaration"

  private def parseDeclsUntilRParen (fuel : Nat) :
      List STok → List PreDecl → Except String (List PreDecl × List STok)
    | .rparen :: rest, acc => .ok (acc.reverse, rest)
    | [], _ => .error "PreIxon S-expr: unexpected EOF in mutual block"
    | toks, acc =>
      match fuel with
      | 0 => .error "PreIxon S-expr: mutual decl fuel exhausted"
      | f + 1 =>
        match parseDeclS f toks with
        | .error e => .error e
        | .ok (d, rest1) => parseDeclsUntilRParen f rest1 (d :: acc)
end

private def parseModuleToks : Nat → List STok → List PreRef → List PreDecl → Except String PreModule
  | 0, _, _, _ => .error "PreIxon S-expr: module fuel exhausted"
  | _, [], imps, decls => .ok { imports := imps.reverse, decls := decls.reverse }
  | fuel + 1, .lparen :: .atom "import" :: .atom target :: .rparen :: rest, imps, decls =>
    parseModuleToks fuel rest (parsePreRefAtom target :: imps) decls
  | fuel + 1, toks, imps, decls =>
    match parseDeclS (toks.length * 4 + 32) toks with
    | .error e => .error e
    | .ok (d, rest1) => parseModuleToks fuel rest1 imps (d :: decls)

def parsePreModule (src : String) : Except String PreModule :=
  let cs := src.toList
  match tokenizeSexprAux (cs.length + 16) cs [] with
  | .error e => .error e
  | .ok toks => parseModuleToks (toks.length + 16) toks [] []

end IxDE.PreIxon
