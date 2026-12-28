import IxOS.Blake3

/-!
# `IxOS.PreIxon` — Compact, Readable, Content-Addressed Pre-Elaboration IR (`.ixp`)

`PreIxon` is the syntax-agnostic, pre-elaboration intermediate representation sitting
between surface frontends (Lean text, alternative syntaxes, structural editors, `IxAgent`)
and the Ix elaborator (`PreIxon → Ixon`).

## Core Design Principles
1. **Minimal Core (~12 `PreExpr` constructors, 4 `PreDecl` constructors):**
   No hardcoded macros, imperative sugar (`do`/`mut`/`for`), `if`, `match`, `struct`, or
   tactic ASTs. Every elaborator and tactic is represented uniformly via
   `PreExpr.form (head : PreRef) (args : List FormArg)` with scope-safe `FormArg.bind`.
2. **De Bruijn Locals + α-Invariant Content Addressing:**
   Local variables are de Bruijn indices (`PreExpr.var idx`). Binder display names stay
   attached for readable rendering (`printPreModule`), while `hashPreExpr` / `hashPreDecl`
   / `hashPreModule` strip local binder names before hashing with pure `IxOS.Blake3`, so
   α-equivalent pre-terms produce bit-for-bit identical 256-bit `Hash256` digests.
3. **Canonical Binary Codec (`.ixp`, magic `"IXPR"`, v1) + Readable S-Expr Reader/Printer:**
   - Binary `.ixp` is compact, total, and exact (`encodePreModule` / `decodePreModule`).
   - S-expr printer (`printPreModule`) resolves de Bruijn indices to binder names for
     human/agent readability, and S-expr parser (`parsePreModule`) parses hand-authored or
     agent-edited PreIxon directly without any Lean surface parser.
4. **Pure `Init` (Zero External Dependencies):**
   Zero `Lean.*`, zero `Std.*`, zero `Ix.*`, zero `IxCC.*`, zero `partial`, zero `unsafe` —
   directly compilable into pure-Ix IxOS SIPs (`ix-store.ixsip`, `IxAgent`, etc.).
-/

set_option autoImplicit false

namespace IxOS.PreIxon

open IxOS.Abi (Hash256)
open IxOS.Blake3 (blake3Bytes)

/-! ## 1. Core PreIxon Abstract Syntax -/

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

/-- Reference to a declaration, elaborator, or tactic: either symbolic name or 256-bit hash. -/
inductive PreRef where
  | name (n : String)
  | hash (h : Hash256)
  deriving Inhabited

def PreRef.beq : PreRef → PreRef → Bool
  | .name a, .name b => a == b
  | .hash a, .hash b => Hash256.eq a b
  | _, _ => false

instance : BEq PreRef := ⟨PreRef.beq⟩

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

/-! ## 2. Structural Equality -/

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

/-! ## 3. α-Normalization (Strip Local Binder Names for Content Hashing) -/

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

/-! ## 4. Canonical Binary Wire Codec (`.ixp`, Magic `"IXPR"`, Version 1) -/

/-- Little-endian unsigned LEB128 (`TagN`-style compact varint) encoder for `Nat`. -/
def encNatAux : Nat → Nat → List UInt8
  | 0, n => [UInt8.ofNat (n % 128)]
  | fuel + 1, n =>
    if n < 128 then [UInt8.ofNat n]
    else UInt8.ofNat (128 + n % 128) :: encNatAux fuel (n / 128)

def encNat (n : Nat) : List UInt8 :=
  encNatAux 16 n

def decNatAux : Nat → List UInt8 → Nat → Nat → Option (Nat × List UInt8)
  | 0, _, _, _ => none
  | _, [], _, _ => none
  | fuel + 1, b :: rest, acc, mult =>
    let v := b.toNat
    if v < 128 then
      some (acc + v * mult, rest)
    else
      decNatAux fuel rest (acc + (v - 128) * mult) (mult * 128)

def decNat (bs : List UInt8) : Option (Nat × List UInt8) :=
  decNatAux 16 bs 0 1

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

def encHash256 (h : Hash256) : List UInt8 :=
  encU32LE h.h0.toUInt32 ++ encU32LE h.h1.toUInt32 ++
  encU32LE h.h2.toUInt32 ++ encU32LE h.h3.toUInt32 ++
  encU32LE h.h4.toUInt32 ++ encU32LE h.h5.toUInt32 ++
  encU32LE h.h6.toUInt32 ++ encU32LE h.h7.toUInt32

def decHash256 (bs : List UInt8) : Option (Hash256 × List UInt8) :=
  match decU32LE bs with
  | none => none
  | some (w0, bs1) => match decU32LE bs1 with
  | none => none
  | some (w1, bs2) => match decU32LE bs2 with
  | none => none
  | some (w2, bs3) => match decU32LE bs3 with
  | none => none
  | some (w3, bs4) => match decU32LE bs4 with
  | none => none
  | some (w4, bs5) => match decU32LE bs5 with
  | none => none
  | some (w5, bs6) => match decU32LE bs6 with
  | none => none
  | some (w6, bs7) => match decU32LE bs7 with
  | none => none
  | some (w7, bs8) =>
    some (Hash256.mk8 w0.toUInt64 w1.toUInt64 w2.toUInt64 w3.toUInt64
                      w4.toUInt64 w5.toUInt64 w6.toUInt64 w7.toUInt64, bs8)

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
  | .hash h => 1 :: encHash256 h

def decPreRef : List UInt8 → Option (PreRef × List UInt8)
  | 0 :: rest => (decString rest).map fun (s, r) => (.name s, r)
  | 1 :: rest => (decHash256 rest).map fun (h, r) => (.hash h, r)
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

/-- Magic header `"IXPR"` + version byte `1`. -/
def ixpMagic : List UInt8 := [0x49, 0x58, 0x50, 0x52, 0x01]

def encodePreModuleBytes (m : PreModule) : List UInt8 :=
  ixpMagic ++ encList encPreRef m.imports ++ encNat m.decls.length ++ encPreDeclsItems m.decls

def decodePreModuleBytes (bs : List UInt8) : Option PreModule :=
  match bs with
  | 0x49 :: 0x58 :: 0x50 :: 0x52 :: 0x01 :: rest =>
    match decList decPreRef rest with
    | none => none
    | some (imports, r1) =>
      match decNat r1 with
      | none => none
      | some (nDecls, r2) =>
        match decPreDeclsNWith (decPreDeclAux (r2.length + 16)) nDecls r2 [] with
        | some (decls, []) => some { imports, decls }
        | _ => none
  | _ => none

def encodePreModule (m : PreModule) : ByteArray :=
  ByteArray.mk (encodePreModuleBytes m).toArray

def decodePreModule (b : ByteArray) : Option PreModule :=
  decodePreModuleBytes b.data.toList

/-! ## 5. α-Invariant 256-Bit Content Hashing (`IxOS.Blake3`) -/

def hashPreExpr (e : PreExpr) : Hash256 :=
  blake3Bytes (encPreExpr (stripPreExpr e))

def hashPreDecl (d : PreDecl) : Hash256 :=
  blake3Bytes (encPreDecl (stripPreDecl d))

def hashPreModule (m : PreModule) : Hash256 :=
  blake3Bytes (encodePreModuleBytes { imports := m.imports, decls := stripPreDecls m.decls })

/-! ## 6. Compact Human/Agent-Readable S-Expr Pretty Printer -/

private def hexDigitChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def u32ToHex8 (w : UInt64) : String :=
  String.ofList [
    hexDigitChar ((w >>> 28) &&& 0xF).toNat,
    hexDigitChar ((w >>> 24) &&& 0xF).toNat,
    hexDigitChar ((w >>> 20) &&& 0xF).toNat,
    hexDigitChar ((w >>> 16) &&& 0xF).toNat,
    hexDigitChar ((w >>> 12) &&& 0xF).toNat,
    hexDigitChar ((w >>> 8)  &&& 0xF).toNat,
    hexDigitChar ((w >>> 4)  &&& 0xF).toNat,
    hexDigitChar (w          &&& 0xF).toNat
  ]

def hash256Hex (h : Hash256) : String :=
  u32ToHex8 h.h0 ++ u32ToHex8 h.h1 ++ u32ToHex8 h.h2 ++ u32ToHex8 h.h3 ++
  u32ToHex8 h.h4 ++ u32ToHex8 h.h5 ++ u32ToHex8 h.h6 ++ u32ToHex8 h.h7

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
  | .hash h => "#" ++ hash256Hex h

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

private def pushBinderNames : List PreBinder → List String → List String
  | [], env => env
  | b :: rest, env => pushBinderNames rest ((if b.name.isEmpty then "_" else b.name) :: env)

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

/-! ## 7. Direct S-Expr Reader (`parsePreModule`) for Hand-Authored / Agent-Edited PreIxon -/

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

private def parseHexNibble (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseHex8 : List Char → Option (UInt64 × List Char)
  | c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: rest =>
    match parseHexNibble c0, parseHexNibble c1, parseHexNibble c2, parseHexNibble c3,
          parseHexNibble c4, parseHexNibble c5, parseHexNibble c6, parseHexNibble c7 with
    | some n0, some n1, some n2, some n3, some n4, some n5, some n6, some n7 =>
      let w : UInt64 :=
        (n0.toUInt64 <<< 28) ||| (n1.toUInt64 <<< 24) ||| (n2.toUInt64 <<< 20) |||
        (n3.toUInt64 <<< 16) ||| (n4.toUInt64 <<< 12) ||| (n5.toUInt64 <<< 8) |||
        (n6.toUInt64 <<< 4)  ||| n7.toUInt64
      some (w, rest)
    | _, _, _, _, _, _, _, _ => none
  | _ => none

private def parseHash256Hex (s : String) : Option Hash256 :=
  match parseHex8 s.toList with
  | none => none
  | some (h0, r1) => match parseHex8 r1 with
  | none => none
  | some (h1, r2) => match parseHex8 r2 with
  | none => none
  | some (h2, r3) => match parseHex8 r3 with
  | none => none
  | some (h3, r4) => match parseHex8 r4 with
  | none => none
  | some (h4, r5) => match parseHex8 r5 with
  | none => none
  | some (h5, r6) => match parseHex8 r6 with
  | none => none
  | some (h6, r7) => match parseHex8 r7 with
  | some (h7, []) => some (Hash256.mk8 h0 h1 h2 h3 h4 h5 h6 h7)
  | _ => none

private def parsePreRefAtom (s : String) : PreRef :=
  match s.toList with
  | '#' :: rest =>
    match parseHash256Hex (String.ofList rest) with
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

end IxOS.PreIxon
