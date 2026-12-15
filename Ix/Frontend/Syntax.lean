/-
  Ix.Frontend.Syntax: Pure constructors and syntax node helpers for the Ix Frontend.

  All content hashes are computed via `Address.admissionHash` (`Address.blake3Pure` in the
  kernel logic, `@[implemented_by Address.blake3]` on the host), so every constructor is
  100% pure, total, and kernel-reducible while producing byte-identical `Address` digests
  to `Ix.Environment`.
-/
module

public import Ix.Environment
public import Ix.Frontend.Sym
public import Ix.Address.Admission
public import IxCK.Ixon.Types.Modes
public import IxCK.Ixon.Types.Contract

@[expose] public section

namespace Ix.Frontend

/-- Strict binding helper (identity under call-by-value `IxCCAiur` / native Lean). -/
@[inline] def forceNat (n : Nat) (k : Nat → α) : α := k n

/-- Pure `Nat` total order using `Nat.ble` and `Nat.beq` (zero `Decidable` proof terms). -/
@[inline] def natCmpPure (a b : Nat) : Ordering :=
  forceNat a fun a' =>
  forceNat b fun b' =>
  if Nat.ble (a' + 1) b' then .lt
  else if Nat.beq a' b' then .eq
  else .gt

/-- Proof-free `BEq Char` instance avoiding `Char.decEq -> UInt32.decEq -> BitVec.decEq -> Fin.decEq`. -/
scoped instance (priority := 2000) : BEq Char where
  beq a b := Nat.beq a.val.toNat b.val.toNat

/-- Structural byte-list equality on `List UInt8` (zero proof terms). -/
def bytesBeq : List UInt8 → List UInt8 → Bool
  | [], []           => true
  | a :: as, b :: bs => Nat.beq a.toNat b.toNat && bytesBeq as bs
  | _, _             => false

/-- Structural lexicographical comparison on `List UInt8` (zero `WellFounded.fix` or proof terms). -/
def bytesCmp : List UInt8 → List UInt8 → Ordering
  | [], []           => .eq
  | [], _ :: _       => .lt
  | _ :: _, []       => .gt
  | a :: as, b :: bs =>
    forceNat a.toNat fun na =>
    forceNat b.toNat fun nb =>
    if Nat.ble (na + 1) nb then .lt
    else if Nat.ble (nb + 1) na then .gt
    else bytesCmp as bs

/-- Structural character-list equality on `List Char` (zero proof terms, zero UTF-8 re-encoding). -/
def charsBeq : List Char → List Char → Bool
  | [], []           => true
  | a :: as, b :: bs => Nat.beq a.val.toNat b.val.toNat && charsBeq as bs
  | _, _             => false

/-- Structural lexicographical comparison on `List Char` (zero `WellFounded.fix` or proof terms). -/
def charsCmp : List Char → List Char → Ordering
  | [], []           => .eq
  | [], _ :: _       => .lt
  | _ :: _, []       => .gt
  | a :: as, b :: bs =>
    forceNat a.val.toNat fun na =>
    forceNat b.val.toNat fun nb =>
    if Nat.ble (na + 1) nb then .lt
    else if Nat.ble (nb + 1) na then .gt
    else charsCmp as bs

/-- Pure structural equality on `String` directly over UTF-8 bytes (zero `String.toList`, zero `Char`). -/
@[inline] def strBeqPure (a b : String) : Bool :=
  bytesBeq a.toByteArray.data.toList b.toByteArray.data.toList

/-- Pure structural lexicographical order on `String` directly over UTF-8 bytes
    (compares byte length first for O(1) shortlex, matching previous `strCmpPure`). -/
@[inline] def strCmpPure (a b : String) : Ordering :=
  match natCmpPure a.toByteArray.data.size b.toByteArray.data.size with
  | .eq => bytesCmp a.toByteArray.data.toList b.toByteArray.data.toList
  | ord => ord

scoped instance (priority := 2000) : BEq String where
  beq := strBeqPure

scoped instance (priority := 2000) : Ord String where
  compare := strCmpPure

/-- Pure UTF-8 byte concatenation on `String` (zero `String.toList`, zero `Char`, zero `opaque`). -/
@[inline] def strAppendPure (a b : String) : String :=
  String.ofByteArray (a.toByteArray ++ b.toByteArray)
    (ByteArray.IsValidUTF8.append a.isValidUTF8 b.isValidUTF8)

scoped instance (priority := 2000) : Append String where
  append := strAppendPure

/-- Pure `intercalate` over `List String` using `strAppendPure`. -/
def strIntercalatePure (sep : String) : List String → String
  | []      => str% ""
  | [x]     => x
  | x :: xs => strAppendPure x (strAppendPure sep (strIntercalatePure sep xs))

/-- Placeholder empty `Address` used during intermediate AST/expression construction
    so that `Address.admissionHash` (`Blake3.Pure.hash`) is not evaluated on every
    temporary `Name`, `Level`, or `Expr` node during parsing and elaboration.
    Exact 32-byte Merkle hashes are populated on demand via `Name.computeHash` and `ConstantInfo.rehash`. -/
def dummyAddr : Address := ⟨ByteArray.mk #[]⟩

/-! ## Pure `Ix.Name` Constructors & Operations -/

namespace Name

/-- The anonymous root `Ix.Name` (with deferred `dummyAddr`). -/
def mkAnon : Ix.Name :=
  .anonymous dummyAddr

/-- Construct a string component `Ix.Name` (with deferred `dummyAddr`). -/
def mkStr (pre : Ix.Name) (s : String) : Ix.Name :=
  .str pre s dummyAddr

/-- Construct a numeric component `Ix.Name` (with deferred `dummyAddr`). -/
def mkNat (pre : Ix.Name) (i : Nat) : Ix.Name :=
  .num pre i dummyAddr

/-- Compute the canonical 32-byte `Address` of an `Ix.Name` via `Address.admissionHash`,
    reusing an already-populated 32-byte hash when present. -/
def computeHash : Ix.Name → Address
  | .anonymous h =>
    if Nat.beq h.hash.size 32 then h
    else Address.admissionHash (ByteArray.mk #[Ix.TAG_NANON])
  | .str p s h =>
    if Nat.beq h.hash.size 32 then h
    else Address.admissionHash (ByteArray.mk #[Ix.TAG_NSTR] ++ (computeHash p).hash ++ s.toUTF8)
  | .num p i h =>
    if Nat.beq h.hash.size 32 then h
    else Address.admissionHash (ByteArray.mk #[Ix.TAG_NNUM] ++ (computeHash p).hash ++ ⟨i.toBytesLE⟩)

/-- Recursively populate the canonical 32-byte `Address` hash on every node of an `Ix.Name`. -/
def rehash : Ix.Name → Ix.Name
  | n@(.anonymous h) =>
    if Nat.beq h.hash.size 32 then n
    else .anonymous (Address.admissionHash (ByteArray.mk #[Ix.TAG_NANON]))
  | n@(.str p s h) =>
    if Nat.beq h.hash.size 32 then n
    else
      let p' := rehash p
      .str p' s (Address.admissionHash (ByteArray.mk #[Ix.TAG_NSTR] ++ p'.getHash.hash ++ s.toUTF8))
  | n@(.num p i h) =>
    if Nat.beq h.hash.size 32 then n
    else
      let p' := rehash p
      .num p' i (Address.admissionHash (ByteArray.mk #[Ix.TAG_NNUM] ++ p'.getHash.hash ++ ⟨i.toBytesLE⟩))

/-- Structural equality on `Ix.Name` that reads no hash (avoiding `Address.blake3Pure`
    reduction during kernel and `IxVM` evaluation of parsing and elaboration). -/
def beqStruct : Ix.Name → Ix.Name → Bool
  | .anonymous _, .anonymous _ => true
  | .str p1 s1 _, .str p2 s2 _ => strBeqPure s1 s2 && beqStruct p1 p2
  | .num p1 i1 _, .num p2 i2 _ => Nat.beq i1 i2 && beqStruct p1 p2
  | _, _                       => false

/-- Leaf-first structural total order on `Ix.Name` that reads no hash and compares
    the leaf component (`i₁` vs `i₂` or `s₁` vs `s₂`) before recursing on the prefix. -/
def cmpStruct : Ix.Name → Ix.Name → Ordering
  | .anonymous _, .anonymous _ => .eq
  | .anonymous _, _            => .lt
  | _, .anonymous _            => .gt
  | .num p₁ i₁ _, .num p₂ i₂ _ => (natCmpPure i₁ i₂).then (cmpStruct p₁ p₂)
  | .num .., .str ..           => .lt
  | .str .., .num ..           => .gt
  | .str p₁ s₁ _, .str p₂ s₂ _ => (strCmpPure s₁ s₂).then (cmpStruct p₁ p₂)

instance (priority := 2000) : Inhabited Ix.Name where
  default := mkAnon

instance (priority := 2000) : BEq Ix.Name where
  beq := beqStruct

instance (priority := 2000) : Ord Ix.Name where
  compare := cmpStruct

def fromComponentsAcc (acc : Ix.Name) : List String → Ix.Name
  | [] => acc
  | p :: rest => fromComponentsAcc (mkStr acc p) rest

/-- Build a hierarchical `Ix.Name` from a list of string components. -/
def fromComponents (parts : List String) : Ix.Name :=
  fromComponentsAcc mkAnon parts

/-- Build a single-component `Ix.Name`. -/
def simple (s : String) : Ix.Name :=
  mkStr mkAnon s

/-- Build a two-component `Ix.Name`. -/
def mkStr2 (s1 s2 : String) : Ix.Name :=
  mkStr (mkStr mkAnon s1) s2

/-- Build a three-component `Ix.Name`. -/
def mkStr3 (s1 s2 s3 : String) : Ix.Name :=
  mkStr (mkStr (mkStr mkAnon s1) s2) s3

/-- True if the name is `.anonymous`. -/
def isAnonymous : Ix.Name → Bool
  | .anonymous _ => true
  | _            => false

/-- Append two `Ix.Name`s purely (`a ++ b`). -/
def append (a b : Ix.Name) : Ix.Name :=
  if isAnonymous a then b else go b
where
  go : Ix.Name → Ix.Name
    | .anonymous _ => a
    | .str p s _   => mkStr (go p) s
    | .num p i _   => mkNat (go p) i

/-- Extract the string components of a name from root to leaf. -/
def componentsRev : Ix.Name → List String
  | .anonymous _ => []
  | .str p s _   => s :: componentsRev p
  | .num p n _   => Sym.toString (Sym.ofNat n) :: componentsRev p

def components (n : Ix.Name) : List String :=
  (componentsRev n).reverse

/-- Check whether `pre` is a structural prefix of `n`. -/
def isPrefixOf (pre : Ix.Name) : Ix.Name → Bool
  | .anonymous _ => isAnonymous pre
  | n@(.str p _ _) => if pre == n then true else isPrefixOf pre p
  | n@(.num p _ _) => if pre == n then true else isPrefixOf pre p

/-- Replace prefix `pre` with `newPre` in `n`. -/
def replacePrefix (n pre newPre : Ix.Name) : Ix.Name :=
  if n == pre then newPre
  else match n with
    | .anonymous _ => n
    | .str p s _ =>
      let p' := replacePrefix p pre newPre
      if p' == p then n else mkStr p' s
    | .num p i _ =>
      let p' := replacePrefix p pre newPre
      if p' == p then n else mkNat p' i

/-- Total `toString` for `Ix.Name`. -/
def toStringTotal : Ix.Name → String
  | .anonymous _ => str% "[anonymous]"
  | .str (.anonymous _) s _ => s
  | .str p s _ => strAppendPure (strAppendPure (toStringTotal p) (str% ".")) s
  | .num (.anonymous _) i _ => Sym.toString (Sym.ofNat i)
  | .num p i _ => strAppendPure (strAppendPure (toStringTotal p) (str% ".")) (Sym.toString (Sym.ofNat i))

/-- Reserved component marker for first-class `IxVCS` merge conflicts (`orig.#merge.<tag>`). -/
def mergeMarker : String := str% "#merge"

/-- Construct a first-class conflict variant name `orig.#merge.<tag>`
    (e.g. `Acme.foobar.#merge._1` or `Acme.foobar.#merge.X`). -/
def mkMergeVariant (orig : Ix.Name) (tag : String) : Ix.Name :=
  mkStr (mkStr orig (str% "#merge")) tag

/-- Structural helper for `splitMergeVariant?`. -/
def splitMergeVariantAux : Ix.Name → List String → Option (Ix.Name × String × List String)
  | .anonymous _, _ => none
  | .str p tag _, trailing =>
    match p with
    | .str orig m _ =>
      if strBeqPure m (str% "#merge") then some (orig, tag, trailing)
      else splitMergeVariantAux p (tag :: trailing)
    | _ =>
      splitMergeVariantAux p (tag :: trailing)
  | .num p i _, trailing =>
    splitMergeVariantAux p (toString i :: trailing)

/-- Check if `n` contains a `.#merge.<tag>` segment, returning
    `some (origBaseName, variantTag, trailingComponents)`.
    - `Acme.foobar.#merge._1` ↦ `some (Acme.foobar, "_1", [])`
    - `Acme.Expr.#merge._1.lit` ↦ `some (Acme.Expr, "_1", ["lit"])` -/
def splitMergeVariant? (n : Ix.Name) : Option (Ix.Name × String × List String) :=
  splitMergeVariantAux n []

/-- True if `n` is a `.#merge.<tag>` conflict declaration or auxiliary. -/
def isMergeConflict (n : Ix.Name) : Bool :=
  (splitMergeVariant? n).isSome

/-- If `n` is `orig.#merge.<tag>[.trailing...]`, return `some (orig[.trailing...])`. -/
def conflictOrigName? (n : Ix.Name) : Option Ix.Name :=
  match splitMergeVariant? n with
  | some (orig, _, trailing) => some (fromComponentsAcc orig trailing)
  | none => none

end Name

/-! ## Pure `Ix.Level` & `Ix.Expr` Constructors -/

namespace Level

def mkZero : Ix.Level :=
  .zero dummyAddr

def mkSucc (x : Ix.Level) : Ix.Level :=
  .succ x dummyAddr

def mkMax (x y : Ix.Level) : Ix.Level :=
  .max x y dummyAddr

def mkIMax (x y : Ix.Level) : Ix.Level :=
  .imax x y dummyAddr

def mkParam (n : Ix.Name) : Ix.Level :=
  .param n dummyAddr

def mkMVar (n : Ix.Name) : Ix.Level :=
  .mvar n dummyAddr

def ofNat : Nat → Ix.Level
  | 0     => mkZero
  | n + 1 => mkSucc (ofNat n)

/-- Recursively populate the canonical 32-byte `Address` hash on every node of an `Ix.Level`. -/
def rehash : Ix.Level → Ix.Level
  | l@(.zero h) =>
    if Nat.beq h.hash.size 32 then l
    else .zero (Address.admissionHash (ByteArray.mk #[Ix.TAG_UZERO]))
  | l@(.succ x h) =>
    if Nat.beq h.hash.size 32 then l
    else
      let x' := rehash x
      .succ x' (Address.admissionHash (ByteArray.mk #[Ix.TAG_USUCC] ++ x'.getHash.hash))
  | l@(.max x y h) =>
    if Nat.beq h.hash.size 32 then l
    else
      let x' := rehash x
      let y' := rehash y
      .max x' y' (Address.admissionHash (ByteArray.mk #[Ix.TAG_UMAX] ++ x'.getHash.hash ++ y'.getHash.hash))
  | l@(.imax x y h) =>
    if Nat.beq h.hash.size 32 then l
    else
      let x' := rehash x
      let y' := rehash y
      .imax x' y' (Address.admissionHash (ByteArray.mk #[Ix.TAG_UIMAX] ++ x'.getHash.hash ++ y'.getHash.hash))
  | l@(.param n h) =>
    if Nat.beq h.hash.size 32 then l
    else
      let n' := Name.rehash n
      .param n' (Address.admissionHash (ByteArray.mk #[Ix.TAG_UPARAM] ++ n'.getHash.hash))
  | l@(.mvar n h) =>
    if Nat.beq h.hash.size 32 then l
    else
      let n' := Name.rehash n
      .mvar n' (Address.admissionHash (ByteArray.mk #[Ix.TAG_UMVAR] ++ n'.getHash.hash))

/-- Structural equality on `Ix.Level` that reads no hash. -/
def beqStruct : Ix.Level → Ix.Level → Bool
  | .zero _, .zero _         => true
  | .succ a _, .succ b _     => beqStruct a b
  | .max a1 a2 _, .max b1 b2 _   => beqStruct a1 b1 && beqStruct a2 b2
  | .imax a1 a2 _, .imax b1 b2 _ => beqStruct a1 b1 && beqStruct a2 b2
  | .param n1 _, .param n2 _ => Name.beqStruct n1 n2
  | .mvar n1 _, .mvar n2 _   => Name.beqStruct n1 n2
  | _, _                     => false

instance (priority := 2000) : Inhabited Ix.Level where
  default := mkZero

instance (priority := 2000) : BEq Ix.Level where
  beq := beqStruct

end Level

namespace Expr

def mkBVar (idx : Nat) : Ix.Expr :=
  .bvar idx dummyAddr

def mkFVar (name : Ix.Name) : Ix.Expr :=
  .fvar name dummyAddr

def mkMVar (name : Ix.Name) : Ix.Expr :=
  .mvar name dummyAddr

def mkSort (u : Ix.Level) : Ix.Expr :=
  .sort u dummyAddr

def mkProp : Ix.Expr :=
  mkSort Level.mkZero

def mkType (u : Ix.Level := Level.mkZero) : Ix.Expr :=
  mkSort (Level.mkSucc u)

def mkConst (name : Ix.Name) (us : Array Ix.Level := #[]) : Ix.Expr :=
  .const name us dummyAddr

def mkApp (f a : Ix.Expr) : Ix.Expr :=
  .app f a dummyAddr

def mkAppList : Ix.Expr → List Ix.Expr → Ix.Expr
  | f, []      => f
  | f, a :: as => mkAppList (mkApp f a) as

def mkAppN (f : Ix.Expr) (args : Array Ix.Expr) : Ix.Expr :=
  mkAppList f args.toList

def mkLam (n : Ix.Name) (t b : Ix.Expr) (bi : Lean.BinderInfo := .default) : Ix.Expr :=
  .lam n t b bi dummyAddr

def mkForallE (n : Ix.Name) (t b : Ix.Expr) (bi : Lean.BinderInfo := .default) : Ix.Expr :=
  .forallE n t b bi dummyAddr

def mkArrow (d c : Ix.Expr) : Ix.Expr :=
  mkForallE Name.mkAnon d c .default

def mkLetE (n : Ix.Name) (t v b : Ix.Expr) (nonDep : Bool := false) : Ix.Expr :=
  .letE n t v b nonDep dummyAddr

def mkLit (l : Lean.Literal) : Ix.Expr :=
  .lit l dummyAddr

def mkNatLit (n : Nat) : Ix.Expr :=
  mkLit (.natVal n)

def mkStrLit (s : String) : Ix.Expr :=
  mkLit (.strVal s)

def mkProj (typeName : Ix.Name) (idx : Nat) (struct : Ix.Expr) : Ix.Expr :=
  .proj typeName idx struct dummyAddr

/-- Encode an `Ix.Int` into bytes matching `Ix.Expr.hashInt`. -/
def encodeIntBytes : Ix.Int → ByteArray
  | .ofNat n => ByteArray.mk #[Ix.TAG_MINT, 0] ++ ⟨n.toBytesLE⟩
  | .negSucc n => ByteArray.mk #[Ix.TAG_MINT, 1] ++ ⟨n.toBytesLE⟩

/-- Rehash any `Ix.Name` inside an `Ix.DataValue`. -/
def rehashDataValue : Ix.DataValue → Ix.DataValue
  | .ofName n => .ofName (Name.rehash n)
  | dv        => dv

/-- Encode an `Ix.DataValue` into bytes matching `Ix.Expr.hashDataValue` (for non-syntax metadata). -/
def encodeDataValueBytes : Ix.DataValue → ByteArray
  | .ofString s => ByteArray.mk #[Ix.TAG_MDVAL, 0] ++ s.toUTF8
  | .ofBool b   => ByteArray.mk #[Ix.TAG_MDVAL, 1, if b then 1 else 0]
  | .ofName n   => ByteArray.mk #[Ix.TAG_MDVAL, 2] ++ (Name.computeHash n).hash
  | .ofNat n    => ByteArray.mk #[Ix.TAG_MDVAL, 3] ++ ⟨n.toBytesLE⟩
  | .ofInt i    => ByteArray.mk #[Ix.TAG_MDVAL, 4] ++ encodeIntBytes i
  | .ofSyntax _ => ByteArray.mk #[Ix.TAG_MDVAL, 5, Ix.TAG_MSYN, 0]

/-- Pure `Ix.Expr.mdata` constructor (with deferred `dummyAddr`). -/
def mkMData (data : Array (Ix.Name × Ix.DataValue)) (e : Ix.Expr) : Ix.Expr :=
  .mdata data e dummyAddr

def beqLevelList : List Ix.Level → List Ix.Level → Bool
  | [], [] => true
  | x :: xs, y :: ys => Level.beqStruct x y && beqLevelList xs ys
  | _, _ => false

def beqDataValue : Ix.DataValue → Ix.DataValue → Bool
  | .ofString s1, .ofString s2 => strBeqPure s1 s2
  | .ofBool b1, .ofBool b2     => b1 == b2
  | .ofName n1, .ofName n2     => Name.beqStruct n1 n2
  | .ofNat n1, .ofNat n2       => Nat.beq n1 n2
  | .ofInt (.ofNat n1), .ofInt (.ofNat n2)     => Nat.beq n1 n2
  | .ofInt (.negSucc n1), .ofInt (.negSucc n2) => Nat.beq n1 n2
  | .ofSyntax _, .ofSyntax _   => true
  | _, _                       => false

def beqMDataList : List (Ix.Name × Ix.DataValue) → List (Ix.Name × Ix.DataValue) → Bool
  | [], [] => true
  | (k1, v1) :: xs, (k2, v2) :: ys =>
    Name.beqStruct k1 k2 && beqDataValue v1 v2 && beqMDataList xs ys
  | _, _ => false

/-- Structural equality on `Ix.Expr` that reads no hash. -/
def beqStruct : Ix.Expr → Ix.Expr → Bool
  | .bvar i _, .bvar j _ => Nat.beq i j
  | .fvar n1 _, .fvar n2 _ => Name.beqStruct n1 n2
  | .mvar n1 _, .mvar n2 _ => Name.beqStruct n1 n2
  | .sort u _, .sort v _ => Level.beqStruct u v
  | .const n1 us1 _, .const n2 us2 _ => Name.beqStruct n1 n2 && beqLevelList us1.toList us2.toList
  | .app f1 a1 _, .app f2 a2 _ => beqStruct f1 f2 && beqStruct a1 a2
  | .lam _ d1 b1 bi1 _, .lam _ d2 b2 bi2 _ => bi1 == bi2 && beqStruct d1 d2 && beqStruct b1 b2
  | .forallE _ d1 b1 bi1 _, .forallE _ d2 b2 bi2 _ => bi1 == bi2 && beqStruct d1 d2 && beqStruct b1 b2
  | .letE _ t1 v1 b1 nd1 _, .letE _ t2 v2 b2 nd2 _ =>
    nd1 == nd2 && beqStruct t1 t2 && beqStruct v1 v2 && beqStruct b1 b2
  | .lit (.natVal n1) _, .lit (.natVal n2) _ => Nat.beq n1 n2
  | .lit (.strVal s1) _, .lit (.strVal s2) _ => strBeqPure s1 s2
  | .mdata d1 e1 _, .mdata d2 e2 _ => beqMDataList d1.toList d2.toList && beqStruct e1 e2
  | .proj s1 i1 e1 _, .proj s2 i2 e2 _ => Name.beqStruct s1 s2 && Nat.beq i1 i2 && beqStruct e1 e2
  | _, _ => false

instance (priority := 2000) : BEq Ix.Expr where
  beq := beqStruct

/-- Recursively populate the canonical 32-byte `Address` hash on every node of an `Ix.Expr`. -/
def rehash : Ix.Expr → Ix.Expr
  | e@(.bvar idx h) =>
    if Nat.beq h.hash.size 32 then e
    else .bvar idx (Address.admissionHash (ByteArray.mk #[Ix.TAG_EVAR] ++ ⟨idx.toBytesLE⟩))
  | e@(.fvar name h) =>
    if Nat.beq h.hash.size 32 then e
    else
      let name' := Name.rehash name
      .fvar name' (Address.admissionHash (ByteArray.mk #[Ix.TAG_EFVAR] ++ name'.getHash.hash))
  | e@(.mvar name h) =>
    if Nat.beq h.hash.size 32 then e
    else
      let name' := Name.rehash name
      .mvar name' (Address.admissionHash (ByteArray.mk #[Ix.TAG_EMVAR] ++ name'.getHash.hash))
  | e@(.sort u h) =>
    if Nat.beq h.hash.size 32 then e
    else
      let u' := Level.rehash u
      .sort u' (Address.admissionHash (ByteArray.mk #[Ix.TAG_ESORT] ++ u'.getHash.hash))
  | e@(.const name us h) =>
    if Nat.beq h.hash.size 32 then e
    else
      let name' := Name.rehash name
      let usList := us.toList.map Level.rehash
      let digest := Address.admissionHash (
        usList.foldl (fun acc u => acc ++ u.getHash.hash)
          (ByteArray.mk #[Ix.TAG_EREF] ++ name'.getHash.hash))
      .const name' (Array.mk usList) digest
  | e@(.app f a h) =>
    if Nat.beq h.hash.size 32 then e
    else
      let f' := rehash f
      let a' := rehash a
      .app f' a' (Address.admissionHash (ByteArray.mk #[Ix.TAG_EAPP] ++ f'.getHash.hash ++ a'.getHash.hash))
  | e@(.lam n t b bi h) =>
    if Nat.beq h.hash.size 32 then e
    else
      let n' := Name.rehash n
      let t' := rehash t
      let b' := rehash b
      let digest := Address.admissionHash (
        ByteArray.mk #[Ix.TAG_ELAM] ++ n'.getHash.hash ++ t'.getHash.hash ++
        b'.getHash.hash ++ ByteArray.mk #[Ix.Expr.binderInfoTag bi])
      .lam n' t' b' bi digest
  | e@(.forallE n t b bi h) =>
    if Nat.beq h.hash.size 32 then e
    else
      let n' := Name.rehash n
      let t' := rehash t
      let b' := rehash b
      let digest := Address.admissionHash (
        ByteArray.mk #[Ix.TAG_EALL] ++ n'.getHash.hash ++ t'.getHash.hash ++
        b'.getHash.hash ++ ByteArray.mk #[Ix.Expr.binderInfoTag bi])
      .forallE n' t' b' bi digest
  | e@(.letE n t v b nonDep h) =>
    if Nat.beq h.hash.size 32 then e
    else
      let n' := Name.rehash n
      let t' := rehash t
      let v' := rehash v
      let b' := rehash b
      let digest := Address.admissionHash (
        ByteArray.mk #[Ix.TAG_ELET] ++ n'.getHash.hash ++ t'.getHash.hash ++
        v'.getHash.hash ++ b'.getHash.hash ++ ByteArray.mk #[if nonDep then 1 else 0])
      .letE n' t' v' b' nonDep digest
  | e@(.lit l h) =>
    if Nat.beq h.hash.size 32 then e
    else
      let digest := Address.admissionHash (match l with
        | .natVal n => ByteArray.mk #[Ix.TAG_ENAT] ++ ⟨n.toBytesLE⟩
        | .strVal s => ByteArray.mk #[Ix.TAG_ESTR] ++ s.toUTF8)
      .lit l digest
  | e@(.proj typeName idx struct h) =>
    if Nat.beq h.hash.size 32 then e
    else
      let typeName' := Name.rehash typeName
      let struct' := rehash struct
      let digest := Address.admissionHash (
        ByteArray.mk #[Ix.TAG_EPRJ] ++ typeName'.getHash.hash ++
        ⟨idx.toBytesLE⟩ ++ struct'.getHash.hash)
      .proj typeName' idx struct' digest
  | e@(.mdata data inner h) =>
    if Nat.beq h.hash.size 32 then e
    else
      let dataList := data.toList.map fun (nm, dv) => (Name.rehash nm, rehashDataValue dv)
      let inner' := rehash inner
      let header := ByteArray.mk #[Ix.TAG_EMDATA] ++ ⟨dataList.length.toBytesLE⟩
      let body := dataList.foldl (fun acc (nm, dv) =>
        acc ++ nm.getHash.hash ++ encodeDataValueBytes dv) header
      let digest := Address.admissionHash (body ++ inner'.getHash.hash)
      .mdata (Array.mk dataList) inner' digest

/-- Pure `Ix.ConstantInfo.getCnst` exposed for kernel-level reduction. -/
def ConstantInfo.getCnstPure : Ix.ConstantInfo → Ix.ConstantVal
  | .axiomInfo v  => v.cnst
  | .defnInfo v   => v.cnst
  | .thmInfo v    => v.cnst
  | .opaqueInfo v => v.cnst
  | .quotInfo v   => v.cnst
  | .inductInfo v => v.cnst
  | .ctorInfo v   => v.cnst
  | .recInfo v    => v.cnst

/-- Populate canonical 32-byte `Address` hashes on an `Ix.ConstantVal`. -/
def rehashConstantVal (cv : Ix.ConstantVal) : Ix.ConstantVal :=
  { name        := Name.rehash cv.name
    levelParams := Array.mk (cv.levelParams.toList.map Name.rehash)
    type        := rehash cv.type }

/-- Populate canonical 32-byte `Address` hashes on an `Ix.RecursorRule`. -/
def rehashRecursorRule (r : Ix.RecursorRule) : Ix.RecursorRule :=
  { r with
    ctor := Name.rehash r.ctor
    rhs  := rehash r.rhs }

/-- Populate canonical 32-byte `Address` hashes throughout an `Ix.ConstantInfo`. -/
def ConstantInfo.rehash : Ix.ConstantInfo → Ix.ConstantInfo
  | .axiomInfo v => .axiomInfo { v with cnst := rehashConstantVal v.cnst }
  | .defnInfo v => .defnInfo {
      v with
      cnst  := rehashConstantVal v.cnst
      value := Expr.rehash v.value
      all   := Array.mk (v.all.toList.map Name.rehash) }
  | .thmInfo v => .thmInfo {
      v with
      cnst  := rehashConstantVal v.cnst
      value := Expr.rehash v.value
      all   := Array.mk (v.all.toList.map Name.rehash) }
  | .opaqueInfo v => .opaqueInfo {
      v with
      cnst  := rehashConstantVal v.cnst
      value := Expr.rehash v.value
      all   := Array.mk (v.all.toList.map Name.rehash) }
  | .quotInfo v => .quotInfo { v with cnst := rehashConstantVal v.cnst }
  | .inductInfo v => .inductInfo {
      v with
      cnst  := rehashConstantVal v.cnst
      all   := Array.mk (v.all.toList.map Name.rehash)
      ctors := Array.mk (v.ctors.toList.map Name.rehash) }
  | .ctorInfo v => .ctorInfo {
      v with
      cnst   := rehashConstantVal v.cnst
      induct := Name.rehash v.induct }
  | .recInfo v => .recInfo {
      v with
      cnst  := rehashConstantVal v.cnst
      all   := Array.mk (v.all.toList.map Name.rehash)
      rules := Array.mk (v.rules.toList.map rehashRecursorRule) }

/-- Pure `ix.contract` metadata key `ix.contract`. -/
def contractKey : Ix.Name := Name.mkStr2 (str% "ix") (str% "contract")

/-- Construct the 3-entry `ix.contract` metadata array (Ixon v5 semantic contract version 4). -/
def mkContractMData (kindCode code : Nat) : Array (Ix.Name × Ix.DataValue) :=
  let key := contractKey
  #[ (key, .ofNat 4),
     (Name.mkStr key (str% "kind"), .ofNat kindCode),
     (Name.mkStr key (str% "code"), .ofNat code) ]

/-- Lower a surface `ValueContract` to an Ixon v5 `ResultMode`. -/
def valueContractToResultMode (vc : Ixon.ValueContract) : Ixon.ResultMode :=
  match vc.owned, vc.locality with
  | .shared, .unrestricted => .shared
  | .shared, .local => .borrowed
  | .unique, .unrestricted => .unique
  | .unique, .local => .uniqueBorrowed

/-- Lower a surface `BinderContract` to an Ixon v5 `BinderMode`. -/
def binderContractToBinderMode (bc : Ixon.BinderContract) : Ixon.BinderMode :=
  match bc.uses with
  | .erased => .erased
  | .many =>
    match bc.value.owned, bc.value.locality with
    | .shared, .unrestricted => .many
    | .shared, .local => .borrowed
    | .unique, .unrestricted => .unique
    | .unique, .local => .uniqueBorrowed
  | .linear | .affine =>
    match bc.value.owned, bc.value.locality with
    | .unique, .unrestricted => .unique
    | .unique, .local => .uniqueBorrowed
    | .shared, .unrestricted => .once
    | .shared, .local => .onceBorrowed

/-- Lower a surface `(BinderContract, LetKind)` to an Ixon v5 `LetMode`. -/
def letContractToLetMode (bc : Ixon.BinderContract) (letKind : Ixon.LetKind) : Ixon.LetMode :=
  match letKind with
  | .borrowShared => .borrow
  | .value => .value (binderContractToBinderMode bc)

/-- Construct a `lam` node, attaching a v5 `ix.contract` frame when its `BinderMode != .many`. -/
def mkLamContract (n : Ix.Name) (t b : Ix.Expr) (bi : Lean.BinderInfo := .default)
    (binder : Ixon.BinderContract := default) : Ix.Expr :=
  let lam := mkLam n t b bi
  let bm := binderContractToBinderMode binder
  if bm == .many then lam
  else mkMData (mkContractMData 0 bm.toCode.toNat) lam

/-- Construct a `forallE` node, attaching a v5 `ix.contract` frame when its `AllMode != {}`. -/
def mkForallContract (n : Ix.Name) (t b : Ix.Expr) (bi : Lean.BinderInfo := .default)
    (binder : Ixon.BinderContract := default)
    (result : Ixon.ValueContract := .shared) : Ix.Expr :=
  let all := mkForallE n t b bi
  let am : Ixon.AllMode := {
    input := binderContractToBinderMode binder
    result := valueContractToResultMode result
  }
  if am == {} then all
  else mkMData (mkContractMData 1 am.toCode.toNat) all

/-- Construct a `letE` node, attaching a v5 `ix.contract` frame when its `LetMode != .value .many`. -/
def mkLetContract (n : Ix.Name) (t v b : Ix.Expr) (nonDep : Bool := false)
    (binder : Ixon.BinderContract := default)
    (letKind : Ixon.LetKind := .value) : Ix.Expr :=
  let letNode := mkLetE n t v b nonDep
  let lm := letContractToLetMode binder letKind
  if lm == .value .many then letNode
  else mkMData (mkContractMData 2 lm.toCode.toNat) letNode

end Expr

/-! ## Substructural Surface Annotation AST -/

/-- Parsed surface usage/ownership/locality modifier on a binder, `let`, or return type. -/
structure ParsedBinderContract where
  uses     : Option Ixon.Uses := none
  owned    : Option Ixon.Owned := none
  locality : Option Ixon.Locality := none
  isBorrow : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ParsedBinderContract

def isEmpty (c : ParsedBinderContract) : Bool :=
  c.uses.isNone && c.owned.isNone && c.locality.isNone && !c.isBorrow

def toValueContract (c : ParsedBinderContract) : Ixon.ValueContract :=
  { owned    := c.owned.getD .shared
    locality := c.locality.getD .unrestricted }

def toBinderContract (c : ParsedBinderContract) : Ixon.BinderContract :=
  { uses  := c.uses.getD .many
    value := c.toValueContract }

end ParsedBinderContract

/-! ## Well-Known Syntax Node Kinds (`SyntaxKind`) -/

namespace SyntaxKind

@[inline] def mkKindTag (tag : Nat) : Ix.Name :=
  Name.mkNat Name.mkAnon tag

def nullKind                : Ix.Name := mkKindTag 1
def missingKind             : Ix.Name := mkKindTag 2
def identKind               : Ix.Name := mkKindTag 3

-- Module & top-level commands
def moduleKind              : Ix.Name := mkKindTag 4
def headerKind              : Ix.Name := mkKindTag 5
def importDecl              : Ix.Name := mkKindTag 6
def hashImport              : Ix.Name := mkKindTag 7
def buildMapDecl            : Ix.Name := mkKindTag 8
def namespaceDecl           : Ix.Name := mkKindTag 9
def sectionDecl             : Ix.Name := mkKindTag 10
def endDecl                 : Ix.Name := mkKindTag 11
def openDecl                : Ix.Name := mkKindTag 12
def variableDecl            : Ix.Name := mkKindTag 13
def universeDecl            : Ix.Name := mkKindTag 14
def mutualDecl              : Ix.Name := mkKindTag 15
def mergeConflictDecl       : Ix.Name := mkKindTag 116
def mergeArm                : Ix.Name := mkKindTag 117
def defDecl                 : Ix.Name := mkKindTag 16
def abbrevDecl              : Ix.Name := mkKindTag 17
def theoremDecl             : Ix.Name := mkKindTag 18
def axiomDecl               : Ix.Name := mkKindTag 19
def opaqueDecl              : Ix.Name := mkKindTag 20
def instanceDecl            : Ix.Name := mkKindTag 21
def inductiveDecl           : Ix.Name := mkKindTag 22
def structureDecl           : Ix.Name := mkKindTag 23
def classDecl               : Ix.Name := mkKindTag 24
def ctorDecl                : Ix.Name := mkKindTag 25
def fieldDecl               : Ix.Name := mkKindTag 26
def notationDecl            : Ix.Name := mkKindTag 27
def macroDecl               : Ix.Name := mkKindTag 28
def modifiersKind           : Ix.Name := mkKindTag 29
def univParamsKind          : Ix.Name := mkKindTag 30

-- Substructural contract nodes
def binderPrefix            : Ix.Name := mkKindTag 31
def valuePrefix             : Ix.Name := mkKindTag 32
def explicitBinder          : Ix.Name := mkKindTag 33
def implicitBinder          : Ix.Name := mkKindTag 34
def strictImplicitBinder    : Ix.Name := mkKindTag 35
def instBinder              : Ix.Name := mkKindTag 36

-- Terms & Universe Levels
def hashRef                 : Ix.Name := mkKindTag 37
def numLit                  : Ix.Name := mkKindTag 38
def strLit                  : Ix.Name := mkKindTag 39
def charLit                 : Ix.Name := mkKindTag 40
def appTerm                 : Ix.Name := mkKindTag 41
def arrowTerm               : Ix.Name := mkKindTag 42
def forallTerm              : Ix.Name := mkKindTag 43
def funTerm                 : Ix.Name := mkKindTag 44
def letTerm                 : Ix.Name := mkKindTag 45
def letBorrowTerm           : Ix.Name := mkKindTag 46
def letRecTerm              : Ix.Name := mkKindTag 47
def haveTerm                : Ix.Name := mkKindTag 48
def ifTerm                  : Ix.Name := mkKindTag 49
def matchTerm               : Ix.Name := mkKindTag 50
def matchAlt                : Ix.Name := mkKindTag 51
def projTerm                : Ix.Name := mkKindTag 52
def anonCtor                : Ix.Name := mkKindTag 53
def structInst              : Ix.Name := mkKindTag 54
def structFieldAssign       : Ix.Name := mkKindTag 55
def listLit                 : Ix.Name := mkKindTag 56
def tupleTerm               : Ix.Name := mkKindTag 57
def parenTerm               : Ix.Name := mkKindTag 58
def typeAscription          : Ix.Name := mkKindTag 59
def holeTerm                : Ix.Name := mkKindTag 60
def sorryTerm               : Ix.Name := mkKindTag 61
def sortTerm                : Ix.Name := mkKindTag 62
def propTerm                : Ix.Name := mkKindTag 63
def typeTerm                : Ix.Name := mkKindTag 64
def binOpTerm               : Ix.Name := mkKindTag 65
def unaryOpTerm             : Ix.Name := mkKindTag 66
def explicitTerm            : Ix.Name := mkKindTag 67
def antiquotTerm            : Ix.Name := mkKindTag 137
def macroCall               : Ix.Name := mkKindTag 138
def levelLit                : Ix.Name := mkKindTag 68
def levelAdd                : Ix.Name := mkKindTag 69
def levelMax                : Ix.Name := mkKindTag 70
def levelIMax               : Ix.Name := mkKindTag 71

-- Tactics & Structured Proofs
def byTactic                : Ix.Name := mkKindTag 72
def tacticSeq               : Ix.Name := mkKindTag 73
def tacticIntro             : Ix.Name := mkKindTag 74
def tacticExact             : Ix.Name := mkKindTag 75
def tacticApply             : Ix.Name := mkKindTag 76
def tacticRefine            : Ix.Name := mkKindTag 77
def tacticRfl               : Ix.Name := mkKindTag 78
def tacticRw                : Ix.Name := mkKindTag 79
def tacticRwRule            : Ix.Name := mkKindTag 80
def tacticCases             : Ix.Name := mkKindTag 81
def tacticInduction         : Ix.Name := mkKindTag 82
def tacticAlt               : Ix.Name := mkKindTag 83
def tacticHave              : Ix.Name := mkKindTag 84
def tacticLet               : Ix.Name := mkKindTag 85
def tacticChange            : Ix.Name := mkKindTag 86
def tacticConstructor       : Ix.Name := mkKindTag 87
def tacticSimp              : Ix.Name := mkKindTag 88
def tacticDecide            : Ix.Name := mkKindTag 89
def tacticAssumption        : Ix.Name := mkKindTag 90
def tacticSorry             : Ix.Name := mkKindTag 91
def tacticAndThen           : Ix.Name := mkKindTag 92
def tacticFocus             : Ix.Name := mkKindTag 93
def tacticCase              : Ix.Name := mkKindTag 94
def tacticParen             : Ix.Name := mkKindTag 95
def tacticFirst             : Ix.Name := mkKindTag 96
def tacticTry               : Ix.Name := mkKindTag 97
def tacticRepeat            : Ix.Name := mkKindTag 98
def tacticAllGoals          : Ix.Name := mkKindTag 99
def tacticAnyGoals          : Ix.Name := mkKindTag 100
def tacticShow              : Ix.Name := mkKindTag 101
def tacticLeft              : Ix.Name := mkKindTag 102
def tacticRight             : Ix.Name := mkKindTag 103
def tacticSplit             : Ix.Name := mkKindTag 104
def tacticExists            : Ix.Name := mkKindTag 105
def tacticSymm              : Ix.Name := mkKindTag 106
def tacticTrans             : Ix.Name := mkKindTag 107
def tacticCongr             : Ix.Name := mkKindTag 108
def tacticFunext            : Ix.Name := mkKindTag 109
def tacticExt               : Ix.Name := mkKindTag 110
def tacticDSimp             : Ix.Name := mkKindTag 111
def tacticTrivial           : Ix.Name := mkKindTag 112
def tacticContradiction     : Ix.Name := mkKindTag 113
def tacticExfalso           : Ix.Name := mkKindTag 114
def tacticDone              : Ix.Name := mkKindTag 115
-- Wave 1 & 3: Calc, Recursive Destructuring (`rcases`/`obtain`/`rintro`), Context/Classical, & Decision Tactics
def calcTerm                : Ix.Name := mkKindTag 118
def calcStep                : Ix.Name := mkKindTag 119
def tacticCalc              : Ix.Name := mkKindTag 120
def rcasesPatWildcard       : Ix.Name := mkKindTag 121
def rcasesPatIdent          : Ix.Name := mkKindTag 122
def rcasesPatRfl            : Ix.Name := mkKindTag 123
def rcasesPatTuple          : Ix.Name := mkKindTag 124
def rcasesPatAlt            : Ix.Name := mkKindTag 125
def tacticRintro            : Ix.Name := mkKindTag 126
def tacticRcases            : Ix.Name := mkKindTag 127
def tacticObtain            : Ix.Name := mkKindTag 128
def tacticSuffices          : Ix.Name := mkKindTag 129
def tacticSpecialize        : Ix.Name := mkKindTag 130
def tacticClear             : Ix.Name := mkKindTag 131
def tacticRevert            : Ix.Name := mkKindTag 132
def tacticGeneralize        : Ix.Name := mkKindTag 133
def tacticSubst             : Ix.Name := mkKindTag 134
def tacticByCases           : Ix.Name := mkKindTag 135
def tacticByContra          : Ix.Name := mkKindTag 136
def tacticNormNum           : Ix.Name := mkKindTag 139
def tacticRing              : Ix.Name := mkKindTag 140
def tacticOmega             : Ix.Name := mkKindTag 141

end SyntaxKind

namespace SyntaxKindF

@[inline] def mkKindTag (tag : Nat) : FName :=
  FName.num .anon tag

def nullKind                : FName := mkKindTag 1
def missingKind             : FName := mkKindTag 2
def identKind               : FName := mkKindTag 3

-- Module & top-level commands
def moduleKind              : FName := mkKindTag 4
def headerKind              : FName := mkKindTag 5
def importDecl              : FName := mkKindTag 6
def hashImport              : FName := mkKindTag 7
def buildMapDecl            : FName := mkKindTag 8
def namespaceDecl           : FName := mkKindTag 9
def sectionDecl             : FName := mkKindTag 10
def endDecl                 : FName := mkKindTag 11
def openDecl                : FName := mkKindTag 12
def variableDecl            : FName := mkKindTag 13
def universeDecl            : FName := mkKindTag 14
def mutualDecl              : FName := mkKindTag 15
def mergeConflictDecl       : FName := mkKindTag 116
def mergeArm                : FName := mkKindTag 117
def defDecl                 : FName := mkKindTag 16
def abbrevDecl              : FName := mkKindTag 17
def theoremDecl             : FName := mkKindTag 18
def axiomDecl               : FName := mkKindTag 19
def opaqueDecl              : FName := mkKindTag 20
def instanceDecl            : FName := mkKindTag 21
def inductiveDecl           : FName := mkKindTag 22
def structureDecl           : FName := mkKindTag 23
def classDecl               : FName := mkKindTag 24
def ctorDecl                : FName := mkKindTag 25
def fieldDecl               : FName := mkKindTag 26
def notationDecl            : FName := mkKindTag 27
def macroDecl               : FName := mkKindTag 28
def modifiersKind           : FName := mkKindTag 29
def univParamsKind          : FName := mkKindTag 30

-- Substructural contract nodes
def binderPrefix            : FName := mkKindTag 31
def valuePrefix             : FName := mkKindTag 32
def explicitBinder          : FName := mkKindTag 33
def implicitBinder          : FName := mkKindTag 34
def strictImplicitBinder    : FName := mkKindTag 35
def instBinder              : FName := mkKindTag 36

-- Terms & Universe Levels
def hashRef                 : FName := mkKindTag 37
def numLit                  : FName := mkKindTag 38
def strLit                  : FName := mkKindTag 39
def charLit                 : FName := mkKindTag 40
def appTerm                 : FName := mkKindTag 41
def arrowTerm               : FName := mkKindTag 42
def forallTerm              : FName := mkKindTag 43
def funTerm                 : FName := mkKindTag 44
def letTerm                 : FName := mkKindTag 45
def letBorrowTerm           : FName := mkKindTag 46
def letRecTerm              : FName := mkKindTag 47
def haveTerm                : FName := mkKindTag 48
def ifTerm                  : FName := mkKindTag 49
def matchTerm               : FName := mkKindTag 50
def matchAlt                : FName := mkKindTag 51
def projTerm                : FName := mkKindTag 52
def anonCtor                : FName := mkKindTag 53
def structInst              : FName := mkKindTag 54
def structFieldAssign       : FName := mkKindTag 55
def listLit                 : FName := mkKindTag 56
def tupleTerm               : FName := mkKindTag 57
def parenTerm               : FName := mkKindTag 58
def typeAscription          : FName := mkKindTag 59
def holeTerm                : FName := mkKindTag 60
def sorryTerm               : FName := mkKindTag 61
def sortTerm                : FName := mkKindTag 62
def propTerm                : FName := mkKindTag 63
def typeTerm                : FName := mkKindTag 64
def binOpTerm               : FName := mkKindTag 65
def unaryOpTerm             : FName := mkKindTag 66
def explicitTerm            : FName := mkKindTag 67
def antiquotTerm            : FName := mkKindTag 137
def macroCall               : FName := mkKindTag 138
def levelLit                : FName := mkKindTag 68
def levelAdd                : FName := mkKindTag 69
def levelMax                : FName := mkKindTag 70
def levelIMax               : FName := mkKindTag 71

-- Tactics & Structured Proofs
def byTactic                : FName := mkKindTag 72
def tacticSeq               : FName := mkKindTag 73
def tacticIntro             : FName := mkKindTag 74
def tacticExact             : FName := mkKindTag 75
def tacticApply             : FName := mkKindTag 76
def tacticRefine            : FName := mkKindTag 77
def tacticRfl               : FName := mkKindTag 78
def tacticRw                : FName := mkKindTag 79
def tacticRwRule            : FName := mkKindTag 80
def tacticCases             : FName := mkKindTag 81
def tacticInduction         : FName := mkKindTag 82
def tacticAlt               : FName := mkKindTag 83
def tacticHave              : FName := mkKindTag 84
def tacticLet               : FName := mkKindTag 85
def tacticChange            : FName := mkKindTag 86
def tacticConstructor       : FName := mkKindTag 87
def tacticSimp              : FName := mkKindTag 88
def tacticDecide            : FName := mkKindTag 89
def tacticAssumption        : FName := mkKindTag 90
def tacticSorry             : FName := mkKindTag 91
def tacticAndThen           : FName := mkKindTag 92
def tacticFocus             : FName := mkKindTag 93
def tacticCase              : FName := mkKindTag 94
def tacticParen             : FName := mkKindTag 95
def tacticFirst             : FName := mkKindTag 96
def tacticTry               : FName := mkKindTag 97
def tacticRepeat            : FName := mkKindTag 98
def tacticAllGoals          : FName := mkKindTag 99
def tacticAnyGoals          : FName := mkKindTag 100
def tacticShow              : FName := mkKindTag 101
def tacticLeft              : FName := mkKindTag 102
def tacticRight             : FName := mkKindTag 103
def tacticSplit             : FName := mkKindTag 104
def tacticExists            : FName := mkKindTag 105
def tacticSymm              : FName := mkKindTag 106
def tacticTrans             : FName := mkKindTag 107
def tacticCongr             : FName := mkKindTag 108
def tacticFunext            : FName := mkKindTag 109
def tacticExt               : FName := mkKindTag 110
def tacticDSimp             : FName := mkKindTag 111
def tacticTrivial           : FName := mkKindTag 112
def tacticContradiction     : FName := mkKindTag 113
def tacticExfalso           : FName := mkKindTag 114
def tacticDone              : FName := mkKindTag 115
-- Wave 1 & 3: Calc, Recursive Destructuring (`rcases`/`obtain`/`rintro`), Context/Classical, & Decision Tactics
def calcTerm                : FName := mkKindTag 118
def calcStep                : FName := mkKindTag 119
def tacticCalc              : FName := mkKindTag 120
def rcasesPatWildcard       : FName := mkKindTag 121
def rcasesPatIdent          : FName := mkKindTag 122
def rcasesPatRfl            : FName := mkKindTag 123
def rcasesPatTuple          : FName := mkKindTag 124
def rcasesPatAlt            : FName := mkKindTag 125
def tacticRintro            : FName := mkKindTag 126
def tacticRcases            : FName := mkKindTag 127
def tacticObtain            : FName := mkKindTag 128
def tacticSuffices          : FName := mkKindTag 129
def tacticSpecialize        : FName := mkKindTag 130
def tacticClear             : FName := mkKindTag 131
def tacticRevert            : FName := mkKindTag 132
def tacticGeneralize        : FName := mkKindTag 133
def tacticSubst             : FName := mkKindTag 134
def tacticByCases           : FName := mkKindTag 135
def tacticByContra          : FName := mkKindTag 136
def tacticNormNum           : FName := mkKindTag 139
def tacticRing              : FName := mkKindTag 140
def tacticOmega             : FName := mkKindTag 141

end SyntaxKindF

/-! ## `Ix.SourceInfo` & `Ix.Syntax` Helpers -/

namespace SourceInfo

def startPos? : Ix.SourceInfo → Option Nat
  | .original _ pos _ _  => some pos
  | .synthetic pos _ _   => some pos
  | .none                => none

def endPos? : Ix.SourceInfo → Option Nat
  | .original _ _ _ pos  => some pos
  | .synthetic _ pos _   => some pos
  | .none                => none

end SourceInfo

/-! ## Non-Nested Concrete Syntax Tree (`Stx`)

Single-inductive concrete syntax tree storing child lists via `.snil`/`.scons`
so `IxCC` compiles every match to an unboxed `case` with zero nested-recursor
(`S25`) or `Array` overhead. Converts cleanly to/from `Ix.Syntax` at the host
boundary. -/

inductive Stx where
  | missing
  | node (info : FSourceInfo) (kind : FName) (args : Stx)
  | atom (info : FSourceInfo) (val : Sym)
  | ident (info : FSourceInfo) (rawVal : Sym) (val : FName)
  | snil
  | scons (head : Stx) (tail : Stx)
  deriving BEq, Repr, Inhabited

namespace Stx

def ofList : List Stx → Stx
  | [] => .snil
  | x :: xs => .scons x (ofList xs)

def ofArray (xs : Array Stx) : Stx :=
  ofList xs.toList

def toList : Stx → List Stx
  | .scons h t => h :: toList t
  | _ => []

def toArray (s : Stx) : Array Stx :=
  Array.mk (toList s)

def sizeAux : Stx → Nat → Nat
  | .scons _ t, acc => sizeAux t (acc + 1)
  | _, acc => acc

def size (s : Stx) : Nat :=
  sizeAux s 0

/-- Total node count of a `Stx` tree (counting `.node` children as well as `.scons` spines).
    Used to bound Pass-1 command processing so modules with > 64 commands never truncate. -/
def totalNodesAux : Stx → Nat → Nat
  | .scons h t, acc => totalNodesAux t (totalNodesAux h (acc + 1))
  | .node _ _ args, acc => totalNodesAux args (acc + 1)
  | _, acc => acc + 1

def totalNodes (s : Stx) : Nat :=
  totalNodesAux s 0

def isEmpty : Stx → Bool
  | .scons _ _ => false
  | _ => true

def getD : Stx → Nat → Stx → Stx
  | .scons h _, 0, _ => h
  | .scons _ t, k + 1, d => getD t k d
  | _, _, d => d

def get? : Stx → Nat → Option Stx
  | .scons h _, 0 => some h
  | .scons _ t, k + 1 => get? t k
  | _, _ => none

instance : GetElem? Stx Nat Stx (fun s i => i < s.size) where
  getElem s i _ := s.getD i .missing
  getElem? s i := s.get? i
  getElem! s i := s.getD i .missing

def any (s : Stx) (p : Stx → Bool) : Bool :=
  match s with
  | .scons h t => if p h then true else any t p
  | _ => false

def all (s : Stx) (p : Stx → Bool) : Bool :=
  match s with
  | .scons h t => if p h then all t p else false
  | _ => true

def foldl {α : Type} (f : α → Stx → α) (init : α) : Stx → α
  | .scons h t => foldl f (f init h) t
  | _ => init

def map (f : Stx → Stx) : Stx → Stx
  | .scons h t => .scons (f h) (map f t)
  | _ => .snil

def findSome? {α : Type} (f : Stx → Option α) : Stx → Option α
  | .scons h t =>
    match f h with
    | some a => some a
    | none => findSome? f t
  | _ => none

def push (s : Stx) (x : Stx) : Stx :=
  match s with
  | .scons h t => .scons h (push t x)
  | _ => .scons x .snil

def filter (p : Stx → Bool) : Stx → Stx
  | .scons h t => if p h then .scons h (filter p t) else filter p t
  | _ => .snil

/-- First-order list slice `[start, stop)` without `Array.extract`. -/
def listTakeCount {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: listTakeCount n xs

def listDropCount {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _, [] => []
  | n + 1, _ :: xs => listDropCount n xs

def arraySlice {α : Type} (a : Array α) (start stop : Nat) : Array α :=
  if stop <= start then #[]
  else Array.mk (listTakeCount (stop - start) (listDropCount start a.toList))

def extract (s : Stx) (start stop : Nat) : Array Stx :=
  arraySlice (toArray s) start stop

def toIxSyntax : Stx → Ix.Syntax
  | .missing => .missing
  | .atom info val => .atom info.toIxSourceInfo (Sym.toString val)
  | .ident info rawVal val =>
    let rawStr := Sym.toString rawVal
    .ident info.toIxSourceInfo ⟨rawStr, 0, rawStr.utf8ByteSize⟩ (FName.toIxName val) #[]
  | .node info kind args => .node info.toIxSourceInfo (FName.toIxName kind) (Array.mk (toIxSyntaxList args))
  | .snil | .scons .. => .missing
where
  toIxSyntaxList : Stx → List Ix.Syntax
    | .scons h t => toIxSyntax h :: toIxSyntaxList t
    | _ => []

def ofIxSyntax (fuel : Nat := 1024) : Ix.Syntax → Stx
  | .missing => .missing
  | .atom info val => .atom (FSourceInfo.ofIxSourceInfo info) (Sym.ofString val)
  | .ident info rawVal val _ =>
    .ident (FSourceInfo.ofIxSourceInfo info) (Sym.ofString rawVal.str) (FName.ofIxName val)
  | .node info kind args =>
    let fi := FSourceInfo.ofIxSourceInfo info
    let fk := FName.ofIxName kind
    match fuel with
    | 0 => .node fi fk .snil
    | f + 1 => .node fi fk (ofList (args.toList.map (ofIxSyntax f)))

end Stx

namespace Syntax

/-! ### Native Circuit Constructors & Accessors (Zero `String` / Zero `Ix.Name`!) -/

@[inline] def mkAtomF (info : FSourceInfo) (val : Sym) : Stx :=
  .atom info val

@[inline] def mkSimpleAtomF (val : Sym) : Stx :=
  .atom .none val

@[inline] def mkIdentF (info : FSourceInfo) (rawVal : Sym) (val : FName) : Stx :=
  .ident info rawVal val

@[inline] def mkSimpleIdentF (val : FName) : Stx :=
  .ident .none (FName.toSym val) val

@[inline] def mkNodeF (kind : FName) (args : Stx) (info : FSourceInfo := .none) : Stx :=
  .node info kind args

@[inline] def mkNodeListF (kind : FName) (args : List Stx) (info : FSourceInfo := .none) : Stx :=
  .node info kind (Stx.ofList args)

@[inline] def mkNullNodeF (args : Stx := .snil) : Stx :=
  .node .none SyntaxKindF.nullKind args

def getKindF : Stx → FName
  | .missing          => SyntaxKindF.missingKind
  | .node _ kind _    => kind
  | .atom _ v         => FName.simple v
  | .ident _ _ _      => SyntaxKindF.identKind
  | .snil | .scons .. => SyntaxKindF.missingKind

@[inline] def isOfKindF (stx : Stx) (k : FName) : Bool :=
  FName.beq (getKindF stx) k

def getIdF : Stx → FName
  | .ident _ _ val => val
  | _              => .anon

def getAtomSym : Stx → Sym
  | .atom _ val => val
  | _           => .nil

def getHeadInfoF? : Nat → Stx → Option FSourceInfo
  | 0, _ => none
  | fuel + 1, stx =>
    match stx with
    | .missing => none
    | .atom info _ => some info
    | .ident info _ _ => some info
    | .node info _ args =>
      match info with
      | .none => getHeadInfoFList? fuel args
      | _ => some info
    | .snil | .scons .. => none
where
  getHeadInfoFList? : Nat → Stx → Option FSourceInfo
    | fuel, .scons h t =>
      match getHeadInfoF? fuel h with
      | some i => some i
      | none => getHeadInfoFList? fuel t
    | _, _ => none

/-! ### Legacy `Ix.Name` / `String` Bridges (For Elab / Format / Merge Host Boundary) -/

def mkAtom (info : Ix.SourceInfo) (val : String) : Stx :=
  .atom (FSourceInfo.ofIxSourceInfo info) (Sym.ofString val)

def mkSimpleAtom (val : String) : Stx :=
  .atom .none (Sym.ofString val)

def mkIdent (info : Ix.SourceInfo) (rawVal : Ix.Substring) (val : Ix.Name) : Stx :=
  .ident (FSourceInfo.ofIxSourceInfo info) (Sym.ofString rawVal.str) (FName.ofIxName val)

def mkSimpleIdent (val : Ix.Name) : Stx :=
  let fn := FName.ofIxName val
  .ident .none (FName.toSym fn) fn

def mkNode (kind : Ix.Name) (args : Array Stx) (info : Ix.SourceInfo := .none) : Stx :=
  .node (FSourceInfo.ofIxSourceInfo info) (FName.ofIxName kind) (Stx.ofArray args)

def mkNodeList (kind : Ix.Name) (args : List Stx) (info : Ix.SourceInfo := .none) : Stx :=
  .node (FSourceInfo.ofIxSourceInfo info) (FName.ofIxName kind) (Stx.ofList args)

def mkNullNode (args : Array Stx := #[]) : Stx :=
  .node .none SyntaxKindF.nullKind (Stx.ofArray args)

def getKind : Stx → Ix.Name
  | .missing          => SyntaxKind.missingKind
  | .node _ kind _    => FName.toIxName kind
  | .atom _ v         => Name.simple (Sym.toString v)
  | .ident _ _ _      => SyntaxKind.identKind
  | .snil | .scons .. => SyntaxKind.missingKind

def isOfKind (stx : Stx) (k : Ix.Name) : Bool :=
  getKind stx == k

def isMissing : Stx → Bool
  | .missing => true
  | _        => false

def getArgs : Stx → Array Stx
  | .node _ _ args => args.toArray
  | _              => #[]

def getArgsStx : Stx → Stx
  | .node _ _ args => args
  | _              => .snil

def getNumArgs (stx : Stx) : Nat :=
  (getArgsStx stx).size

/-- Proof-free `List` element lookup with default for kernel reduction. -/
def listGetD : List α → Nat → α → α
  | [], _, d            => d
  | x :: _, 0, _        => x
  | _ :: rest, k + 1, d => listGetD rest k d

/-- Proof-free `List` optional element lookup for kernel reduction. -/
def listGet? : List α → Nat → Option α
  | [], _            => none
  | x :: _, 0        => some x
  | _ :: rest, k + 1 => listGet? rest k

def getArg (stx : Stx) (i : Nat) : Stx :=
  (getArgsStx stx).getD i .missing

def isNone : Stx → Bool
  | .node _ kind .snil => FName.beq kind SyntaxKindF.nullKind
  | _                  => false

def getOptional? (stx : Stx) : Option Stx :=
  if isOfKindF stx SyntaxKindF.nullKind then
    (getArgsStx stx).get? 0
  else
    none

def getId : Stx → Ix.Name
  | .ident _ _ val => FName.toIxName val
  | _              => Name.mkAnon

def getAtomVal : Stx → String
  | .atom _ val => Sym.toString val
  | _           => str% ""

def getHeadInfo? (fuel : Nat := 128) (stx : Stx) : Option Ix.SourceInfo :=
  match getHeadInfoF? fuel stx with
  | some fi => some (FSourceInfo.toIxSourceInfo fi)
  | none => none

def getPos? (stx : Stx) : Option Nat :=
  match getHeadInfoF? 128 stx with
  | some info => FSourceInfo.startPos? info
  | none => none

/-- Pretty-print a `Stx` tree for debugging and tests (fuel-bounded). -/
def format (fuel : Nat := 256) (stx : Stx) : String :=
  match fuel with
  | 0 => "..."
  | fuel + 1 =>
    match stx with
    | .missing => "<missing>"
    | .atom _ val => reprStr (Sym.toString val)
    | .ident _ _ val => s!"`{Name.toStringTotal (FName.toIxName val)}"
    | .node _ kind args =>
      let kStr := Name.toStringTotal (FName.toIxName kind)
      if args.isEmpty then
        s!"({kStr})"
      else
        let childStrs := args.toList.map (format fuel)
        s!"({kStr} {strIntercalatePure " " childStrs})"
    | .snil | .scons .. => "<list>"

end Syntax

end Ix.Frontend
