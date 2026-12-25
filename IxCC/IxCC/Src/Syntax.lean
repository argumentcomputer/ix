import IxCC.Ixon.V3.Const
import IxCC.Src.Level
import IxCC.Src.NatMap
import IxCC.Src.Word
import IxCC.Src.ArraySpec

/-! # Src syntax

The first IR of the rebuilt pipeline: the resolved, table-free reading of an Ixon closure the certified kernel accepted,
with the relevance annotation written into its binders, arguments and
lets, and the evaluation modes that `Src.Lazify` sets.

Relevance is level-exact (D18): every annotated position carries a `Rel`
whose `proof` class holds under a zero condition over the constant's universe
parameters (`Src.Level`), so sort-polymorphic code is irrelevant exactly at
the instances where its position is a proof.

Constants are numbered densely (`CId`) by ingress; each entry keeps its source
identity (`CRef`, Ix.Kernel's `ConstRef` shape) and its v3 address. Src is not
content-addressed. Modes are carried exactly and never read by the
semantics (D16).

The program, its table and its declarations are kernel-evaluable data (D17): persistent `NatMap`s
over `CId` and lists, never arrays or hash maps, so the recheck path reads them by structural
recursion. -/

namespace IxCC.Src

open IxCC.Ixon

/-- Source identity of a constant: a member of a (possibly singleton) block,
or a constructor of an inductive member. -/
inductive CRef where
  | member (block : Address) (i : Nat)
  | ctor (block : Address) (i c : Nat)
  deriving BEq, Hashable, Repr, Inhabited

/-- Dense constant index into `Program.consts`, fixed by ingress. -/
abbrev CId := Nat

/-- Evaluation mode of an argument where it is relevant: `byName` comes only
from `Src.Lazify`. Any assignment preserves meaning. Whether the argument is
relevant at all is its `Rel`. -/
inductive Mode where
  | strict
  | byName
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

/-- Relevance class of a binder, argument, let or constructor field, level-exact (D18): `proof when`
is a proof exactly where `when` holds and relevant elsewhere (`proof .never` is written `rel`); a
`type` is irrelevant at every instance. -/
inductive Rel where
  | rel
  | proof (when : PropWhen)
  | type
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace Rel

/-- A proof at every instance. -/
def prf : Rel := .proof .always

/-- When the position is irrelevant. -/
def irrWhen : Rel → PropWhen
  | .rel => .never
  | .proof w => w
  | .type => .always

/-- Irrelevant at concrete levels (SrcEval). -/
def irrAt (ls : Levels) (r : Rel) : Bool := r.irrWhen.holds ls

/-- Irrelevant at a profile (the checker, `Admit`, erasure). -/
def irrP (prof : Profile) (r : Rel) : Bool := r.irrWhen.holdsP prof

/-- Irrelevant at every instance: never evaluated, never annotated inside. -/
def alwaysIrr (r : Rel) : Bool := r.irrWhen == .always

end Rel

structure Binder where
  /-- Written Ixon v5 mode (`input : BinderMode` and arrow `result : ResultMode`):
  read by relevance (`isErased`), table transport, specialisation (`isUnique`),
  ownership (`zeroRcBinder`), and RC production. -/
  mode : V3.AllMode := {}
  /-- Untrusted relevance annotation of the parameter. -/
  rel : Rel := .rel
  /-- When this λ is a proof (the A1 guard): the zero condition of its
  codomain's sort. -/
  propWhen : PropWhen := .never
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace Binder

def binderMode (b : Binder) : V3.BinderMode := b.mode.input
def resultMode (b : Binder) : V3.ResultMode := b.mode.result
def usage (b : Binder) : V3.Usage := b.mode.usage
def isUnique (b : Binder) : Bool := b.mode.isUnique
def isBorrowed (b : Binder) : Bool := b.mode.isBorrowed
def isErased (b : Binder) : Bool := b.mode.isErased
def isDefault (b : Binder) : Bool := b.mode.isDefault

end Binder

inductive Term where
  | var (i : Nat)
  | sort (u : Univ)
  | const (c : CId) (us : List Univ)
  /-- `a` is irrelevant where `r` is; elsewhere it is passed by `m`. -/
  | app (f a : Term) (m : Mode) (r : Rel)
  | lam (b : Binder) (dom body : Term)
  | pi (b : Binder) (dom cod : Term)
  | letE (nonDep : Bool) (letMode : V3.LetMode) (r : Rel) (ty val body : Term)
  | proj (s : CId) (field : Nat) (e : Term)
  | natLit (n : Nat)
  /-- A valid UTF-8 string literal (stage S only; declined before K4). -/
  | strLit (s : String)
  deriving BEq, Repr, Inhabited, Hashable

/-- The proof ingress stores (as `Shared.ofTerm Term.unreadProof`) for a theorem
it reads by its statement (`Program.byStatement`): `Sort 0`, which is no proof
of an equation (its type is `Sort 1`). It stands for a proof that is not in the
program; the theorem is recorded in `Program.byStatement`, and every consumer
that could take a theorem's proof either never takes one (SrcEval, erasure, the
annotator: a theorem is never a runtime term) or refuses a theorem recorded
there. -/
def Term.unreadProof : Term := .sort .zero

/-- `k l`, with `l` brought to a constructor first: a list accumulator threaded through `k`
is evaluated as it is built, not left as a chain of pending calls for the kernel to unwind. -/
def forceThen (l : List CId) (k : List CId → List CId) : List CId :=
  match l with
  | [] => k []
  | x :: xs => k (x :: xs)

theorem forceThen_eq (l : List CId) (k : List CId → List CId) : forceThen l k = k l := by
  cases l <;> rfl

/-- A term of a shared table (`Shared`): `Term`'s nodes plus `ref i`, which stands for
entry `i` of the table, pasted literally (no shifting, as an Ixon `share`). -/
inductive STerm where
  | var (i : Nat)
  | sort (u : Univ)
  | const (c : CId) (us : List Univ)
  | app (f a : STerm) (m : Mode) (r : Rel)
  | lam (b : Binder) (dom body : STerm)
  | pi (b : Binder) (dom cod : STerm)
  | letE (nonDep : Bool) (letMode : V3.LetMode) (r : Rel) (ty val body : STerm)
  | proj (s : CId) (field : Nat) (e : STerm)
  | natLit (n : Nat)
  | strLit (s : String)
  | ref (i : Nat)
  deriving Repr, Inhabited

namespace STerm

/-- The term `t` stands for, entry `i` being `env.get? i` (a missing entry is
`Term.unreadProof`, which mentions no constant). -/
def expand (env : NatMap Term) : STerm → Term
  | .var i => .var i
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a m r => .app (f.expand env) (a.expand env) m r
  | .lam b d t => .lam b (d.expand env) (t.expand env)
  | .pi b d t => .pi b (d.expand env) (t.expand env)
  | .letE n lm r t v b => .letE n lm r (t.expand env) (v.expand env) (b.expand env)
  | .proj s i e => .proj s i (e.expand env)
  | .natLit n => .natLit n
  | .strLit s => .strLit s
  | .ref i => (env.get? i).getD Term.unreadProof

/-- `t` as a shared term with no `ref`. -/
def ofTerm : Term → STerm
  | .var i => .var i
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a m r => .app (ofTerm f) (ofTerm a) m r
  | .lam b d t => .lam b (ofTerm d) (ofTerm t)
  | .pi b d t => .pi b (ofTerm d) (ofTerm t)
  | .letE n lm r t v b => .letE n lm r (ofTerm t) (ofTerm v) (ofTerm b)
  | .proj s i e => .proj s i (ofTerm e)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

/-- Whether constant `c` occurs in `t` itself (not behind a `ref`). -/
def mentions (c : CId) : STerm → Bool
  | .const d _ => c == d
  | .app f a _ _ => f.mentions c || a.mentions c
  | .lam _ d t | .pi _ d t => d.mentions c || t.mentions c
  | .letE _ _ _ t v b => t.mentions c || v.mentions c || b.mentions c
  | .proj s _ e => s == c || e.mentions c
  | _ => false

/-- Whether every `ref` in `t` is below `n`. -/
def refsBelow (n : Nat) : STerm → Bool
  | .app f a _ _ => f.refsBelow n && a.refsBelow n
  | .lam _ d t | .pi _ d t => d.refsBelow n && t.refsBelow n
  | .letE _ _ _ t v b => t.refsBelow n && v.refsBelow n && b.refsBelow n
  | .proj _ _ e => e.refsBelow n
  | .ref i => decide (i < n)
  | _ => true

/-- The constants `t` itself mentions, added to `acc` (each once; structural, one visit per node). -/
def consts : STerm → List CId → List CId
  | .const c _, acc => if acc.contains c then acc else c :: acc
  | .app f a _ _, acc => forceThen (f.consts acc) fun acc => a.consts acc
  | .lam _ d t, acc | .pi _ d t, acc => forceThen (d.consts acc) fun acc => t.consts acc
  | .letE _ _ _ t v b, acc =>
    forceThen (t.consts acc) fun acc => forceThen (v.consts acc) fun acc => b.consts acc
  | .proj s _ e, acc => e.consts (if acc.contains s then acc else s :: acc)
  | _, acc => acc

end STerm

/-- A term with sharing: `entries[i]` may refer (`STerm.ref`) only to entries below `i`, and
`root` to any entry. Its term is `expand`; a reference at or above its own entry's index
expands to `Term.unreadProof`, and `wellScoped` detects one. -/
structure Shared where
  entries : List STerm := []
  root : STerm := .sort .zero
  deriving Repr, Inhabited

namespace Shared

/-- The expanded entries from index `n` on, given those below `n` in `env`. -/
def expandFrom : List STerm → Nat → NatMap Term → NatMap Term
  | [], _, env => env
  | e :: es, n, env => expandFrom es (n + 1) (env.insert n (e.expand env))

/-- The expanded entries (each built once, from the ones below it). -/
def env (s : Shared) : NatMap Term := expandFrom s.entries 0 .leaf

/-- The term `s` stands for. -/
def expand (s : Shared) : Term := s.root.expand s.env

/-- Every `ref` of entry `i` is below `i`, and the root's below the entry count. -/
def wellScoped (s : Shared) : Bool :=
  go s.entries 0 && s.root.refsBelow s.entries.length
where
  go : List STerm → Nat → Bool
    | [], _ => true
    | e :: es, n => e.refsBelow n && go es (n + 1)

/-- The constants of the entries and the root, each stored node visited once. -/
def consts (s : Shared) : List CId :=
  go s.entries (s.root.consts [])
where
  go : List STerm → List CId → List CId
    | [], acc => acc
    | e :: es, acc => forceThen (e.consts acc) fun acc => go es acc

/-- A term without sharing. -/
def ofTerm (t : Term) : Shared := { root := STerm.ofTerm t }

end Shared

/-- One recursor rule: `rhs = λ ps motives minors fields. …`, selected by
`ctor` (constructor index `rules[j]` of the major inductive). -/
structure Rule where
  ctor : CId
  fields : Nat
  rhs : Term
  deriving BEq, Repr, Inhabited

inductive Decl where
  | defn (kind : DefKind) (safety : DefinitionSafety) (lvls : Nat) (type value : Term)
  | induct (safe : Bool) (lvls params indices : Nat) (type : Term) (ctors : List CId)
  | ctor (safe : Bool) (lvls : Nat) (ind : CId) (cidx params fields : Nat) (type : Term)
  | recr (safe k : Bool) (lvls params motives minors indices : Nat) (ind : CId)
      (rules : List Rule) (type : Term)
  | quot (kind : QuotKind) (lvls : Nat) (type : Term)
  | axio (safe : Bool) (lvls : Nat) (type : Term)
  /-- A theorem: its statement, and its proof with sharing (`Shared`). A theorem read by its
  statement only (`Program.byStatement`) has the proof `Shared.ofTerm Term.unreadProof`. -/
  | thm (safety : DefinitionSafety) (lvls : Nat) (type : Term) (proof : Shared)
  deriving Repr, Inhabited

namespace Decl

def type : Decl → Term
  | .defn _ _ _ type _ | .induct _ _ _ _ type _ | .ctor _ _ _ _ _ _ type
  | .recr _ _ _ _ _ _ _ _ _ type | .quot _ _ type | .axio _ _ type | .thm _ _ type _ => type

def lvls : Decl → Nat
  | .defn _ _ lvls .. | .induct _ lvls .. | .ctor _ lvls .. | .recr _ _ lvls ..
  | .quot _ lvls _ | .axio _ lvls _ | .thm _ lvls _ _ => lvls

/-- A theorem whose proof is the term `v`, without sharing. -/
def thmOfTerm (safety : DefinitionSafety) (lvls : Nat) (type v : Term) : Decl :=
  .thm safety lvls type (Shared.ofTerm v)

/-- Short kind label for diagnostics. -/
def kindName : Decl → String
  | .defn .defn .safe .. => "definition"
  | .defn .defn .unsaf .. => "unsafe definition"
  | .defn .defn .part .. => "partial definition"
  | .defn .opaq .. => "opaque"
  | .defn .thm .. => "definition of kind theorem"
  | .thm .. => "theorem"
  | .induct .. => "inductive"
  | .ctor .. => "constructor"
  | .recr .. => "recursor"
  | .quot .. => "quotient"
  | .axio .. => "axiom"

/-- Arity of a recursor spine: parameters, motives, minors, indices, major. -/
def recArity : Decl → Option Nat
  | .recr _ _ _ params motives minors indices .. =>
      some (params + motives + minors + indices + 1)
  | _ => none

end Decl

/-- A constant: its source identity, v3 address and resolved declaration. -/
structure ConstEntry where
  ref : CRef
  addr : Address
  decl : Decl
  deriving Repr, Inhabited

/-- Nat primitives with a native meaning. -/
inductive PrimOp where
  | add | sub | mul | div | mod | pow | gcd | beq | ble
  | land | lor | xor | shiftLeft | shiftRight | pred
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace PrimOp

def all : List PrimOp :=
  [.add, .sub, .mul, .div, .mod, .pow, .gcd, .beq, .ble,
   .land, .lor, .xor, .shiftLeft, .shiftRight, .pred]

def arity : PrimOp → Nat
  | .pred => 1
  | _ => 2

/-- Whether the result is a `Bool` rather than a `Nat`. -/
def isPredicate : PrimOp → Bool
  | .beq | .ble => true
  | _ => false

def name : PrimOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .mod => "mod"
  | .pow => "pow" | .gcd => "gcd" | .beq => "beq" | .ble => "ble" | .land => "land"
  | .lor => "lor" | .xor => "xor" | .shiftLeft => "shiftLeft"
  | .shiftRight => "shiftRight" | .pred => "pred"

end PrimOp

/-- How a reference is resolved; absent means its declaration's body. -/
inductive Resolve where
  | prim (op : PrimOp)
  /-- `us` are `g`'s levels over `f`'s parameters. -/
  | csimp (g : CId) (us : List Univ) (thm : CId)
  /-- `body = λ xs. rhs`, from the checked equation theorem. -/
  | eqn (thm : CId) (body : Term)
  /-- Key `T.casesOn`; `rec` is `T.rec`. -/
  | case (rec : CId)
  /-- A fixed-width word operation (stage W1, F6w): `op` at width `w`, its meaning the stored
  theorem `thm`, which states the operation on `UIntN.ofNat` words as `UIntN.ofNat` of a
  formula over `Nat`'s operations (`ofNat`'s: the bridge to the constructor tower). -/
  | word (w : Width) (op : WordOp) (thm : CId)
  /-- An `Array` primitive operation (F6a): `op`, its meaning the stored theorem `thm`. -/
  | array (op : ArrayOp) (thm : CId)
  /-- A 64-bit hardware limb primitive (`IxCC.Nat.LimbOps`, F6l): `op`, its meaning the
  stored theorem `thm` (`Src.Table.limbEqnType`). -/
  | limb (op : LimbOp) (thm : CId)
  deriving BEq, Repr, Inhabited

/-- Where a subsingleton recursor field comes from. -/
inductive FieldSrc where
  | index (i : Nat)
  | proof
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Derived recursor kind, per universe profile (D18): a
`subsingleton when` recursor is a subsingleton eliminator where `when` holds
(its inductive is a proposition there) and an ordinary one elsewhere; for
`PUnit.{u}.rec` it is `u = 0`, for `Eq.rec` always. -/
inductive RecKind where
  | ordinary
  | subsingleton (when : PropWhen) (fields : List FieldSrc)
  | empty
  deriving BEq, Repr, Inhabited

namespace RecKind

/-- The kind at concrete levels (a subsingleton kind whose condition fails
is ordinary). -/
def atLevels (ls : Levels) : RecKind → RecKind
  | .subsingleton w fs => if w.holds ls then .subsingleton w fs else .ordinary
  | k => k

/-- The kind at a profile. -/
def atProfile (prof : Profile) : RecKind → RecKind
  | .subsingleton w fs => if w.holdsP prof then .subsingleton w fs else .ordinary
  | k => k

/-- Whether an irrelevant major is allowed (subsingleton or empty). -/
def allowsIrrMajor : RecKind → Bool
  | .ordinary => false
  | _ => true

end RecKind

/-- A checked guess-and-verify entry for a subject function `f` (Phase 2.2 Tier-2
`guess f c θ [θc]`): its verified boolean checker `checker` (`c`), checked argument arity
`arity` (`k`), soundness/uniqueness theorem `thm` (`c xs y = true → y = f xs`), and optional
completeness theorem `comp?` (`c xs (f xs) = true`). -/
structure GuessEntry where
  checker : CId
  arity : Nat
  thm : CId
  comp? : Option CId := none
  deriving BEq, DecidableEq, Repr, Inhabited

/-- The checked unfolding table, keyed by `CId` (D17). -/
structure Table where
  resolve : NatMap Resolve := .leaf
  recKind : NatMap RecKind := .leaf
  /-- By-name arity of `lazy` constants, consumed by `Src.Lazify`. -/
  lazy : NatMap Nat := .leaf
  /-- Inliner hints for the middle end; no semantic effect. -/
  inline : NatSet := .leaf
  /-- D12 allowlist: opaques evaluated through their value (`Lean.opaqueId`). -/
  opaqueByValue : NatSet := .leaf
  /-- Phase 2.2 Tier-2 guess-and-verify entries (`guess f c θ [θc]`). -/
  guess : NatMap GuessEntry := .leaf
  deriving Repr, Inhabited

namespace Table

def resolveOf (t : Table) (c : CId) : Option Resolve := t.resolve.get? c
def recKindOf (t : Table) (c : CId) : Option RecKind := t.recKind.get? c
def lazyOf (t : Table) (c : CId) : Option Nat := t.lazy.get? c
def isInline (t : Table) (c : CId) : Bool := t.inline.contains c
def isOpaqueByValue (t : Table) (c : CId) : Bool := t.opaqueByValue.contains c
def guessOf (t : Table) (c : CId) : Option GuessEntry := t.guess.get? c

end Table

/-- Where the pinned identities are: each address as a 256-bit number, its 32
bytes read big-endian (`Src.Pinned.addrNat`), so that the recheck path compares
addresses with pins in the kernel (D17). An identity without a pin (`none`, or
an operation or axiom missing from its list) is absent from the program, as an
identity whose constant is missing from the closure is. Ingress takes the pins
from the role table the certified kernel admitted, through the stated mapping
from the kernel's roles (`KernelFront.pinsOfTable`); the fixed table
`Pins.fixed` is the default (`Src.Pinned`). -/
structure Pins where
  nat : Option Nat := none
  natZero : Option Nat := none
  natSucc : Option Nat := none
  natRec : Option Nat := none
  bool : Option Nat := none
  boolTrue : Option Nat := none
  boolFalse : Option Nat := none
  eq : Option Nat := none
  decIsFalse : Option Nat := none
  decIsTrue : Option Nat := none
  /-- The primitive operations that have a pin, with it. -/
  prims : List (PrimOp × Nat) := []
  /-- The standard axioms (`propext`, `Quot.sound`, `Classical.choice`). -/
  stdAxioms : List Nat := []
  /-- The D12 allowlist: opaques evaluated through their value (`Lean.opaqueId`). -/
  opaqueByValue : List Nat := []
  /-- `Nat.le` (the kernel's role `natLe`): the bound of a word's bridge (stage W1). -/
  natLe : Option Nat := none
  /-- Fixed-width words (stage W1), which no kernel role names, so always the fixed table's: per
  width the type `UIntN` and its constructor `UIntN.ofBitVec`, the inner constructors of a
  word's tower `BitVec.ofFin` and `Fin.mk`, and the primitive operations with their pins. -/
  wordTypes : List (Width × Nat) := []
  wordCtors : List (Width × Nat) := []
  bitVecOfFin : Option Nat := none
  finMk : Option Nat := none
  wordOps : List ((Width × WordOp) × Nat) := []
  /-- Constructors read and built by `Resolve.array` (F6a) and `Resolve.limb` (F6l):
  `Array.mk`, `List.nil`, `List.cons`, and `Prod.mk`. -/
  arrayMk : Option Nat := none
  listNil : Option Nat := none
  listCons : Option Nat := none
  prodMk : Option Nat := none
  /-- The constructors a string literal reads as (E9): `String.ofByteArray` and `ByteArray.mk`. -/
  stringOfByteArray : Option Nat := none
  byteArrayMk : Option Nat := none
  deriving Repr, Inhabited

namespace Pins

/-- The fixed table: the addresses of `fixtures/ixon-v4/primitives.tsv` and
`src-tables.tsv` (`Src.Pinned`'s rows, which `#guard`s tie to these numbers):
the default pins of a program built without ingress, and the allowlist's
address (`KernelFront.pinsOfTable`). -/
def fixed : Pins :=
  { nat := some 0xee5d424f6fbb5410ce82a4657c586ed8dc57eb2588947578636676e42ed0072b
    natZero := some 0x09851a0422a18822447d9785123b46be1d53f1a2d0137992fe16ae693cb3f07d
    natSucc := some 0x757ca9ddbbfdfcb939a42c164c435dede6d6d234279f89e1d13668f3ef4d891d
    natRec := some 0xa37d28a22a02cd33b3c87380f45c8990c95cce53f154ad332a9cb5f9b1638753
    bool := some 0x77db82d7052a606eaaf324893161d6989049ef4e0f393e2fe9edaf52f4225ed8
    boolTrue := some 0xef156463a527bfd236472e606b2ccddf73f4585195e365e0430ee3c20921d8cc
    boolFalse := some 0xa5fc856de635cfc40ab703eea51cb704dce6985fd7de921f94b8d635e9d3667f
    eq := some 0x9d3c7bcfcc8f1f1661bce87d371a5da0d5188c1bc05def21d4aa176138c91b10
    decIsFalse := some 0xf1fe3bef188e3a340b3ba29ae5ecdd265c970439e3993b5b3fb3bf8d85342663
    decIsTrue := some 0x23e3b904854e2f117770ac908a90ef0bdd50bf2ed11a6274b8c233db4cdb866f
    prims :=
      [ (.add, 0xa04e7e6b19f5e48dbb0b53dae24db5dcc1b1a98c8e97551db8fb4b5f4a14caa8),
        (.sub, 0xf8410bb7b91afaa0cb6f9162faeee2a682e98cde21acf19712380f4e9dbcbf00),
        (.mul, 0x7e736639472dcc920bdc54d8ff0255a4c03b3c05375eacf08814e341deebd331),
        (.div, 0x2f22b34c61096990d6ce6b2485b31ed9696feaae6902855de6116b6a58e90331),
        (.mod, 0xfdc3d6f24a0d4968b0e2bd5502a95a54506566a6d6f8bf5673b95b5278da8cdd),
        (.pow, 0x473d7239744c820ddb45b6ce56d0506734ba90e5699e985444fd7a6647e9b0a0),
        (.gcd, 0xf1286e3ceac7bf4afa1c95a2f70c69ffc0667295035661b9be57ed6f0b08babb),
        (.beq, 0xdd0668fbe8c2b2a2260e95da62a2bea5df42c670a3e95ccffea03c3a7ffdc1c2),
        (.ble, 0xa939cc7925834d04a7ced860c5c44484231c9f5c44728d83d55f19c08037f3b4),
        (.land, 0xa4f25748d7376a55ce31462ae4ad90ac33181a6000b9908f398cc850ad865f67),
        (.lor, 0x0330cfdb86165b40463f2931bf794d375aa7acecd21feaabe1319e03fd80a5d9),
        (.xor, 0x7c79bfc28b46cca9137779a26b8da0b4aedc718eaf554f76e6e38650074327d6),
        (.shiftLeft, 0xc2a2258d56e14ebdb8c9986365cf0c0f6dfe4128a8faf847dd5e50b4ae7bb310),
        (.shiftRight, 0x74a4836a0eddfd07e45e5da0929df974e0caef28fd26001f7de1712d5beddd4e),
        (.pred, 0xb8d8ab1875dbb7fdb150a34988c32d7006204b9506a0ba148f453e5c555bf218) ]
    stdAxioms :=
      [ 0xa56bf0c90cd1e293cacb5ad709212c8ba11e3473c8b8bef8ca00e21dc6d094e1,
        0x84f6bad412f1b4ea4396a0c4d15eefc28d3078521bf00621cfbbfa5b2fe439cf,
        0xc68061d89f1d05288db51b6befa396d3c7d7941ea105a48609c92dec9afaf3bb ]
    opaqueByValue := [0xef85cfcf05fee3d8108813b6b572dc2d4561a7b1ea5f177f245fe5c5adca5be9]
    natLe := some 0xe21c596c35b75e7bc59cf21bf4bb5cd494179366612215fb0b263bca4236ecdd
    wordTypes :=
      [ (.w8, 0x93be7ce2ba5276dcfdc71099cb3d30f67a72965636ea4d24ceb7a845d2f52ca6),
        (.w16, 0xf759e0d786f5911dcacd44a51f546ede706e4aecc7027dacaf336a09a8ad31af),
        (.w32, 0x70fc2340e867d05c63df7e616cfa1f937fb080d2db7eb49b7e223ad2c9fdf203),
        (.w64, 0x7a31307b020bb907fa3c972dc19cdafcf213109498e9b124fd0466a71b429934) ]
    wordCtors :=
      [ (.w8, 0x04059c9d4b0851a74177a675add3c99dd3042e41e37ca871d5e8000f5bb8412a),
        (.w16, 0x6c9bc90402a456c3a7579e8e0beb4ac431c47afdfa0c78d328303fae8f639f3e),
        (.w32, 0x1ece74a7af34175db6c6633af4cea37e9490f262835b2b46568faa7cdc4b8c02),
        (.w64, 0x3c0514850ce61d4ea2be26f444140aa56badd7d3fec77d6b3dce56a6ba09acef) ]
    bitVecOfFin := some 0x78863b037be3f1025dfb3cb04942b82942e1c7dd1dd97b285648c7e62b6766cf
    finMk := some 0x5539b6daf9043f34c808412384e515aa6503e72b411d04ef000bddc11a7b5a97
    wordOps :=
      [ ((.w8, .add), 0xfc56b9c28ed33de651eb2987cdcd3955c15524c6a16900db20b7078821991b06),
        ((.w8, .sub), 0xdf4b7256512999e59132ce21043a45d46b7b3355af2f1233a1d705de1eeca80f),
        ((.w8, .mul), 0xec21ae6609c843851a3cda0b0f68fe2d04b6fff27d46060a027e67ddb5f73ac2),
        ((.w8, .div), 0xf5a25c82817d935f7a2e785f814392e4e71dfa3d37188ae408f6c3e8b3fb5c6b),
        ((.w8, .mod), 0x840b89085bb989e5e7a526edb48d5b58a06ce5fe5126e4cd4fb4614499496e11),
        ((.w8, .land), 0x50a6b934d8a45dafd986b76abc29be993d5cc1ecd5bae3f167892070bbb9832e),
        ((.w8, .lor), 0x96c0b1970d97a4ccd8b85043b4eec2625a6ebc491a0ff7be7ba6e535d2cef780),
        ((.w8, .xor), 0x0e5f87983f211af1ba7ebea7a86c404fda131d254d27a96e786175a0c388a5e1),
        ((.w8, .shiftLeft), 0x59377487e72b3fa1cd4d49b5cb00ecb37224a446b0295ed0f72d7f2bc9863f75),
        ((.w8, .shiftRight), 0xefdd5ec1d9e2f2f96c0f6517d676b173fec1a418a8eca5daa48d0039caa52a6f),
        ((.w8, .complement), 0x95c05c20957bce2d90216a491308c578310272cbea53d30dc1a7327b9128f3fa),
        ((.w8, .neg), 0xce7013ec1563bccdf1482180612610f8397395d1c8be5c09cd2f6617edbb8909),
        ((.w8, .ofNat), 0x7314090c6dff1b634aaa2283415a27cbc7db41d03f5664f18530b04692a8e3da),
        ((.w8, .toNat), 0xa0c2c77fb7f42644f635a3d25f914baaa15a5cbfc006815c32d565751fa6c8ed),
        ((.w8, .convert .w16), 0x0bb457d6cb7a7d85b13e0a3d77411fac31d5b5af1ce4a95c4b8a100e724a6346),
        ((.w8, .convert .w32), 0x446c80a5509fea7cb9a5f3f4dec8304eb10ac0913f5b6453a113c3ae4eb1716d),
        ((.w8, .convert .w64), 0x8ff9b8c0280d94eba5e39a380deac9689afb95558837bb62106a60e1f6a28a2f),
        ((.w16, .add), 0x0d8ee0047e4ef6120cb9acbcd75bb1beddc556095ed601034ab01a3571a6b938),
        ((.w16, .sub), 0x886a61979c44d21b38e1d1ebb83605a9d9b8a1da5bd275da0f91ab095535a4a1),
        ((.w16, .mul), 0xda120d4bf9fb8f8b5957136c0a2f89dda72b1464cb2531a6acef70bc7f13ccbc),
        ((.w16, .div), 0x304126634a53a9bd9c0aa1d5cc09ed81f4e5cc353546f16bc8cf7ddfe760bbd9),
        ((.w16, .mod), 0x5db1e86ed013772016f4a68c3cb006c43cdebc7580c83a830668771246267961),
        ((.w16, .land), 0xb68f086e1d2c3bddd0d54576bdf3dbb03b2d0df738ef04718fc0aeb5f9d213d7),
        ((.w16, .lor), 0x0ca38582e573fd089c72bd34f542279ed1fe9b9442aa9244c12a1eaf8f713cc0),
        ((.w16, .xor), 0xa53c4613de0f7369a77def74fd3b15138134759842bc4d9d0fcc751cb6d5e731),
        ((.w16, .shiftLeft), 0xaf89a898af86a8964ab99e6ff760c3f52fd2fc980ea8f227f4e887e823855ef4),
        ((.w16, .shiftRight), 0xc515d10a2c94243e4acafd64a02e4f80ffdf53c31b1d6072e023c74de2579258),
        ((.w16, .complement), 0x43c230af8c26fd5039880eaa34789cf6cb860f96152c979720aa6056000ec165),
        ((.w16, .neg), 0x7ba579706ac7835aaefb4c96c4636705c8107d90d82b952c4bc56a751517bd8a),
        ((.w16, .ofNat), 0x686dd7580df6137349cba7e43d627beb19f90dea4d26e5c7676fc004d267f8fe),
        ((.w16, .toNat), 0xe39b3eacafc58b79d948a708d035ada7fba42628ce9f88ed978fef9a428c773f),
        ((.w16, .convert .w8), 0x804360d6c65855cb209bbf3f860239ae2b93d87fae350353803d8a46990923bc),
        ((.w16, .convert .w32), 0x77e6472ef4ddd35faae6eedfce69840cbd90416481db76796cd3e7d82c7e4ec5),
        ((.w16, .convert .w64), 0x7f22212ead635eab0d608f557e282c9e7e7d9368e89f4e142a8a3e3a91bbef35),
        ((.w32, .add), 0x2777f287d20586bfc762300a0cddbb148a958f5fca01d28426863740c318fcbd),
        ((.w32, .sub), 0x8008fe38585660bee22027ae68ec3094fb8f89fe6fcb06c24cde9eee1cadfed9),
        ((.w32, .mul), 0x575b5ba790bc80b3a77447cdff119ca86e1735c5c2185dae069b309524e3daa2),
        ((.w32, .div), 0x9c84824847bafe925934238376bf52015ae8b507e33756b9fc76ec9f72f92e9b),
        ((.w32, .mod), 0x803b1924aef6be11adf6026fef90edc7b3d05c3ff36acf50b4f93b5c1576a068),
        ((.w32, .land), 0x2663e08c39482aac31a319b86a84c47c8677f97cc034fe790e58f915f2113392),
        ((.w32, .lor), 0x3e946ce00a8daf1a672e46d35d060a02c83e4671e0595444b6f5e2944972a334),
        ((.w32, .xor), 0x2b860fd097e555cf8d6f1a1431b455f656d5915d6f42ba83c6cf22f5ddfeb8bb),
        ((.w32, .shiftLeft), 0xa71f5748e75913d4934dbff9cc01a93bef1df27825ce49d6094df587d95d1892),
        ((.w32, .shiftRight), 0xcffba7a6990ebd5bc956dfebb16439f264b94b9084da72886ccdb22fc712912c),
        ((.w32, .complement), 0x2af0ca4f6dfc7b45feb5fef246fa58918ce2ff4f939ef2e4913861611a5c456e),
        ((.w32, .neg), 0xea7fc9de90dc64b91630e52422717c1430ee672e9c88cba6fb276577e276d534),
        ((.w32, .ofNat), 0x66e93962b9fd7c59ceb25f464d743cc91e1a71ede93531b8c2845365656247bb),
        ((.w32, .toNat), 0x5be965ce1a377f2906072c2e3ece076a225492b6494dd03f32104a7ce4d8bbd5),
        ((.w32, .convert .w8), 0x4432c7bb164ab242c83d7561b3ed52dd07e7b22057ad8f7def5811e3e7357625),
        ((.w32, .convert .w16), 0x6730293c3cec038e03b7afd228e657a2e946de72f54d66a3e77a7ebbd66875fd),
        ((.w32, .convert .w64), 0x4810543904c09cbe37bd3ae0aa62120cf56970c6eb96d841541093092d6bd548),
        ((.w64, .add), 0xaede79e0eb58dd8bbc0ebc8a62fcf9b4b0f1c4d9a2cb307aa52f55e4856070d7),
        ((.w64, .sub), 0x5d5bf18754b0e2b117409cf433957717f320174dd0c9249429067e1dadd5dd2b),
        ((.w64, .mul), 0x56201633afdcbcec0c2ea478dafaa294c0567c4cacf5c9213acee77ef75afccf),
        ((.w64, .div), 0x53771b78fc95038290543c451a98664a2f3c387eb7eb85ad6d6ed386d560491e),
        ((.w64, .mod), 0x6653bc25dd5801201db6731b97976abb34d5425bbf93198f93e4e0d598ff6aca),
        ((.w64, .land), 0x712a83ec9fe8a1cf51db851554a7e746fc31a6ea1065ea0d4913faa4df2b4639),
        ((.w64, .lor), 0x91b5ab70755d2d22a212b8e63a9dafeb6c67c0dbf5a5948277f13d66ce1bd8ed),
        ((.w64, .xor), 0x6ee654a8024610d5f893b9bb779b3059e50529cb0fec792e07c63accc05b8456),
        ((.w64, .shiftLeft), 0xa797b319a421a39ec619fd8d4dbdb9caf087f29e4fc5c73d977e182f2d97f1c9),
        ((.w64, .shiftRight), 0x6a3eaecb08c2e75bac09d8ff001da3838511416290bdcbac59c049e54a6a694a),
        ((.w64, .complement), 0xf39f5aaec910251b1fe78b7cb790f0197efb4a1ab2b6088918bc6497c92b7928),
        ((.w64, .neg), 0x333d59279c125c3b76eb9cb8ab196dac21962f45933b3735757b93eca095bb12),
        ((.w64, .ofNat), 0x39d1228356e89b66707825b482f59a27b84417b58db3866939065878cabf7919),
        ((.w64, .toNat), 0xb15266d22b62aabf5799e9008036bbfcca016b7fee6d5937300e133079471ed2),
        ((.w64, .convert .w8), 0x7b9034c00374a5b444bfe0a5310cd8db77a523f68b7f3e2161c0b411b3c85fc8),
        ((.w64, .convert .w16), 0x46fc52f9a4f722e836fb971ec1d6f46d57f36eac9f6059bdd35bd4fef779d8d9),
        ((.w64, .convert .w32), 0xa313a2c84cf34dc3d899b5c485bdf77bcb91bd60988fedbc6eafab37ee7c6317) ]
    arrayMk := some 0xc356c7e900e3853cb89a8dd81e459d31d17eb9e2d75ad23a0c77892ce3df02c2
    listNil := some 0xacc4102c8c32f222b755f3f15b5046484ca98618da9a4932143a9711786818fa
    listCons := some 0x63cc7dc0943c85e1d79b41c5ca23cbb5e080b67aec17e5c6bfca4fd0073e01ab
    prodMk := some 0xefd7b9e8886802b68f43ed65519c1fbbfac7c28c2190b94b97ebf499d04d2b4f
    stringOfByteArray := some 0x7b66454521da4be88795d96d021b712db573aa0bc848a02b3e9dd0b044bdbc1f
    byteArrayMk := some 0x7b9e02fc85465ac6a3f62c910e4f4d21a95543e0b552dc3c4614e1b2a1363ec9 }

/-- Companion Lean `v4.37.1` auxiliary pin table. Keeps `Pins.fixed` untouched for committed
`v4.34.1` fixtures until Wave 5B's atomic refreeze; `KernelFront.pinsOfTable` auto-selects
`Pins.v437` when the admitted role table binds `v4.37.1`'s `Decidable.isTrue`/`isFalse`. -/
def v437 : Pins :=
  { fixed with
    decIsFalse := some 0xc73f49d6c73837c4976d37710f5aafe3c7626eec4d1e893f804f480acd181ac9
    decIsTrue := some 0xe8cbabcc064bf6132553aa1e8b55968e03c825f8d8cc942df7cbba0925ddb205
    wordOps :=
      [ ((.w8, .add), 0xadf2b5b928280f7bd1965d454f457af07af7bf1e454a2b26d3bc7fdbbba9db6d),
        ((.w8, .sub), 0x66e52fb309b781a42fc8c86cae856fb5bbb722f1a49fe991c18c451770dc3e4a),
        ((.w8, .mul), 0x10e159359bde3b6da2ecaaaaf04f35dcb7360e8e29313f26f5de170248e73cff),
        ((.w8, .div), 0x8d33d263ceb868c16ebeb9674072ae5e5112b6a426dddc6beedbace83240389a),
        ((.w8, .mod), 0xf552bb686e0deb03dcba638391f1d39d824e8f3a6fda3ed0060c4b93095a7648),
        ((.w8, .land), 0x887b46234edca46070e72699f47ba0928c2fbb4adb4c7cd1f435095195fb723d),
        ((.w8, .lor), 0x280c69d46761c346a2673cc2fb97412f4691216b168b0802cb7fed67729d8d0d),
        ((.w8, .xor), 0xd14f6ce992983acb91b2a2c2340b054ccf079eb294922ea9d0df4c8b9e4fe13b),
        ((.w8, .shiftLeft), 0xde23da224850e86b3dfaf3a897094ff7195619aec16f68b6426f3e69fdd298e7),
        ((.w8, .shiftRight), 0x57103cf7d0ae42b0a30aa7dcc1815e09960ddab13bc80b4161e27c8eb9d154cb),
        ((.w8, .complement), 0x405d4e58a4d51f765e102dfe11ffd37a8f1baa08bf71c22c23bdce01def3e190),
        ((.w8, .neg), 0xc1dc0f34366217ff2eb450dd07901e21bee0b151e7e9ebe73e8e5d9841db1ad4),
        ((.w8, .ofNat), 0x1177b336d3d3b8ccd0c606d330135db11a86123016fb7c1f70eb5d4c390c478c),
        ((.w8, .toNat), 0xa0c2c77fb7f42644f635a3d25f914baaa15a5cbfc006815c32d565751fa6c8ed),
        ((.w8, .convert .w16), 0x4a83b118eaab39f572aa4d0f2066e311987a5c6224a463ccd44def300b563d3c),
        ((.w8, .convert .w32), 0x75fff9ac204fade029b94c95ae13689ff975df06a9b0245c9e1f18eb9f181b8d),
        ((.w8, .convert .w64), 0x04d7c33b2a2f6e9d44e699cb4b1509880c2662d9c4b6ec3e39cd117b4b65624c),
        ((.w16, .add), 0xa4529794f50f37dcf38524c546de47800ed7508172bede03583c849693d127ef),
        ((.w16, .sub), 0x3d8e85ac3abca429a97ce8d5b9c0301de32aa253a3a697aea4936e91a3654298),
        ((.w16, .mul), 0x296eb34beaa71d81c86b15361cfa840bfa3d3a061a445bf478cd071dfea513c9),
        ((.w16, .div), 0x60376d86baa9d079b4e21df1764f7d702e2c1d42f32f901eb13223ab7991c877),
        ((.w16, .mod), 0x0eb5315ae2255ee549088132ebb0713422a99015fa9df73d3a87adc385a4305e),
        ((.w16, .land), 0x5224b4d45736153831aff30d4fe7590de1c3d80d2e7463161853972d53fc5f89),
        ((.w16, .lor), 0x8c5c1b7208032c710bfa3986d72dad7eb5e26696f6554f88eaf71e8c05fdb16a),
        ((.w16, .xor), 0xf0e70a6963e1fffd08deeedcfa9fd06b8d2f95ce95e4580ab2c942cc203404d1),
        ((.w16, .shiftLeft), 0xe237071a0cc20bfa273aaf9948a120c3eea66fe78342da7412f92fb84885a984),
        ((.w16, .shiftRight), 0x7a85d1b3801218878714ba32477bb8d46d1df4bb629dcc42700e83035cc3e6a8),
        ((.w16, .complement), 0x666c41ea09517d7482b48e0520fafbafd60a1c22c9a512bb289b886a8eae79d8),
        ((.w16, .neg), 0xa01d018c6c79f8664692ed51dc290f111d07d6f2c3a132a7821daadbddf06992),
        ((.w16, .ofNat), 0x60565cb57eacc98bce668d5d6b1786bc2c972bf3b37ea43c38d2507d606ff3d0),
        ((.w16, .toNat), 0xe39b3eacafc58b79d948a708d035ada7fba42628ce9f88ed978fef9a428c773f),
        ((.w16, .convert .w8), 0xb670f6e4ff33c860fbefd70438f07c7442ee17930b1c2a8278342eaa2e927394),
        ((.w16, .convert .w32), 0xe7cc05adedf2b88105c30ddd7fe1f44f7422359c18b602775f9cd03496af07d7),
        ((.w16, .convert .w64), 0x4128383d6b2da56291c7b00ce4e8b9dee6b36766b96e3d3fc0ab6edfbe01a3b4),
        ((.w32, .add), 0x4e7b0c732c4dcb77cf8dec9345e5409f51c2a05d6860f499377721acbb1374c1),
        ((.w32, .sub), 0x44e0189041194f9108d72d434c36fb85c6c5ea63e0bc8af7abc26401a98fc789),
        ((.w32, .mul), 0xd8bd990cc18568513b6e00d84ebacbf423de6490001d8a6d854b476374fb7cea),
        ((.w32, .div), 0x15a035963bb6be1fcae5ea7b8a045f7c1a947b38bafbf29a63cc702715cf29ce),
        ((.w32, .mod), 0x5df4d4b29938fcc4c00e050362548bfb88ed79d44361541343c1474a639d4647),
        ((.w32, .land), 0xfd488898a6dac6bddd53ac927bbffe2bc43f043c9183f3ba1224678449a4411e),
        ((.w32, .lor), 0xa5795416982beb82cfbd91ef99f13cec7f3ca202d6858d130c727f12efd9771a),
        ((.w32, .xor), 0x57d6e8b815db4ea3bdeef508ec9fe5fb7648b19c3a4735ca11d2374d5d79549b),
        ((.w32, .shiftLeft), 0x4c5129def02bcd85bb14d7c62807e1aee77cac53e974a9dcee56b7e3d8891af7),
        ((.w32, .shiftRight), 0xd79b4f2ba71b8ca0480fbf777c92b6737a21e07993e6bdccfedce0161e55b134),
        ((.w32, .complement), 0x8f83de0fd5e43ac25a84efb02f4470139ac0bbba542acd439f985376e2135897),
        ((.w32, .neg), 0x708d9cdbb59dc1dc60c2f9628f02ffa1ed87cd308565410e1285058a11078d76),
        ((.w32, .ofNat), 0xca6da7f2a8fe8d0157b5cdf58268e289e4b27c2acbca34b34d6e6eda87c99e88),
        ((.w32, .toNat), 0x5be965ce1a377f2906072c2e3ece076a225492b6494dd03f32104a7ce4d8bbd5),
        ((.w32, .convert .w8), 0x62d3d29eefc7c27ecc45778150ec2fb65b07d1ab4f64e4d0e0061e3ad4e6fda3),
        ((.w32, .convert .w16), 0x4e6287a461fa47ccd89348273d350d16c261f498bb416e0c9071f38f2c0cc467),
        ((.w32, .convert .w64), 0x087a912c680cd49eeeef160e1e3fdfc88b5686e1f665751ea7e821a7fa97e132),
        ((.w64, .add), 0x7c75a8a01ed1648df955fe141954e7646e020892ba2c9618478a4795ee687da4),
        ((.w64, .sub), 0x9cef3e56444001abea2a9ce24f9cf958ce31322afc6411799a15a7c255b3cd26),
        ((.w64, .mul), 0x6409a31a5c74c93abfca0de8253c77d9d4af5cee641ee7a9c89118a4a8730e97),
        ((.w64, .div), 0xf52a2f0263dc2531c282ede634c89df9f14660de1e748be751d186888cc06af4),
        ((.w64, .mod), 0x019051828bbdde0351cc466b197b144893f401920c5965f29a5e005c3813612d),
        ((.w64, .land), 0x1a9806dd8de56cbac2c86b591644dcd31322733db437e26ce9384099718c0a28),
        ((.w64, .lor), 0xe149887c5a7353503c6111f40e538bce57fc12bccb77f6dba68ad0adae7913db),
        ((.w64, .xor), 0x651e500ff427e74d8e6520fcaee261ec254875ffd07f084b48af6a35eabf06dc),
        ((.w64, .shiftLeft), 0x61ca348c0d956c0d0c3625859ff422c515a342a61ba07a10f0b92973d2e3bfea),
        ((.w64, .shiftRight), 0x85af46c8774dbff4e177e86bb51206c91b933989cc8bab6949d0ea70b0ed7755),
        ((.w64, .complement), 0x97edadc45dd5029d37c29f023bf125499efc7b5126141e48085c4aba7ff74bcc),
        ((.w64, .neg), 0x483f28793bfde5a9dea2fe2b9ca237b48127d1c2c74f57a9fc9e474017c76c51),
        ((.w64, .ofNat), 0xb17308e834e11ae35b6af5d6a44d7460f588a7eb45002cebd3bd1fc31e395dda),
        ((.w64, .toNat), 0xb15266d22b62aabf5799e9008036bbfcca016b7fee6d5937300e133079471ed2),
        ((.w64, .convert .w8), 0x80dc3a7852bfd040eab1352306fa6a0e19404687f5ab2eab9dbf8931a5b00627),
        ((.w64, .convert .w16), 0xc50c9148ea5447c4cf629194e9052b506efa25ad374f1d687b238f8f67f9fd59),
        ((.w64, .convert .w32), 0xbd97b2b63444c7b9fbfb7398fe02e00c5f8bf4ccd7578e4099a0fb128fac35c5) ]
    stringOfByteArray := some 0x35e2f4b1e4fb2f61fe2b50a185980c10107b7c72b6718ab3d55a5fc19cc3553b }

/-- Companion Lean `v4.37.1` 64-byte `B2M16` auxiliary pin table. Keeps `Pins.fixed` and
`Pins.v437` untouched for legacy 32-byte fixtures; `KernelFront.pinsOfTable` auto-selects
`Pins.v437B2M16` when the admitted role table binds `v4.37.1` 64-byte `B2M16`
`Decidable.isTrue`/`isFalse`. -/
def v437B2M16 : Pins :=
  { fixed with
    decIsFalse := some 0xdfa0a7ecb06aacab107049383c7f287c77cd7dcaa38a0912cc9451f26e837a2736ed42ed1b58a5b44a46f61a4e32612ae20f6c5cd73414273ff541a2b95e8eab
    decIsTrue := some 0xfcefcf8b0054690c27378fa4bd0c6d79f21250f47582c41072c2b64ad5bec2c9283e94da35830b0278e2485fe38d5cc10222f269e7f632d0d3ec8f1a5bf88042
    opaqueByValue := [0x6d34811628ccc98896bfb8f0338b8920c7f7324299d7e45ba7947e87cb8ef16e13d6bda182e3ee8cbce962101134c409f6c04050b77afd6956cf915e8e386f43]
    wordTypes :=
      [ (.w8, 0x32d1118f4c6c9c3ce820d83dbae1d308b2c4a9e48a52fd0c8d93d575db38ea9222888adaf5d309f706d43a783db87408954750b8c6ec90161be32247b238a44c),
        (.w16, 0xbf744a33668fb6e1002038c432a8917f2368158b0fecf4a07ee637b15a32b52daa81fe8f60bb00557c6c8ddf50749ee0bb50c63cfb036ab7a18506958ed68246),
        (.w32, 0x5124b5462525426a2bc87a3adc0b3e6cbaa121e687b3b41e53e4ae8af7e7de8ff706f485c6772fa849dca1771f51df9d128f00ca07ad7a21501ea986b2a2c251),
        (.w64, 0xd08fb99377e832ad6b38f3b1c26fb1836fddf7aa7e29ebc42f814777778cca4bbc94204741bdbf307a6f7a7b1e430525507e0a81924ff42a243d64f0e267bd5f) ]
    wordCtors :=
      [ (.w8, 0x8794e680d549610e40371a2e79363d71e027f994d154a3c6e5b4e1d89122ec5bc1d93505a29003fa1cbc159125506bf0ac924d77e8fd2ad1ac075e9acb363372),
        (.w16, 0x75fa7cfa1538d78714e94712f5c8705043f1e1ab798aa37056736cfcc1a2d1ef1ca113698eb91352611076aa7b9ae20f064eddcad2df647ac7accc55d7cb00dc),
        (.w32, 0x430f0542eeb3f35b4e76a697c95c776d035e75874bcbbc8e9ef63abb470821c5dde758166606504ddf712f534e82235f58ba2b0e326d593a8c6afd8aac8d024b),
        (.w64, 0x21d8f60d1f80810590759317c039200f74894966a39fd987903e2a2d8f0e479e6364d4ec6f7150c9169ddc54c6c21b31205838136259d2d15f2fe3f224a27744) ]
    bitVecOfFin := some 0x2144d90a11da4cdc58fe9b26316f829d1013d1a52cc222ff212a3484c5a31fbd109d73fe311fa21903c41616f965d6c58b2927374ed41c9ac1ce4bdb134baa8c
    finMk := some 0x9650d8f7ead052d8acefe468cc6399afbddfda609b1495b21b9958d9a88b8c44904fd5f698b99907e15fb97f626bbd6ed723d6b8a4e28dcc44b53004771e02ef
    wordOps :=
      [ ((.w8, .add), 0xa1078eb5c2ead7f10a1cd80bec7cbbc6abecf62608bc7b9a27b964361df83b5ea26cf60f5568aa3c1113881299072826e121d5718c87c0b4f26942593e1633dc),
        ((.w8, .sub), 0x5c87eb2ea28be1c373400cfbc5b82f6e2be007b91d1e1718262dd36853561ab97313d268e6a4ddcd3d902d6e3b0e818c7cbee6f0a7af6a177bc5b620880eb5da),
        ((.w8, .mul), 0x6328cad28ddb524ba51f9a379e74043e85734d1bb3a94c4fa18fb17044877df403ef7c6bafe21bcf6d830e1b8b3d3e34e1b9891429eab363033276bf415c6200),
        ((.w8, .div), 0x9bcc933a560a1a3b1128b45fe78d35f46cc9c063fe3adbcb0594391b308d38a56e95677382c78b869190e2035d16468c58cbe62208fb8fc001f0cdd761aafb21),
        ((.w8, .mod), 0x57ed4c1f7213519c4f9ab268ad7eef98d492ba9374c116e9048cb2664e91e8d46b0ea3cfcf866de3143323f30cd723d4f1f38c02d4985e05bb4ee71263c939c1),
        ((.w8, .land), 0x09ba73216bdefe136428903c191a98061f17a3016ca8726057767919c17aee3b4fbdc2a86f8a4907e8b25f5d3bd9aa49b97169fccde4e7e9bfa635dc9fd1f43e),
        ((.w8, .lor), 0x41ffebe25e9ac10fe9ce0845da2f3e120ca31d6c16b106dae4cc08dbd74516e4a2fa2da4f0361bd82d857254b9b8c3719de4cf7eb2bf10a36234a039dad2270c),
        ((.w8, .xor), 0xdafef32d991c561594dd3d8f3291ad6906377686cee874e679005b9d7413bc6e94f278a0538d79f7b8ccf9287f887e071025ebcb40ac7c9eb3ef65082cef1f89),
        ((.w8, .shiftLeft), 0x1c206a93bc1fa10cba3e21434d48052e04995a3d9785e33d807f433fc30c662ae5cce9e175f55bf67f35dc1150657780e7a756984a011685f8e7b74cb98136f6),
        ((.w8, .shiftRight), 0x1503d846b38a7c54e5266d51bba09df4b7cbcfb8f3d178a080b8da9f92e4b703321fc37b14c204af86c1867c644134a48e3f0fb1ea7f65e9aa36f075afc5878c),
        ((.w8, .complement), 0x38e11f19f982947efd8bdb5afe5dedf923d80617ea4fe1c232024edfee4909121f0536f1ccc71a5ddb08db1d93b6e5d7ecc50cbc4ce1319e6004c763d158ef18),
        ((.w8, .neg), 0x5c03548262724917fd4cc4e5e02a71123bffaaaca48fce2bfdae88f4c9a7847d82fffd4c00d17808662c18258e2bc4bba8314526cc5a33d843f4f683b673761d),
        ((.w8, .ofNat), 0xe32d93bcfd336e5a2cb3ccf8dd85e009f6bd2d2cad542718d4574e1e80c76abcb1d0d69a66010b360daacbfeb9ff4178a228a0e46611a5feb2c935a1d0d74c11),
        ((.w8, .toNat), 0xfb89001385c7bc86edf53c0b25a978ba2149449a3d21703f02f9453ad8bbde0d63fec25f18387f372af0ae6d8ac62f0f6b22eac771eb23edee316f2ee08348e3),
        ((.w8, .convert .w16), 0x86085b5238edda99113268d88fe23c7413ac4403ab39d8e0ee67192a0578d6bc8d63418ead8027063e5e48da185c18552947d825055b9c26db771b61937c8b30),
        ((.w8, .convert .w32), 0xaf430033adf6a50e85cb48e001638f5a4f98c3575540e8cd935db55a81d5bdc2e88e9fc33651b475bff2d234673b7b1269d4a58f1a7e21e61724cb7a623cd774),
        ((.w8, .convert .w64), 0x830946018236c48a96431ea00173366fec90475b5db405bbae31672c894ee7609bdd064e7da8253851b90bc193f37621cc12650004c2536764b52c288ea13c49),
        ((.w16, .add), 0x2afef5c76b404aa802f3e3272b96fcf14cbc536a5a6ac30431a10f51b6b6ccb9aad6be38aa3a949dd90f4ef18bc8a06e03a092d4de2e56e35011ed72a1bc71e1),
        ((.w16, .sub), 0xafdc0a1a8916253cb6c0f082c060e84920aa1ff62f8e3f9f87dc5e08d2e5f387e6f315e6c476eec51cff8aca27e24bf5c3776e036317f35edd947933813e984e),
        ((.w16, .mul), 0x5e9ad984c9ab8da3798e6da4e091d86eb2a66a633283afbc02d463b196d84ada1874687beda2315f37eb1abcef5d89f996c8708cfff9e1e1daecfc9c5da8f643),
        ((.w16, .div), 0x2069c0ba65370ed61f1b615ed8ccdc40b7ac4adb8443765011e88c21cb1b888343811b56614013208d2d9b6368ed4f3ff52ffa0915f8efb2c473c2d09de53686),
        ((.w16, .mod), 0xd19eeb5ba7ae215aeba5cd8b0bee528726c4bc963db35413aeee57bdfd58a52121639d2b8878e425fd9f7a5874187603ae4bf94bf5bd52aedca11a2338e808b9),
        ((.w16, .land), 0xe1e52ae3c721376226e291cbd2f0fd99087e6a66c6bda24c4b989373558b0bc0feddeab586cb10c8d29a8bd66039658838f4fb49616f0ccd6327833b09fc3bf2),
        ((.w16, .lor), 0x69e9779d667a02f303465f1b5cf6315db47fdcc7b56e2d2164d7a3208dfece9c449f23277fee8cc4aaafe32658443f5c4619b30ffb505e7b875652337ebe76f0),
        ((.w16, .xor), 0xe57ca1931e5f941d28531bb8ea45d87e7a3f816d4dcb09292d21eb6de3b11f422fa94bc8ceb2136633ba445cb962de7a8f47c3a09691016ca7e7dabaaf0e9594),
        ((.w16, .shiftLeft), 0x0b0e2f69c6364f5ac47411ba3419b6ed685902f6c4464ad74adb13bd0d7052b482c5f2c7034d6e8a6b22f8cc243bb878641abd2a7d3b4491213bb0f9578f67e0),
        ((.w16, .shiftRight), 0x159585045cb8c4b3a35f8a61b55636694b930a497597eda0270b30bf537da27c23390acec89ffb1433b9b259e56077ce9d4a9cd699f5565e3c6c95b1724b3458),
        ((.w16, .complement), 0xf478f79effcb24af90066d780becf1f7406b3a8fd73674aed65ff48bc3367a248893bc4a517109ebb9aa5b1688dccd5bf741c76bbe20196d7f5248b35dbcb38d),
        ((.w16, .neg), 0x7ab599ff44f8ccb39a48a5c59b67e8c0ea9f1da6dd170a9209c5b36c483ddcefc2db3ad7a0d72039e2ff93cbbdf702aa4b845401adb83325a156d3eb1117aa64),
        ((.w16, .ofNat), 0x2feb6e56b4788750fb966318e23ff2bb877c8b2854462ab753d0ee0063ff44f4e043488422f3510fa1e73e58989c9b9fdb724735ee9b4b3ce6cae792f5dee984),
        ((.w16, .toNat), 0x7a78988e6e35fd28da9213940de33071a2862f7374816c8f0d0a8f24ef55f6f91b3cf8c79530bd6fe2c7fca74bfb331dafbd2f0e4a935ae0be2f93b75bb75015),
        ((.w16, .convert .w8), 0xfa77f61087680363d9c9b263d9711adeeceab3225d4f87c5c82b82abbc92430ecbd33380cd5afdfabc8e9704f8b48ad68f7bb6d9ec3e02baf7394d807b714ae8),
        ((.w16, .convert .w32), 0x2cb899eebb7937968a6f62b81513cbf8de14d6795ca3f9153e1da26e928dc38997e78d4b6631d10fd834eb30ecf949ad19a08ff84d19d7fae88732da69b26828),
        ((.w16, .convert .w64), 0xd64af4c5acf5d8bbfbb6d04db56bc1a70926873d5e2fc9e73811d7546131d2967ce26fb25d26aae0eda791e6f1956e94a2b969d3cb4dcfd8ae536606bac3c6e0),
        ((.w32, .add), 0x646670a860697052ca0215ff1179b7379c561354f718d74a232a2fc8e4b2b55baea3c10afda413a4a2f02f93997d9b0a34f58c897dda242f3927ba2ff2546296),
        ((.w32, .sub), 0x595172e5d97a58509d87c404501a9eb02654d764decd0058340ce8ea778dde80f39911199b59f5911f928854269a11d6978119f5b136b429527bfdecc6338749),
        ((.w32, .mul), 0x04546ac0dacdbe234b47ea38c5132207c26f3769a40f78d9181de9df6290dca8310770a894c411b03bb0a5b9b168335d81600351bef5cadff7de86168fe7e457),
        ((.w32, .div), 0xf2ade10201a9fa9a8f71805cfe835b19dbb1de18dbb66bb5d6f8c48daf57d07f321155748ce528df6fff5b9c856b8b2b8bed1e326cca6b9b0dafdb4e87d6ac31),
        ((.w32, .mod), 0x533dbe44e3431e61ed5fdfa4c6a9becff6b8453659b7256defd79b97f018420ef79dca51df9479df6f444caea34d435708ce2272c375e23e4be13bdb145278c4),
        ((.w32, .land), 0xc2bf67512b6cd2af56c99e31ea1e7dbb20ff0e6514561b99e801ab80af7556bd73f658a434bf8a935889561411eda57774893795dd377a2807120530fc553a76),
        ((.w32, .lor), 0xfa56129bf36e38f73e106aa9bf32344270b3e66d4ef8d4c1caa1af1ea94fb5d7c45bb1492f43cbe46b5b8b58e0f75054304ab33b51545aceaff4eeb4037ff27a),
        ((.w32, .xor), 0x9b88f4ae00f2acf976a58fba4d4b9a70a9677f723c593db5bd4bcb65eb7ea796e59afc51a77efbe3469a1501cea3fc8976f4c40cfe5da752d0a5c094239df5d0),
        ((.w32, .shiftLeft), 0xc218f5f6cdb6c93066202b6f85711254bd8cfcec17f353c5e2e6a1cba142386c99f03390752b7083db54cbb3bb937b926931c9bb256c6b87dc619362d06bf52c),
        ((.w32, .shiftRight), 0x246088c724e78fb1687152dc1b00667fcaf16fc76208f8ab2271516c0fadc929b26ab1782102aa9e45e8c9cfecb5e77b0203b1578d5cb2c62509f065515ddd33),
        ((.w32, .complement), 0xd2206ac8601026541efa5f94b1d6bc7ebd5aab71d3d475478b7424d83cd27f32b14aa8598a758f12a2ddc24757e2938ce571798f9a8af1936a1d7d46f80e60aa),
        ((.w32, .neg), 0x0a51efa6b65155af203246e79b964f8f276ec0e3fe1b5adf08ccacdc0ad778f4b7e3de03df3576feee39a3cee855c7b39b99259e3eb2dabf196aa4c22d57b2db),
        ((.w32, .ofNat), 0x6a18f06a2c1c3a65ca54488d7f1d73c3a9073b0e9651eb9bb079395a1b44075777d5269df2009995ce364d4e7657bd8bbebd2ab425406c502ff850c14e8a0c4e),
        ((.w32, .toNat), 0x092b57c097b937eb3d3164a10a367147c3c7063fd6f5843b70e5cb6888dd0b66680662e814a85ada66db5c64263c6563ea585fa5432282b84d9839db329df3e2),
        ((.w32, .convert .w8), 0xd01ad75b4ef79b28b2067c1f48f4e9440494551a90b99a98e8121f69a970d96ac3230ac96a2fe5741d2125295f39adff6f4ba2bc82eea54645dc2e4e84fc990a),
        ((.w32, .convert .w16), 0xc779b967aa4621cdefcd28fcdd9471cee70aeaa0c66a4d486a6d562c456c67e0555b44479a8604411d11aa51ecd00ceac745cfdc2708f0ff9f7028b0fa633d4d),
        ((.w32, .convert .w64), 0xe0e41227975e4288de4bd4865a13eee3bf18c9eca9792e63c9b0eebb3c7721b72111903ae9687b2d70e58e953a010570cf928f1c458e2ed46cd64cb118a073b0),
        ((.w64, .add), 0x88da7735958adfd913def78715033039919dd38d55e9cbf3f0b3060346efa735e050cc8a966fb0f7eb9dfc512821425ad67fe3011c150132122ead59ec43ef9d),
        ((.w64, .sub), 0x673192a5444f1b52fe028e67482653d7a4c212dff888867592b6f4a69bdb5e988f5e63e522332187b7d1e3efee47018fd5831379ed8d4151380cd457b87a07b1),
        ((.w64, .mul), 0x303eecdf1e9e8d600a79515a6ff0d8e370479a2c0b7b958d3351f6095b2b7e4d0499765fdfd9ee9f103cfb83bc323bda841c402b2c44e8b7cef352fc1246ebef),
        ((.w64, .div), 0x8b0c0b68bd3a7a1627ad5f3cb014d7c58f1f20c85b390f5041b8f835f68734395efc9c6edfc5decc27e5339cd4c7af5de4e3d2d3b994c6f07c651f09477939e4),
        ((.w64, .mod), 0x1431105beb8abe6870d948f22d44cc8a2c23c8b03227e6ce85ef84abcbda1b5ec729b81c01e6d910defac7fca332fe267d786e88816ff9335d8c4350f8984cdf),
        ((.w64, .land), 0xc937909a2dd1c509bd5b6a2e6d99d1cf9624927588125fda181e9b637cf04e8fa84f3d7097570c73cb166b37a2e27e1d1abda6d81217a08f01e7ed6e3ddd06cc),
        ((.w64, .lor), 0xcefed06b33ab857d2059ddb76f2b9b646550b228bbbb82a86edfb2068bd956b1fd2ab974d154892acc30a02723a546308853d3732f55aca996565416766908d6),
        ((.w64, .xor), 0xe8c645445e4e15a7d88766824f41e1140f861835cf5d6bd48e22e34ab5c0be775d34e4f2b5ad44576ba2261a1bc073fa5b956a53a52d02e64d8fd59e72523597),
        ((.w64, .shiftLeft), 0xb2d2e69650acc18fae940cf61b5a08aad216bca8dd5f3da910e10fd9ffe763589c75a19ef503eaa489f4774542e75e8a7cd7a10ea4db67dc7a1545eb13c9b36c),
        ((.w64, .shiftRight), 0x44eb528132b35222407f4e0b98481721dac5e24737c9c8f1c0667f26a31692865e0d395dd4ca372f7f358286c0c68d067331a453119950ad2dabcdf5a45bb880),
        ((.w64, .complement), 0xaef846a0945fdfc4b0a4b860b9097baf6896c1c6d71bf5a622f603119ca87c129d745942381619f92cfd3f7bbee0fd471b11bd98f5927b7522295ece97f40016),
        ((.w64, .neg), 0x0d46b266f259d60cd476154aabfb140f64fe060b209ab18eb9a09e5e06dedd4dd76960731a24c733f3b4ba87d0cfcd325953057bd8974cbd32332f745c00c4b0),
        ((.w64, .ofNat), 0x8f96b48647c2499fb411d1887f26d3dead7bbe3c5b37776956f6ab34956b96920d5b6687251a912f05a9469cbd26038b6c6b51dac83989dcaead4bf915b991b3),
        ((.w64, .toNat), 0xf25aa1ba096440e32c538ed0a9c99eb75552861ae930adbe0e3752bb427f12e5e1ed3e32ef5bbc870caaf3f0ce971f8880b0f8dcff5f8c5a4825c49ad4b3e43f),
        ((.w64, .convert .w8), 0x0fef607bf95a140c0548a70a1b4298a99c2ac97041aede05270c232d69623ba36fdac6dc091946b9b9a8de3a6655e7cd818011ebe39701ef188d7d4167c16691),
        ((.w64, .convert .w16), 0x6aa9a1fe65ade3dd7f62fe7d22124cac985fb8129168563d3ea59a68257fcf782433fb3f0eaafe993d0c346d51872bd6e04e3214e591bdd087d6be0f9a6b1b68),
        ((.w64, .convert .w32), 0xe95ebfb65aa819cefd44a2e926d190d65b905afc6aafcf101f1a6f7b2ed46b32f40c66f63fbe97e4a9048e086c0c15fd777ac61fb38a53de4395abfe44cc4f05) ]
    arrayMk := some 0xa1aef58d858770bc705d5c08dae726e7e489251d6c956979df9a2aeead64c725efc1a1cb117a56715da008d7382a6893a4505ad48df38a1ca58e41ae1335f048
    listNil := some 0xe5e1a5847bc46e0c3fe237af235765ceb34c4f3ea931eae5dabb2b690844fe3582e3caab7265efa6b6ff49fd6f5340b540c061305829b69effe1a42e34d36a9d
    listCons := some 0xf8d0f1f511e15e10731870746486960378c624d2218b3180a388e071fd5b8a35f1428f385b9da464e5bb7f3ca681e416f2fae8daad6dda26511d133a57e88c80
    prodMk := some 0x680f635ce76c0413f55aee62e9216fb802a60da1519acb885b3840c50fdce35cf7ae7e8652755b4c608cb4ad57d21f55f04306f3084afe812dd64f3c3ff491d5
    stringOfByteArray := some 0x60ed603f5bef19d00fae58ac98e09fed92b6fe4f868e7d8066ae67206b7258818be74ef145b8461c06d6856616fa6277e0ce90b7945a77041cd03ec9ced6ecfe
    byteArrayMk := some 0x136a6c123ace9e362ff839fc5f595e83fe269364b74ef6e47ccaf826fd388d3b057597ba8d9742672f1c7638edd91c62c9198fed4320efe8a28b8951efe5baa7 }


/-- The pin of a primitive operation, if it has one. -/
def prim? (p : Pins) (op : PrimOp) : Option Nat := p.prims.lookup op

/-- The pin of a word operation, if it has one. -/
def wordOp? (p : Pins) (w : Width) (op : WordOp) : Option Nat := p.wordOps.lookup (w, op)

end Pins

/-- `CId`s of the pinned constants present in the program, and the pins they
were resolved against. -/
structure Known where
  nat : Option CId := none
  natZero : Option CId := none
  natSucc : Option CId := none
  natRec : Option CId := none
  bool : Option CId := none
  boolTrue : Option CId := none
  boolFalse : Option CId := none
  eq : Option CId := none
  /-- `Decidable.isFalse`/`isTrue`: erasure retags them as `Bool.false`/`true`
  (D19). -/
  decIsFalse : Option CId := none
  decIsTrue : Option CId := none
  /-- Fixed-width words (stage W1): per width the constructor `UIntN.ofBitVec`, and the inner
  constructors `BitVec.ofFin` and `Fin.mk` of a word's tower, which F6w reads and builds. -/
  wordCtors : List (Width × CId) := []
  bitVecOfFin : Option CId := none
  finMk : Option CId := none
  /-- Constructors and types read and built by `Resolve.array` (F6a) and `Resolve.limb` (F6l). -/
  arrayMk : Option CId := none
  listNil : Option CId := none
  listCons : Option CId := none
  prodMk : Option CId := none
  uint64 : Option CId := none
  /-- The constructors and element type a string literal reads as (E9): `String.ofByteArray`,
  `ByteArray.mk`, and `UInt8`. -/
  stringOfByteArray : Option CId := none
  byteArrayMk : Option CId := none
  uint8 : Option CId := none
  /-- The pins: ingress's choice for the environment the program was read
  from; every check of a pinned identity compares with these. -/
  pins : Pins := Pins.fixed
  deriving Repr, Inhabited

/-- A resolved program with its unfolding table and roots.

Identity: every constant is keyed by its Ixon source identity (`CRef`: block
address and member index, and constructor index) and its v3 address. Terms
refer to constants by a dense `CId`, a key of `consts` fixed by ingress
(every key below `size` is present). The program is kernel-evaluable data
(D17): `consts` is a persistent `NatMap`, and the address index that inverts
it belongs to the producer (`lookup` scans; `Table.build` indexes once). -/
structure Program where
  consts : NatMap ConstEntry := .leaf
  /-- The number of constants: `consts` holds exactly the keys below it. -/
  size : Nat := 0
  table : Table := {}
  roots : List (Address × CId) := []
  known : Known := {}
  /-- The theorems ingress read by their statement (`Src.Ingress.reach`):
  theorems the program reaches only as constants, not as ones whose proof the
  unfolding table may examine. Each one's type is read; its proof is not, and
  its stored proof is `Shared.ofTerm Term.unreadProof`. The unfolding table's
  checks refuse such a theorem (`Table.checkEqn`, `checkCsimp`, and
  `checkAxiomClosure`, whose walk refuses any constant recorded here), and the
  recheck path refuses an
  annotation that names its value (`Recheck.checkRelevanceKeys`). -/
  byStatement : NatSet := .leaf
  deriving Inhabited

namespace Program

/-- A program whose constants are `consts`, in `CId` order. -/
def ofConsts (consts : List ConstEntry) : Program :=
  { consts := NatMap.ofDense consts, size := consts.length }

def entry? (p : Program) (c : CId) : Option ConstEntry := p.consts.get? c
def decl? (p : Program) (c : CId) : Option Decl := (p.entry? c).map (·.decl)
def addr (p : Program) (c : CId) : Address := ((p.entry? c).map (·.addr)).getD default
def cref (p : Program) (c : CId) : CRef := ((p.entry? c).map (·.ref)).getD default

/-- The constants in `CId` order. -/
def entries (p : Program) : List ConstEntry := (List.range p.size).filterMap p.entry?

/-- Append a constant under the next `CId`. -/
def push (p : Program) (e : ConstEntry) : Program :=
  { p with consts := p.consts.insert p.size e, size := p.size + 1 }

/-- Replace the declaration of `c`. -/
def setDecl (p : Program) (c : CId) (decl : Decl) : Program :=
  { p with consts := p.consts.modify c fun e => { e with decl } }

/-- The constant at an address: a linear scan (addresses are unique in a
closure); `Table.addrIndex` indexes a whole program once. -/
def lookup (p : Program) (a : Address) : Option CId :=
  (List.range p.size).find? fun c => (p.entry? c).any (·.addr == a)

/-- Short address prefix for diagnostics. -/
def short (p : Program) (c : CId) : String := ((toString (p.addr c)).take 8).toString

end Program

/-! ## Diagnostics -/

/-- A pipeline diagnostic: its code, the constant it concerns, the reference
path from the root (by address), an optional name from untrusted metadata or
a sidecar (labelled as such), and a message. -/
structure Diag where
  code : String
  addr : Option Address := none
  path : List Address := []
  name : Option String := none
  message : String := ""
  deriving Inhabited

def Diag.of (code message : String) (addr : Option Address := none) (path : List Address := [])
    (name : Option String := none) : Diag :=
  { code, addr, path, name, message }

def Diag.render (d : Diag) : String :=
  let where_ := match d.addr with
    | some a => s!" at {((toString a).take 8).toString}"
    | none => ""
  let named := match d.name with
    | some n => s!" (untrusted name {n})"
    | none => ""
  let path := if d.path.isEmpty then "" else
    s!" via {String.intercalate " → " (d.path.map fun a => ((toString a).take 8).toString)}"
  s!"[{d.code}]{where_}{named}{path}: {d.message}"

instance : ToString Diag := ⟨Diag.render⟩

/-! ## Term utilities -/

namespace Term

/-- An application argument: the term, its mode where relevant, and its class. -/
abbrev Arg := Term × Mode × Rel

/-- Collect an application spine: head and arguments with their modes and
classes, left to right (structural). -/
def spine (t : Term) : Term × List Arg :=
  go t []
where
  go : Term → List Arg → Term × List Arg
    | .app f a m r, acc => go f ((a, m, r) :: acc)
    | t, acc => (t, acc)

/-- `spine`, under the name the checker and erasure use. -/
abbrev spineL (t : Term) : Term × List Arg := t.spine

def mkApps (f : Term) (args : List Arg) : Term :=
  args.foldl (fun t (a, m, r) => .app t a m r) f

/-- Split a leading λ-telescope (structural). -/
def lams : Term → List (Binder × Term) × Term
  | .lam b d t => let (bs, body) := lams t; ((b, d) :: bs, body)
  | t => ([], t)

/-- Split a leading Π-telescope (structural). -/
def pis : Term → List (Binder × Term) × Term
  | .pi b d t => let (bs, body) := pis t; ((b, d) :: bs, body)
  | t => ([], t)

/-- The number of leading Π binders. -/
def piCount : Term → Nat
  | .pi _ _ t => t.piCount + 1
  | _ => 0

def lamCount : Term → Nat
  | .lam _ _ t => t.lamCount + 1
  | _ => 0

/-- Syntactic equality ignoring modes and annotations (the
equality of the table checks). -/
def eqv : Term → Term → Bool
  | .var i, .var j => i == j
  | .sort u, .sort v => u == v
  | .const c us, .const d vs => c == d && us == vs
  | .app f a _ _, .app g b _ _ => eqv f g && eqv a b
  | .lam _ d t, .lam _ e u => eqv d e && eqv t u
  | .pi _ d t, .pi _ e u => eqv d e && eqv t u
  | .letE _ _ _ t v b, .letE _ _ _ t' v' b' => eqv t t' && eqv v v' && eqv b b'
  | .proj s i e, .proj s' i' e' => s == s' && i == i' && eqv e e'
  | .natLit n, .natLit m => n == m
  | .strLit s, .strLit s' => s == s'
  | _, _ => false

/-- Ordinary Lean source modes: default `AllMode` on every λ and Π, and
default `LetMode` on every `let` (the Src reading of `V3.Expr.leanFragment`). -/
def leanFragment : Term → Bool
  | .lam b d t | .pi b d t => b.isDefault && d.leanFragment && t.leanFragment
  | .letE _ m _ t v b => m.isDefault &&
      t.leanFragment && v.leanFragment && b.leanFragment
  | .app f a _ _ => f.leanFragment && a.leanFragment
  | .proj _ _ e => e.leanFragment
  | _ => true

/-- Whether constant `c` occurs syntactically. -/
def mentions (c : CId) : Term → Bool
  | .const d _ => c == d
  | .app f a _ _ => f.mentions c || a.mentions c
  | .lam _ d t | .pi _ d t => d.mentions c || t.mentions c
  | .letE _ _ _ t v b => t.mentions c || v.mentions c || b.mentions c
  | .proj s _ e => s == c || e.mentions c
  | _ => false

/-- Number of nodes (a tree size; shared subterms count once per use). -/
def nodes : Term → Nat
  | .app f a _ _ => f.nodes + a.nodes + 1
  | .lam _ d t | .pi _ d t => d.nodes + t.nodes + 1
  | .letE _ _ _ t v b => t.nodes + v.nodes + b.nodes + 1
  | .proj _ _ e => e.nodes + 1
  | _ => 1

/-- Remaining node budget after visiting `t`, or `none` if `t`'s tree expansion
exceeds `b` nodes. Structural over `t`, short-circuiting as soon as the budget
is exhausted so shared DAGs cannot cause exponential walks. -/
def nodesBudget : Term → Nat → Option Nat
  | _, 0 => none
  | .app f a _ _, b + 1 => do
    let b1 ← nodesBudget f b
    nodesBudget a b1
  | .lam _ d t, b + 1 | .pi _ d t, b + 1 => do
    let b1 ← nodesBudget d b
    nodesBudget t b1
  | .letE _ _ _ t v body, b + 1 => do
    let b1 ← nodesBudget t b
    let b2 ← nodesBudget v b1
    nodesBudget body b2
  | .proj _ _ e, b + 1 =>
    nodesBudget e b
  | _, b + 1 => some b

/-- Whether `t`'s tree expansion has at most `cap` nodes. -/
def nodesLe (t : Term) (cap : Nat) : Bool :=
  (nodesBudget t (cap + 1)).isSome

/-- Collect constant IDs referenced in `t` within a node budget `b`, returning
`none` if the tree expansion of `t` exceeds `b` nodes. -/
def constsBudget : Term → Nat → List CId → Option (Nat × List CId)
  | _, 0, _ => none
  | .const c _, b + 1, acc =>
    some (b, if acc.contains c then acc else c :: acc)
  | .app f a _ _, b + 1, acc => do
    let (b1, acc1) ← constsBudget f b acc
    constsBudget a b1 acc1
  | .lam _ d t, b + 1, acc | .pi _ d t, b + 1, acc => do
    let (b1, acc1) ← constsBudget d b acc
    constsBudget t b1 acc1
  | .letE _ _ _ t v body, b + 1, acc => do
    let (b1, acc1) ← constsBudget t b acc
    let (b2, acc2) ← constsBudget v b1 acc1
    constsBudget body b2 acc2
  | .proj s _ e, b + 1, acc =>
    let acc' := if acc.contains s then acc else s :: acc
    constsBudget e b acc'
  | _, b + 1, acc => some (b, acc)

/-- The universe arguments of a Π-telescope's `i`-th binder domain head
(structural: no array indexing). -/
def domainUnivs? : Nat → Term → Option (List Univ)
  | 0, .pi _ d _ =>
    match d.spineL.1 with
    | .const _ us => some us
    | _ => none
  | i + 1, .pi _ _ t => domainUnivs? i t
  | _, _ => none

end Term

/-- The universe arguments of a recursor's major inductive, over the
recursor's own universe parameters (read off the major binder's domain). -/
def Program.majorUnivs (p : Program) (r : CId) : Option (List Univ) :=
  match p.decl? r with
  | some (.recr _ _ _ np nmot nmin ni _ _ ty) => ty.domainUnivs? (np + nmot + nmin + ni)
  | _ => none

/-- How deep a source term may nest: eight times the deepest term of a
committed program (256), and four times below the shallowest depth at which a
traversal from ingress to erasure overflows an 8 MiB stack (erasure, on a
constructor chain about 8,960 deep; the front end survives 32,768). Ingress
checks it per expression (`Ingress.depthBudget`), the recheck path again on the
whole program (`Recheck.checkSrc`), and erasure's fuel is the same
(`Lam.Erase.termFuel`). -/
def maxTermDepth : Nat := 2048

end IxCC.Src
