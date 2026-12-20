module

public import IxCK.Kernel.Name
public import IxCK.Address.Core
/- `withPtrEq` is `public` but not `@[expose]`, and its whole point here
is that it is *definitionally* `k ()`, which is what `Key.beqPtr_eq`
proves. `import all` makes that body visible **in this module only**, as in
`IxCK/Kernel/Name.lean`; the executed `Key.beq` stays the plain
`decide (· = ·)` that the kernel can still reduce. -/
import all Init.Util
import all IxCK.Address.Core

@[expose] public section

/-!
# Constant keys

What the checker knows a constant by, and the two vocabularies in which it
names constants itself:

* `Key`, the identity of a constant: an input constant's identifier
  (`Key.id`: Lean's own name in Source mode, the address its references use
  in the Ixon modes), a constant bound to a role
  (`Key.role`), or a constant the checker or the front ends' shared back half
  generates from another key (`Key.aux`);
* `Role`, the closed set of constants the checker names (the basis blocks,
  the standard and inert axioms, the literal support, the certified `Nat`
  operations), each at `roleKey r = .role r`;
* `Derived`, the shapes of the generated constants, each at
  `auxKey k d = .aux k d`.

Every fabrication of a role or derived key goes through `roleKey` and
`auxKey`, and every inspection of a derived shape (`Key.isModelSuffix`,
`Key.isProjFnShape`, `Key.isProjIota`) is a test of `Key.aux`'s shape. An
input is always `.id` or `.role`, never `.aux`: the front ends make no
derived keys, so no input name can collide with, or be refused for, a
generated shape.

Proofs reason about keys through the lemmas here, which are constructor
injectivity and disjointness: `auxKey` is injective in its base and shape
together (`auxKey_inj₂`); a derived key differs from its base
(`auxKey_ne_self`), from every role key (`auxKey_ne_roleKey`) and from every
input key (`auxKey_ne_id`); `roleKey` is injective (`roleKey_inj`), so a
`decide` between role keys is a `decide` between roles.

**Rendering.** `Key.toName` spells a key for display, each mode its own way:
an input key as its id (`Mode.idName`: an address as `#` and its first twelve
hexadecimal digits, a name as itself), `.role r` as `r.leanName`, and
`.aux k d` as `k`'s spelling with `d`'s suffix (`Derived.spell`). `ToString`
and `Repr` print that name. The checker never reads a key's spelling; the
front ends read it for their name maps only.
-/

namespace Ix.Kernel

/-! ## Roles -/

/-- The constants the checker names: the pinned basis blocks and their
recursors, the standard axioms with the families they quantify over, the
literal support, the certified `Nat` operations and the inert axioms. Closed:
a constant outside it is an input or a derived key.

The certified theory is Lean with its three standard axioms. Native
evaluation is outside it. Its three axioms (`Lean.trustCompiler`,
`Lean.ofReduceBool`, `Lean.ofReduceNat`) are roles so that a binding names
them as inert axioms, as it names `sorryAx`: declared, and used by no accepted
constant. The opaques `Lean.reduceBool` and `Lean.reduceNat` are roles because
those axioms' types mention them; no rule reduces either. -/
inductive Role where
  | nat | natZero | natSucc | natRec | bool | boolFalse | boolTrue | boolRec
  | eq | eqRefl | eqRec | punit | punitUnit | punitRec | empty | emptyRec | false | falseRec
  | true | trueIntro | and | andIntro | andRec | iff | iffIntro | iffRec
  | nonempty | nonemptyIntro | nonemptyRec | list | listNil | listCons
  | quot | quotMk | quotLift | quotInd | quotSound
  | string | stringOfList | char | charOfNat
  | natPred | natAdd | natSub | natMul | natPow | natBeq | natBle
  | natDiv | natMod | natGcd | natLand | natLor | natXor | natShiftLeft | natShiftRight
  | propext | choice | sorryAx
  | decidable | decidableIsTrue | decidableIsFalse | notProp | ofDecideEqTrue | ofDecideEqFalse
  | decidableDecide | natLe | natDecEq | natDecLe | natDecLt
  | int | intOfNat | intNegSucc | intNegOfNat | intSubNatNat | intNeg | intAdd | intSub | intMul
  | intNatAbs | intEdiv | intEmod | intPow
  | bitVec | bitVecOfNat | bitVecToNat | bitVecUlt
  | stringDecEq | byteArray | byteArrayEmpty | stringToByteArray | listAppend | stringAppend
  | ifThenElse | intLe | intDecEq | intDecLe | intDecLt | intBmod | intBdiv
  | charUtf8Size | stringUtf8ByteSize | stringBack
  | trustCompiler | reduceBool | reduceNat | ofReduceBool | ofReduceNat
  | outParam | optParam | autoParam
  deriving DecidableEq, Hashable, Ord, Repr, Inhabited

namespace Role

/-- A top-level Lean name. -/
@[inline] def topName (s : String) : Name := .str .anonymous s

/-- A two-component Lean name. -/
@[inline] def subName (a b : String) : Name := .str (.str .anonymous a) b

/-- The Lean name of a role's constant: Source mode's fixed binding, and the
role key's rendering. -/
@[inline] def leanName : Role → Name
  | .nat => topName "Nat"
  | .natZero => subName "Nat" "zero"
  | .natSucc => subName "Nat" "succ"
  | .natRec => subName "Nat" "rec"
  | .bool => topName "Bool"
  | .boolFalse => subName "Bool" "false"
  | .boolTrue => subName "Bool" "true"
  | .boolRec => subName "Bool" "rec"
  | .eq => topName "Eq"
  | .eqRefl => subName "Eq" "refl"
  | .eqRec => subName "Eq" "rec"
  | .punit => topName "PUnit"
  | .punitUnit => subName "PUnit" "unit"
  | .punitRec => subName "PUnit" "rec"
  | .empty => topName "Empty"
  | .emptyRec => subName "Empty" "rec"
  | .false => topName "False"
  | .falseRec => subName "False" "rec"
  | .true => topName "True"
  | .trueIntro => subName "True" "intro"
  | .and => topName "And"
  | .andIntro => subName "And" "intro"
  | .andRec => subName "And" "rec"
  | .iff => topName "Iff"
  | .iffIntro => subName "Iff" "intro"
  | .iffRec => subName "Iff" "rec"
  | .nonempty => topName "Nonempty"
  | .nonemptyIntro => subName "Nonempty" "intro"
  | .nonemptyRec => subName "Nonempty" "rec"
  | .list => topName "List"
  | .listNil => subName "List" "nil"
  | .listCons => subName "List" "cons"
  | .quot => topName "Quot"
  | .quotMk => subName "Quot" "mk"
  | .quotLift => subName "Quot" "lift"
  | .quotInd => subName "Quot" "ind"
  | .quotSound => subName "Quot" "sound"
  | .string => topName "String"
  | .stringOfList => subName "String" "ofList"
  | .char => topName "Char"
  | .charOfNat => subName "Char" "ofNat"
  | .natPred => subName "Nat" "pred"
  | .natAdd => subName "Nat" "add"
  | .natSub => subName "Nat" "sub"
  | .natMul => subName "Nat" "mul"
  | .natPow => subName "Nat" "pow"
  | .natBeq => subName "Nat" "beq"
  | .natBle => subName "Nat" "ble"
  | .natDiv => subName "Nat" "div"
  | .natMod => subName "Nat" "mod"
  | .natGcd => subName "Nat" "gcd"
  | .natLand => subName "Nat" "land"
  | .natLor => subName "Nat" "lor"
  | .natXor => subName "Nat" "xor"
  | .natShiftLeft => subName "Nat" "shiftLeft"
  | .natShiftRight => subName "Nat" "shiftRight"
  | .propext => topName "propext"
  | .choice => subName "Classical" "choice"
  | .sorryAx => topName "sorryAx"
  | .decidable => topName "Decidable"
  | .decidableIsTrue => subName "Decidable" "isTrue"
  | .decidableIsFalse => subName "Decidable" "isFalse"
  | .notProp => topName "Not"
  | .ofDecideEqTrue => topName "of_decide_eq_true"
  | .ofDecideEqFalse => topName "of_decide_eq_false"
  | .decidableDecide => subName "Decidable" "decide"
  | .natLe => subName "Nat" "le"
  | .natDecEq => subName "Nat" "decEq"
  | .natDecLe => subName "Nat" "decLe"
  | .natDecLt => subName "Nat" "decLt"
  | .int => topName "Int"
  | .intOfNat => subName "Int" "ofNat"
  | .intNegSucc => subName "Int" "negSucc"
  | .intNegOfNat => subName "Int" "negOfNat"
  | .intSubNatNat => subName "Int" "subNatNat"
  | .intNeg => subName "Int" "neg"
  | .intAdd => subName "Int" "add"
  | .intSub => subName "Int" "sub"
  | .intMul => subName "Int" "mul"
  | .intNatAbs => subName "Int" "natAbs"
  | .intEdiv => subName "Int" "ediv"
  | .intEmod => subName "Int" "emod"
  | .intPow => subName "Int" "pow"
  | .bitVec => topName "BitVec"
  | .bitVecOfNat => subName "BitVec" "ofNat"
  | .bitVecToNat => subName "BitVec" "toNat"
  | .bitVecUlt => subName "BitVec" "ult"
  | .stringDecEq => subName "String" "decEq"
  | .byteArray => topName "ByteArray"
  | .byteArrayEmpty => subName "ByteArray" "empty"
  | .stringToByteArray => subName "String" "toByteArray"
  | .listAppend => subName "List" "append"
  | .stringAppend => subName "String" "append"
  | .ifThenElse => topName "ite"
  | .intLe => subName "Int" "le"
  | .intDecEq => subName "Int" "decEq"
  | .intDecLe => subName "Int" "decLe"
  | .intDecLt => subName "Int" "decLt"
  | .intBmod => subName "Int" "bmod"
  | .intBdiv => subName "Int" "bdiv"
  | .charUtf8Size => subName "Char" "utf8Size"
  | .stringUtf8ByteSize => subName "String" "utf8ByteSize"
  | .stringBack => subName "String" "back"
  | .trustCompiler => subName "Lean" "trustCompiler"
  | .reduceBool => subName "Lean" "reduceBool"
  | .reduceNat => subName "Lean" "reduceNat"
  | .ofReduceBool => subName "Lean" "ofReduceBool"
  | .ofReduceNat => subName "Lean" "ofReduceNat"
  | .outParam => topName "outParam"
  | .optParam => topName "optParam"
  | .autoParam => topName "autoParam"

/-- The arity at which the kernel may consume a type annotation.
`outParam` and `semiOutParam` have the same Ixon content. -/
def wrapperArity? : Role → Option Nat
  | .outParam => some 1
  | .optParam | .autoParam => some 2
  | _ => none

/-- Every role, in declaration order. -/
def all : List Role :=
  [.nat, .natZero, .natSucc, .natRec, .bool, .boolFalse, .boolTrue, .boolRec,
   .eq, .eqRefl, .eqRec, .punit, .punitUnit, .punitRec, .empty, .emptyRec, .false, .falseRec,
   .true, .trueIntro, .and, .andIntro, .andRec, .iff, .iffIntro, .iffRec,
   .nonempty, .nonemptyIntro, .nonemptyRec, .list, .listNil, .listCons,
   .quot, .quotMk, .quotLift, .quotInd, .quotSound, .string, .stringOfList, .char, .charOfNat,
   .natPred, .natAdd, .natSub, .natMul, .natPow, .natBeq, .natBle,
   .natDiv, .natMod, .natGcd, .natLand, .natLor, .natXor, .natShiftLeft, .natShiftRight,
   .propext, .choice, .sorryAx,
   .decidable, .decidableIsTrue, .decidableIsFalse, .notProp, .ofDecideEqTrue, .ofDecideEqFalse,
   .decidableDecide, .natLe, .natDecEq, .natDecLe, .natDecLt,
   .int, .intOfNat, .intNegSucc, .intNegOfNat, .intSubNatNat, .intNeg, .intAdd, .intSub, .intMul,
   .intNatAbs, .intEdiv, .intEmod, .intPow,
   .bitVec, .bitVecOfNat, .bitVecToNat, .bitVecUlt,
   .stringDecEq, .byteArray, .byteArrayEmpty, .stringToByteArray, .listAppend, .stringAppend,
   .ifThenElse, .intLe, .intDecEq, .intDecLe, .intDecLt, .intBmod, .intBdiv,
   .charUtf8Size, .stringUtf8ByteSize, .stringBack,
   .trustCompiler, .reduceBool, .reduceNat, .ofReduceBool, .ofReduceNat,
   .outParam, .optParam, .autoParam]

theorem mem_all (r : Role) : r ∈ all := by cases r <;> decide

/-- The role whose Lean name is `n`, if any. -/
def ofLeanName? (n : Name) : Option Role := all.find? (decide <| ·.leanName = n)

theorem ofLeanName?_leanName (r : Role) : ofLeanName? r.leanName = some r := by
  cases r <;> decide

theorem leanName_inj {r s : Role} : r.leanName = s.leanName ↔ r = s := by
  constructor
  · intro h
    have h' := ofLeanName?_leanName r
    rw [h, ofLeanName?_leanName] at h'
    exact (Option.some.inj h').symm
  · intro h; rw [h]

/-- **The recursor of a basis inductive role**: the role of `T.rec` for the
inductive `T`, for the roles whose recursor is itself a role. -/
def recOf : Role → Option Role
  | .nat => some .natRec
  | .bool => some .boolRec
  | .eq => some .eqRec
  | .punit => some .punitRec
  | .empty => some .emptyRec
  | .false => some .falseRec
  | .and => some .andRec
  | .iff => some .iffRec
  | .nonempty => some .nonemptyRec
  | _ => none

/-- `recOf`, case by case. -/
theorem recOf_eq_some {r r' : Role} :
    r.recOf = some r' ↔
      (r = .nat ∧ r' = .natRec) ∨ (r = .bool ∧ r' = .boolRec) ∨ (r = .eq ∧ r' = .eqRec) ∨
      (r = .punit ∧ r' = .punitRec) ∨ (r = .empty ∧ r' = .emptyRec) ∨
      (r = .false ∧ r' = .falseRec) ∨ (r = .and ∧ r' = .andRec) ∨
      (r = .iff ∧ r' = .iffRec) ∨ (r = .nonempty ∧ r' = .nonemptyRec) := by
  cases r <;> simp [recOf, eq_comm]

end Role

/-! ## Derived shapes -/

/-- **The shapes of generated constants.** At a base key `k`:
* `model`: the model companion of a block member, constructor or recursor;
  `impl` (under `model`): the modeller's namespace, never declared;
* `tag`, `auxFamily` (under `impl`): the tag family and the auxiliary family;
  `member k` (under either): its constructor for member `k`; `ctor j` (under
  the auxiliary family's `member k`): its constructor for member `k`'s
  constructor `j`; `recursor`: their recursors;
* `iota j` (under a recursor's `model`): the iota theorem of rule `j`;
  `eta`, `unitlike` (under `model`): the capability theorems;
* `projModel i` (under `model`): field `i`'s model projection; `projIota`
  (under it): its constructor-reduction theorem;
* `projFn i`: field `i`'s installed projection function; `projTable`: the
  structure's projection table;
* `pack j`, `unpack j`, `unpackPack j`, `packUnpack j`, `congrPack j`,
  `unpackAll`, `packUnpackAll`, `implRec` (under `impl`): the nested
  modeller's transport definitions.

An input recursor (`T.rec`, `T.rec_j`) is never derived: it is an input key. -/
inductive Derived where
  | model | impl | tag | auxFamily | member (k : Nat) | ctor (j : Nat) | recursor
  | iota (j : Nat) | eta | unitlike | projModel (i : Nat) | projIota
  | projFn (i : Nat) | projTable
  | pack (j : Nat) | unpack (j : Nat) | unpackPack (j : Nat) | packUnpack (j : Nat)
  | congrPack (j : Nat) | unpackAll | packUnpackAll | implRec
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- `s` followed by the decimal digits of `j`. -/
def indexedStr (s : String) (j : Nat) : String := s ++ toString j

/-- **The spelling of shape `d` at a base spelled `n`**: the name the
generated constant had while keys were names. Display only (`Key.toName`). -/
def Derived.spell (n : Name) : Derived → Name
  | .model => n.str "_model"
  | .impl => n.str "_impl"
  | .tag => n.str "tag"
  | .auxFamily => n.str "aux"
  | .member i => n.num i
  | .ctor j => n.str (indexedStr "ctor_" j)
  | .recursor => n.str "rec"
  | .iota j => n.str (indexedStr "iota_" j)
  | .eta => n.str "eta"
  | .unitlike => n.str "unitlike"
  | .projModel i => n.str (indexedStr "proj_" i)
  | .projIota => n.str "iota"
  | .projFn i => (n.str "proj").num i
  | .projTable => (n.str "projTable").num 0
  | .pack j => n.str (indexedStr "pack_" j)
  | .unpack j => n.str (indexedStr "unpack_" j)
  | .unpackPack j => n.str (indexedStr "unpackPack_" j)
  | .packUnpack j => n.str (indexedStr "packUnpack_" j)
  | .congrPack j => n.str (indexedStr "congrPack_" j)
  | .unpackAll => n.str "unpack"
  | .packUnpackAll => n.str "packUnpack"
  | .implRec => n.str "rec"

/-! ## Modes -/

/-- **The checker's modes**: what identifies an input constant,
and what display data a term carries.
* `anon`: Ixon, anonymous: identity by address, no names;
* `meta`: Ixon with its metadata: identity by address, names for display;
* `source`: Lean through `CanonM`, unhashed: identity by Lean name.

The checker is generic in the mode. Its theorems hold in every mode while no
term carries display data (`Mode.D` is used from step 6 on); they are stated
at `.anon` (the Ixon entry) and `.source` (the Lean ingress). -/
inductive Mode where
  | anon | «meta» | source
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Mode

/-- What identifies an input constant: its address in the Ixon modes (the
address in a record's `refs` table: a singleton's own, a block member's
projection record's), its name in Source mode. -/
@[reducible] def Id : Mode → Type
  | .anon | .meta => Address
  | .source => Name

/-- Display data: present only in `.meta`, and never read by the checker. -/
@[reducible] def D : Mode → Type → Type
  | .meta, α => α
  | .anon, _ | .source, _ => Unit

/-! ### Display fields

A display field has type `md.D α`: a value in `.meta`, `()` elsewhere. The
instances below case on the mode, so a structure with display fields derives
`DecidableEq`, `Repr` and `Inhabited` at every mode. The reader's output
carries `.meta`'s display (`Reader.Read.display`: the names the `.ixe`'s
metadata gives the keys a record declares), which the meta reader fills; the
checker's own types carry none, and no checker code reads a display field
(the display-use audit, `IxCK/Kernel/Audit/Display.lean`). -/

/-- The empty display: `default` in `.meta`, `()` elsewhere. -/
def D.none [Inhabited α] : {md : Mode} → md.D α
  | .meta => default
  | .anon | .source => ()

/-- A display field holding `a` in `.meta`; `()` elsewhere. -/
def D.mk : {md : Mode} → α → md.D α
  | .meta, a => a
  | .anon, _ | .source, _ => ()

/-- A display field's value, in `.meta`; `none` elsewhere. For renderers. -/
def D.get? : {md : Mode} → md.D α → Option α
  | .meta, a => some a
  | .anon, _ | .source, _ => Option.none

instance {md : Mode} [Inhabited α] : Inhabited (md.D α) := ⟨D.none⟩

/-- Display fields compare as their values in `.meta`; elsewhere they are
`()`. -/
def D.decEq [DecidableEq α] : (md : Mode) → DecidableEq (md.D α)
  | .meta => inferInstanceAs (DecidableEq α)
  | .anon | .source => inferInstanceAs (DecidableEq Unit)

instance {md : Mode} [DecidableEq α] : DecidableEq (md.D α) := D.decEq md

/-- Display fields print as their values in `.meta`, as `()` elsewhere. -/
def D.repr [Repr α] : {md : Mode} → md.D α → Nat → Std.Format
  | .meta, a, p => reprPrec a p
  | .anon, _, _ | .source, _, _ => "()"

instance {md : Mode} [Repr α] : Repr (md.D α) := ⟨D.repr⟩

/-- Input ids compare as addresses or as names. -/
def decEqId : (md : Mode) → DecidableEq md.Id
  | .anon | .meta => inferInstanceAs (DecidableEq Address)
  | .source => inferInstanceAs (DecidableEq Name)

instance {md : Mode} : DecidableEq md.Id := decEqId md

/-- An input id's share of its key's hash: an address's leading eight bytes
(`Hashable Address`), a name's cached hash. -/
def idHash : {md : Mode} → md.Id → UInt64
  | .anon, a | .meta, a => hash a
  | .source, n => n.hashData

/-- An input id for display: an address as its first twelve hexadecimal
digits after `#`, a name as itself. -/
def idName : {md : Mode} → md.Id → Name
  | .anon, a | .meta, a => .str .anonymous ("#" ++ (hexOfBytes a.hash).take 12)
  | .source, n => n

/-- The id an Ixon address gives an input constant: the address itself in the
modes keyed by address; none in Source mode (its ids are names, and its one
reading of Ixon records, the prelude's, names every constant by its role). -/
def addressId? : (md : Mode) → Address → Option md.Id
  | .anon, a | .meta, a => some a
  | .source, _ => none

end Mode

/-! ## Keys -/

/-- **What identifies a constant.**
* `id i`: an input constant, by its identifier (`md.Id`);
* `role r`: the constant bound to role `r` (the front ends rename a bound
  constant to its role);
* `aux k d`: the constant of shape `d` that the checker or the front ends'
  shared back half generates from `k`. No input is ever `aux`. -/
inductive Key (md : Mode) where
  | id (i : md.Id)
  | role (r : Role)
  | aux (base : Key md) (d : Derived)
with
  /-- The cached hash of a key: an input key's is its id's
  (`Mode.idHash`), a role key and a derived key mix their role's or shape's
  hash. -/
  @[computed_field] hashData : (md : Mode) → Key md → UInt64
    | _, .id i => Mode.idHash i
    | _, .role r => mixHash 1741 (hash r)
    | _, .aux k d => mixHash k.hashData (hash d)

/-- Pure 0-based index of each `Role` in `Role.all` (`0..110 < 128`), for
7-bit radix trie indexing without hashing. -/
def Role.toIdx : Role → Nat
  | .nat => 0 | .natZero => 1 | .natSucc => 2 | .natRec => 3
  | .bool => 4 | .boolFalse => 5 | .boolTrue => 6 | .boolRec => 7
  | .eq => 8 | .eqRefl => 9 | .eqRec => 10
  | .punit => 11 | .punitUnit => 12 | .punitRec => 13
  | .empty => 14 | .emptyRec => 15 | .false => 16 | .falseRec => 17
  | .true => 18 | .trueIntro => 19 | .and => 20 | .andIntro => 21 | .andRec => 22
  | .iff => 23 | .iffIntro => 24 | .iffRec => 25
  | .nonempty => 26 | .nonemptyIntro => 27 | .nonemptyRec => 28
  | .list => 29 | .listNil => 30 | .listCons => 31
  | .quot => 32 | .quotMk => 33 | .quotLift => 34 | .quotInd => 35 | .quotSound => 36
  | .string => 37 | .stringOfList => 38 | .char => 39 | .charOfNat => 40
  | .natPred => 41 | .natAdd => 42 | .natSub => 43 | .natMul => 44
  | .natPow => 45 | .natBeq => 46 | .natBle => 47
  | .natDiv => 48 | .natMod => 49 | .natGcd => 50
  | .natLand => 51 | .natLor => 52 | .natXor => 53
  | .natShiftLeft => 54 | .natShiftRight => 55
  | .propext => 56 | .choice => 57 | .sorryAx => 58
  | .decidable => 59 | .decidableIsTrue => 60 | .decidableIsFalse => 61
  | .notProp => 62 | .ofDecideEqTrue => 63 | .ofDecideEqFalse => 64
  | .decidableDecide => 65 | .natLe => 66 | .natDecEq => 67 | .natDecLe => 68 | .natDecLt => 69
  | .int => 70 | .intOfNat => 71 | .intNegSucc => 72 | .intNegOfNat => 73
  | .intSubNatNat => 74 | .intNeg => 75 | .intAdd => 76 | .intSub => 77 | .intMul => 78
  | .intNatAbs => 79 | .intEdiv => 80 | .intEmod => 81 | .intPow => 82
  | .bitVec => 83 | .bitVecOfNat => 84 | .bitVecToNat => 85 | .bitVecUlt => 86
  | .stringDecEq => 87 | .byteArray => 88 | .byteArrayEmpty => 89
  | .stringToByteArray => 90 | .listAppend => 91 | .stringAppend => 92
  | .ifThenElse => 93 | .intLe => 94 | .intDecEq => 95 | .intDecLe => 96
  | .intDecLt => 97 | .intBmod => 98 | .intBdiv => 99
  | .charUtf8Size => 100 | .stringUtf8ByteSize => 101 | .stringBack => 102
  | .trustCompiler => 103 | .reduceBool => 104 | .reduceNat => 105
  | .ofReduceBool => 106 | .ofReduceNat => 107
  | .outParam => 108 | .optParam => 109 | .autoParam => 110

theorem Role.toIdx_lt (r : Role) : r.toIdx < 128 := by
  cases r <;> decide

theorem Role.all_getElem?_toIdx (r : Role) : Role.all[r.toIdx]? = some r := by
  cases r <;> rfl

theorem Role.toIdx_inj {r₁ r₂ : Role} (h : r₁.toIdx = r₂.toIdx) : r₁ = r₂ := by
  have h1 := Role.all_getElem?_toIdx r₁
  rw [h, Role.all_getElem?_toIdx] at h1
  exact (Option.some.inj h1).symm

/-! ## First-order structural equalities (zero `DecidableEq` / `List.beq` closures) -/

/-- Byte-first structural equality on `List UInt8` (nested single-scrutinee `match`, zero closures). -/
def uint8ListEq : List UInt8 → List UInt8 → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' => Nat.beq x.toNat y.toNat && uint8ListEq xs ys'

/-- Byte-first structural equality on `Address` (`addressEq_eq` proves it equals `BEq.beq`). -/
@[inline] def addressEq (a b : Address) : Bool :=
  uint8ListEq a.hash.data.toList b.hash.data.toList

/-- First-order equality on `Role` via its bijective index (`0..110`), avoiding 111-ctor `DecidableEq`. -/
@[inline] def roleEqFO (a b : Role) : Bool :=
  Nat.beq a.toIdx b.toIdx

/-- Constructor tag of `Derived` (`0..21`), enumerating all 22 constructors explicitly. -/
def derivedTag : Derived → Nat
  | .model => 0 | .impl => 1 | .tag => 2 | .auxFamily => 3
  | .member _ => 4 | .ctor _ => 5 | .recursor => 6 | .iota _ => 7
  | .eta => 8 | .unitlike => 9 | .projModel _ => 10 | .projIota => 11
  | .projFn _ => 12 | .projTable => 13 | .pack _ => 14 | .unpack _ => 15
  | .unpackPack _ => 16 | .packUnpack _ => 17 | .congrPack _ => 18
  | .unpackAll => 19 | .packUnpackAll => 20 | .implRec => 21

/-- Numeric payload of `Derived` (`0` for nullary constructors), enumerating all 22 constructors explicitly. -/
def derivedArg : Derived → Nat
  | .model => 0 | .impl => 0 | .tag => 0 | .auxFamily => 0
  | .member k => k | .ctor j => j | .recursor => 0 | .iota j => j
  | .eta => 0 | .unitlike => 0 | .projModel i => i | .projIota => 0
  | .projFn i => i | .projTable => 0 | .pack j => j | .unpack j => j
  | .unpackPack j => j | .packUnpack j => j | .congrPack j => j
  | .unpackAll => 0 | .packUnpackAll => 0 | .implRec => 0

/-- First-order equality on `Derived` (2 `Nat.beq`s, zero `DecidableEq` closures). -/
@[inline] def derivedEqFO (a b : Derived) : Bool :=
  Nat.beq (derivedTag a) (derivedTag b) && Nat.beq (derivedArg a) (derivedArg b)

/-- First-order equality on `String` via its UTF-8 bytes (zero `String.decEq`,
zero `List.hasDecEq`, zero `Char` decoding). -/
@[inline] def stringEqFO (a b : String) : Bool :=
  uint8ListEq a.toByteArray.data.toList b.toByteArray.data.toList

/-- First-order structural equality on `Name` (nested single-scrutinee `match`,
zero `DecidableEq Name`, zero `String.decEq`). -/
def nameEqFO : Name → Name → Bool
  | .anonymous, b =>
    match b with
    | .anonymous => true
    | .str _ _ => false
    | .num _ _ => false
  | .str p₁ s₁, b =>
    match b with
    | .anonymous => false
    | .str p₂ s₂ => stringEqFO s₁ s₂ && nameEqFO p₁ p₂
    | .num _ _ => false
  | .num p₁ n₁, b =>
    match b with
    | .anonymous => false
    | .str _ _ => false
    | .num p₂ n₂ => Nat.beq n₁ n₂ && nameEqFO p₁ p₂

/-- Mode-specialized first-order equality on `md.Id` (`addressEq` in `.anon`/`.meta`,
`nameEqFO` in `.source`; zero `DecidableEq`). -/
def keyIdEqFO : {md : Mode} → md.Id → md.Id → Bool
  | .anon, a, b => addressEq a b
  | .meta, a, b => addressEq a b
  | .source, a, b => nameEqFO a b

/-- First-order structural equality on `Key md` (nested single-scrutinee `match`, zero `DecidableEq`). -/
def keyEqFO : Key md → Key md → Bool
  | .id a, b =>
    match b with
    | .id b' => keyIdEqFO a b'
    | .role _ => false
    | .aux _ _ => false
  | .role r₁, b =>
    match b with
    | .id _ => false
    | .role r₂ => roleEqFO r₁ r₂
    | .aux _ _ => false
  | .aux k₁ d₁, b =>
    match b with
    | .id _ => false
    | .role _ => false
    | .aux k₂ d₂ => derivedEqFO d₁ d₂ && keyEqFO k₁ k₂

/-! ## `Nat.beq` and `addressEq` lawfulness -/

theorem natBeq_eq_beq (a b : Nat) : Nat.beq a b = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem natBeq_eq_true (a b : Nat) : (Nat.beq a b = true) ↔ a = b := by
  rw [natBeq_eq_beq, beq_iff_eq]

theorem natBeq_refl (a : Nat) : Nat.beq a a = true := by
  exact Nat.beq_refl a

theorem natBeq_eq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  rw [natBeq_eq_beq]; exact beq_false_of_ne h

theorem uint8ListEq_eq : ∀ (xs ys : List UInt8), uint8ListEq xs ys = decide (xs = ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [uint8ListEq, uint8ListEq_eq xs ys]
    by_cases hxy : x = y
    · subst hxy
      simp only [natBeq_refl, Bool.true_and]
      by_cases hxs : xs = ys <;> simp [hxs]
    · have hne : x.toNat ≠ y.toNat := fun h => hxy (UInt8.toNat_inj.mp h)
      simp [natBeq_eq_false_of_ne hne, hxy]

theorem addressEq_eq (a b : Address) : addressEq a b = decide (a = b) := by
  unfold addressEq
  rw [uint8ListEq_eq]
  cases a with | mk ha =>
  cases b with | mk hb =>
  cases ha with | mk da =>
  cases hb with | mk db =>
  cases da with | mk la =>
  cases db with | mk lb =>
  by_cases h : la = lb
  · subst h; simp
  · simp [h]

theorem addressEq_iff {a b : Address} : addressEq a b = true ↔ a = b := by
  rw [addressEq_eq, decide_eq_true_iff]

@[simp] theorem roleEqFO_eq (a b : Role) : roleEqFO a b = (a == b) := by
  unfold roleEqFO
  by_cases h : a = b
  · subst h; simp
  · have hne : a.toIdx ≠ b.toIdx := fun heq => h (Role.toIdx_inj heq)
    simp [natBeq_eq_false_of_ne hne, beq_false_of_ne h]

private def derivedOfTagArg (t a : Nat) : Option Derived :=
  match t with
  | 0 => some .model | 1 => some .impl | 2 => some .tag | 3 => some .auxFamily
  | 4 => some (.member a) | 5 => some (.ctor a) | 6 => some .recursor | 7 => some (.iota a)
  | 8 => some .eta | 9 => some .unitlike | 10 => some (.projModel a) | 11 => some .projIota
  | 12 => some (.projFn a) | 13 => some .projTable | 14 => some (.pack a)
  | 15 => some (.unpack a) | 16 => some (.unpackPack a) | 17 => some (.packUnpack a)
  | 18 => some (.congrPack a) | 19 => some .unpackAll | 20 => some .packUnpackAll
  | 21 => some .implRec | _ => none

private theorem derivedOfTagArg_self (d : Derived) :
    derivedOfTagArg (derivedTag d) (derivedArg d) = some d := by
  cases d <;> rfl

private theorem derived_eq_of_tag_arg {a b : Derived}
    (ht : derivedTag a = derivedTag b) (ha : derivedArg a = derivedArg b) : a = b := by
  have h1 := derivedOfTagArg_self a
  rw [ht, ha, derivedOfTagArg_self] at h1
  exact (Option.some.inj h1).symm

@[simp] theorem derivedEqFO_eq (a b : Derived) : derivedEqFO a b = (a == b) := by
  unfold derivedEqFO
  by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne h]
    cases ht : Nat.beq (derivedTag a) (derivedTag b) with
    | false => rfl
    | true =>
      cases ha : Nat.beq (derivedArg a) (derivedArg b) with
      | false => rfl
      | true =>
        exact absurd (derived_eq_of_tag_arg (Nat.eq_of_beq_eq_true ht)
          (Nat.eq_of_beq_eq_true ha)) h

@[simp] theorem stringEqFO_eq (a b : String) : stringEqFO a b = (a == b) := by
  unfold stringEqFO
  rw [uint8ListEq_eq, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h
    have hd : a.toByteArray.data = b.toByteArray.data := Array.toList_inj.mp h
    have hba : a.toByteArray = b.toByteArray := by
      cases h1 : a.toByteArray
      cases h2 : b.toByteArray
      simp_all
    exact String.toByteArray_inj.mp hba
  · intro h; subst h; rfl

@[simp] theorem nameEqFO_eq : ∀ (a b : Name), nameEqFO a b = (a == b)
  | .anonymous, b => by
    cases b with
    | anonymous => exact (BEq.rfl (a := Name.anonymous)).symm
    | str _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | num _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
  | .str p₁ s₁, b => by
    cases b with
    | anonymous => exact (beq_false_of_ne (by intro h; cases h)).symm
    | str p₂ s₂ =>
      simp only [nameEqFO, stringEqFO_eq, nameEqFO_eq p₁ p₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Name.str.injEq]
      exact ⟨fun ⟨hs, hp⟩ => ⟨hp, hs⟩, fun ⟨hp, hs⟩ => ⟨hs, hp⟩⟩
    | num _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
  | .num p₁ n₁, b => by
    cases b with
    | anonymous => exact (beq_false_of_ne (by intro h; cases h)).symm
    | str _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | num p₂ n₂ =>
      simp only [nameEqFO, nameEqFO_eq p₁ p₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, natBeq_eq_true, beq_iff_eq, Name.num.injEq]
      exact ⟨fun ⟨hn, hp⟩ => ⟨hp, hn⟩, fun ⟨hp, hn⟩ => ⟨hn, hp⟩⟩

@[simp] theorem keyIdEqFO_eq {md : Mode} (a b : md.Id) : keyIdEqFO a b = (a == b) := by
  cases md with
  | anon => exact (addressEq_eq a b).trans (by rw [Bool.eq_iff_iff]; simp)
  | «meta» => exact (addressEq_eq a b).trans (by rw [Bool.eq_iff_iff]; simp)
  | source => exact nameEqFO_eq a b

theorem keyEqFO_iff {a b : Key md} : keyEqFO a b = true ↔ a = b := by
  induction a generalizing b with
  | id i | role r => cases b <;> simp [keyEqFO]
  | aux a d ih =>
    cases b <;> simp [keyEqFO, ih, and_comm]

/-- A derived decider would retain proof-valued continuations in the circuit
translation. The structural comparison uses the same bytes and tags as the trie. -/
def instDecidableEqKey.decEq {md : Mode} (a b : Key md) : Decidable (a = b) :=
  match h : keyEqFO a b with
  | true => isTrue (keyEqFO_iff.mp h)
  | false => isFalse fun he => Bool.noConfusion (h.symm.trans (keyEqFO_iff.mpr he))

instance instDecidableEqKey {md : Mode} : DecidableEq (Key md) :=
  instDecidableEqKey.decEq

instance : Inhabited (Key md) := ⟨.role default⟩

/-- Hashing a key is an `O(1)` field read. -/
instance : Hashable (Key md) := ⟨Key.hashData md⟩

/-- The executed key equality: definitionally `decide (a = b)`, so the
kernel, `by decide` and `#guard` see structural equality, with `beqPtr`
substituted by the compiler on the `@[csimp]` equation below (as
`Name.beq_eq_beqPtr`). -/
def Key.beq (a b : Key md) : Bool := decide (a = b)

instance : BEq (Key md) := ⟨Key.beq⟩

/-- `Key.beq` is lawful: it *is* `decide (· = ·)`. -/
instance : LawfulBEq (Key md) where
  eq_of_beq h := of_decide_eq_true h
  rfl := by simp [BEq.beq, Key.beq]

/-! ## Renaming -/

/-- **A renaming of input keys**: `.id i` becomes `.id (f i)`, a
role key is fixed, and a derived key is renamed through its base. The bridge
from Source to Ixon renames by `Key.map f` with `f` a Lean name's compiled
address (`Ix.Cert.RenamingLemma`). -/
def Key.map {md md' : Mode} (f : md.Id → md'.Id) : Key md → Key md'
  | .id i => .id (f i)
  | .role r => .role r
  | .aux k d => .aux (k.map f) d

/-- **The base of a key**: the key with its derivations stripped. -/
def Key.base : Key md → Key md
  | .aux k _ => k.base
  | k => k

/-- **The prelude's shape** (pinned): the role keys its twelve declarations
name, in order (`Ix.Kernel.Reader.preludeFor` checks the prelude it reads
against it): the basis blocks `Eq`, `Nat`, `PUnit`, `Empty`, `False`, the
quotient package's four records and `Quot.sound`, then `And` and `Bool`. -/
def preludeShape : List (List Role) :=
  [[.eq, .eqRefl, .eqRec], [.nat, .natZero, .natSucc, .natRec], [.punit, .punitUnit, .punitRec],
   [.empty, .emptyRec], [.false, .falseRec], [.quot], [.quotMk], [.quotLift], [.quotInd],
   [.quotSound], [.and, .andIntro, .andRec], [.bool, .boolFalse, .boolTrue, .boolRec]]

/-- The number of the prelude's declarations, the fold input's front. -/
def preludeSize : Nat := preludeShape.length

/-- **A prelude role's key** (a base the front alone may declare). -/
def Key.isPreludeRole : Key md → Bool
  | .role r => preludeShape.any (·.contains r)
  | _ => false

/-! ## Rendering -/

/-- **A key's spelling**: an input key's id as `Mode.idName` shows it,
`.role r` as `r.leanName`, `.aux k d` as `k`'s spelling with `d`'s suffix. For
messages, rows and the front ends' name maps only. -/
def Key.toName : Key md → Name
  | .id i => Mode.idName i
  | .role r => r.leanName
  | .aux k d => d.spell k.toName

instance : ToString (Key md) := ⟨fun k => k.toName.toString⟩

/-- A key prints as its spelling's `Repr`. -/
instance : Repr (Key md) := ⟨fun k prec => reprPrec k.toName prec⟩

/-! ## Source mode's naming -/

/-- The roles by their Lean names. -/
def Role.byLeanName : Std.HashMap Name Role :=
  all.foldl (fun m r => m.insert r.leanName r) {}

/-- **The key of the constant Lean names `n`**, under Source mode's fixed
binding: the role whose Lean name `n` is, otherwise the input key `n`. For
the front ends and their tests; the checker never reads a key's name. -/
def Key.ofName (n : Name) : Key .source :=
  match Role.byLeanName[n]? with
  | some r => .role r
  | none => .id n

/-! ## Role and derived keys -/

/-- **The key of a role's constant.** -/
@[reducible, inline] def roleKey (r : Role) : Key md := .role r

/-- **The key of a generated constant**: shape `d` at base `k`. -/
@[inline] def auxKey (k : Key md) (d : Derived) : Key md := .aux k d

/-- Role keys are distinct exactly when their roles are. -/
@[simp] theorem roleKey_inj {r s : Role} : (roleKey r : Key md) = roleKey s ↔ r = s := by
  simp [roleKey]

theorem roleKey_ne {r s : Role} (h : r ≠ s) : (roleKey r : Key md) ≠ roleKey s :=
  fun e => h (roleKey_inj.mp e)

/-- A role key is not an input key. -/
@[simp] theorem roleKey_ne_id (r : Role) (n : md.Id) : (roleKey r : Key md) ≠ .id n := nofun

/-- A derived key is larger than its base. -/
theorem sizeOf_lt_auxKey (k : Key md) (d : Derived) : sizeOf k < sizeOf (auxKey k d) := by
  simp [auxKey]; omega

/-- A derived key is not its base. -/
theorem auxKey_ne_self (k : Key md) (d : Derived) : auxKey k d ≠ k := fun h =>
  absurd (h ▸ sizeOf_lt_auxKey k d) (Nat.lt_irrefl _)

/-- A key derived twice is not its base. -/
theorem auxKey_auxKey_ne_self (k : Key md) (d d' : Derived) : auxKey (auxKey k d) d' ≠ k :=
  fun h => absurd (h ▸ Nat.lt_trans (sizeOf_lt_auxKey k d) (sizeOf_lt_auxKey _ d'))
    (Nat.lt_irrefl _)

/-- **`auxKey` is injective in its base.** -/
@[simp] theorem auxKey_inj {k k' : Key md} {d : Derived} : auxKey k d = auxKey k' d ↔ k = k' := by
  simp [auxKey]

/-- **`auxKey` is injective in its base and its shape together.** -/
theorem auxKey_inj₂ {k k' : Key md} {d d' : Derived} (h : auxKey k d = auxKey k' d') :
    k = k' ∧ d = d' := by
  simpa [auxKey] using h

/-- **Distinct shapes at one base are distinct keys.** -/
theorem auxKey_derived_eq {k : Key md} {d d' : Derived} (h : auxKey k d = auxKey k d') : d = d' :=
  (auxKey_inj₂ h).2

/-- **Different shapes are different keys**, at any bases. -/
theorem auxKey_ne_auxKey {k k' : Key md} {d d' : Derived} (hne : d ≠ d') :
    auxKey k d ≠ auxKey k' d' := fun h => hne (auxKey_inj₂ h).2

/-- The shapes whose spelling ends in a number: a member's constructor, a
projection function, a projection table. -/
def Derived.endsNum : Derived → Bool
  | .member _ | .projFn _ | .projTable => true
  | _ => false

/-- **Shapes of different ends are different keys**, at any bases. -/
theorem auxKey_ne_of_endsNum {k k' : Key md} {d d' : Derived} (h : d.endsNum ≠ d'.endsNum) :
    auxKey k d ≠ auxKey k' d' :=
  auxKey_ne_auxKey fun e => h (e ▸ rfl)

/-- **A derived key is not a role key.** -/
@[simp] theorem auxKey_ne_roleKey (k : Key md) (d : Derived) (r : Role) : auxKey k d ≠ roleKey r :=
  nofun

/-- **A derived key is not an input key.** -/
@[simp] theorem auxKey_ne_id (k : Key md) (d : Derived) (n : md.Id) : auxKey k d ≠ .id n := nofun

/-! ## Views of derived shapes

The inspections of a key's shape, each a test of `Key.aux`'s constructor. No
input key (`.id`, `.role`) has a derived shape. -/

namespace Key

/-- Is `k` a model companion, `auxKey _ .model`? -/
def isModelSuffix : Key md → Bool
  | .aux _ .model => true
  | _ => false

/-- Is `k` an installed projection function `auxKey _ (.projFn i)` or a
projection table `auxKey _ .projTable`? Both shapes are reserved for the
checker's own installs. -/
def isProjFnShape : Key md → Bool
  | .aux _ (.projFn _) => true
  | .aux _ .projTable => true
  | _ => false

/-- Is `k` a projection's constructor-reduction theorem, `auxKey _ .projIota`? -/
def isProjIota : Key md → Bool
  | .aux _ .projIota => true
  | _ => false

@[simp] theorem isModelSuffix_id (n : md.Id) : (Key.id (md := md) n).isModelSuffix = false := rfl
@[simp] theorem isModelSuffix_role (r : Role) : (Key.role (md := md) r).isModelSuffix = false := rfl
@[simp] theorem isProjFnShape_id (n : md.Id) : (Key.id (md := md) n).isProjFnShape = false := rfl
@[simp] theorem isProjFnShape_role (r : Role) : (Key.role (md := md) r).isProjFnShape = false := rfl

end Key

theorem isModelSuffix_iff {k : Key md} : k.isModelSuffix = true ↔ ∃ b, k = auxKey b .model := by
  constructor
  · intro h
    match k, h with
    | .aux b .model, _ => exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩; rfl

theorem isModelSuffix_auxKey (k : Key md) (d : Derived) :
    (auxKey k d).isModelSuffix = (d == .model) := by
  cases d <;> rfl

@[simp] theorem isProjFnShape_auxKey_projFn (k : Key md) (i : Nat) :
    (auxKey k (.projFn i)).isProjFnShape = true := rfl

@[simp] theorem isProjFnShape_auxKey_projTable (k : Key md) :
    (auxKey k .projTable).isProjFnShape = true := rfl

/-- A derived key has the projection shape exactly at the projection shapes. -/
theorem isProjFnShape_auxKey (k : Key md) (d : Derived) :
    (auxKey k d).isProjFnShape = (d matches .projFn _ | .projTable) := by
  cases d <;> rfl

theorem isProjIota_auxKey (k : Key md) (d : Derived) :
    (auxKey k d).isProjIota = (d == .projIota) := by
  cases d <;> rfl

/-- A model companion is not a key of another shape. -/
theorem auxKey_model_ne {n m : Key md} (hm : m.isModelSuffix = false) : auxKey n .model ≠ m := by
  intro h
  subst h
  exact absurd hm (by rw [isModelSuffix_auxKey]; decide)

/-- A projection function is not a key of another shape. -/
theorem auxKey_projFn_ne {T n : Key md} {j : Nat} (h : n.isProjFnShape = false) :
    auxKey T (.projFn j) ≠ n := by
  intro he
  subst he
  exact absurd h (by rw [isProjFnShape_auxKey_projFn]; decide)

/-! ## Compiler-trust inert roles (§7.10)

The five compiler-trust roles (`Lean.trustCompiler`, `Lean.ofReduceBool`,
`Lean.ofReduceNat`, and the opaques `Lean.reduceBool`, `Lean.reduceNat`) are
tolerated as declarations without installing anything; any use declines.
Predicates live here (the allowlisted module for the `Role` names) so other
checker modules test them without naming the constructors directly. -/

/-- Whether `r` is one of Lean's three compiler-trust axiom roles
(`Lean.trustCompiler`, `Lean.ofReduceBool`, `Lean.ofReduceNat`). -/
def Role.isCompilerTrustAxiom : Role → Bool
  | .trustCompiler | .ofReduceBool | .ofReduceNat => Bool.true
  | _ => Bool.false

/-- Whether `r` is one of Lean's two compiler-trust opaque roles
(`Lean.reduceBool`, `Lean.reduceNat`). -/
def Role.isCompilerTrustOpaque : Role → Bool
  | .reduceBool | .reduceNat => Bool.true
  | _ => Bool.false

/-- Whether `r` is any of Lean's five compiler-trust roles. -/
def Role.isCompilerTrust (r : Role) : Bool :=
  r.isCompilerTrustAxiom || r.isCompilerTrustOpaque

/-- Whether `k` is one of Lean's three compiler-trust axiom role keys. -/
def Key.isCompilerTrustAxiom : Key md → Bool
  | .role r => r.isCompilerTrustAxiom
  | _ => false

/-- Whether `k` is one of Lean's two compiler-trust opaque role keys. -/
def Key.isCompilerTrustOpaque : Key md → Bool
  | .role r => r.isCompilerTrustOpaque
  | _ => false

/-- Whether `k` is any of Lean's five compiler-trust role keys. -/
def Key.isCompilerTrust : Key md → Bool
  | .role r => r.isCompilerTrust
  | _ => false

/-- The five compiler-trust role keys, for unresolved-constant diagnostics. -/
def compilerTrustKeys : List (Key md) :=
  [roleKey .trustCompiler, roleKey .reduceBool, roleKey .reduceNat,
   roleKey .ofReduceBool, roleKey .ofReduceNat]

@[simp] theorem Key.map_isCompilerTrustAxiom {md md' : Mode} (f : md.Id → md'.Id) (k : Key md) :
    (k.map f).isCompilerTrustAxiom = k.isCompilerTrustAxiom := by
  cases k <;> rfl

@[simp] theorem Key.map_isCompilerTrustOpaque {md md' : Mode} (f : md.Id → md'.Id) (k : Key md) :
    (k.map f).isCompilerTrustOpaque = k.isCompilerTrustOpaque := by
  cases k <;> rfl

@[simp] theorem Key.map_isCompilerTrust {md md' : Mode} (f : md.Id → md'.Id) (k : Key md) :
    (k.map f).isCompilerTrust = k.isCompilerTrust := by
  cases k <;> rfl

/-- Whether `k` is the `Lean.trustCompiler` role key. -/
def Key.isTrustCompiler : Key md → Bool
  | .role .trustCompiler => true
  | _ => false

theorem Key.isTrustCompiler_iff {k : Key md} :
    k.isTrustCompiler = true ↔ k = roleKey .trustCompiler := by
  cases k with
  | role r => cases r <;> simp [Key.isTrustCompiler, roleKey]
  | _ => simp [Key.isTrustCompiler, roleKey]

/-! ## Fast compiled equality (`@[csimp]` replacements)

Placed after all logical `Key`/`Role` definitions so auxiliary pattern-match
helpers (`_sparseCasesOn_*`, `.match_*`) generated here are never reused by
logical definitions in the pinned closure manifests. -/

/-- Pack 8 bytes into a little-endian `UInt64` so clang coalesces 8 consecutive
byte loads into a single 64-bit load (or 256-bit SIMD compare across 4 words). -/
@[inline] def packU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 ||| ((b1.toUInt64 ||| ((b2.toUInt64 ||| ((b3.toUInt64 |||
    ((b4.toUInt64 ||| ((b5.toUInt64 ||| ((b6.toUInt64 |||
      (b7.toUInt64 <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8)

private theorem or_shift8_toNat (low : UInt8) (high : UInt64) (hh : high.toNat < 2 ^ 56) :
    (low.toUInt64 ||| high <<< 8).toNat = low.toNat + high.toNat * 256 := by
  have hlow := low.toNat_lt
  have hsh : high.toNat * 256 < 2 ^ 64 := by omega
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
  rw [show 2 ^ 8 = 256 from rfl, Nat.mod_eq_of_lt hsh, Nat.or_comm,
    show high.toNat * 256 = high.toNat <<< 8 by rw [Nat.shiftLeft_eq],
    ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hlow), Nat.shiftLeft_eq]
  omega

private theorem or_shift8_lt (low : UInt8) (high : UInt64) {k : Nat}
    (hk : k ≤ 56) (hh : high.toNat < 2 ^ k) :
    (low.toUInt64 ||| high <<< 8).toNat < 2 ^ (k + 8) := by
  have hlow := low.toNat_lt
  have hpow : 2 ^ k ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hk
  rw [or_shift8_toNat low high (Nat.lt_of_lt_of_le hh hpow), Nat.pow_add]
  omega

private theorem or_shift8_inj {a b : UInt8} {x y : UInt64}
    (hx : x.toNat < 2 ^ 56) (hy : y.toNat < 2 ^ 56)
    (h : (a.toUInt64 ||| x <<< 8) = (b.toUInt64 ||| y <<< 8)) :
    a = b ∧ x = y := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hnat := congrArg UInt64.toNat h
  rw [or_shift8_toNat a x hx, or_shift8_toNat b y hy] at hnat
  exact ⟨UInt8.toNat_inj.mp (by omega), UInt64.toNat_inj.mp (by omega)⟩

private theorem packU64_inj {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : UInt8}
    (h : packU64 a0 a1 a2 a3 a4 a5 a6 a7 = packU64 b0 b1 b2 b3 b4 b5 b6 b7) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 := by
  unfold packU64 at h
  have ha7 : a7.toUInt64.toNat < 2 ^ 8 := by rw [UInt8.toNat_toUInt64]; exact a7.toNat_lt
  have hb7 : b7.toUInt64.toNat < 2 ^ 8 := by rw [UInt8.toNat_toUInt64]; exact b7.toNat_lt
  have ha6 := or_shift8_lt a6 a7.toUInt64 (by omega) ha7
  have hb6 := or_shift8_lt b6 b7.toUInt64 (by omega) hb7
  have ha5 := or_shift8_lt a5 _ (by omega) ha6
  have hb5 := or_shift8_lt b5 _ (by omega) hb6
  have ha4 := or_shift8_lt a4 _ (by omega) ha5
  have hb4 := or_shift8_lt b4 _ (by omega) hb5
  have ha3 := or_shift8_lt a3 _ (by omega) ha4
  have hb3 := or_shift8_lt b3 _ (by omega) hb4
  have ha2 := or_shift8_lt a2 _ (by omega) ha3
  have hb2 := or_shift8_lt b2 _ (by omega) hb3
  have ha1 := or_shift8_lt a1 _ (by omega) ha2
  have hb1 := or_shift8_lt b1 _ (by omega) hb2
  obtain ⟨h0, h⟩ := or_shift8_inj ha1 hb1 h
  obtain ⟨h1, h⟩ := or_shift8_inj (Nat.lt_of_lt_of_le ha2 (by decide)) (Nat.lt_of_lt_of_le hb2 (by decide)) h
  obtain ⟨h2, h⟩ := or_shift8_inj (Nat.lt_of_lt_of_le ha3 (by decide)) (Nat.lt_of_lt_of_le hb3 (by decide)) h
  obtain ⟨h3, h⟩ := or_shift8_inj (Nat.lt_of_lt_of_le ha4 (by decide)) (Nat.lt_of_lt_of_le hb4 (by decide)) h
  obtain ⟨h4, h⟩ := or_shift8_inj (Nat.lt_of_lt_of_le ha5 (by decide)) (Nat.lt_of_lt_of_le hb5 (by decide)) h
  obtain ⟨h5, h⟩ := or_shift8_inj (Nat.lt_of_lt_of_le ha6 (by decide)) (Nat.lt_of_lt_of_le hb6 (by decide)) h
  obtain ⟨h6, h⟩ := or_shift8_inj (Nat.lt_of_lt_of_le ha7 (by decide)) (Nat.lt_of_lt_of_le hb7 (by decide)) h
  have h7 : a7 = b7 := UInt8.toNat_inj.mp (by
    have := congrArg UInt64.toNat h
    simpa [UInt8.toNat_toUInt64] using this)
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

@[inline] def getU64 (ba : @& ByteArray) (off : Nat) (h : off + 7 < ba.size) : UInt64 :=
  packU64
    (ba[off]'(by omega)) (ba[off + 1]'(by omega))
    (ba[off + 2]'(by omega)) (ba[off + 3]'(by omega))
    (ba[off + 4]'(by omega)) (ba[off + 5]'(by omega))
    (ba[off + 6]'(by omega)) (ba[off + 7]'(by omega))

private theorem getU64_eq_slice {x y : ByteArray} {off : Nat}
    (hx : off + 7 < x.size) (hy : off + 7 < y.size)
    (heq : getU64 x off hx = getU64 y off hy)
    (i : Nat) (hlo : off ≤ i) (hhi : i < off + 8)
    (hix : i < x.size) (hiy : i < y.size) :
    x[i]'hix = y[i]'hiy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := packU64_inj heq
  have hk : i = off ∨ i = off + 1 ∨ i = off + 2 ∨ i = off + 3 ∨
            i = off + 4 ∨ i = off + 5 ∨ i = off + 6 ∨ i = off + 7 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

/-- Inline 4×`UInt64` equality of two 32-byte `ByteArray`s. -/
@[inline] def addrEq32 (x y : @& ByteArray) (hx : x.size = 32) (hy : y.size = 32) : Bool :=
  getU64 x 0 (by omega) == getU64 y 0 (by omega) &&
  getU64 x 8 (by omega) == getU64 y 8 (by omega) &&
  getU64 x 16 (by omega) == getU64 y 16 (by omega) &&
  getU64 x 24 (by omega) == getU64 y 24 (by omega)

private theorem addrEq32_eq (x y : ByteArray) (hx : x.size = 32) (hy : y.size = 32) :
    addrEq32 x y hx hy = decide (x = y) := by
  by_cases hxy : x = y
  · subst hxy; simp [addrEq32]
  · simp only [hxy, decide_false]
    cases h : addrEq32 x y hx hy
    · rfl
    · exfalso
      apply hxy
      unfold addrEq32 at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨w0, w1⟩, w2⟩, w3⟩ := h
      apply ByteArray.ext
      have hxs : x.data.size = 32 := hx
      have hys : y.data.size = 32 := hy
      apply Array.ext (by omega)
      intro i hix hiy
      have hix' : i < x.size := hix
      have hiy' : i < y.size := hiy
      have hget : x[i]'hix' = y[i]'hiy' :=
        if h8 : i < 8 then
          getU64_eq_slice (by omega) (by omega) w0 i (by omega) h8 hix' hiy'
        else if h16 : i < 16 then
          getU64_eq_slice (by omega) (by omega) w1 i (by omega) h16 hix' hiy'
        else if h24 : i < 24 then
          getU64_eq_slice (by omega) (by omega) w2 i (by omega) h24 hix' hiy'
        else
          getU64_eq_slice (by omega) (by omega) w3 i (by omega) (by omega) hix' hiy'
      exact hget

/-- Fast inline equality for 32-byte BLAKE3 addresses: pointer identity on the
backing `ByteArray`, then 4×`UInt64` word comparisons without crossing module
boundaries into `instBEqAddress.beq` / `lean_sarray_dec_eq`. -/
@[inline] def addrBeqFast (a b : @& Address) : Bool :=
  withPtrEq a.hash b.hash (fun _ =>
    let x := a.hash
    let y := b.hash
    if h : x.size = 32 ∧ y.size = 32 then
      addrEq32 x y h.1 h.2
    else
      decide (a = b))
    (fun h => by
      dsimp only
      split
      · next hs => rw [addrEq32_eq a.hash b.hash hs.1 hs.2]; simp [h]
      · cases a; cases b; simp at h; subst h; simp)

theorem addrBeqFast_eq (a b : Address) : addrBeqFast a b = decide (a = b) := by
  show (if h : a.hash.size = 32 ∧ b.hash.size = 32 then
      addrEq32 a.hash b.hash h.1 h.2
    else decide (a = b)) = decide (a = b)
  split
  · next h =>
    rw [addrEq32_eq a.hash b.hash h.1 h.2]
    cases a; cases b; simp
  · rfl

private theorem instBEqAddress_beq_eq_decide (a b : Address) :
    instBEqAddress.beq a b = decide (a = b) := by
  cases a with | mk ah =>
  cases b with | mk bh =>
  change (ah.data == bh.data) = decide (Address.mk ah = Address.mk bh)
  cases h : (ah.data == bh.data)
  · simp only [Bool.false_eq, decide_eq_false_iff_not]
    intro heq
    have hba : ah = bh := Address.mk.inj heq
    subst hba
    have ht : (ah.data == ah.data) = true := beq_self_eq_true _
    rw [ht] at h; cases h
  · simp only [Bool.true_eq, decide_eq_true_eq]
    exact congrArg Address.mk (ByteArray.ext (eq_of_beq h))

/-- Proved `@[csimp]` replacement for the un-exposed derived `BEq Address`
(`instBEqAddress.beq`), substituting inline pointer + 4×`UInt64` comparison. -/
@[csimp] theorem instBEqAddress_beq_eq_addrBeqFast :
    @instBEqAddress.beq = @addrBeqFast := by
  funext a b
  rw [instBEqAddress_beq_eq_decide, addrBeqFast_eq]

/-- Non-inline recursive helper for derived (`Key.aux`) key equality. -/
@[specialize md] def Key.beqAux (a b : @& Key md) : Bool :=
  match a, b with
  | .aux k₁ d₁, .aux k₂ d₂ => d₁ == d₂ && Key.beq k₁ k₂
  | _, _ => false

/-- Inline structural comparison after pointer and cached-hash checks: compares
32-byte addresses via `addrBeqFast`, names via `Name.beq` (`Name.beqPtr`),
roles by tag, and derived keys via `Key.beqAux`. -/
@[inline] def Key.beqStruct : {md : Mode} → (a b : @& Key md) → Bool
  | .anon, .id x, .id y => addrBeqFast x y
  | .meta, .id x, .id y => addrBeqFast x y
  | .source, .id x, .id y => x == y
  | _, .role r₁, .role r₂ => r₁ == r₂
  | _, a@(.aux _ _), b@(.aux _ _) => Key.beqAux a b
  | _, _, _ => false

private theorem Key.beqStruct_eq {md : Mode} (a b : Key md) :
    Key.beqStruct a b = decide (a = b) := by
  cases md <;> cases a <;> cases b <;>
    simp [Key.beqStruct, Key.beqAux, Key.beq, addrBeqFast_eq, BEq.beq, Name.beq, Bool.and_comm]

/-- Key equality in `Name`'s shape: **pointer**, then the **cached hash**,
then the mode-specialized structural comparison. The implementation of
`Key.beq`; `Key.beqPtr_eq` proves all guards redundant. -/
@[inline, specialize md] def Key.beqPtr (a b : Key md) : Bool :=
  withPtrEq a b (fun _ => a.hashData == b.hashData && Key.beqStruct a b)
    (fun h => by subst h; simp [Key.beqStruct_eq])

/-- Both guards are redundant: `withPtrEq a b k h` is *defined* as `k ()`,
and `hashData` is a function of the value. -/
theorem Key.beqPtr_eq (a b : Key md) : Key.beqPtr a b = decide (a = b) := by
  show (a.hashData == b.hashData && Key.beqStruct a b) = decide (a = b)
  rw [Key.beqStruct_eq]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

/-- The `Key` twin of `Name.beq_eq_beqPtr`: `@[csimp]`, not
`@[implemented_by]`, on a kernel-checked equality. -/
@[csimp] theorem Key.beq_eq_beqPtr : @Key.beq = @Key.beqPtr := by
  funext md a b; exact (Key.beqPtr_eq a b).symm

/-- Fast `DecidableEq (Key md)` using pointer identity, cached 64-bit hash,
and 4×`UInt64` address equality (`Key.beqPtr`). -/
@[inline, specialize md] def Key.decEqFast {md : Mode} (a b : Key md) : Decidable (a = b) :=
  if h : Key.beqPtr a b = true then
    isTrue (of_decide_eq_true (by rwa [← Key.beqPtr_eq]))
  else
    isFalse (of_decide_eq_false (by
      rw [← Key.beqPtr_eq]
      exact Bool.eq_false_iff.mpr h))

@[csimp] theorem instDecidableEqKey_decEq_eq_fast :
    @instDecidableEqKey.decEq = @Key.decEqFast := by
  funext md a b
  exact Subsingleton.elim _ _

/-- Specializing a higher-order call like `List.find?` can unfold an instance
directly to its Boolean body before the simplifier sees `Key.beq`. Rewriting
the instance itself preserves pointer and cached-hash checks on that path. -/
@[instance_reducible] def Key.fastBEq {md : Mode} : BEq (Key md) := ⟨Key.beqPtr⟩

@[csimp] theorem instBEqKey_eq_fast : @instBEqKey = @Key.fastBEq := by
  funext md
  unfold instBEqKey Key.fastBEq
  rw [Key.beq_eq_beqPtr]

@[csimp] theorem instDecidableEqKey_eq_fast :
    @instDecidableEqKey = @Key.decEqFast := by
  funext md a b
  exact Subsingleton.elim _ _

end Ix.Kernel
