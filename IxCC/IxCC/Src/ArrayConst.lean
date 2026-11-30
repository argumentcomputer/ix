import IxCC.Src.ArrayOp

/-!
# The bound array constants (`IxCC.Src.ArrConst`)

Design note: `ONE-PIPELINE.md` §1.2–§1.4 (lane `src-prims`). The Lean constants an `arr` entry of
the unfolding table may bind to an array primitive (`ArrOp`), with what SrcEval's rule F6a needs
of each: its **family** (which tower SrcEval reads and builds), its **operation**, its **arity**
as SrcEval applies it (types and proofs included) and the **positions of its value arguments**,
in the operation's argument order. The table is part of the compiler, never certificate data: a
certificate chooses whether a pinned constant is a primitive, not what it means.

**The families.** At SrcEval an array is what the kernel says it is:
* `Array`: `Array.mk α l`, over the `List` spine `List.cons α x (… (List.nil α))`;
* `ByteArray`: `ByteArray.mk (Array.mk UInt8 l)`.

Below erasure the two are one value (`ONE-PIPELINE.md` decision D1; lane `erase-prims`).

**The bound constants** (Lean 4.34.1; everything else compiles from its reference body over
these):

| Constant | Operation | Arity | Values at |
| --- | --- | --- | --- |
| `Array.emptyWithCapacity α c` (and `Array.mkEmpty`, the same constant by content) | `empty` | 2 | 1 |
| `Array.replicate α n v` | `replicate` | 3 | 1, 2 |
| `Array.size α a` | `size` | 2 | 1 |
| `Array.getInternal α a i h` | `get` | 4 | 1, 2 |
| `Array.set α a i v h` | `set` | 5 | 1, 2, 3 |
| `Array.push α a v` | `push` | 3 | 1, 2 |
| `Array.pop α a` | `pop` | 2 | 1 |
| `ByteArray.emptyWithCapacity c` | `empty` | 1 | 0 |
| `ByteArray.size b` | `size` | 1 | 0 |
| `ByteArray.get b i h` | `get` | 3 | 0, 1 |
| `ByteArray.set b i v h` | `set` | 4 | 0, 1, 2 |
| `ByteArray.push b v` | `push` | 2 | 0, 1 |
| `ByteArray.append a b` | `append` | 2 | 0, 1 |

`Array.get!Internal`/`getD`/`[i]?` (a decidable bound test, then `getInternal`),
`setIfInBounds`/`set!`, `swap`/`swapIfInBounds`, `append` (a `foldl` of `push`), `extract` (a
loop of `push`), `ofFn`, `foldl`, `map`, and `ByteArray.get!`/`set!`/`extract`/`copySlice`/
`toList` compile from their bodies over these, each access O(1) once the primitives are native.
-/

set_option autoImplicit false

namespace IxCC.Src

/-- The source types whose values are arrays at SrcEval, each with its own tower. -/
inductive ArrFamily where
  /-- `Array.mk α l`. -/
  | array
  /-- `ByteArray.mk (Array.mk UInt8 l)`. -/
  | byteArray
  /-- `Array.mk.{0} UInt64 l` whose elements F6a reads and builds as 64-bit word towers
  (`UInt64.ofBitVec (BitVec.ofFin (Fin.mk n _))`, F6w's form): the two representation primitives
  of arbitrary-precision `Nat` (`IxCC.NatRep.toLimbs`/`ofLimbs`, bignat lane `nat-src`). -/
  | limbs
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- **A Lean constant an `arr` entry may bind** (Lean 4.34.1). -/
inductive ArrConst where
  | arrayEmptyWithCapacity
  | arrayReplicate
  | arraySize
  | arrayGetInternal
  | arraySet
  | arrayPush
  | arrayPop
  | byteArrayEmptyWithCapacity
  | byteArraySize
  | byteArrayGet
  | byteArraySet
  | byteArrayPush
  | byteArrayAppend
  /-- `IxCC.NatRep.toLimbs n`: the canonical little-endian 64-bit limbs of `n`. -/
  | natToLimbs
  /-- `IxCC.NatRep.ofLimbs a`: the natural the 64-bit limbs of `a` denote. -/
  | natOfLimbs
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace ArrConst

def all : List ArrConst :=
  [.arrayEmptyWithCapacity, .arrayReplicate, .arraySize, .arrayGetInternal,
   .arraySet, .arrayPush, .arrayPop, .byteArrayEmptyWithCapacity, .byteArraySize, .byteArrayGet,
   .byteArraySet, .byteArrayPush, .byteArrayAppend]

/-- The two representation primitives of arbitrary-precision `Nat` (family `limbs`; bignat lane
`nat-src`). Not in `all`, which lists the `Init` constants (the `arr` rows of `src-tables.tsv`):
these are the arithmetic library's own (`IxCC.Nat.Rep`), pinned by `ArrPins.natRep`. -/
def natRep : List ArrConst := [.natToLimbs, .natOfLimbs]

/-- The family whose tower SrcEval reads and builds. -/
def family : ArrConst → ArrFamily
  | .arrayEmptyWithCapacity | .arrayReplicate | .arraySize | .arrayGetInternal
  | .arraySet | .arrayPush | .arrayPop => .array
  | .byteArrayEmptyWithCapacity | .byteArraySize | .byteArrayGet | .byteArraySet
  | .byteArrayPush | .byteArrayAppend => .byteArray
  | .natToLimbs | .natOfLimbs => .limbs

/-- The primitive. -/
def op : ArrConst → ArrOp
  | .arrayEmptyWithCapacity | .byteArrayEmptyWithCapacity => .empty
  | .arrayReplicate => .replicate
  | .arraySize | .byteArraySize => .size
  | .arrayGetInternal | .byteArrayGet => .get
  | .arraySet | .byteArraySet => .set
  | .arrayPush | .byteArrayPush => .push
  | .arrayPop => .pop
  | .byteArrayAppend => .append
  | .natToLimbs => .toLimbs
  | .natOfLimbs => .ofLimbs

/-- The Lean name (for the sidecar, the emitter and diagnostics; never read by a check). -/
def leanName : ArrConst → String
  | .arrayEmptyWithCapacity => "Array.emptyWithCapacity"
  | .arrayReplicate => "Array.replicate"
  | .arraySize => "Array.size"
  | .arrayGetInternal => "Array.getInternal"
  | .arraySet => "Array.set"
  | .arrayPush => "Array.push"
  | .arrayPop => "Array.pop"
  | .byteArrayEmptyWithCapacity => "ByteArray.emptyWithCapacity"
  | .byteArraySize => "ByteArray.size"
  | .byteArrayGet => "ByteArray.get"
  | .byteArraySet => "ByteArray.set"
  | .byteArrayPush => "ByteArray.push"
  | .byteArrayAppend => "ByteArray.append"
  | .natToLimbs => "IxCC.NatRep.toLimbs"
  | .natOfLimbs => "IxCC.NatRep.ofLimbs"

/-- The constant's arity as SrcEval applies it: its type's parameters, the element type and the
bound proofs included. -/
def arity : ArrConst → Nat
  | .arrayEmptyWithCapacity | .arraySize | .arrayPop => 2
  | .arrayReplicate | .arrayPush => 3
  | .arrayGetInternal => 4
  | .arraySet => 5
  | .byteArrayEmptyWithCapacity | .byteArraySize => 1
  | .byteArrayGet => 3
  | .byteArraySet => 4
  | .byteArrayPush | .byteArrayAppend => 2
  | .natToLimbs | .natOfLimbs => 1

/-- The positions of the value arguments, in the operation's argument order (`ArrOp.eval`): the
arguments F6a forces. The others (an element type, a bound proof) are never read. -/
def vals : ArrConst → List Nat
  | .arrayEmptyWithCapacity | .arraySize | .arrayPop => [1]
  | .arrayReplicate | .arrayPush => [1, 2]
  | .arrayGetInternal => [1, 2]
  | .arraySet => [1, 2, 3]
  | .byteArrayEmptyWithCapacity | .byteArraySize => [0]
  | .byteArrayGet | .byteArrayPush | .byteArrayAppend => [0, 1]
  | .byteArraySet => [0, 1, 2]
  | .natToLimbs | .natOfLimbs => [0]

/-- Whether F6a reads argument `i`. -/
def reads (b : ArrConst) (i : Nat) : Bool := b.vals.contains i

/-- The number of universe parameters of the constant (and of its main equation). -/
def lvls (b : ArrConst) : Nat :=
  match b.family with
  | .array => 1
  | .byteArray | .limbs => 0

/-- The values are as many as the operation takes, all below the arity. -/
theorem vals_length (b : ArrConst) : b.vals.length = b.op.arity := by
  cases b <;> rfl

theorem vals_lt (b : ArrConst) : ∀ i ∈ b.vals, i < b.arity := by
  cases b <;> decide

theorem arity_pos (b : ArrConst) : 0 < b.arity := by
  cases b <;> decide

end ArrConst

/-- **The pins of the array primitives** (as 256-bit numbers, `Src.Pinned.addrNat`), which no
kernel role names, so always the fixed table's (`ArrPins.fixed`, the `arr`, `arr-ctor` and
`arr-part` rows of `fixtures/ixon-v4/src-tables.tsv`): the types and constructors of the towers
F6a reads and builds, the bound constants, and the `List` functions their canonical equations
name. -/
structure ArrPins where
  listType : Option Nat := none
  listNil : Option Nat := none
  listCons : Option Nat := none
  arrayType : Option Nat := none
  arrayMk : Option Nat := none
  byteArrayType : Option Nat := none
  byteArrayMk : Option Nat := none
  consts : List (ArrConst × Nat) := []
  listLength : Option Nat := none
  listConcat : Option Nat := none
  listSet : Option Nat := none
  listDropLast : Option Nat := none
  listReplicate : Option Nat := none
  listAppend : Option Nat := none
  /-- `And`, which joins an entry's equations into one statement. -/
  and : Option Nat := none
  /-- The representation primitives of arbitrary-precision `Nat` (`ArrConst.natRep`; bignat lane
  `nat-src`): the content addresses of the library's `IxCC.NatRep.toLimbs`/`ofLimbs`, which are
  not `Init` constants and so not `src-tables.tsv` rows. The compiler holds them as it holds the
  library's identity (design note section 4.4). A stale pin only leaves the constant to its
  reference body; a wrong one cannot make F6a wrong, since the entry's stored theorem fixes what the
  bound constant computes. -/
  natRep : List (ArrConst × Nat) := []
  deriving Repr, Inhabited

namespace ArrPins

/-- The pin of a bound constant. -/
def const? (p : ArrPins) (b : ArrConst) : Option Nat := (p.consts ++ p.natRep).lookup b

/-- The bound constant pinned at `n`, if any. -/
def constAt? (p : ArrPins) (n : Nat) : Option ArrConst :=
  ((p.consts ++ p.natRep).find? (·.2 == n)).map (·.1)

/-- The fixed table (Lean 4.34.1, Ixon v5 anonymous content addresses, `ix addr-of`; the
`arr-*` rows of `fixtures/ixon-v4/src-tables.tsv`, which `tests-src` compares with
`Src.Pinned.arrTableRows`). `Array.mkEmpty` has `Array.emptyWithCapacity`'s content, so its
address. -/
def fixed : ArrPins where
  listType := some 0x487a90b33c7dcd5f3434aa04338e1a5b290552cbe922eeb59b025b1dcdbf5de0
  listNil := some 0xacc4102c8c32f222b755f3f15b5046484ca98618da9a4932143a9711786818fa
  listCons := some 0x63cc7dc0943c85e1d79b41c5ca23cbb5e080b67aec17e5c6bfca4fd0073e01ab
  arrayType := some 0x1a31b4f2797c86158ebf5401b11364b35cb1058ce4b0be81a29f167da2d1c06f
  arrayMk := some 0xc356c7e900e3853cb89a8dd81e459d31d17eb9e2d75ad23a0c77892ce3df02c2
  byteArrayType := some 0x6b445a78e86e8fce5ebf9cfd88f6e29ad42fabb3ff7d1c330e1bb67c5cabf817
  byteArrayMk := some 0x7b9e02fc85465ac6a3f62c910e4f4d21a95543e0b552dc3c4614e1b2a1363ec9
  consts :=
    [ (.arrayEmptyWithCapacity, 0xd27013066dc5af007427fdaa0bd0f55b01483edb54343bdbca2c37cdb457b450),
      (.arrayReplicate, 0xb5007e8f8936a156899d14a083a8406ee2652a6a4a529d1336399f90f57a4086),
      (.arraySize, 0x981e548b7f36a9b6af5c5c5f257cb40b2999db0dc3ab103c242d1dc4dd877324),
      (.arrayGetInternal, 0x82bc2b6a0b914596e5e67905c7c377bd65c0e15768a40b0a2abda21c479c1725),
      (.arraySet, 0xc1999b81eba0e71a0ffd0507d82d372353a7232d3e05d04eeb0b28798d6cbdbc),
      (.arrayPush, 0xb5dab32a8c14b54dab8d779860c45f90f4a7198980d5e1dbdd53ba8174641fe1),
      (.arrayPop, 0xd0a0c0846201ca3b44f228dc60964fdaecfde5553149dd72f15330779e6cddbe),
      (.byteArrayEmptyWithCapacity, 0x15d22788c97d2dba8589b1b22152c5bbdd4b6e9571d684677f65e851be0a16c6),
      (.byteArraySize, 0xbbae44fa0a44e824e6dc66bb671a62d8b9f893471978e831f7a0bfe3a6c3c1bb),
      (.byteArrayGet, 0x5b984a8c14903ae52470346077d73b1d72be44214273f284f6ba7f288d62216b),
      (.byteArraySet, 0xac24641561b9caedc194238770bdae323f0026f68492de75ffee6c4fb6378a80),
      (.byteArrayPush, 0x1470babb7696bcd82315672578fcf74412b3e539884e0b1b0ebb5250805a8c9e),
      (.byteArrayAppend, 0x9a917c3c920bb198b83b7d8f340c55777345444636e70aeeebc3a337153c3029) ]
  listLength := some 0x4e86835f8ec37d0ed6edd9037f45d80d2a15034ed691eb71d8d661f6eea83b8f
  listConcat := some 0xedfad99820172f098102f6f052e869846802415cb4945e7ade00b76ca0665c22
  listSet := some 0xb96681cb5af57d060aa275332caca920408e675d27fe3716b1fa1ab7a8b3cf94
  listDropLast := some 0xe8f9a98cfc2d2442c71ba70d09bb45a4079b44bf3111e74f9e96758468a688ce
  listReplicate := some 0x29622397e805830308e2717f8b0e69c51d29621bb55ab73a7f1bff9a863b5e42
  listAppend := some 0x3592ca0eb5c75d177cee1babcdcbbb4f4e8708a3618d70f92bdcae21306a7d54
  and := some 0x4f492a94b0f892cedcc49d2c0d632bb50febf6fd78e7c0a688610198cc148e31
  -- `ix addr-of` in `ix compile --consts IxCC.NatRep.toLimbs,IxCC.NatRep.ofLimbs IxCC/Nat/Rep.lean`
  natRep :=
    [ (.natToLimbs, 0xe17b98a9f929049e7ac89bf145df322046ae638a3379128e4f2cfa78399122d5),
      (.natOfLimbs, 0x1ccd6c726e75dcc90d6a7f57c6aa5cb17b5108f9f8e5736e7dfaa077de19387f) ]

end ArrPins

/-- The arguments at positions `is` of a saturated application (`default` past the end, which a
saturated head never meets). -/
def pickArgs {α : Type} [Inhabited α] (is : List Nat) (args : List α) : List α :=
  is.map fun i => args.getD i default

end IxCC.Src
