import IxCC.Src.Table.Word

/-! # Array entries of the unfolding table (lane `src-prims`)

An `arr b thm` entry makes the constant pinned for the bound array constant `b` (`Src.ArrConst`) a
special head of SrcEval (rule F6a), its meaning the stored theorem `thm`. The check (`checkArr`)
asks: array primitives are enabled (`Config.arrays`); the constant is at `b`'s pinned address
(`ArrPins.const?`); the constructors of `b`'s family's tower are in the program
(`Known.listNil`, `listCons`, `arrayMk`, and `byteArrayMk` for a `ByteArray`); and `thm` is a safe
theorem of `b`'s level count (one for an `Array`, none for a `ByteArray`), read with its proof
(never `Program.byStatement`), whose standard-axiom closure `checkAxiomClosure` walks, and whose
stored statement is, syntactically (`Term.eqv`), the one `arrEqnType` builds from the program's
pinned constants: the conjunction (`And`, right-nested) of

* **the canonical equation of `b` over its family's tower**, the operation on
  `Array.mk α xs` (`ByteArray.mk (Array.mk UInt8 xs)`) stated as the tower of a `List` function of
  `xs`: `Array.push (Array.mk xs) v = Array.mk (List.concat xs v)`,
  `Array.size (Array.mk xs) = List.length xs`, `Array.set (Array.mk xs) i v h =
  Array.mk (List.set xs i v)`, … ; the proof-carrying reads by their two constructor cases,
  `getInternal (Array.mk (x :: xs)) 0 h = x` and
  `getInternal (Array.mk (x :: xs)) (i + 1) h = getInternal (Array.mk xs) i h'` (decision D7's
  `getInternal_zero`/`getInternal_succ`); every bound proof is stated as `Nat.le (Nat.succ i) n`;
* **the constructor equations of each `List` function it names** (`List.length`, `concat`, `set`,
  `dropLast`, `replicate`, `append`; D7(a)): every symbol of these is the function itself, a `List`
  constructor, a variable, `Nat.succ` or a literal, so the kernel's model fixes the function with
  no further pin.

An `Array` entry's conjuncts are each closed over `α : Type u` (the theorem's one universe
parameter); a `ByteArray` entry's are at `UInt8`. Every conjunct holds by `rfl` on Lean 4.34.1's
reference bodies. `ix compile --array-equations` adds exactly these theorems
(`Ix.Compile.ArrayEquations`) and names each in its output's `theorems` list (kind `arr`, subject
the bound constant); the producer proposes the entry from there or from `AutoHints`. The theorem
fixes what the pinned constant computes on every tower, so a wrong pin cannot make a statement
about the model false; F6a agrees with the reference bodies on towers
(`IxCC.Src.Proof.ArrayFire`, `tests-src`). -/

namespace IxCC.Src.Table

open IxCC.Ixon

private def ap (f a : Term) : Term := .app f a .strict .rel
private def ap2 (f a b : Term) : Term := ap (ap f a) b
private def ap3 (f a b c : Term) : Term := ap (ap2 f a b) c
private def ap4 (f a b c d : Term) : Term := ap (ap3 f a b c) d
private def ap5 (f a b c d e : Term) : Term := ap (ap4 f a b c d) e
private def pi (dom body : Term) : Term := .pi {} dom body
private def v (i : Nat) : Term := .var i

/-- The conjuncts of an entry's statement, in order. -/
inductive ArrEqn where
  /-- The canonical equation of a bound constant (for a proof-carrying read, its case at
  index zero). -/
  | main (b : ArrConst)
  /-- A proof-carrying read's case at a successor index. -/
  | getSucc (fam : ArrFamily)
  | lengthNil | lengthCons
  | concatNil | concatCons
  | setNil | setConsZero | setConsSucc
  | dropLastNil | dropLastSingle | dropLastConsCons
  | replicateZero | replicateSucc
  | appendNil | appendCons
  /-- `toLimbs`'s step at a successor (its `main` conjunct is the case at zero; bignat lane
  `nat-src`). -/
  | toLimbsSucc
  /-- `ofLimbs` one limb more (its `main` conjunct is the empty array). -/
  | ofLimbsCons
  deriving DecidableEq, Repr, Inhabited

/-- **The conjuncts of `b`'s statement**: its canonical equation and the constructor equations of
the `List` functions the equation names. -/
def arrEqns : ArrConst → List ArrEqn
  | .arrayEmptyWithCapacity => [.main .arrayEmptyWithCapacity]
  | .arrayReplicate => [.main .arrayReplicate, .replicateZero, .replicateSucc]
  | .arraySize => [.main .arraySize, .lengthNil, .lengthCons]
  | .arrayGetInternal => [.main .arrayGetInternal, .getSucc .array]
  | .arraySet => [.main .arraySet, .setNil, .setConsZero, .setConsSucc]
  | .arrayPush => [.main .arrayPush, .concatNil, .concatCons]
  | .arrayPop => [.main .arrayPop, .dropLastNil, .dropLastSingle, .dropLastConsCons]
  | .byteArrayEmptyWithCapacity => [.main .byteArrayEmptyWithCapacity]
  | .byteArraySize => [.main .byteArraySize, .lengthNil, .lengthCons]
  | .byteArrayGet => [.main .byteArrayGet, .getSucc .byteArray]
  | .byteArraySet => [.main .byteArraySet, .setNil, .setConsZero, .setConsSucc]
  | .byteArrayPush => [.main .byteArrayPush, .concatNil, .concatCons]
  | .byteArrayAppend => [.main .byteArrayAppend, .appendNil, .appendCons]
  | .natToLimbs => [.main .natToLimbs, .toLimbsSucc]
  | .natOfLimbs => [.main .natOfLimbs, .ofLimbsCons]

/-- The constants an entry's statement names, through the program's pins. -/
structure ArrIds where
  eq : CId
  nat : CId
  succ : CId
  le : CId
  list : CId
  nil : CId
  cons : CId
  array : CId
  arrMk : CId
  deriving Inhabited

/-- Resolve `ArrIds`; `none` if one is absent. -/
def arrIds? (p : Program) : Option ArrIds := do
  let pins := p.known.pins
  pure { eq := ← p.known.eq, nat := ← p.known.nat, succ := ← p.known.natSucc
         le := ← pinnedId p pins.natLe, list := ← pinnedId p pins.arr.listType
         nil := ← pinnedId p pins.arr.listNil, cons := ← pinnedId p pins.arr.listCons
         array := ← pinnedId p pins.arr.arrayType, arrMk := ← pinnedId p pins.arr.arrayMk }

/-- The `List` functions over element type `el d` (a term under `d` binders) at universe `lu`. -/
structure ListCx where
  I : ArrIds
  lu : Univ
  el : Nat → Term

namespace ListCx

def listT (L : ListCx) (a : Term) : Term := ap (.const L.I.list [L.lu]) a
def nilT (L : ListCx) (a : Term) : Term := ap (.const L.I.nil [L.lu]) a
def consT (L : ListCx) (a x xs : Term) : Term := ap3 (.const L.I.cons [L.lu]) a x xs
def mkT (L : ListCx) (a l : Term) : Term := ap2 (.const L.I.arrMk [L.lu]) a l
def arrT (L : ListCx) (a : Term) : Term := ap (.const L.I.array [L.lu]) a
def natT (L : ListCx) : Term := .const L.I.nat []
def succT (L : ListCx) (n : Term) : Term := ap (.const L.I.succ []) n
/-- `Nat.le (Nat.succ i) n`: a bound proof's statement. -/
def ltT (L : ListCx) (i n : Term) : Term := ap2 (.const L.I.le []) (L.succT i) n
/-- `@Eq.{lvl} T a b`. -/
def eqT (L : ListCx) (lvl : Univ) (T a b : Term) : Term := ap3 (.const L.I.eq [lvl]) T a b
/-- `@Eq.{lu+1} (List (el d)) a b`. -/
def eqL (L : ListCx) (d : Nat) (a b : Term) : Term := L.eqT (.succ L.lu) (L.listT (L.el d)) a b
/-- `@Eq.{1} Nat a b`. -/
def eqN (L : ListCx) (a b : Term) : Term := L.eqT (.succ .zero) L.natT a b
def fn (L : ListCx) (c : CId) : Term := .const c [L.lu]

end ListCx

/-- The constructor equations of the `List` functions (closed under `el`'s binders, if any). -/
def listEqnBody (p : Program) (L : ListCx) : ArrEqn → Option Term
  | .lengthNil => do
    let len ← pinnedId p p.known.pins.arr.listLength
    pure (L.eqN (ap2 (L.fn len) (L.el 0) (L.nilT (L.el 0))) (.natLit 0))
  | .lengthCons => do
    let len ← pinnedId p p.known.pins.arr.listLength
    pure (pi (L.el 0) (pi (L.listT (L.el 1))
      (L.eqN (ap2 (L.fn len) (L.el 2) (L.consT (L.el 2) (v 1) (v 0)))
        (L.succT (ap2 (L.fn len) (L.el 2) (v 0))))))
  | .concatNil => do
    let cat ← pinnedId p p.known.pins.arr.listConcat
    pure (pi (L.el 0) (L.eqL 1 (ap3 (L.fn cat) (L.el 1) (L.nilT (L.el 1)) (v 0))
      (L.consT (L.el 1) (v 0) (L.nilT (L.el 1)))))
  | .concatCons => do
    let cat ← pinnedId p p.known.pins.arr.listConcat
    pure (pi (L.el 0) (pi (L.listT (L.el 1)) (pi (L.el 2)
      (L.eqL 3 (ap3 (L.fn cat) (L.el 3) (L.consT (L.el 3) (v 2) (v 1)) (v 0))
        (L.consT (L.el 3) (v 2) (ap3 (L.fn cat) (L.el 3) (v 1) (v 0)))))))
  | .setNil => do
    let set ← pinnedId p p.known.pins.arr.listSet
    pure (pi L.natT (pi (L.el 1)
      (L.eqL 2 (ap4 (L.fn set) (L.el 2) (L.nilT (L.el 2)) (v 1) (v 0)) (L.nilT (L.el 2)))))
  | .setConsZero => do
    let set ← pinnedId p p.known.pins.arr.listSet
    pure (pi (L.el 0) (pi (L.listT (L.el 1)) (pi (L.el 2)
      (L.eqL 3 (ap4 (L.fn set) (L.el 3) (L.consT (L.el 3) (v 2) (v 1)) (.natLit 0) (v 0))
        (L.consT (L.el 3) (v 0) (v 1))))))
  | .setConsSucc => do
    let set ← pinnedId p p.known.pins.arr.listSet
    pure (pi (L.el 0) (pi (L.listT (L.el 1)) (pi L.natT (pi (L.el 3)
      (L.eqL 4 (ap4 (L.fn set) (L.el 4) (L.consT (L.el 4) (v 3) (v 2)) (L.succT (v 1)) (v 0))
        (L.consT (L.el 4) (v 3) (ap4 (L.fn set) (L.el 4) (v 2) (v 1) (v 0))))))))
  | .dropLastNil => do
    let dl ← pinnedId p p.known.pins.arr.listDropLast
    pure (L.eqL 0 (ap2 (L.fn dl) (L.el 0) (L.nilT (L.el 0))) (L.nilT (L.el 0)))
  | .dropLastSingle => do
    let dl ← pinnedId p p.known.pins.arr.listDropLast
    pure (pi (L.el 0) (L.eqL 1
      (ap2 (L.fn dl) (L.el 1) (L.consT (L.el 1) (v 0) (L.nilT (L.el 1)))) (L.nilT (L.el 1))))
  | .dropLastConsCons => do
    let dl ← pinnedId p p.known.pins.arr.listDropLast
    pure (pi (L.el 0) (pi (L.el 1) (pi (L.listT (L.el 2))
      (L.eqL 3 (ap2 (L.fn dl) (L.el 3) (L.consT (L.el 3) (v 2) (L.consT (L.el 3) (v 1) (v 0))))
        (L.consT (L.el 3) (v 2) (ap2 (L.fn dl) (L.el 3) (L.consT (L.el 3) (v 1) (v 0))))))))
  | .replicateZero => do
    let rep ← pinnedId p p.known.pins.arr.listReplicate
    pure (pi (L.el 0) (L.eqL 1 (ap3 (L.fn rep) (L.el 1) (.natLit 0) (v 0)) (L.nilT (L.el 1))))
  | .replicateSucc => do
    let rep ← pinnedId p p.known.pins.arr.listReplicate
    pure (pi L.natT (pi (L.el 1)
      (L.eqL 2 (ap3 (L.fn rep) (L.el 2) (L.succT (v 1)) (v 0))
        (L.consT (L.el 2) (v 0) (ap3 (L.fn rep) (L.el 2) (v 1) (v 0))))))
  | .appendNil => do
    let app ← pinnedId p p.known.pins.arr.listAppend
    pure (pi (L.listT (L.el 0)) (L.eqL 1 (ap3 (L.fn app) (L.el 1) (L.nilT (L.el 1)) (v 0)) (v 0)))
  | .appendCons => do
    let app ← pinnedId p p.known.pins.arr.listAppend
    pure (pi (L.el 0) (pi (L.listT (L.el 1)) (pi (L.listT (L.el 2))
      (L.eqL 3 (ap3 (L.fn app) (L.el 3) (L.consT (L.el 3) (v 2) (v 1)) (v 0))
        (L.consT (L.el 3) (v 2) (ap3 (L.fn app) (L.el 3) (v 1) (v 0)))))))
  | .main _ | .getSucc _ | .toLimbsSucc | .ofLimbsCons => none

/-- The canonical equations of the `Array` family (closed under `α`, the outermost binder:
`L.el d = .var d`). -/
def arrayEqnBody (p : Program) (L : ListCx) : ArrEqn → Option Term
  | .main b => do
    let op ← pinnedId p (p.known.pins.arr.const? b)
    let opT := L.fn op
    let eqA := fun (d : Nat) (a b : Term) => L.eqT (.succ L.lu) (L.arrT (L.el d)) a b
    match b with
    | .arrayEmptyWithCapacity =>
      pure (pi L.natT (eqA 1 (ap2 opT (L.el 1) (v 0)) (L.mkT (L.el 1) (L.nilT (L.el 1)))))
    | .arrayReplicate =>
      let rep ← pinnedId p p.known.pins.arr.listReplicate
      pure (pi L.natT (pi (L.el 1) (eqA 2 (ap3 opT (L.el 2) (v 1) (v 0))
        (L.mkT (L.el 2) (ap3 (L.fn rep) (L.el 2) (v 1) (v 0))))))
    | .arraySize =>
      let len ← pinnedId p p.known.pins.arr.listLength
      pure (pi (L.listT (L.el 0)) (L.eqN (ap2 opT (L.el 1) (L.mkT (L.el 1) (v 0)))
        (ap2 (L.fn len) (L.el 1) (v 0))))
    | .arrayGetInternal =>
      let len ← pinnedId p p.known.pins.arr.listLength
      pure (pi (L.el 0) (pi (L.listT (L.el 1))
        (pi (L.ltT (.natLit 0) (ap2 (L.fn len) (L.el 2) (L.consT (L.el 2) (v 1) (v 0))))
          (L.eqT (.succ L.lu) (L.el 3)
            (ap4 opT (L.el 3) (L.mkT (L.el 3) (L.consT (L.el 3) (v 2) (v 1))) (.natLit 0) (v 0))
            (v 2)))))
    | .arraySet =>
      let len ← pinnedId p p.known.pins.arr.listLength
      let set ← pinnedId p p.known.pins.arr.listSet
      pure (pi (L.listT (L.el 0)) (pi L.natT (pi (L.el 2)
        (pi (L.ltT (v 1) (ap2 (L.fn len) (L.el 3) (v 2)))
          (eqA 4 (ap5 opT (L.el 4) (L.mkT (L.el 4) (v 3)) (v 2) (v 1) (v 0))
            (L.mkT (L.el 4) (ap4 (L.fn set) (L.el 4) (v 3) (v 2) (v 1))))))))
    | .arrayPush =>
      let cat ← pinnedId p p.known.pins.arr.listConcat
      pure (pi (L.listT (L.el 0)) (pi (L.el 1) (eqA 2 (ap3 opT (L.el 2) (L.mkT (L.el 2) (v 1)) (v 0))
        (L.mkT (L.el 2) (ap3 (L.fn cat) (L.el 2) (v 1) (v 0))))))
    | .arrayPop =>
      let dl ← pinnedId p p.known.pins.arr.listDropLast
      pure (pi (L.listT (L.el 0)) (eqA 1 (ap2 opT (L.el 1) (L.mkT (L.el 1) (v 0)))
        (L.mkT (L.el 1) (ap2 (L.fn dl) (L.el 1) (v 0)))))
    | _ => none
  | .getSucc .array => do
    let op ← pinnedId p (p.known.pins.arr.const? .arrayGetInternal)
    let len ← pinnedId p p.known.pins.arr.listLength
    let opT := L.fn op
    pure (pi (L.el 0) (pi (L.listT (L.el 1)) (pi L.natT
      (pi (L.ltT (L.succT (v 0)) (ap2 (L.fn len) (L.el 3) (L.consT (L.el 3) (v 2) (v 1))))
        (pi (L.ltT (v 1) (ap2 (L.fn len) (L.el 4) (v 2)))
          (L.eqT (.succ L.lu) (L.el 5)
            (ap4 opT (L.el 5) (L.mkT (L.el 5) (L.consT (L.el 5) (v 4) (v 3))) (L.succT (v 2)) (v 1))
            (ap4 opT (L.el 5) (L.mkT (L.el 5) (v 3)) (v 2) (v 0))))))))
  | e => listEqnBody p L e

/-- The canonical equations of the `ByteArray` family (at `UInt8`; `L.el` constant). -/
def byteArrayEqnBody (p : Program) (L : ListCx) (ba bmk : CId) : ArrEqn → Option Term
  | .main b => do
    let op ← pinnedId p (p.known.pins.arr.const? b)
    let opT : Term := .const op []
    let u8 := L.el 0
    let tower := fun (l : Term) => ap (.const bmk []) (L.mkT u8 l)
    let eqB := fun (a b : Term) => L.eqT (.succ .zero) (.const ba []) a b
    match b with
    | .byteArrayEmptyWithCapacity =>
      pure (pi L.natT (eqB (ap opT (v 0)) (tower (L.nilT u8))))
    | .byteArraySize =>
      let len ← pinnedId p p.known.pins.arr.listLength
      pure (pi (L.listT u8) (L.eqN (ap opT (tower (v 0))) (ap2 (L.fn len) u8 (v 0))))
    | .byteArrayGet =>
      let len ← pinnedId p p.known.pins.arr.listLength
      pure (pi u8 (pi (L.listT u8)
        (pi (L.ltT (.natLit 0) (ap2 (L.fn len) u8 (L.consT u8 (v 1) (v 0))))
          (L.eqT (.succ .zero) u8 (ap3 opT (tower (L.consT u8 (v 2) (v 1))) (.natLit 0) (v 0))
            (v 2)))))
    | .byteArraySet =>
      let len ← pinnedId p p.known.pins.arr.listLength
      let set ← pinnedId p p.known.pins.arr.listSet
      pure (pi (L.listT u8) (pi L.natT (pi u8 (pi (L.ltT (v 1) (ap2 (L.fn len) u8 (v 2)))
        (eqB (ap4 opT (tower (v 3)) (v 2) (v 1) (v 0))
          (tower (ap4 (L.fn set) u8 (v 3) (v 2) (v 1))))))))
    | .byteArrayPush =>
      let cat ← pinnedId p p.known.pins.arr.listConcat
      pure (pi (L.listT u8) (pi u8 (eqB (ap2 opT (tower (v 1)) (v 0))
        (tower (ap3 (L.fn cat) u8 (v 1) (v 0))))))
    | .byteArrayAppend =>
      let app ← pinnedId p p.known.pins.arr.listAppend
      pure (pi (L.listT u8) (pi (L.listT u8) (eqB (ap2 opT (tower (v 1)) (tower (v 0)))
        (tower (ap3 (L.fn app) u8 (v 1) (v 0))))))
    | _ => none
  | .getSucc .byteArray => do
    let op ← pinnedId p (p.known.pins.arr.const? .byteArrayGet)
    let len ← pinnedId p p.known.pins.arr.listLength
    let opT : Term := .const op []
    let u8 := L.el 0
    let tower := fun (l : Term) => ap (.const bmk []) (L.mkT u8 l)
    pure (pi u8 (pi (L.listT u8) (pi L.natT
      (pi (L.ltT (L.succT (v 0)) (ap2 (L.fn len) u8 (L.consT u8 (v 2) (v 1))))
        (pi (L.ltT (v 1) (ap2 (L.fn len) u8 (v 2)))
          (L.eqT (.succ .zero) u8 (ap3 opT (tower (L.consT u8 (v 4) (v 3))) (L.succT (v 2)) (v 1))
            (ap3 opT (tower (v 3)) (v 2) (v 0))))))))
  | e => listEqnBody p L e

/-- **The canonical equations of the `limbs` family** (the representation primitives of
arbitrary-precision `Nat`; bignat lane `nat-src`), at `UInt64` (`L.el` constant, `L.lu` zero),
`B` the literal `2^64`:
* `toLimbs`: `toLimbs 0 = Array.mk []` and, for every `m` and `xs`,
  `toLimbs (Nat.div (Nat.succ m) B) = Array.mk xs →
   toLimbs (Nat.succ m) = Array.mk (UInt64.ofNat (Nat.mod (Nat.succ m) B) :: xs)`;
* `ofLimbs`: `ofLimbs (Array.mk []) = 0` and, for every `x` and `ls`,
  `ofLimbs (Array.mk (UInt64.ofNat x :: ls)) = Nat.add (Nat.mod x B) (Nat.mul B (ofLimbs (Array.mk ls)))`.
Every symbol is the bound constant, a constructor, a variable, a literal, `Eq`, a `Nat` operation
the kernel's model gives natively, or `UInt64.ofNat`, which the word table binds; the first pair
fixes `toLimbs` on every natural (by strong induction, every `Array UInt64` being an `Array.mk`),
the second `ofLimbs` on every array (every `UInt64` being an `ofNat`). The library states them as
`IxCC.NatRep.toLimbs_canon` and `ofLimbs_canon`. -/
def limbsEqnBody (p : Program) (L : ListCx) : ArrEqn → Option Term
  | .main b => do
    let op ← pinnedId p (p.known.pins.arr.const? b)
    let opT : Term := .const op []
    let u64 := L.el 0
    let arrEq := fun (a b : Term) => L.eqT (.succ .zero) (L.arrT u64) a b
    match b with
    | .natToLimbs => pure (arrEq (ap opT (.natLit 0)) (L.mkT u64 (L.nilT u64)))
    | .natOfLimbs => pure (L.eqN (ap opT (L.mkT u64 (L.nilT u64))) (.natLit 0))
    | _ => none
  | .toLimbsSucc => do
    let op ← pinnedId p (p.known.pins.arr.const? .natToLimbs)
    let ofN ← wordOpId p .w64 .ofNat
    let divC ← natOpId p .div
    let modC ← natOpId p .mod
    let opT : Term := .const op []
    let u64 := L.el 0
    let B : Term := .natLit Width.w64.size
    let arrEq := fun (a b : Term) => L.eqT (.succ .zero) (L.arrT u64) a b
    -- `m` is `v 1` in the hypothesis (under `m`, `xs`) and `v 2` after it
    pure (pi L.natT (pi (L.listT u64)
      (pi (arrEq (ap opT (ap2 (.const divC []) (L.succT (v 1)) B)) (L.mkT u64 (v 0)))
        (arrEq (ap opT (L.succT (v 2)))
          (L.mkT u64 (L.consT u64 (ap (.const ofN []) (ap2 (.const modC []) (L.succT (v 2)) B))
            (v 1)))))))
  | .ofLimbsCons => do
    let op ← pinnedId p (p.known.pins.arr.const? .natOfLimbs)
    let ofN ← wordOpId p .w64 .ofNat
    let addC ← natOpId p .add
    let mulC ← natOpId p .mul
    let modC ← natOpId p .mod
    let opT : Term := .const op []
    let u64 := L.el 0
    let B : Term := .natLit Width.w64.size
    pure (pi L.natT (pi (L.listT u64)
      (L.eqN (ap opT (L.mkT u64 (L.consT u64 (ap (.const ofN []) (v 1)) (v 0))))
        (ap2 (.const addC []) (ap2 (.const modC []) (v 1) B)
          (ap2 (.const mulC []) B (ap opT (L.mkT u64 (v 0))))))))
  | _ => none

/-- Right-nested `And` of the conjuncts (`none` for none). -/
def andAll (andC : CId) : List Term → Option Term
  | [] => none
  | [t] => some t
  | t :: ts => (andAll andC ts).map fun r => ap2 (.const andC []) t r

/-- **The statement an `arr` entry's theorem must have** (the module docstring), over the
program's pinned constants; `none` if one of them is absent. -/
def arrEqnType (p : Program) (b : ArrConst) : Option Term := do
  let I ← arrIds? p
  let andC ← pinnedId p p.known.pins.arr.and
  match b.family with
  | .array =>
    -- `∀ (α : Type u), …` around each conjunct; `α` is the outermost binder.
    let L : ListCx := { I, lu := .var 0, el := fun d => .var d }
    let typeU : Term := .sort (.succ (.var 0))
    let parts ← (arrEqns b).mapM fun e => (arrayEqnBody p L e).map (pi typeU)
    andAll andC parts
  | .byteArray =>
    let ba ← pinnedId p p.known.pins.arr.byteArrayType
    let bmk ← pinnedId p p.known.pins.arr.byteArrayMk
    let u8 ← pinnedId p (p.known.pins.wordTypes.lookup .w8)
    let L : ListCx := { I, lu := .zero, el := fun _ => .const u8 [] }
    let parts ← (arrEqns b).mapM (byteArrayEqnBody p L ba bmk)
    andAll andC parts
  | .limbs =>
    let u64 ← pinnedId p (p.known.pins.wordTypes.lookup .w64)
    let L : ListCx := { I, lu := .zero, el := fun _ => .const u64 [] }
    let parts ← (arrEqns b).mapM (limbsEqnBody p L)
    andAll andC parts

/-- The tower constructors of `b`'s family are in the program (F6a's model, `arrModel?`). -/
def arrCtorsKnown (p : Program) (b : ArrConst) : Bool :=
  p.known.listNil.isSome && p.known.listCons.isSome && p.known.arrayMk.isSome &&
    match b.family with
    | .array => true
    | .byteArray => p.known.byteArrayMk.isSome
    | .limbs => (p.known.wordCtors.lookup .w64).isSome && p.known.bitVecOfFin.isSome &&
        p.known.finMk.isSome

/-- **Check `arr b thm` for constant `f`** (the module docstring). -/
def checkArr (cfg : Config) (p : Program) (f : CId) (b : ArrConst) (thm : CId) :
    Except String Unit := do
  unless cfg.arrays do throw "arr: array primitives are not enabled"
  unless some (Pinned.addrNat (p.addr f)) == p.known.pins.arr.const? b do
    throw s!"arr: {b.leanName}: the address is not the pinned one"
  unless arrCtorsKnown p b do
    throw s!"arr: {b.leanName}: a constructor of the family's tower is not in the program"
  let some expected := arrEqnType p b
    | throw s!"arr: a constant the statement of {b.leanName} names is absent"
  let some (.defn .thm .safe lv ty _) := p.decl? thm
    | throw s!"arr: the equation of {b.leanName} is not a safe theorem"
  unless lv == b.lvls do
    throw s!"arr: the equation of {b.leanName} has {lv} universe parameters, not {b.lvls}"
  if p.byStatement.contains thm then
    throw "arr: the equation was read by its statement; its proof is not in the program"
  unless ty.nodesLe maxTermNodes do throw "arr: the statement exceeds the node budget"
  unless ty.eqv expected do throw s!"arr: the theorem does not state {b.leanName}'s equations"
  checkAxiomClosure p thm

end IxCC.Src.Table
