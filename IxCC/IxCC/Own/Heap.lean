import IxCC.Fir.Semantics

/-! # The abstract heap

Own's values and heap, shared with Cfg and
the runtime refinement:

* an **immediate** is any value other than `loc`: a literal, a field-less
  constructor (`ctor0`) or □ (`erased`); it has no cell and no RC;
* a cell is `live rc mode body` or `dead`; `alloc` appends, and a dead cell
  is never reused. The mode is `dyn` under the RC policy and `static`
  under the immortal one (`AllocPol`), where nothing is freed.

A `ctor0` carries its constructor info (key and tag), so `case` still
selects by key, as Fir does; the runtime represents it by its tag (`2·tag + 1`).
Reserved cells (credits) and region cells are planned. -/

namespace IxCC.Own

open IxCC.Sem (Obs)

/-- What evaluating a right-hand side reads from a program: Lam's
constructor table (`Fir.CtorInfo.ofKey`) and the pinned keys. -/
structure Tables where
  ctors : List Lam.CtorInfo
  known : Lam.Known
  deriving Inhabited

inductive RVal where
  | loc (ℓ : Nat)
  | lit (l : Lam.Lit)
  | ctor0 (c : Fir.CtorInfo)
  | erased
  deriving DecidableEq, Repr, Inhabited

inductive OMode where
  | dyn
  | static
  deriving DecidableEq, Repr, Inhabited

structure Body where
  ctor : Fir.CtorInfo
  fields : List RVal
  deriving DecidableEq, Repr, Inhabited

inductive Cell where
  | live (rc : Nat) (m : OMode) (b : Body)
  | dead
  deriving DecidableEq, Repr, Inhabited

/-- The allocation policy: `immortal` cells are static and never freed; `rc`
cells are counted. -/
inductive AllocPol where
  | rc
  | immortal
  deriving DecidableEq, Repr, Inhabited

def AllocPol.mode : AllocPol → OMode
  | .rc => .dyn
  | .immortal => .static

structure Heap where
  cells : Array Cell := #[]
  deriving DecidableEq, Repr, Inhabited

namespace Heap

def cell? (H : Heap) (ℓ : Nat) : Option Cell := H.cells[ℓ]?

/-- A fresh live cell with one reference, in the policy's mode. -/
def alloc (pol : AllocPol) (H : Heap) (b : Body) : RVal × Heap :=
  (.loc H.cells.size, { cells := H.cells.push (.live 1 pol.mode b) })

def size (H : Heap) : Nat := H.cells.size

end Heap

/-! ## Naturals' leaf cells

On the reference-counted route a natural at or above `natCellMin` that a `Nat` primitive computes
is a counted leaf cell, so that it is counted (design `plans/ONE-PIPELINE.md`, section 4.1). The
cell is `live rc .dyn (natBody n)`: one field, the number as a literal, under the reserved
constructor info `natInfo`. Nothing else makes such a cell: a constructor allocation of a checked
program has no scalar field (`Own.Plain.rhsIn`), a reuse takes a table constructor, an array cell
is under `Fir.arrInfo k`, and the immortal route makes `static` cells only. A natural below
`natCellMin`, and every literal of the code, is the immediate `.lit (.nat n)`. -/

/-- The least natural a `Nat` primitive places in a leaf cell (`Rt.natLimit`): below it a natural
is the tagged immediate `2n + 1`. -/
def natCellMin : Nat := 2 ^ 63

/-- **The constructor info of a natural's leaf cell**: the reserved key `.arr` at tag 1 (an array is
tag 0, `Fir.arrInfo`), no object field and one scalar payload, which the release never scans. No
constructor table row and no array has it. -/
def natInfo : Fir.CtorInfo := { key := .arr, tag := 1, nobj := 0, nscalar := 1, fieldKinds := [] }

/-- The body of the leaf cell of the natural `n`. -/
def natBody (n : Nat) : Body := { ctor := natInfo, fields := [.lit (.nat n)] }

/-- **The natural a live cell holds**, if it is a natural's leaf cell: a counted (`dyn`) cell whose
body is `natBody n`. -/
def natCell? : OMode → Body → Option Nat
  | .dyn, b =>
    match b.fields with
    | [.lit (.nat n)] => if b.ctor = natInfo then some n else none
    | _ => none
  | .static, _ => none

/-- The constructor view of the natural `n`, as `case` and `proj` read it: `0` is the pinned
`Nat.zero` with no field, `n + 1` the pinned `Nat.succ` with field `n`. -/
def natPeel (K : Lam.Known) : Nat → Option (Key.CtorKey × List RVal)
  | 0 => K.natZero.map (·, [])
  | n + 1 => K.natSucc.map (·, [.lit (.nat n)])

namespace RVal

/-- An immediate: no cell. -/
def isImm : RVal → Bool
  | .loc _ => false
  | _ => true

/-- A value as a constructor: a live cell's body, a field-less constructor,
or a `Nat` literal peeling with the pinned keys; a dead cell is stuck. -/
def asCtor (K : Lam.Known) (H : Heap) : RVal → Option (Key.CtorKey × List RVal)
  | .loc ℓ =>
    match H.cell? ℓ with
    | some (.live _ _ b) => some (b.ctor.key, b.fields)
    | _ => none
  | .ctor0 c => some (c.key, [])
  | .lit (.nat 0) => K.natZero.map (·, [])
  | .lit (.nat (n + 1)) => K.natSucc.map (·, [.lit (.nat n)])
  | _ => none

/-- **A value as a natural**: a literal, or a live natural's leaf cell (`natCell?`). -/
def natIn (H : Heap) : RVal → Option Nat
  | .lit (.nat n) => some n
  | .loc ℓ =>
    match H.cell? ℓ with
    | some (.live _ m b) => natCell? m b
    | _ => none
  | _ => none

def shape : RVal → String
  | .loc ℓ => s!"loc {ℓ}"
  | .lit (.nat n) => s!"lit {n}"
  | .lit (.str _) => "str"
  | .ctor0 c => s!"ctor0#{c.tag}"
  | .erased => "erased"

end RVal

/-! ## Readback -/

mutual

/-- The Fir value a heap value denotes (`fuel` bounds the depth; cells only
point to older cells, so the heap size suffices). -/
def toFir (H : Heap) : Nat → RVal → Option Fir.Val
  | _, .lit l => some (.lit l)
  | _, .ctor0 c => some (.ctor c [])
  | _, .erased => some .erased
  | 0, .loc _ => none
  | fuel + 1, .loc ℓ =>
    match H.cell? ℓ with
    | some (.live _ _ b) => (toFirList H fuel b.fields).map (.ctor b.ctor)
    | _ => none

def toFirList (H : Heap) (fuel : Nat) : List RVal → Option (List Fir.Val)
  | [] => some []
  | v :: vs =>
    match toFir H fuel v, toFirList H fuel vs with
    | some w, some ws => some (w :: ws)
    | _, _ => none

end

/-- The Fir value of a heap value. -/
def Heap.value? (H : Heap) (v : RVal) : Option Fir.Val := toFir H (H.size + 1) v

/-- First-order readback, through the Fir value. -/
def Heap.readback (H : Heap) (v : RVal) : Option Obs := (H.value? v).bind Fir.readback

/-! ## The immortal invariant (`ImmortalHolds`) -/

/-- Every cell is live and static, has as many fields as its constructor,
and its fields are immediates or older cells. -/
def Heap.immortalOk (H : Heap) : Bool :=
  (H.cells.toList.zipIdx).all fun (c, ℓ) =>
    match c with
    | .live _ .static b =>
      b.fields.length == b.ctor.arity && b.ctor.arity > 0 &&
      b.fields.all fun
        | .loc ℓ' => decide (ℓ' < ℓ)
        | _ => true
    | _ => false

end IxCC.Own
