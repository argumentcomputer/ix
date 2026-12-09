import IxCC.Cfg.WellFormed

/-! # Liveness at Cfg program points (`IxCC.Rt.NatCells.Live`)

For the two-copy lowering of the big-`Nat` switch `natCells` (design `plans/onerc/design.md`
§10.2.4, "raw representation with deopt edges"). A program point `(b, k)` of a Cfg function is
the moment before instruction `k` of block `b` (`k = |body|`: before the terminator). It is
numbered by a selector `sel ≥ 1` (`selOf`); `0` stands for the function's entry.

The registers live at a point are those read at or after it before being redefined, including
registers a later block reads because their definition dominates it (Cfg blocks may read
registers of dominating blocks without a parameter). `blockLive` is the least solution of the
backward equations: what block `b` needs on entry beyond its own parameters. Nothing certified
reads this module. -/

set_option autoImplicit false

namespace IxCC.Rt.NatCells.Live

open IxCC.Cfg
open IxCC.Cfg.Check (rhsVars termVars)

def members (s : Src.NatSet) : List Nat := s.toList.map (·.1)

def addAll (s : Src.NatSet) (xs : List Nat) : Src.NatSet := xs.foldl Src.NatSet.insert s

def instrDef : Instr → Nat
  | .bind x _ => x

def instrUses : Instr → List Nat
  | .bind _ rhs => rhsVars rhs

/-- The live sets before each instruction of a block and before its terminator (`|body| + 1`
sets, first to last), given what its successors need (`out`). -/
def points (body : List Instr) (term : Term) (out : Src.NatSet) : List Src.NatSet :=
  body.foldr (fun i acc =>
    match acc with
    | s :: _ => addAll (Src.NatMap.erase s (instrDef i)) (instrUses i) :: acc
    | [] => []) [addAll out (termVars term)]

/-- What the successors of a terminator need beyond their parameters. -/
def outOf (L : Src.NatMap Src.NatSet) (t : Term) : Src.NatSet :=
  t.edges.foldl (fun s e => addAll s (members (L.getD e.target .leaf))) .leaf

/-- What block `b` needs on entry beyond its parameters. -/
def entryOf (L : Src.NatMap Src.NatSet) (b : Block) : Src.NatSet :=
  let s := ((points b.body b.term (outOf L b.term)).head?).getD .leaf
  b.params.foldl (fun s p => Src.NatMap.erase s p.1) s

def step (fd : Fun) (L : Src.NatMap Src.NatSet) : Src.NatMap Src.NatSet :=
  fd.blocks.zipIdx.foldr (fun (b, i) L => L.insert i (entryOf L b)) L

def same (n : Nat) (L L' : Src.NatMap Src.NatSet) : Bool :=
  (List.range n).all fun i => members (L.getD i .leaf) == members (L'.getD i .leaf)

def iterate (fd : Fun) : Nat → Src.NatMap Src.NatSet → Option (Src.NatMap Src.NatSet)
  | 0, _ => none
  | fuel + 1, L =>
    let L' := step fd L
    if same fd.blocks.length L L' then some L else iterate fd fuel L'

/-- The least fixed point of the liveness equations, by block; each round that changes something
adds a register to some block's set, so `blocks · registers + 2` rounds suffice. `none` when the
function reads a register beyond `vars`. -/
def blockLive (fd : Fun) : Option (Src.NatMap Src.NatSet) :=
  let regs := max fd.vars ((fd.blocks.flatMap Check.blockDefs).foldl max 0 + 1)
  iterate fd (fd.blocks.length * regs + 2) .leaf

/-- The selector of `(b, 0)`: one past the points of the blocks before `b`. -/
def selBase (fd : Fun) (b : Nat) : Nat :=
  1 + ((fd.blocks.take b).map (·.body.length + 1)).sum

/-- The selector of point `(b, k)`. -/
def selOf (fd : Fun) (b k : Nat) : Nat := selBase fd b + k

/-- The point a selector names, if any. -/
def pointOf (fd : Fun) (sel : Nat) : Option (Nat × Nat) :=
  (fd.blocks.zipIdx.find? fun (blk, b) =>
    selBase fd b ≤ sel && sel ≤ selBase fd b + blk.body.length).map fun (_, b) =>
      (b, sel - selBase fd b)

/-- The registers live at every point, by selector. -/
def pointLive (fd : Fun) (L : Src.NatMap Src.NatSet) : Src.NatMap (List Nat) :=
  Src.NatMap.ofList (fd.blocks.zipIdx.flatMap fun (blk, b) =>
    (points blk.body blk.term (outOf L blk.term)).zipIdx.map fun (s, k) =>
      (selOf fd b k, members s))

end IxCC.Rt.NatCells.Live
