import IxCC.Xv.Select.Basic

/-!
# Sole-Predecessor Straight-Line Block Sinking (`Xv.Select.SinkJump`)

Sinks a call-free straight-line block's body across an unconditional empty-arg
jump (`jmp dst()`) into a non-entry target block `dst` that has `params = []`
and `src` as its unique CFG predecessor.

The source block keeps its `.jmp { target := dst, args := [] }` terminator
(preserving every backward-edge clock tick identically, so `optProgram_sim`
holds with `Sem.Sim Eq id`), while exposing the combined straight-line 32-bit
memory/ALU block to `RegSimd` for 4-lane SSE2 SLP vectorization.
-/

set_option autoImplicit false

namespace IxCC.Xv.Select.SinkJump

open IxCC.Lir (VReg Label)
open IxCC.Xv

/-- Whether an `Xv` instruction is a function call. -/
def instIsCall : Inst VReg → Bool
  | .call _ _ _ => true
  | _ => false

/-- Whether an `Xv` instruction accesses 32-bit memory. -/
def isMem32 : Inst VReg → Bool
  | .op o _ args =>
      o.w == .w32 && args.any fun a => match a with | .m _ => true | _ => false
  | _ => false

/-- Count 32-bit memory instructions in a block body. -/
def countMem32 (body : Array (Inst VReg)) : Nat :=
  body.toList.foldl (fun n i => if isMem32 i then n + 1 else n) 0

/-- Check that no block other than `src` has any outgoing CFG edge to `dst`. -/
def uniquePred (f : Func VReg) (src dst : Label) : Bool :=
  (List.range f.blocks.size).all fun l =>
    match f.blocks[l]? with
    | none => true
    | some b => b.term.edges.all fun e => e.target != dst || l == src

/-- Trusted soundness gate for sinking `src.body` into `dst.body`. -/
def validPair (f : Func VReg) (src dst : Label) : Bool :=
  src != dst && dst != 0 && decide (src < f.blocks.size) && decide (dst < f.blocks.size) &&
  match f.blocks[src]?, f.blocks[dst]? with
  | some bSrc, some bDst =>
      decide (0 < bSrc.body.size) &&
      bSrc.body.toList.all (fun i => !instIsCall i) &&
      (bSrc.term == .jmp { target := dst, args := [] }) &&
      bDst.params.isEmpty &&
      uniquePred f src dst
  | _, _ => false

/-- Heuristic finder: locate a memory-heavy straight-line sole-predecessor jump
pair `(src, dst)` whose combined body is a strong candidate for 4-lane SLP. -/
def findPair? (f : Func VReg) : Option (Label × Label) :=
  (List.range f.blocks.size).findSome? fun src =>
    match f.blocks[src]? with
    | none => none
    | some bSrc =>
        match bSrc.term with
        | .jmp e =>
            if e.args.isEmpty && countMem32 bSrc.body ≥ 4 then
              match f.blocks[e.target]? with
              | none => none
              | some bDst =>
                  if countMem32 bDst.body ≥ 4 && validPair f src e.target then
                    some (src, e.target)
                  else none
            else none
        | _ => none

/-- Rewrite `f` by emptying `src.body` and prepending `src.body` to `dst.body`. -/
def applyPair (f : Func VReg) (src dst : Label) : Func VReg :=
  match f.blocks[src]?, f.blocks[dst]? with
  | some bSrc, some bDst =>
      { f with blocks := (f.blocks.toList.zipIdx.map fun (b, l) =>
          if l == src then { bSrc with body := #[] }
          else if l == dst then { bDst with body := bSrc.body ++ bDst.body }
          else b).toArray }
  | _, _ => f

/-- Sink at most one qualifying sole-predecessor jump pair in a function. -/
def optFunc (f : Func VReg) : Func VReg :=
  match findPair? f with
  | some (src, dst) => if validPair f src dst then applyPair f src dst else f
  | none => f

/-- Apply `optFunc` to every function of an `Xv` program. -/
def optProgram (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map optFunc).toArray }

end IxCC.Xv.Select.SinkJump
