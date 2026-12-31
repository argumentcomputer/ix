import IxCC.Lir.WellFormed

/-!
# Forward jump-block coalescing (`Lir.Opt.MergeJump`)

Collapses unconditional forward jump chains (`a → b` with `a < b`,
`blkA.term = .jump { target := b, args := jArgs }`, and
`∀ e ∈ blkB.term.edges, (e.target ≤ a) = (e.target ≤ b)`):

- **Sole predecessor (`some true`)**: when `jArgs = []`, `blkB.params = []`, and `a` is
  the sole CFG predecessor of `b`, merges `blkB` into `blkA` and clears `b` to a dead
  `.trap` stub (preserving SSA uniqueness immediately before `pruneUnreachable`).
- **Multi-predecessor def-free (`some false`)**: when `jArgs.length = blkB.params.length`,
  `blkB.params` has no duplicates and is local to `b` (no block `u ≠ b` uses any
  register in `blkB.params`), `blkB.body` contains only `.store` statements (defining no
  registers) whose addresses/values substitute cleanly under `blkB.params ↦ jArgs`, and
  `blkB.term` is def-free (not `.brOvf`), substitutes and folds `blkB.body` and `blkB.term`
  directly into `blkA` while leaving `blkB` intact for other predecessors.

Used both after structural passes (eliminating empty `jmp +0` chains) and on Perceus
FBIP `reset`+`reuse` join blocks (merging the fast-path `jump join(ptr, ptr)` with the
store-only join block so cross-block redundant self-store elimination and `dropShadowed`
can delete unchanged field stores).
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (FunId Label VReg Arg Addr Stmt Edge Term Block Func Program)

/-- Whether a register list has no duplicate entries. -/
def noDupRegs : List VReg → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDupRegs xs

/-- Look up a parameter substitution in `sub`. -/
def mjLookupSub (sub : List (VReg × Arg)) (x : VReg) : Option Arg :=
  match sub with
  | [] => none
  | (p, a) :: rest => if p == x then some a else mjLookupSub rest x

/-- Substitute a register argument using `sub`. -/
def mjSubstArg (sub : List (VReg × Arg)) : Arg → Arg
  | .imm w => .imm w
  | .v x => match mjLookupSub sub x with | some a => a | none => .v x

/-- Substitute register operands inside an `Addr` (fails if a base or index maps to `.imm`). -/
def mjSubstAddr? (sub : List (VReg × Arg)) (m : Addr) : Option Addr := do
  let base' ← match m.base with
    | none => some none
    | some .ctx => some (some .ctx)
    | some (.v x) =>
        match mjLookupSub sub x with
        | none => some (some (.v x))
        | some (.v y) => some (some (.v y))
        | some (.imm _) => none
  let idx' ← match m.index with
    | none => some none
    | some (x, s) =>
        match mjLookupSub sub x with
        | none => some (some (x, s))
        | some (.v y) => some (some (y, s))
        | some (.imm _) => none
  some { m with base := base', index := idx' }

/-- Substitute a def-free (`.store`-only) statement using `sub`. -/
def mjSubstStoreStmt? (sub : List (VReg × Arg)) : Stmt → Option Stmt
  | .store w m a => do
      let m' ← mjSubstAddr? sub m
      some (.store w m' (mjSubstArg sub a))
  | _ => none

/-- Substitute a list of def-free (`.store`-only) statements using `sub`. -/
def mjSubstStmts? (sub : List (VReg × Arg)) : List Stmt → Option (List Stmt)
  | [] => some []
  | s :: rest => do
      let s' ← mjSubstStoreStmt? sub s
      let rest' ← mjSubstStmts? sub rest
      some (s' :: rest')

/-- Substitute edge arguments using `sub`. -/
def mjSubstEdge (sub : List (VReg × Arg)) (e : Edge) : Edge :=
  { e with args := e.args.map (mjSubstArg sub) }

/-- Substitute a def-free terminator using `sub` (rejects `.brOvf`). -/
def mjSubstTerm? (sub : List (VReg × Arg)) : Term → Option Term
  | .jump e => some (.jump (mjSubstEdge sub e))
  | .br c w a b t f =>
      some (.br c w (mjSubstArg sub a) (mjSubstArg sub b) (mjSubstEdge sub t) (mjSubstEdge sub f))
  | .ret as => some (.ret (as.map (mjSubstArg sub)))
  | .tail g as => some (.tail g (as.map (mjSubstArg sub)))
  | .fail r => some (.fail r)
  | .trap => some .trap
  | .brOvf .. => none

/-- Whether no block `u ≠ b` in `F` uses any register in `ps` (so `b`'s parameters are local to `b`). -/
def paramsLocalTo (F : Func) (b : Label) (ps : List VReg) : Bool :=
  if ps.isEmpty then true
  else (List.range F.blocks.size).all fun u =>
    if u == b then true
    else match F.blocks[u]? with
    | none => true
    | some blk =>
        blk.body.toList.all (fun s => s.uses.all (fun x => !ps.contains x)) &&
        blk.term.uses.all (fun x => !ps.contains x) &&
        blk.term.edgeUses.all (fun x => !ps.contains x)

/-- Whether no block in `F` (including `b` itself) uses any register in `ps`. -/
def paramsUnused (F : Func) (ps : List VReg) : Bool :=
  if ps.isEmpty then true
  else (List.range F.blocks.size).all fun u =>
    match F.blocks[u]? with
    | none => true
    | some blk =>
        blk.body.toList.all (fun s => s.uses.all (fun x => !ps.contains x)) &&
        blk.term.uses.all (fun x => !ps.contains x) &&
        blk.term.edgeUses.all (fun x => !ps.contains x)

/-- Whether `a` is the sole CFG predecessor of `b` in `F`. -/
def isSolePred (F : Func) (a b : Label) : Bool :=
  (List.range F.blocks.size).all fun u =>
    if u == a then true
    else match F.blocks[u]? with
    | none => true
    | some blk => blk.term.edges.all fun e => e.target != b

/-- Whether merging forward jump target `b` into block `a` is valid. Returns
`some true` for sole-predecessor merge (clearing `b` to a dead `.trap` stub, including when
`b` carries dead unused block parameters) and `some false` for def-free multi-predecessor
merge with parameter substitution (leaving `b` intact). -/
def mergeJumpMode (F : Func) (a b : Label) : Option Bool :=
  if !(a < b) then none
  else match F.blocks[a]?, F.blocks[b]? with
  | some blkA, some blkB =>
      match blkA.term with
      | .jump { target := b', args := jArgs } =>
          if b' == b &&
             blkB.term.edges.all (fun e => decide (e.target ≤ a) == decide (e.target ≤ b)) then
            if jArgs.length == blkB.params.length && paramsUnused F blkB.params && isSolePred F a b then
              some true
            else if jArgs.length == blkB.params.length &&
                    noDupRegs blkB.params &&
                    paramsLocalTo F b blkB.params &&
                    (mjSubstStmts? (blkB.params.zip jArgs) blkB.body.toList).isSome &&
                    (mjSubstTerm? (blkB.params.zip jArgs) blkB.term).isSome then
              some false
            else none
          else none
      | _ => none
  | _, _ => none

/-- Dead stub written to sole-predecessor merged block `b` so SSA uniqueness holds immediately. -/
def deadTrapBlock : Block :=
  { params := [], body := #[], term := .trap, cold := true }

/-- Build the function with block `b` merged into block `a`. -/
def buildMergedJumpFunc (F : Func) (a b : Label) (clearB : Bool) : Func :=
  match F.blocks[a]?, F.blocks[b]? with
  | some blkA, some blkB =>
      let merged : Block :=
        if clearB then
          { blkA with body := blkA.body ++ blkB.body, term := blkB.term }
        else
          match blkA.term with
          | .jump { args := jArgs, .. } =>
              let sub := blkB.params.zip jArgs
              match mjSubstStmts? sub blkB.body.toList, mjSubstTerm? sub blkB.term with
              | some body', some term' =>
                  { blkA with body := blkA.body ++ body'.toArray, term := term' }
              | _, _ => blkA
          | _ => blkA
      let bs1 := F.blocks.set! a merged
      let bs2 := if clearB then bs1.set! b deadTrapBlock else bs1
      { F with blocks := bs2 }
  | _, _ => F

/-- Single-site forward jump-block coalescing on `(fi, a, b)`. -/
def mergeJumpSite (p : Program) (fi : FunId) (a b : Label) : Option Program :=
  match p.funcs[fi]? with
  | none => none
  | some F =>
      match mergeJumpMode F a b with
      | none => none
      | some clearB =>
          some { p with funcs := p.funcs.set! fi (buildMergedJumpFunc F a b clearB) }

/-- Checked single-site forward jump-block coalescing preserving `WellFormed`. -/
def mergeJumpSiteChecked (p : Program) (fi : FunId) (a b : Label) : Program × Bool :=
  match mergeJumpSite p fi a b with
  | none => (p, false)
  | some q => if !p.wellFormed || q.wellFormed then (q, true) else (p, false)

/-- Whether virtual register `r` is used in any block of `F` other than `skipBlk`. -/
private def funcUsesRegOutside (F : Func) (skipBlk : Label) (r : VReg) : Bool :=
  (List.range F.blocks.size).any fun i =>
    if i == skipBlk then false
    else match F.blocks[i]? with
      | none => false
      | some blk =>
          blk.body.any (fun s => s.uses.contains r) ||
          blk.term.uses.contains r ||
          blk.term.edgeUses.contains r

/-- Find a non-cold forward jump merge site `(a, b)` in `F` (keeping merged blocks bounded;
supports sole-predecessor merges, multi-predecessor store-only/single-succ merges, and
jump-threading constant arguments into empty-body forward `.br` blocks whose params are local). -/
def findMergeJumpSite (F : Func) : Option (Label × Label) :=
  (List.range F.blocks.size).findSome? fun a =>
    match F.blocks[a]? with
    | none => none
    | some blkA =>
        if blkA.cold then none
        else match blkA.term with
        | .jump { target := b, args := jArgs } =>
            match F.blocks[b]? with
            | none => none
            | some blkB =>
                if blkA.body.size + blkB.body.size ≤ 128 then
                  match mergeJumpMode F a b with
                  | some true => some (a, b)
                  | some false =>
                      let isParamTagBr : Bool :=
                        match blkB.term with
                        | .br .tnz .w64 (.v p) (.imm 1) _ _ | .br .tz .w64 (.v p) (.imm 1) _ _ =>
                            blkB.params.contains p
                        | _ => false
                      if blkB.body.size ≤ 40 && blkB.term.edges.length ≤ 1 then some (a, b)
                      else if blkB.body.isEmpty && !blkB.params.isEmpty &&
                              (jArgs.any (fun | .imm _ => true | .v _ => false) || isParamTagBr) &&
                              blkB.term.edges.all (fun e => decide (b < e.target)) &&
                              blkB.params.all (fun p => !funcUsesRegOutside F b p) then
                        match blkB.term with
                        | .br _ _ _ _ _ _ => some (a, b)
                        | _ => none
                      else none
                  | none => none
                else none
        | _ => none

/-! ## Block relabeling (`relabelSite`) -/

/-- Relabel an edge's target using block permutation `perm`. -/
def relabelEdge (perm : Array Label) (e : Edge) : Edge :=
  { e with target := perm.getD e.target e.target }

/-- Relabel every outgoing edge target of a terminator using `perm`. -/
def relabelTerm (perm : Array Label) : Term → Term
  | .jump e => .jump (relabelEdge perm e)
  | .br c w a b t f => .br c w a b (relabelEdge perm t) (relabelEdge perm f)
  | .brOvf o x a b ok ovf => .brOvf o x a b (relabelEdge perm ok) (relabelEdge perm ovf)
  | .ret as => .ret as
  | .tail g as => .tail g as
  | .fail r => .fail r
  | .trap => .trap

/-- Relabel every outgoing edge target of a block using `perm`. -/
def relabelBlock (perm : Array Label) (blk : Block) : Block :=
  { blk with term := relabelTerm perm blk.term }

/-- Construct the inverse table of a candidate permutation on `0 .. n - 1`. -/
def buildPermInv (n : Nat) (perm : Array Label) : Array Label :=
  (List.range n).foldl (init := Array.replicate n n) fun inv i =>
    match perm[i]? with
    | some p => if p < n then inv.set! p i else inv
    | none => inv

/-- Check that `perm` is a bijection on `0 .. n - 1` (`n > 0`) fixing entry label `0`. -/
def isValidBlockPerm (n : Nat) (perm : Array Label) : Bool :=
  n > 0 && perm.size == n && perm[0]? == some 0 &&
  let inv := buildPermInv n perm
  (List.range n).all (fun i =>
    match perm[i]? with
    | some p => p < n && inv[p]? == some i
    | none => false) &&
  (List.range n).all (fun j =>
    match inv[j]? with
    | some i => i < n && perm[i]? == some j
    | none => false)

/-- Rebuild `F` with block `i` placed at index `perm[i]` and all edge targets relabeled. -/
def buildRelabelFunc (F : Func) (perm : Array Label) : Func :=
  let n := F.blocks.size
  let inv := buildPermInv n perm
  let blocks' := (List.range n).toArray.map fun j =>
    match inv[j]? >>= fun i => F.blocks[i]? with
    | some blk => relabelBlock perm blk
    | none => deadTrapBlock
  { F with blocks := blocks' }

/-- Checked single-function block relabeling by a bijection `perm` fixing entry label `0`. -/
def relabelSite (p : Program) (fi : FunId) (perm : List Label) : Option Program :=
  let pa := perm.toArray
  match p.funcs[fi]? with
  | none => none
  | some F =>
      if isValidBlockPerm F.blocks.size pa then
        some { p with funcs := p.funcs.set! fi (buildRelabelFunc F pa) }
      else none

/-- Untrusted RPO block-permutation finder: returns an RPO permutation fixing `0` when `F` has
a non-cold non-dominating backward edge and RPO strictly reduces the count of non-cold backward
edges (turning fake `Cfg → Lir` backward relays into forward edges for `MergeJump` and `IfConv`). -/
def findRpoRelabelPerm (F : Func) : Option (List Label) :=
  let n := F.blocks.size
  if n ≤ 2 || n > 4000 then none
  else
    let doms := F.dominators
    let hasFakeBack : Bool := (List.range n).any fun b =>
      match F.blocks[b]? with
      | none => false
      | some blk =>
          !blk.cold &&
          blk.term.edges.any fun e => e.target ≤ b && !Lir.Func.dominates doms e.target b
    if !hasFakeBack then none
    else
      let rpo := F.rpo
      if rpo[0]? != some 0 then none
      else
        let seen0 := rpo.foldl (init := Array.replicate n false) fun a b =>
          if b < n then a.set! b true else a
        let order := (List.range n).foldl (init := rpo) fun acc b =>
          if seen0[b]?.getD true then acc else acc.push b
        let perm := (List.range order.size).foldl (init := Array.replicate n n) fun p idx =>
          match order[idx]? with
          | some oldL => if oldL < n then p.set! oldL idx else p
          | none => p
        let backBefore := (List.range n).foldl (init := 0) fun acc b =>
          match F.blocks[b]? with
          | some blk =>
              if blk.cold then acc
              else acc + blk.term.edges.countP fun e => e.target ≤ b
          | none => acc
        let backAfter := (List.range n).foldl (init := 0) fun acc b =>
          match F.blocks[b]? with
          | some blk =>
              if blk.cold then acc
              else
                let pb := perm.getD b b
                acc + blk.term.edges.countP fun e => perm.getD e.target e.target ≤ pb
          | none => acc
        if isValidBlockPerm n perm && backAfter < backBefore then some perm.toList else none

end IxCC.Lir.Opt
