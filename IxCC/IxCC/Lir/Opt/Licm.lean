import IxCC.Lir.Opt.Sym
import IxCC.Lir.Graph
import IxCC.Lir.SplitEdges
import IxCC.Src.NatMap

/-!
# Natural-loop LICM and invariant check hoisting (untrusted optimizer)

Detects natural loops on a `Lir.Func` CFG using dominator sets (`Lir.Graph`),
and performs four loop optimizations while preserving `WellFormed` (SSA
dominance, no critical edges, exact back-edge charges):

1. **Loop-invariant block parameter substitution**: when a loop header parameter
   `pᵢ` receives itself on every back-edge and the same dominating value `a₀` on
   every outside entry edge, replaces loop-body uses (and back-edge passes) of
   `pᵢ` with `a₀`. This unlocks LICM for expressions like `shr v0 1` in
   `prime-count`.
2. **Preheader identification & insertion**: uses an existing dedicated single
   preheader when present, or inserts a new preheader block right before the
   loop header for multi-entry loops (preserving exact clock charges).
3. **Pure loop-invariant code motion (LICM)**: iteratively hoists pure, total
   (non-trapping, non-memory) loop-invariant statements (`assign` and pure
   `limb` ops) out of loop bodies into the preheader.
4. **Invariant fail-guard hoisting**: hoists loop-invariant `.fail r` guard
   branches that execute unconditionally at loop entry into the preheader
   (splitting the ok-edge via a trampoline hop so no critical edge is created)
   and folds the redundant check inside the loop to `.jump`.

This pass is **untrusted**; its output is checked by `Lir.Opt.check`.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (VReg Label FunId Width Ext Base Addr Arg Cond BinOp Ovf LimbOp
  Rhs Stmt Edge Term Block Func)

/-! ## Helpers -/

/-- Fresh register strictly above every register appearing in `F`. -/
def nextFreshVReg (F : Func) : VReg :=
  let maxList (xs : List VReg) (acc : VReg) : VReg := xs.foldl max acc
  let m0 := maxList F.params 0
  let m1 := F.blocks.foldl (init := m0) fun acc b =>
    let acc := maxList b.params acc
    let acc := b.body.foldl (init := acc) fun a s => maxList s.uses (maxList s.defs a)
    maxList b.term.edgeUses (maxList b.term.defs (maxList b.term.uses acc))
  m1 + 1

/-- Whether a statement is pure and total (safe to hoist speculatively before a loop). -/
def isHoistableStmt : Stmt → Bool
  | .assign _ r =>
      match r with
      | .arg _ | .addr _ | .select .. | .test .. => true
      | .bin o w _ b =>
          binOpIsTotal o || match b with | .imm k => w.truncate k != 0 | _ => false
      | .bsr64 (.imm k) => k != 0
      | .bsr64 _ | .load .. => false
  | .limb _ _ op =>
      match op with
      | .mulWide64 .. | .addCarry64 .. | .subBorrow64 .. | .mulAddCarry64 .. => true
      | .divWide64 .. => false
  | .store .. | .call .. => false

/-- Substitute register occurrences according to `env : Src.NatMap Arg`. -/
def substArg (env : Src.NatMap Arg) : Arg → Arg
  | .v x => env.getD x (.v x)
  | .imm w => .imm w

def substAddr (env : Src.NatMap Arg) (m : Addr) : Addr :=
  let base := match m.base with
    | some (.v x) =>
        match env.get? x with
        | some (.v y) => some (.v y)
        | _ => some (.v x)
    | b => b
  let index := match m.index with
    | some (x, s) =>
        match env.get? x with
        | some (.v y) => some (y, s)
        | _ => some (x, s)
    | none => none
  { m with base, index }

def substRhs (env : Src.NatMap Arg) : Rhs → Rhs
  | .arg a => .arg (substArg env a)
  | .bin o w a b => .bin o w (substArg env a) (substArg env b)
  | .load w e m => .load w e (substAddr env m)
  | .addr m => .addr (substAddr env m)
  | .select c w a b t f =>
      .select c w (substArg env a) (substArg env b) (substArg env t) (substArg env f)
  | .test c w a b => .test c w (substArg env a) (substArg env b)
  | .bsr64 a => .bsr64 (substArg env a)

def substLimb (env : Src.NatMap Arg) : LimbOp → LimbOp
  | .mulWide64 a b => .mulWide64 (substArg env a) (substArg env b)
  | .divWide64 hi lo d => .divWide64 (substArg env hi) (substArg env lo) (substArg env d)
  | .addCarry64 a b c => .addCarry64 (substArg env a) (substArg env b) (substArg env c)
  | .subBorrow64 a b c => .subBorrow64 (substArg env a) (substArg env b) (substArg env c)
  | .mulAddCarry64 a b acc carry =>
      .mulAddCarry64 (substArg env a) (substArg env b) (substArg env acc) (substArg env carry)

def substStmt (env : Src.NatMap Arg) : Stmt → Stmt
  | .assign x r => .assign x (substRhs env r)
  | .limb r1 r2 op => .limb r1 r2 (substLimb env op)
  | .store w m a => .store w (substAddr env m) (substArg env a)
  | .call rs f as => .call rs f (as.map (substArg env))

def substEdge (env : Src.NatMap Arg) (e : Edge) : Edge :=
  { e with args := e.args.map (substArg env) }

def substTerm (env : Src.NatMap Arg) : Term → Term
  | .jump e => .jump (substEdge env e)
  | .br c w a b t f => .br c w (substArg env a) (substArg env b) (substEdge env t) (substEdge env f)
  | .brOvf o x a b ok ovf => .brOvf o x (substArg env a) (substArg env b) (substEdge env ok) (substEdge env ovf)
  | .ret as => .ret (as.map (substArg env))
  | .tail f as => .tail f (as.map (substArg env))
  | .fail r => .fail r
  | .trap => .trap

def substBlock (env : Src.NatMap Arg) (b : Block) : Block :=
  { b with body := b.body.map (substStmt env), term := substTerm env b.term }

/-- Map each defined register in `F` to its defining block label. -/
def defBlockMap (F : Func) : Src.NatMap Label :=
  let m0 := F.params.foldl (fun m x => m.insert x 0) Src.NatMap.empty
  (List.range F.blocks.size).foldl (init := m0) fun m b =>
    match F.blocks[b]? with
    | none => m
    | some blk =>
        let m := blk.params.foldl (fun m x => m.insert x b) m
        let m := blk.body.foldl (fun m s => s.defs.foldl (fun m x => m.insert x b) m) m
        blk.term.defs.foldl (fun m x => m.insert x b) m

/-- Natural loop nodes for header `h` given back-edge sources `backSrcs` and predecessor array `preds`. -/
def naturalLoopNodes (n : Nat) (preds : Array (List Label)) (h : Label) (backSrcs : List Label) :
    Src.NatSet :=
  let rec bfs : Nat → List Label → Src.NatSet → Src.NatSet
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, b :: work, seen =>
        let ps := (preds[b]?.getD []).filter fun p => !seen.contains p
        let seen' := ps.foldl (fun s p => s.insert p) seen
        bfs fuel (ps ++ work) seen'
  let init0 : Src.NatSet := Src.NatSet.ofList [h]
  let start := backSrcs.filter fun b => b != h
  let init : Src.NatSet := start.foldl (fun s b => Src.NatSet.insert s b) init0
  bfs (n * n + 2) start init

/-- Shift all edge targets `≥ cut` up by `delta`. -/
def shiftEdgeTargets (cut delta : Nat) (e : Edge) : Edge :=
  if e.target ≥ cut then { e with target := e.target + delta } else e

def shiftTermTargets (cut delta : Nat) (t : Term) : Term :=
  t.setEdges (t.edges.map (shiftEdgeTargets cut delta))

/-- Insert a dedicated preheader block right before loop header `h` (at label `h`),
redirecting all outside edges `u → h` (with `u ∉ loopNodes`) to `ph = h` while back-edges
from `loopNodes` go to `h + 1`. -/
def insertPreheader (F : Func) (h : Label) (loopNodes : Src.NatSet) : Func × Label :=
  match F.blocks[h]? with
  | none => (F, h)
  | some hdr =>
      let fresh0 := nextFreshVReg F
      let phParams := (List.range hdr.params.length).map (fresh0 + ·)
      let phBlk : Block :=
        { params := phParams
          body := #[]
          term := .jump { target := h + 1, args := phParams.map .v }
          cold := hdr.cold }
      let n := F.blocks.size
      let rewriteBlock (b : Label) (blk : Block) : Block :=
        let inLoop := loopNodes.contains b
        let newEdges := blk.term.edges.map fun e =>
          if e.target == h then
            if inLoop then { e with target := h + 1 }
            else { e with target := h } -- points to preheader `ph`!
          else shiftEdgeTargets h 1 e
        { blk with term := blk.term.setEdges newEdges }
      let before := (List.range h).filterMap fun b => (F.blocks[b]?).map (rewriteBlock b)
      let after := (List.range (n - h)).filterMap fun d =>
        let b := h + d
        (F.blocks[b]?).map (rewriteBlock b)
      ({ F with blocks := (before ++ [phBlk] ++ after).toArray }, h)

/-- Detect whether edge `e` goes with no args to an immediate `.fail r` block and return `r`. -/
def failEdgeResource? (F : Func) (e : Edge) : Option Sem.Resource :=
  if !e.args.isEmpty then none
  else match F.blocks[e.target]? with
  | some b =>
      if b.params.isEmpty && b.body.isEmpty then
        match b.term with | .fail r => some r | _ => none
      else none
  | none => none

/-- Find unconditional entry blocks of loop `h` (starting from `h`, following only
single-succ non-back forward edges inside `loopNodes` with no stores/calls). -/
def unconditionalLoopBlocks (F : Func) (loopNodes : Src.NatSet) (h : Label) : List Label :=
  let rec go : Nat → Label → Src.NatSet → List Label → List Label
    | 0, _, _, acc => acc.reverse
    | fuel + 1, b, seen, acc =>
        match F.blocks[b]? with
        | none => acc.reverse
        | some blk =>
            let acc' := b :: acc
            let hasEffect := blk.body.any fun | .store .. | .call .. => true | _ => false
            if hasEffect then acc'.reverse
            else match blk.term with
            | .jump e =>
                if e.target > b && loopNodes.contains e.target && !seen.contains e.target then
                  go fuel e.target (seen.insert e.target) acc'
                else acc'.reverse
            | .br _ _ _ _ t f =>
                -- Can continue past an immediate fail-guard!
                if (failEdgeResource? F f).isSome && t.target > b &&
                   loopNodes.contains t.target && !seen.contains t.target then
                  go fuel t.target (seen.insert t.target) acc'
                else if (failEdgeResource? F t).isSome && f.target > b &&
                   loopNodes.contains f.target && !seen.contains f.target then
                  go fuel f.target (seen.insert f.target) acc'
                else acc'.reverse
            | _ => acc'.reverse
  go (F.blocks.size + 1) h (Src.NatSet.ofList [h]) []

/-- Optimize one natural loop with header `h` (recomputing dominators cleanly).
Returns the updated function and a label-remapping function from old labels to new labels. -/
def optimizeLoop (F : Func) (h : Label) : Func × (Label → Label) :=
  let n := F.blocks.size
  if h == 0 || h ≥ n then (F, id)
  else
    let doms := F.dominators
    let preds := F.preds
    let backSrcs := (preds[h]!).filter fun b => Lir.Func.dominates doms h b
    if backSrcs.isEmpty then (F, id)
    else
      let loopNodes := naturalLoopNodes n preds h backSrcs
      let outsidePreds := (preds[h]!).filter fun p => !loopNodes.contains p
      if outsidePreds.isEmpty then (F, id)
      else
        -- Step 1: Loop-invariant block parameter substitution
        let hdr := F.blocks[h]!
        let defMap := defBlockMap F
        let domStrictH (a : Arg) : Bool :=
          match a with
          | .imm _ => true
          | .v x =>
              match defMap.get? x with
              | some db => db != h && Lir.Func.dominates doms db h
              | none => false
        let invSub : Src.NatMap Arg :=
          hdr.params.zipIdx.foldl (init := Src.NatMap.empty) fun sub (p, idx) =>
            -- Check all outside edges pass the exact same dominating arg `a0`
            let outArgs := outsidePreds.flatMap fun u =>
              (F.blocks[u]!.term.edges.filter (·.target == h)).filterMap fun e => e.args[idx]?
            match outArgs with
            | [] => sub
            | a0 :: rest =>
                if domStrictH a0 && rest.all (· == a0) then
                  -- Check all back-edges pass `.v p` or `a0` at position `idx`
                  let backOk := backSrcs.all fun b =>
                    (F.blocks[b]!.term.edges.filter (·.target == h)).all fun e =>
                      e.args[idx]? == some (.v p) || e.args[idx]? == some a0
                  if backOk then sub.insert p a0 else sub
                else sub
        let F1 : Func :=
          if invSub.toList.isEmpty then F
          else
            let newBlocks := (List.range n).toArray.map fun b =>
              let blk := F.blocks[b]!
              if Lir.Func.dominates doms h b then substBlock invSub blk else blk
            { F with blocks := newBlocks }
        -- Step 2: Check whether there is anything hoistable BEFORE inserting a new preheader
        let doms1 := F1.dominators
        let defMap1 := defBlockMap F1
        let domStrictH1 (x : VReg) : Bool :=
          match defMap1.get? x with
          | some db => db != h && Lir.Func.dominates doms1 db h
          | none => false
        let anyHoistable : Bool :=
          (loopNodes.toList.map Prod.fst).any fun b =>
            match F1.blocks[b]? with
            | none => false
            | some blk =>
                (blk.body.any fun s => isHoistableStmt s && s.uses.all domStrictH1) ||
                (match blk.term with
                 | .br _ _ a b' t f =>
                     ((failEdgeResource? F1 t).isSome || (failEdgeResource? F1 f).isSome) &&
                     (a.uses ++ b'.uses).all domStrictH1
                 | _ => false)
        if !anyHoistable then (F1, id)
        else
          -- Step 3: Locate existing dedicated preheader, or insert one for multi-entry loops
          let uniqueOutside := outsidePreds.eraseDups
          let dedicatedPh? : Option Label :=
            match uniqueOutside with
            | [ph] =>
                match F1.blocks[ph]? with
                | some phBlk =>
                    match phBlk.term with
                    | .jump e => if e.target == h then some ph else none
                    | _ => none
                | none => none
            | _ => none
          let (F2, ph, h2, loopNodes2, remap1) :=
            match dedicatedPh? with
            | some ph => (F1, ph, h, loopNodes, (id : Label → Label))
            | none =>
                let (Fins, phNew) := insertPreheader F1 h loopNodes
                let shiftedLoop := Src.NatSet.ofList ((loopNodes.toList.map Prod.fst).map fun b => if b ≥ h then b + 1 else b)
                (Fins, phNew, h + 1, shiftedLoop, fun l => if l ≥ h then l + 1 else l)
          -- Step 4: Iteratively hoist pure total loop-invariant statements into `ph`
          let doms2 := F2.dominators
          let defMap2 := defBlockMap F2
          let initHoisted : Src.NatSet :=
            Src.NatSet.ofList <| defMap2.toList.filterMap fun (x, db) =>
              if Lir.Func.dominates doms2 db ph then some x else none
          let loopOrder := F2.rpo.toList.filter loopNodes2.contains
          let hoistRound (cur : Func) (avail : Src.NatSet) : Func × Src.NatSet × Bool :=
            loopOrder.foldl (init := (cur, avail, false)) fun (fAcc, avAcc, chAcc) b =>
              match fAcc.blocks[b]? with
              | none => (fAcc, avAcc, chAcc)
              | some blk =>
                  let (kept, moved, av') := blk.body.foldl
                    (init := (#[], #[], avAcc)) fun (k, m, av) s =>
                      if isHoistableStmt s && s.uses.all av.contains then
                        let av1 := s.defs.foldl (fun a x => a.insert x) av
                        (k, m.push s, av1)
                      else (k.push s, m, av)
                  if moved.isEmpty then (fAcc, avAcc, chAcc)
                  else
                    let bs1 := fAcc.blocks.set! b { blk with body := kept }
                    let phBlk := bs1[ph]!
                    let bs2 := bs1.set! ph { phBlk with body := phBlk.body ++ moved }
                    ({ fAcc with blocks := bs2 }, av', true)
          let rec hoistFix : Nat → Func → Src.NatSet → Func × Src.NatSet
            | 0, cur, av => (cur, av)
            | fuel + 1, cur, av =>
                let (cur', av', ch) := hoistRound cur av
                if !ch then (cur', av') else hoistFix fuel cur' av'
          let (F3, avail3) := hoistFix 8 F2 initHoisted
          -- Step 5: Hoist invariant unconditional `.fail r` checks into `ph`
          -- (splitting `ph → h2` with a forward trampoline `hop` right after `ph` to avoid critical edges!)
          let unconds := unconditionalLoopBlocks F3 loopNodes2 h2
          let hoistableGuard? : Option (Label × Cond × Width × Arg × Arg × Edge × Sem.Resource × Bool) :=
            unconds.findSome? fun b =>
              match F3.blocks[b]? with
              | none => none
              | some blk =>
                  match blk.term with
                  | .br c w a b' t f =>
                      if (a.uses ++ b'.uses).all avail3.contains then
                        match failEdgeResource? F3 f with
                        | some r => some (b, c, w, a, b', t, r, false)
                        | none =>
                            match failEdgeResource? F3 t with
                            | some r => some (b, c, w, a, b', f, r, true)
                            | none => none
                      else none
                  | _ => none
          match hoistableGuard?, F3.blocks[ph]? with
          | some (gb, c, w, a, b', okEdge, res, failOnTrue), some phBlk =>
              match phBlk.term with
              | .jump eToH =>
                  -- Insert `hop` at index `ph + 1` (shifting labels `≥ ph + 1` up by 1),
                  -- and append `failBlk` at the end (no critical edge!).
                  let cut := ph + 1
                  let n3 := F3.blocks.size
                  let failIdx := n3 + 1
                  let hopBlk : Block :=
                    { params := []
                      body := #[]
                      term := .jump (shiftEdgeTargets cut 1 eToH)
                      cold := phBlk.cold }
                  let failBlk : Block := { params := [], body := #[], term := .fail res, cold := true }
                  let newPhTerm : Term :=
                    if failOnTrue then
                      .br c w a b' { target := failIdx, args := [] } { target := cut, args := [] }
                    else
                      .br c w a b' { target := cut, args := [] } { target := failIdx, args := [] }
                  let rewriteBlk (idx : Label) (blk : Block) : Block :=
                    if idx == ph then { blk with term := newPhTerm }
                    else if idx == gb then { blk with term := .jump (shiftEdgeTargets cut 1 okEdge) }
                    else { blk with term := shiftTermTargets cut 1 blk.term }
                  let before := (List.range cut).filterMap fun i => (F3.blocks[i]?).map (rewriteBlk i)
                  let after := (List.range (n3 - cut)).filterMap fun d =>
                    let i := cut + d
                    (F3.blocks[i]?).map (rewriteBlk i)
                  let remap2 (l : Label) : Label :=
                    let l' := remap1 l
                    if l' ≥ cut then l' + 1 else l'
                  ({ F3 with blocks := (before ++ [hopBlk] ++ after ++ [failBlk]).toArray }, remap2)
              | _ => (F3, remap1)
          | _, _ => (F3, remap1)

/-! ## Preheader BCE loop versioning & straight-line constant-index BCE hoisting -/

/-- Whether edge `e` jumps with no args to a `.trap` block (directly or via 1 empty jump hop). -/
private def isTrapEdge (F : Func) (e : Edge) : Bool :=
  e.args.isEmpty &&
  match F.blocks[e.target]? with
  | some b =>
      b.params.isEmpty && b.body.isEmpty &&
      match b.term with
      | .trap => true
      | .jump e2 =>
          e2.args.isEmpty &&
          match F.blocks[e2.target]? with
          | some b2 =>
              b2.params.isEmpty && b2.body.isEmpty &&
              match b2.term with | .trap => true | _ => false
          | none => false
      | _ => false
  | none => false

/-- Extract `(idx, len, okEdge)` from a 64-bit unsigned bounds check trapping iff `idx ≥ len`. -/
private def extractTrapBound (F : Func) : Term → Option (Arg × Arg × Edge)
  | .br .uge .w64 x y bt bf => if isTrapEdge F bt then some (x, y, bf) else none
  | .br .ule .w64 x y bt bf => if isTrapEdge F bt then some (y, x, bf) else none
  | .br .ult .w64 x y bt bf => if isTrapEdge F bf then some (x, y, bt) else none
  | .br .ugt .w64 x y bt bf => if isTrapEdge F bf then some (y, x, bt) else none
  | _ => none

/-- Extract `(iv, limit, isStrict)` from a loop guard `br c .w64 a b t f` when taking arm `onTrue`. -/
def extractLoopUpper (c : Cond) (a b : Arg) (onTrue : Bool) : Option (VReg × Arg × Bool) :=
  let c' := if onTrue then c else condNegate c
  match c', a, b with
  | .ult, .v iv, lim => some (iv, lim, true)
  | .ugt, lim, .v iv => some (iv, lim, true)
  | .ule, .v iv, lim => some (iv, lim, false)
  | .uge, lim, .v iv => some (iv, lim, false)
  | _, _, _ => none

/-- Walk up to `fuel` unconditional entry blocks starting at loop header `h` (skipping initial
fuel/counter exit guards like `fuel == 0 -> exit`) to find `(guardBlk, iv, limit, isStrict)`
where `limit` satisfies `limitOk`. -/
def findLoopUpper (F : Func) (preds : Array (List Label)) (loopNodes : Src.NatSet)
    (limitOk : Arg → Bool) (h : Label) (fuel : Nat := 5) : Option (Label × VReg × Arg × Bool) :=
  let rec go (cur : Label) : Nat → Option (Label × VReg × Arg × Bool)
    | 0 => none
    | fuel' + 1 =>
        match F.blocks[cur]? with
        | none => none
        | some blk =>
            match blk.term with
            | .jump e =>
                if e.args.isEmpty && e.target != h && loopNodes.contains e.target &&
                   (preds[e.target]?.getD []).length == 1 then
                  go e.target fuel'
                else none
            | .br c .w64 a b' t f =>
                let tryArm (inArm outArm : Edge) (onTrue : Bool) : Option (Label × VReg × Arg × Bool) :=
                  if loopNodes.contains inArm.target && !loopNodes.contains outArm.target then
                    match extractLoopUpper c a b' onTrue with
                    | some (iv, lim, isSt) =>
                        if limitOk lim then some (cur, iv, lim, isSt)
                        else if inArm.args.isEmpty && inArm.target != h &&
                                (preds[inArm.target]?.getD []).length == 1 then
                          go inArm.target fuel'
                        else none
                    | none =>
                        if inArm.args.isEmpty && inArm.target != h &&
                           (preds[inArm.target]?.getD []).length == 1 then
                          go inArm.target fuel'
                        else none
                  else none
                (tryArm t f true).orElse fun _ => tryArm f t false
            | _ => none
  go h fuel

/-- Step a single statement in the forward LSB parity lattice. -/
def stepStmtParity (pm : Src.NatMap Parity) : Stmt → Src.NatMap Parity
  | .assign x r =>
      let pArg : Arg → Parity
        | .imm k => if k &&& 1 == 0 then .even else .odd
        | .v v => pm.getD v .unknown
      let p : Parity := match r with
        | .arg a => pArg a
        | .bin .add .w64 a b | .bin .sub .w64 a b | .bin .xor .w64 a b =>
            (pArg a).xor (pArg b)
        | .bin .mul .w64 a b => (pArg a).mul (pArg b)
        | .bin .or .w64 a b => (pArg a).or (pArg b)
        | .bin .and .w64 a b => (pArg a).and (pArg b)
        | .bin .shl .w64 a (.imm k) =>
            if (k &&& 63) != 0 then .even else pArg a
        | .select _ _ _ _ t f => (pArg t).join (pArg f)
        | .addr m =>
            let pb := match m.base with
              | none => Parity.even
              | some (.v v) => pm.getD v .unknown
              | some .ctx => .unknown
            let pi := match m.index with
              | none => Parity.even
              | some (v, .one) => pm.getD v .unknown
              | some (_, _) => .even
            -- `r + r*1` is `2r`, even whatever `r` is.
            let pbi := match m.base, m.index with
              | some (.v b), some (i, .one) => if b == i then Parity.even else pb.xor pi
              | _, _ => pb.xor pi
            let pd := if Lir.dispWord m.disp &&& 1 == 0 then Parity.even else .odd
            pbi.xor pd
        | _ => .unknown
      if p == .unknown then pm else pm.insert x p
  | .limb r1 r2 _ => (pm.insert r1 .unknown).insert r2 .unknown
  | .call rs _ _ => rs.foldl (fun m r => m.insert r .unknown) pm
  | .store .. => pm

/-- `stepStmtParity`, where a call to a function whose summary in `oddSums` (its odd parameter
indices) has odd arguments gives odd results. -/
def stepStmtParitySum (oddSums : Array (Option (List Nat))) (pm : Src.NatMap Parity) :
    Stmt → Src.NatMap Parity
  | .call rs g as =>
      let argOdd (i : Nat) : Bool :=
        match as[i]? with
        | some (.imm k) => k &&& 1 == 1
        | some (.v x) => pm.getD x .unknown == .odd
        | none => false
      match oddSums[g]? with
      | some (some idxs) =>
          if idxs.all argOdd then rs.foldl (fun m r => m.insert r .odd) pm
          else stepStmtParity pm (.call rs g as)
      | _ => stepStmtParity pm (.call rs g as)
  | s => stepStmtParity pm s

/-- Forward parity dataflow over `F.rpo`, returning per-block entry parity maps; `oddSums` are
the odd parameter indices of the summarised callees. -/
def inferBlockParityMaps (F : Func) (oddSums : Array (Option (List Nat)) := #[]) :
    Array (Option (Src.NatMap Parity)) :=
  let n := F.blocks.size
  if n == 0 then #[]
  else
    let order := F.rpo.toList
    let pArg (pm : Src.NatMap Parity) : Arg → Parity
      | .imm k => if k &&& 1 == 0 then .even else .odd
      | .v x => pm.getD x .unknown
    let meetMap (a b : Src.NatMap Parity) : Src.NatMap Parity :=
      a.toList.foldl (init := .leaf) fun acc (x, pa) =>
        let p := pa.join (b.getD x .unknown)
        if p == .unknown then acc else acc.insert x p
    let rec upsert (xs : List ((Label × Nat) × Src.NatMap Parity)) (k : Label × Nat)
        (v : Src.NatMap Parity) : List ((Label × Nat) × Src.NatMap Parity) :=
      match xs with
      | [] => [(k, v)]
      | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: upsert rest k v
    let mergeIn : List ((Label × Nat) × Src.NatMap Parity) → Src.NatMap Parity
      | [] => .leaf
      | (_, m) :: rest => rest.foldl (fun acc (_, m') => meetMap acc m') m
    let rec markAndOdd (fuel : Nat) (pm : Src.NatMap Parity)
        (andPairs : Src.NatMap (VReg × VReg)) (x : VReg) : Src.NatMap Parity :=
      match fuel with
      | 0 => pm
      | fuel' + 1 =>
          match andPairs.get? x with
          | some (x1, x2) =>
              let pm1 := (pm.insert x1 ((pm.getD x1 .unknown).meet .odd)).insert x2
                ((pm.getD x2 .unknown).meet .odd)
              markAndOdd fuel' (markAndOdd fuel' pm1 andPairs x1) andPairs x2
          | none => pm
    let refineBr (pm : Src.NatMap Parity) (andPairs : Src.NatMap (VReg × VReg))
        (c : Cond) (w : Width) (a b : Arg) (res : Bool) : Src.NatMap Parity :=
      let applySide (x : VReg) (c' : Cond) (k : Lir.Word) : Src.NatMap Parity :=
        let p := parityFromCondImm w c' k res
        let pm1 := if p == .unknown then pm else pm.insert x ((pm.getD x .unknown).meet p)
        if w == .w64 && k == 1 && ((if res then c' else condNegate c') == .tnz) then
          markAndOdd 8 pm1 andPairs x
        else pm1
      match a, b with
      | .v x, .imm k => applySide x c k
      | .imm k, .v x => applySide x (condSwap c) k
      | _, _ => pm
    let evalBrParity (pm : Src.NatMap Parity) (c : Cond) (w : Width) (a b : Arg) : Option Bool :=
      let checkSide (p : Parity) (c' : Cond) (k : Lir.Word) : Option Bool :=
        if w == .w64 && k == 1 then
          match c', p with
          | .tnz, .odd => some true
          | .tnz, .even => some false
          | .tz, .even => some true
          | .tz, .odd => some false
          | _, _ => none
        else none
      match a, b with
      | .v x, .imm k => checkSide (pm.getD x .unknown) c k
      | .imm k, .v x => checkSide (pm.getD x .unknown) (condSwap c) k
      | _, _ => none
    let initBlocks : Array (Option (Src.NatMap Parity)) := (Array.replicate n none).set! 0 (some .leaf)
    let initEdges : Array (List ((Label × Nat) × Src.NatMap Parity)) := Array.replicate n []
    let pass (bs : Array (Option (Src.NatMap Parity)))
        (es : Array (List ((Label × Nat) × Src.NatMap Parity))) :
        Array (Option (Src.NatMap Parity)) × Array (List ((Label × Nat) × Src.NatMap Parity)) × Bool :=
      order.foldl (init := (bs, es, false)) fun (cur, edges, ch) L =>
        match cur[L]?, F.blocks[L]? with
        | some (some pm0), some blk =>
            let (pm1, andPairs) := blk.body.foldl (init := (pm0, (Src.NatMap.leaf : Src.NatMap (VReg × VReg))))
              fun (pm, ap) s =>
                let ap' := match s with
                  | .assign x (.bin .and .w64 (.v r1) (.v r2)) => ap.insert x (r1, r2)
                  | _ => ap
                (stepStmtParitySum oddSums pm s, ap')
            let outs : List (Nat × Edge × Src.NatMap Parity) := match blk.term with
              | .jump e => [(0, e, pm1)]
              | .br c w a b t f =>
                  match evalBrParity pm1 c w a b with
                  | some true => [(0, t, refineBr pm1 andPairs c w a b true)]
                  | some false => [(1, f, refineBr pm1 andPairs c w a b false)]
                  | none =>
                      [(0, t, refineBr pm1 andPairs c w a b true),
                       (1, f, refineBr pm1 andPairs c w a b false)]
              | .brOvf o x a b ok ovf =>
                  let px := match o with
                    | .addC | .subB => (pArg pm1 a).xor (pArg pm1 b)
                    | .mulOvf => (pArg pm1 a).mul (pArg pm1 b)
                  let pm2 := if px == .unknown then pm1 else pm1.insert x px
                  [(0, ok, pm2), (1, ovf, pm2)]
              | _ => []
            outs.foldl (init := (cur, edges, ch)) fun (cAcc, eAcc, chAcc) (eIdx, e, pmEdge) =>
              match F.blocks[e.target]? with
              | none => (cAcc, eAcc, chAcc)
              | some tBlk =>
                  if e.target < cAcc.size then
                    let pVals := e.args.map (pArg pmEdge)
                    let pmTgt := (tBlk.params.zip pVals).foldl (init := pmEdge) fun m (p, pv) =>
                      if pv == .unknown then m.insert p .unknown else m.insert p pv
                    let esTgt := upsert eAcc[e.target]! (L, eIdx) pmTgt
                    let eAcc' := eAcc.set! e.target esTgt
                    let merged := mergeIn esTgt
                    match cAcc[e.target]! with
                    | none => (cAcc.set! e.target (some merged), eAcc', true)
                    | some old =>
                        if merged.toList == old.toList then (cAcc, eAcc', chAcc)
                        else (cAcc.set! e.target (some merged), eAcc', true)
                  else (cAcc, eAcc, chAcc)
        | _, _ => (cur, edges, ch)
    let rec fix : Nat → Array (Option (Src.NatMap Parity)) →
        Array (List ((Label × Nat) × Src.NatMap Parity)) → Array (Option (Src.NatMap Parity))
      | 0, bs, _ => bs
      | fuel + 1, bs, es =>
          let (bs', es', ch) := pass bs es
          if !ch then bs' else fix fuel bs' es'
    fix (4 * n + 4) initBlocks initEdges

/-- Forward parity dataflow over `F.rpo` to discover inductive LSB parity facts at loop
headers and merge points (e.g., odd tagged `Nat` accumulators and counters), with odd results
after calls to the callees `oddSums` summarises. -/
def inferBlockParities (F : Func) (oddSums : Array (Option (List Nat)) := #[]) :
    Array (List PFact) :=
  let n := F.blocks.size
  if n == 0 then #[]
  else
    let finalMaps := inferBlockParityMaps F oddSums
    (List.range n).toArray.map fun b =>
      match finalMaps[b]?, F.blocks[b]? with
      | some (some pm), some blk =>
          blk.params.filterMap fun p =>
            match pm.getD p .unknown with
            | .odd => some { cond := .tnz, width := .w64, lhs := .reg p, rhs := .imm 1, result := true }
            | .even => some { cond := .tz, width := .w64, lhs := .reg p, rhs := .imm 1, result := true }
            | .unknown => none
      | _, _ => []

private def renameV (m : Src.NatMap VReg) (x : VReg) : VReg := m.getD x x

private def renameArg (m : Src.NatMap VReg) : Arg → Arg
  | .v x => .v (renameV m x)
  | .imm w => .imm w

private def renameAddr (m : Src.NatMap VReg) (ad : Addr) : Addr :=
  { ad with
    base := match ad.base with
      | some (.v x) => some (.v (renameV m x))
      | b => b
    index := ad.index.map fun (x, s) => (renameV m x, s) }

private def renameRhs (m : Src.NatMap VReg) : Rhs → Rhs
  | .arg a => .arg (renameArg m a)
  | .bin o w a b => .bin o w (renameArg m a) (renameArg m b)
  | .load w e ad => .load w e (renameAddr m ad)
  | .addr ad => .addr (renameAddr m ad)
  | .select c w a b t f =>
      .select c w (renameArg m a) (renameArg m b) (renameArg m t) (renameArg m f)
  | .test c w a b => .test c w (renameArg m a) (renameArg m b)
  | .bsr64 a => .bsr64 (renameArg m a)

private def renameLimb (m : Src.NatMap VReg) : LimbOp → LimbOp
  | .mulWide64 a b => .mulWide64 (renameArg m a) (renameArg m b)
  | .divWide64 hi lo d => .divWide64 (renameArg m hi) (renameArg m lo) (renameArg m d)
  | .addCarry64 a b c => .addCarry64 (renameArg m a) (renameArg m b) (renameArg m c)
  | .subBorrow64 a b c => .subBorrow64 (renameArg m a) (renameArg m b) (renameArg m c)
  | .mulAddCarry64 a b acc c =>
      .mulAddCarry64 (renameArg m a) (renameArg m b) (renameArg m acc) (renameArg m c)

private def renameStmt (m : Src.NatMap VReg) : Stmt → Stmt
  | .assign x r => .assign (renameV m x) (renameRhs m r)
  | .limb r1 r2 op => .limb (renameV m r1) (renameV m r2) (renameLimb m op)
  | .store w ad a => .store w (renameAddr m ad) (renameArg m a)
  | .call rs f as => .call (rs.map (renameV m)) f (as.map (renameArg m))

private def renameEdge (m : Src.NatMap VReg) (e : Edge) : Edge :=
  { e with args := e.args.map (renameArg m) }

private def renameTerm (m : Src.NatMap VReg) : Term → Term
  | .jump e => .jump (renameEdge m e)
  | .br c w a b t f => .br c w (renameArg m a) (renameArg m b) (renameEdge m t) (renameEdge m f)
  | .brOvf o x a b ok ovf =>
      .brOvf o (renameV m x) (renameArg m a) (renameArg m b) (renameEdge m ok) (renameEdge m ovf)
  | .ret as => .ret (as.map (renameArg m))
  | .tail f as => .tail f (as.map (renameArg m))
  | .fail r => .fail r
  | .trap => .trap

private def blockAllDefs (blk : Block) : List VReg :=
  blk.params ++ blk.body.toList.flatMap (·.defs) ++ blk.term.defs

private def blockAllUses (blk : Block) : List VReg :=
  blk.body.toList.flatMap (·.uses) ++ blk.term.uses ++ blk.term.edgeUses

private def isTrapOrFailEdge (F : Func) (e : Edge) : Bool :=
  isTrapEdge F e || (failEdgeResource? F e).isSome

/-- 2-way preheader BCE loop versioning for one natural loop `h` given precomputed `(doms, preds,
defMap)` and lazily-supplied entry parity maps. Returns `some (F', remap, parityMaps')` iff `F`
was transformed; `none` (with updated `parityMaps'`) otherwise so callers can reuse `(doms, preds,
defMap)` across untouched loop headers without recomputation. -/
private def bceVersionLoopWith (F : Func) (doms : Array Nat)
    (preds : Array (List Label)) (defMap : Src.NatMap Label)
    (parityCache : Option (Array (Option (Src.NatMap Parity)))) (h : Label) :
    Option (Func × (Label → Label)) × Option (Array (Option (Src.NatMap Parity))) :=
  let n := F.blocks.size
  if h == 0 || h ≥ n then (none, parityCache)
  else
    let backSrcs := (preds[h]!).filter fun b => Lir.Func.dominates doms h b
    if backSrcs.isEmpty then (none, parityCache)
    else
      let loopNodes := naturalLoopNodes n preds h backSrcs
      let loopList := (loopNodes.toList.map Prod.fst).mergeSort (· ≤ ·)
      let outsidePreds := (preds[h]!).filter fun p => !loopNodes.contains p
      let hasCall := loopList.any fun b =>
        match F.blocks[b]? with
        | some blk => blk.body.any fun | .call .. => true | _ => false
        | none => false
      if outsidePreds.isEmpty || loopList.length > 32 || hasCall || !loopList.all (h ≤ ·) then
        (none, parityCache)
      else
        let hdr := F.blocks[h]!
        if hdr.cold then (none, parityCache)
        else
        let domStrictH (x : VReg) : Bool :=
          match defMap.get? x with
          | some db => db != h && Lir.Func.dominates doms db h
          | none => false
        let domStrictHArg : Arg → Bool
          | .imm _ => true
          | .v x => domStrictH x
        -- Step 1: Extract loop induction upper bound `iv < limit` / `iv ≤ limit` from header `h`
        -- (looking past initial fuel/counter exit guards like `fuel == 0`).
        let upper? := findLoopUpper F preds loopNodes domStrictHArg h 6
        let freshStart := nextFreshVReg F
        let (bceGuards, fresh1, parityCache') :
            List (List Stmt × Cond × Arg × Arg) × VReg × Option (Array (Option (Src.NatMap Parity))) :=
          match upper? with
          | none => ([], freshStart, parityCache)
          | some (guardBlk, ivReg, limitArg, isStrict) =>
              -- Map `r ↦ arr` for in-loop `r := load64 [arr + 8]` and `arr ↦ len0` for dominating loads
              let domLenLoad : Src.NatMap VReg :=
                (List.range n).foldl (init := .leaf) fun acc b =>
                  if b != h && Lir.Func.dominates doms b h then
                    match F.blocks[b]? with
                    | some blk =>
                        blk.body.foldl (init := acc) fun m s =>
                          match s with
                          | .assign r (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
                              m.insert arr r
                          | _ => m
                    | none => acc
                  else acc
              let domTagLen : Src.NatMap VReg :=
                let lenToArr : Src.NatMap VReg :=
                  domLenLoad.toList.foldl (init := .leaf) fun m (arr, len0) => m.insert len0 arr
                (List.range n).foldl (init := .leaf) fun acc b =>
                  if b != h && Lir.Func.dominates doms b h then
                    match F.blocks[b]? with
                    | some blk =>
                        let (m1, _) := blk.body.foldl (init := (acc, (Src.NatMap.leaf : Src.NatMap VReg)))
                          fun (m, sm) s =>
                            match s with
                            | .assign r (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
                                if l1 == l2 then
                                  match lenToArr.get? l1 with
                                  | some arr => (m.insert arr r, sm)
                                  | none => (m, sm)
                                else (m, sm)
                            | .assign r (.bin .shl .w64 (.v l1) (.imm 1)) =>
                                (m, sm.insert r l1)
                            | .assign r (.bin .or .w64 (.v sh) (.imm 1))
                            | .assign r (.bin .or .w64 (.imm 1) (.v sh))
                            | .assign r (.bin .add .w64 (.v sh) (.imm 1))
                            | .assign r (.bin .add .w64 (.imm 1) (.v sh)) =>
                                match sm.get? sh >>= lenToArr.get? with
                                | some arr => (m.insert arr r, sm)
                                | none => (m, sm)
                            | _ => (m, sm)
                        m1
                    | none => acc
                  else acc
              let inLoopLenArr : Src.NatMap VReg :=
                loopList.foldl (init := .leaf) fun acc b =>
                  match F.blocks[b]? with
                  | some blk =>
                      blk.body.foldl (init := acc) fun m s =>
                        match s with
                        | .assign r (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
                            if domStrictH arr then m.insert r arr else m
                        | _ => m
                  | none => acc
              let inLoopTagArr : Src.NatMap VReg :=
                let m0 := loopList.foldl (init := .leaf) fun acc b =>
                  match F.blocks[b]? with
                  | some blk =>
                      let (m1, _) := blk.body.foldl (init := (acc, (Src.NatMap.leaf : Src.NatMap VReg)))
                        fun (m, sm) s =>
                          match s with
                          | .assign r (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
                              if l1 == l2 then
                                match inLoopLenArr.get? l1 with
                                | some arr => (m.insert r arr, sm)
                                | none => (m, sm)
                              else (m, sm)
                          | .assign r (.bin .shl .w64 (.v l1) (.imm 1)) => (m, sm.insert r l1)
                          | .assign r (.bin .or .w64 (.v sh) (.imm 1))
                          | .assign r (.bin .or .w64 (.imm 1) (.v sh))
                          | .assign r (.bin .add .w64 (.v sh) (.imm 1))
                          | .assign r (.bin .add .w64 (.imm 1) (.v sh)) =>
                              match sm.get? sh >>= inLoopLenArr.get? with
                              | some arr => (m.insert r arr, sm)
                              | none => (m, sm)
                          | _ => (m, sm)
                      m1
                  | none => acc
                -- Also map dominating `tagLen0` registers back to their `arr`
                let m1 := domTagLen.toList.foldl (init := m0) fun m (arr, tl) => m.insert tl arr
                -- Propagate across 1-hop block parameter merges inside the loop
                loopList.foldl (init := m1) fun acc b =>
                  match F.blocks[b]? with
                  | none => acc
                  | some blk =>
                      blk.term.edges.foldl (init := acc) fun m e =>
                        if loopNodes.contains e.target && e.target != h then
                          match F.blocks[e.target]? with
                          | some tb =>
                              (tb.params.zip e.args).foldl (init := m) fun m' (p, a) =>
                                match a with
                                | .v r => match m'.get? r with | some arr => m'.insert p arr | none => m'
                                | _ => m'
                          | none => m
                        else m
              -- Map `r` defined inside the loop as `r := ivReg >>> 1` or `r := ivReg + 2`
              let (ivShr1, ivPlus2) : Src.NatSet × Src.NatSet :=
                loopList.foldl (init := (.leaf, .leaf)) fun (s1, s2) b =>
                  match F.blocks[b]? with
                  | some blk =>
                      blk.body.foldl (init := (s1, s2)) fun (a1, a2) st =>
                        match st with
                        | .assign r (.bin .shr .w64 (.v x) (.imm 1)) =>
                            (if x == ivReg then a1.insert r else a1, a2)
                        | .assign r (.bin .add .w64 (.v x) (.imm 2))
                        | .assign r (.bin .add .w64 (.imm 2) (.v x)) =>
                            (a1, if x == ivReg then a2.insert r else a2)
                        | _ => (a1, a2)
                  | none => (s1, s2)
              let hasScaledStore : Bool :=
                loopList.any fun b =>
                  match F.blocks[b]? with
                  | some blk =>
                      blk.body.any fun
                        | .store _ m _ => m.disp ≥ 24 && m.index.isSome
                        | _ => false
                  | none => false
              -- Step 2: Find bounds checks `(guardLen, mode, need258)` in the loop:
              -- mode 0 = raw/tag `iv < guardLen`, mode 1 = tagged `iv >>> 1 < guardLen`,
              -- mode 2 = strict offset `iv + 2 < guardLen` (requires `limit + 1 < guardLen` + `limit < 2^58`).
              let rawTrapCands : List (Arg × Nat × Bool) :=
                loopList.filterMap fun b =>
                  match F.blocks[b]? with
                  | none => none
                  | some blk =>
                      match extractTrapBound F blk.term with
                      | none => none
                      | some (idxArg, lenArg, _) =>
                          let mode? : Option Nat :=
                            if idxArg == .v ivReg then some 0
                            else match idxArg with
                              | .v r => if ivShr1.contains r then some 1 else none
                              | _ => none
                          match mode? with
                          | none => none
                          | some mode =>
                              if domStrictHArg lenArg then
                                some (lenArg, mode, false)
                              else match lenArg with
                              | .v lr =>
                                  match inLoopLenArr.get? lr >>= domLenLoad.get? with
                                  | some len0 => some (.v len0, mode, true)
                                  | none => none
                              | _ => none
              let rawDiamondCands : List (Arg × Nat × Bool) :=
                loopList.filterMap fun b =>
                  if b == guardBlk then none
                  else match F.blocks[b]? with
                  | none => none
                  | some blk =>
                      match blk.term with
                      | .br c .w64 a b' t f =>
                          if loopNodes.contains t.target && loopNodes.contains f.target then
                            let matchPair? : Option (Nat × VReg) := match c, a, b' with
                              | .ult, .v x, .v tr | .uge, .v x, .v tr
                              | .ugt, .v tr, .v x | .ule, .v tr, .v x =>
                                  if x == ivReg then some (0, tr)
                                  else if isStrict && ivPlus2.contains x then some (2, tr)
                                  else none
                              | _, _, _ => none
                            match matchPair? with
                            | some (mode, tr) =>
                                match inLoopTagArr.get? tr >>= domTagLen.get? with
                                | some tag0 => some (.v tag0, mode, true)
                                | none => none
                            | none => none
                          else none
                      | _ => none
              let rawCands := rawTrapCands ++ rawDiamondCands
              let hasTaggedStrict := isStrict && rawCands.any (fun p => p.2.1 == 1)
              let limitIsEvenImm := match limitArg with | .imm k => k &&& 1 == 0 | .v _ => false
              let (taggedParityOk, pCache1) : Bool × Option (Array (Option (Src.NatMap Parity))) :=
                if !hasTaggedStrict || limitIsEvenImm then (true, parityCache)
                else
                  let pms := match parityCache with
                    | some cached => cached
                    | none => inferBlockParityMaps F
                  let gBody := (F.blocks[guardBlk]?.map (·.body)).getD #[]
                  let ok := match pms[guardBlk]? with
                    | some (some pm0) =>
                        let pm := gBody.foldl stepStmtParity pm0
                        pm.getD ivReg .unknown == .odd ||
                        (match limitArg with
                         | .v lr => pm.getD lr .unknown == .even
                         | .imm _ => false)
                    | _ => false
                  (ok, some pms)
              -- Only keep tagged strict candidates when `iv` is proven odd or `limit` even
              -- (matching `Check.ultTrans` so the fast copy genuinely folds the bounds check).
              let cands := (rawCands.filter fun (_, mode, _) => mode != 1 || taggedParityOk).eraseDups.take 2
              if cands.isEmpty then ([], freshStart, pCache1)
              else
                let limitLt258 : Bool :=
                  match limitArg with
                  | .imm k => k.toNat < 2 ^ 58
                  | .v _ => false
                let need258 := (!limitLt258) && (cands.any (·.2.2) || hasScaledStore)
                let (guardsRev, fr1) := cands.foldl
                  (init := (([] : List (List Stmt × Cond × Arg × Arg)), freshStart))
                  fun (gs, fr) (guardLen, mode, _) =>
                    if mode == 0 then
                      if isStrict && limitArg == guardLen then (gs, fr)
                      else (([], if isStrict then .ule else .ult, limitArg, guardLen) :: gs, fr)
                    else if mode == 1 then
                      let limRaw := fr
                      let st := Stmt.assign limRaw (.bin .shr .w64 limitArg (.imm 1))
                      (([st], if isStrict then .ule else .ult, .v limRaw, guardLen) :: gs, fr + 1)
                    else
                      let limP1 := fr
                      let st := Stmt.assign limP1 (.bin .add .w64 limitArg (.imm 1))
                      (([st], .ult, .v limP1, guardLen) :: gs, fr + 1)
                let guards0 := guardsRev.reverse
                let gsFinal :=
                  if need258 && guards0.length < 3 then
                    guards0 ++ [([], .ult, limitArg, .imm (UInt64.ofNat (2 ^ 58)))]
                  else guards0.take 3
                (gsFinal, fr1, pCache1)
        let guards := bceGuards
        if guards.isEmpty then (none, parityCache')
        else
                  -- Step 3: Check SSA live-out dominance safety
                  let loopDefs := (loopList.flatMap fun b =>
                    match F.blocks[b]? with | some blk => blockAllDefs blk | none => []).eraseDups
                  let loopDefSet := Src.NatSet.ofList loopDefs
                  let outsideUses := ((List.range n).flatMap fun u =>
                    if loopNodes.contains u then []
                    else match F.blocks[u]? with
                      | some blk => (blockAllUses blk).filter loopDefSet.contains
                      | none => []).eraseDups
                  let nonTrapExits := (loopList.flatMap fun b =>
                    match F.blocks[b]? with
                    | some blk =>
                        blk.term.edges.filterMap fun e =>
                          if !loopNodes.contains e.target && !isTrapOrFailEdge F e then some e.target
                          else none
                    | none => []).eraseDups
                  let nonTrapSet := Src.NatSet.ofList nonTrapExits
                  let cloneAllExits : Bool :=
                    !nonTrapExits.isEmpty &&
                    nonTrapExits.all (fun ex =>
                      (preds[ex]!).all loopNodes.contains &&
                      match F.blocks[ex]? with
                      | some exBlk =>
                          exBlk.params.isEmpty && exBlk.body.isEmpty &&
                          match exBlk.term with | .ret _ | .tail _ _ => true | _ => false
                      | none => false) &&
                    !((List.range n).any fun u =>
                      !nonTrapSet.contains u && !loopNodes.contains u &&
                      match F.blocks[u]? with
                      | some blk => (blockAllUses blk).any loopDefSet.contains
                      | none => false)
                  let exitTarget? : Option Label :=
                    if outsideUses.isEmpty || cloneAllExits then some 0 -- unused placeholder
                    else match nonTrapExits with
                      | [ex] => if (preds[ex]!).all loopNodes.contains then some ex else none
                      | _ => none
                  let addExitParams : Bool := !outsideUses.isEmpty && !cloneAllExits
                  match exitTarget? with
                  | none => (none, parityCache')
                  | some exRaw =>
                      -- Step 4: Ensure a dedicated preheader `ph` with `.jump h`
                      let uniqueOutside := outsidePreds.eraseDups
                      let dedicatedPh? : Option Label :=
                        match uniqueOutside with
                        | [ph] =>
                            match F.blocks[ph]? with
                            | some phBlk =>
                                match phBlk.term with
                                | .jump e => if e.target == h && ph < h then some ph else none
                                | _ => none
                            | none => none
                        | _ => none
                      let (F2, ph, h2, _loopNodes2, loopList2, ex2, remap1) :=
                        match dedicatedPh? with
                        | some ph => (F, ph, h, loopNodes, loopList, exRaw, (id : Label → Label))
                        | none =>
                            let (Fins, phNew) := insertPreheader F h loopNodes
                            let rm (l : Label) : Label := if l ≥ h then l + 1 else l
                            let sl := loopList.map rm
                            (Fins, phNew, h + 1, Src.NatSet.ofList sl, sl, rm exRaw, rm)
                      let phBlk := F2.blocks[ph]!
                      let eToH? : Option Edge := match phBlk.term with | .jump e => some e | _ => none
                      match eToH? with
                      | none => (none, parityCache')
                      | some eToH =>
                          -- Step 5: Insert guard chain + orig hops at `cut = ph + 1` (delta = 2*k - 1)
                          let k := guards.length
                          let delta := 2 * k - 1
                          let cut := ph + 1
                          let shift (l : Label) : Label := if l ≥ cut then l + delta else l
                          let n2 := F2.blocks.size
                          let nShifted := n2 + delta
                          let hOrig := shift h2
                          let exShifted := shift ex2
                          let loopList3 := loopList2.map shift
                          let loopSet3 := Src.NatSet.ofList loopList3
                          let eToHOrig := shiftEdgeTargets cut delta eToH
                          let hopFastIdx := nShifted
                          let fastBase := nShifted + 1
                          let fastLabelMap : Src.NatMap Label :=
                            loopList3.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (fastBase + i)
                          let hFast := fastLabelMap.getD hOrig fastBase
                          let eToHFast : Edge := { eToHOrig with target := hFast }
                          -- Allocate fresh VRegs for fast loop clone + exit live-out params
                          let fr0 := max fresh1 (nextFreshVReg F2)
                          let (renameMap, fr1) := loopDefs.foldl (init := (.leaf, fr0)) fun (m, fr) v =>
                            (m.insert v fr, fr + 1)
                          let (exitParams, outSub, _) :=
                            if addExitParams then
                              outsideUses.foldl
                                (init := ([], (.leaf : Src.NatMap Arg), fr1)) fun (ps, sub, fr) v =>
                                  (ps ++ [fr], sub.insert v (.v fr), fr + 1)
                            else ([], .leaf, fr1)
                          -- First build shifted base array with `ph` + `2*k - 1` guard/hopOrig blocks inserted
                          let gLabel (i : Nat) : Label := if i == 0 then ph else cut + i - 1
                          let hopOrigLabel (i : Nat) : Label := cut + (k - 1) + i
                          let mkGuardBlock (i : Nat) (baseBody : Array Stmt) (baseParams : List VReg)
                              (baseCold : Bool) : Block :=
                            let (gStmts, gc, ga, gb) := guards[i]!
                            let trueTgt := if i + 1 < k then gLabel (i + 1) else hopFastIdx
                            let falseTgt := hopOrigLabel i
                            { params := baseParams
                              body := baseBody ++ gStmts.toArray
                              term := .br gc .w64 ga gb { target := trueTgt, args := [] } { target := falseTgt, args := [] }
                              cold := baseCold }
                          let phNewBlk := mkGuardBlock 0 phBlk.body phBlk.params phBlk.cold
                          let extraGuards : List Block :=
                            (List.range (k - 1)).map fun j => mkGuardBlock (j + 1) #[] [] phBlk.cold
                          let origHops : List Block :=
                            (List.range k).map fun _ =>
                              { params := [], body := #[], term := .jump eToHOrig, cold := true }
                          let shiftBlk (oldIdx : Label) (blk : Block) : Block :=
                            let newIdx := shift oldIdx
                            let blk1 := { blk with term := shiftTermTargets cut delta blk.term }
                            if addExitParams && !loopSet3.contains newIdx then
                              let blk2 := substBlock outSub blk1
                              if newIdx == exShifted then
                                { blk2 with params := blk2.params ++ exitParams }
                              else blk2
                            else blk1
                          let before := (List.range cut).filterMap fun i =>
                            if i == ph then some phNewBlk
                            else (F2.blocks[i]?).map (shiftBlk i)
                          let after := (List.range (n2 - cut)).filterMap fun d =>
                            let i := cut + d
                            (F2.blocks[i]?).map (shiftBlk i)
                          let baseBlocks : Array Block :=
                            (before ++ extraGuards ++ origHops ++ after).toArray
                          -- Append `hopFast`, then `fastBlocks`, then any needed exit trampolines / terminal clones
                          let hopFastBlk : Block :=
                            { params := [], body := #[], term := .jump eToHFast, cold := phBlk.cold }
                          let origExtraArgs : List Arg := outsideUses.map .v
                          let fastExtraArgs : List Arg := outsideUses.map fun v => .v (renameV renameMap v)
                          let nextAuxStart := fastBase + loopList3.length
                          -- Rewrite exit edges on both `orig` loop blocks (inside `baseBlocks`) and `fast` loop blocks
                          let rewriteEdges (isFast : Bool) (bsAcc : Array Block) (auxAcc : List Block)
                              (term : Term) : Term × List Block :=
                            let edges := term.edges
                            let isMultiSucc := edges.length > 1
                            let (edgesRev, aux') := edges.foldl (init := ([], auxAcc)) fun (es, aux) e =>
                              let tgt := e.target
                              if loopSet3.contains tgt then
                                let tgt' := if isFast then fastLabelMap.getD tgt tgt else tgt
                                ({ e with target := tgt' } :: es, aux)
                              else
                                -- Exit edge!
                                let eAdj :=
                                  if addExitParams && tgt == exShifted then
                                    { e with args := e.args ++ (if isFast then fastExtraArgs else origExtraArgs) }
                                  else e
                                let isCloneableTerm := match bsAcc[tgt]? with
                                  | some tb =>
                                      e.args.isEmpty && tb.params.isEmpty && tb.body.isEmpty &&
                                      (match tb.term with | .trap | .fail _ | .ret _ | .tail _ _ => true | _ => false)
                                  | none => false
                                if isCloneableTerm then
                                  if isFast then
                                    let newTgt := nextAuxStart + aux.length
                                    let tb := bsAcc[tgt]!
                                    let cloneBlk : Block :=
                                      { params := [], body := #[], term := renameTerm renameMap tb.term, cold := tb.cold }
                                    ({ target := newTgt, args := [] } :: es, aux ++ [cloneBlk])
                                  else (eAdj :: es, aux)
                                else if isMultiSucc then
                                  let hopTgt := nextAuxStart + aux.length
                                  let hopBlk : Block := { params := [], body := #[], term := .jump eAdj, cold := !isFast }
                                  ({ target := hopTgt, args := [] } :: es, aux ++ [hopBlk])
                                else (eAdj :: es, aux)
                            (term.setEdges edgesRev.reverse, aux')
                          -- First rewrite orig loop blocks' exit edges
                          let (baseBlocks2, aux1) := loopList3.foldl (init := (baseBlocks, ([] : List Block)))
                            fun (bs, aux) b =>
                              let blk := bs[b]!
                              let (t', aux') := rewriteEdges false bs aux blk.term
                              (bs.set! b { blk with term := t' }, aux')
                          -- Build fast loop blocks (renamed + edges rewritten)
                          let (fastBlksRev, aux2) := loopList3.foldl (init := (([] : List Block), aux1))
                            fun (fAcc, aux) b =>
                              let blk := baseBlocks[b]!
                              let rBlk : Block :=
                                { params := blk.params.map (renameV renameMap)
                                  body := blk.body.map (renameStmt renameMap)
                                  term := renameTerm renameMap blk.term
                                  cold := blk.cold }
                              let (t', aux') := rewriteEdges true baseBlocks2 aux rBlk.term
                              ({ rBlk with term := t' } :: fAcc, aux')
                          let allBlocks := baseBlocks2 ++ #[hopFastBlk] ++ fastBlksRev.reverse.toArray ++ aux2.toArray
                          let remap2 (l : Label) : Label := shift (remap1 l)
                          (some ({ F2 with blocks := allBlocks }, remap2), parityCache')

/-- 2-way preheader BCE loop versioning for one natural loop `h`:
when `h` has an unsigned loop upper bound `iv < limit` (or `iv ≤ limit`) with loop-invariant
`limit` and the call-free loop body (`≤ 20` blocks) performs `.trap` bounds checks on `iv`
(or tagged `iv >>> 1` when `iv` is odd or `limit` even) against a loop-invariant array length
`len` (or `[arr + 8]` previously loaded into dominating `len0`), versions the loop into a fast
copy (guarded by `limit ≤ len` and, when scaled stores exist, `limit < 2^58`) and the original
slow copy. Validated fail-closed by `Lir.Opt.check` (no speculative loads or traps). -/
def bceVersionLoop (F : Func) (h : Label) : Func × (Label → Label) :=
  match (bceVersionLoopWith F F.dominators F.preds (defBlockMap F) none h).1 with
  | some res => res
  | none => (F, id)

/-- Run preheader BCE loop versioning across all natural loops of `F` (innermost first),
reusing `(doms, preds, defMap, parityMaps)` across loop headers that are not transformed. -/
def bceVersionLoops (F : Func) : Func :=
  let n := F.blocks.size
  if n ≤ 1 then F
  else
      let doms0 := F.dominators
      let preds0 := F.preds
      let headers := ((List.range n).filter fun h =>
        h > 0 && (preds0[h]!).any fun b => Lir.Func.dominates doms0 h b).reverse
      if headers.isEmpty then F
      else
        let defMap0 := defBlockMap F
        let rec go : Nat → List Label → Func →
            Array Nat → Array (List Label) → Src.NatMap Label →
            Option (Array (Option (Src.NatMap Parity))) → Func
          | 0, _, cur, _, _, _, _ => cur
          | _, [], cur, _, _, _, _ => cur
          | fuel + 1, h :: rest, cur, doms, preds, defMap, pCache =>
              match bceVersionLoopWith cur doms preds defMap pCache h with
              | (some (cur', remap), _) =>
                  let rest' := rest.map remap
                  if rest'.isEmpty then cur'
                  else go fuel rest' cur' cur'.dominators cur'.preds (defBlockMap cur') none
              | (none, pCache') =>
                  go fuel rest cur doms preds defMap pCache'
        go (headers.length + 1) headers F doms0 preds0 defMap0 none

/-- Extract `(k, lenReg, okEdge)` from a constant-index trap bounds check (`k < len` on `okEdge`,
`k < 2^62`, `okEdge.args.isEmpty`). -/
private def extractConstTrapBound (F : Func) (t : Term) : Option (Lir.Word × VReg × Edge) :=
  match extractTrapBound F t with
  | some (.imm k, .v lenReg, okEdge) =>
      if k.toNat < 2 ^ 62 && okEdge.args.isEmpty then some (k, lenReg, okEdge) else none
  | _ => none

/-- Blocks reachable from entry block `0` without traversing `cold` blocks. -/
private def hotReachable (F : Func) : Src.NatSet :=
  let n := F.blocks.size
  let rec go : Nat → List Label → Src.NatSet → Src.NatSet
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, b :: work, seen =>
        if b ≥ n || seen.contains b then go fuel work seen
        else match F.blocks[b]? with
        | none => go fuel work seen
        | some blk =>
            if blk.cold then go fuel work seen
            else go fuel ((blk.term.edges.map (·.target)) ++ work) (seen.insert b)
  go (n * 4 + 1) [0] .leaf

/-- Perform one straight-line constant-index `len ≥ K` 2-way BCE versioning on `F`, returning
`some F'` when a call-free chain with `≥ 3` constant-index bounds checks on the same `len`
(and `maxK > k0`) is hoisted. Validated fail-closed by `Lir.Opt.check` via `checkBrSplitArm`. -/
private def hoistConstBceOnce (F : Func) : Option Func :=
  let n := F.blocks.size
  if n ≤ 2 then none
  else
    let preds := F.preds
    let hotReach := hotReachable F
    -- Walk a straight-line chain starting at `start` collecting `(blkLabel, boundK?, okNext?)`
    let rec walkChain : Nat → Label → Label → VReg → List (Label × Option (Lir.Word × Edge)) →
        List (Label × Option (Lir.Word × Edge))
      | 0, _, _, _, acc => acc.reverse
      | fuel + 1, prev, b, lenReg, acc =>
          if b ≤ prev || b ≥ n || (preds[b]!).length != 1 then acc.reverse
          else match F.blocks[b]? with
          | none => acc.reverse
          | some blk =>
              let hasCall := blk.body.any fun | .call .. => true | _ => false
              if !blk.params.isEmpty || hasCall then acc.reverse
              else match extractConstTrapBound F blk.term with
              | some (k, lr, okE) =>
                  if lr == lenReg then
                    walkChain fuel b okE.target lenReg ((b, some (k, okE)) :: acc)
                  else acc.reverse
              | none =>
                  match blk.term with
                  | .jump e =>
                      if e.args.isEmpty && e.target > b then
                        walkChain fuel b e.target lenReg ((b, none) :: acc)
                      else acc.reverse
                  | _ => acc.reverse
    -- Drop trailing non-check jump blocks so the chain ends right on the last bounds check
    let rec trimTail : List (Label × Option (Lir.Word × Edge)) → List (Label × Option (Lir.Word × Edge))
      | [] => []
      | (b, some info) :: rest =>
          match trimTail rest with
          | [] => [(b, some info)]
          | rest' => (b, some info) :: rest'
      | (b, none) :: rest =>
          match trimTail rest with
          | [] => []
          | rest' => (b, none) :: rest'
    (List.range n).findSome? fun L0 =>
      if !hotReach.contains L0 then none
      else match F.blocks[L0]? with
      | none => none
      | some blk0 =>
          match extractConstTrapBound F blk0.term with
          | none => none
          | some (k0, lenReg, ok1) =>
              let rawChain := walkChain 64 L0 ok1.target lenReg []
              let chain := trimTail rawChain
              let ks : List Lir.Word := k0 :: chain.filterMap fun p => p.2.map Prod.fst
              let maxK : Lir.Word := ks.foldl (fun a b => if b.toNat > a.toNat then b else a) k0
              if ks.length < 3 || maxK.toNat ≤ k0.toNat || maxK.toNat + 1 ≥ 2 ^ 63 then none
              else match chain.getLast? with
              | some (bLast, some (_, lastOk)) =>
                  let postChain := lastOk.target
                  let chainLabels := chain.map Prod.fst
                  let chainSet := Src.NatSet.ofList chainLabels
                  if chainSet.contains postChain || postChain == L0 then none
                  else
                    let chainDefs := (chainLabels.flatMap fun b =>
                      match F.blocks[b]? with | some blk => blockAllDefs blk | none => []).eraseDups
                    let chainDefSet := Src.NatSet.ofList chainDefs
                    let outsideUses := ((List.range n).flatMap fun u =>
                      if chainSet.contains u then []
                      else match F.blocks[u]? with
                        | some blk => (blockAllUses blk).filter chainDefSet.contains
                        | none => []).eraseDups
                    if !outsideUses.isEmpty && (preds[postChain]!).length != 1 then none
                    else
                      -- Build versioned blocks:
                      -- L0 -> br .uge len (maxK + 1) fastStart origRelay
                      -- origRelay (at n): original L0.term
                      -- origExitHop (at n + 1): jump postChain (with orig outsideUses)
                      -- fastBlocks (at n + 2 ..): cloned chain with all `k_i < len` checks folded to `.jump`!
                      let guardK := UInt64.ofNat (maxK.toNat + 1)
                      let origRelayIdx := n
                      let origExitHopIdx := n + 1
                      let fastStart := n + 2
                      let fastMap : Src.NatMap Label :=
                        chainLabels.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (fastStart + i)
                      let fr0 := nextFreshVReg F
                      let (renameMap, fr1) := chainDefs.foldl (init := (.leaf, fr0)) fun (m, fr) v =>
                        (m.insert v fr, fr + 1)
                      let (exitParams, outSub, _) := outsideUses.foldl
                        (init := ([], (.leaf : Src.NatMap Arg), fr1)) fun (ps, sub, fr) v =>
                          (ps ++ [fr], sub.insert v (.v fr), fr + 1)
                      let origPostArgs := lastOk.args ++ outsideUses.map .v
                      let fastPostArgs := lastOk.args.map (renameArg renameMap) ++
                        outsideUses.map fun v => .v (renameV renameMap v)
                      let origRelayBlk : Block :=
                        { params := [], body := #[], term := blk0.term, cold := true }
                      let origExitHopBlk : Block :=
                        { params := [], body := #[], term := .jump { target := postChain, args := origPostArgs }, cold := true }
                      let replaceEdgeTgt (t : Term) (oldTgt newTgt : Label) : Term :=
                        t.setEdges (t.edges.map fun e => if e.target == oldTgt then { target := newTgt, args := [] } else e)
                      let bs1 : Array Block := (List.range n).toArray.map fun i =>
                        let blk := F.blocks[i]!
                        let blk1 :=
                          if !outsideUses.isEmpty && !chainSet.contains i then
                            let bSub := substBlock outSub blk
                            if i == postChain then { bSub with params := bSub.params ++ exitParams } else bSub
                          else blk
                        if i == L0 then
                          { blk1 with
                            term := .br .uge .w64 (.v lenReg) (.imm guardK)
                              { target := fastStart, args := [] } { target := origRelayIdx, args := [] } }
                        else if i == bLast then
                          { blk1 with term := replaceEdgeTgt blk1.term postChain origExitHopIdx }
                        else blk1
                      let fastBlks : List Block := chain.map fun (b, checkInfo?) =>
                        let blk := F.blocks[b]!
                        let body' := blk.body.map (renameStmt renameMap)
                        let term' : Term :=
                          match checkInfo? with
                          | some (_, okE) =>
                              if b == bLast then
                                .jump { target := postChain, args := fastPostArgs }
                              else
                                .jump { target := fastMap.getD okE.target okE.target, args := [] }
                          | none =>
                              match blk.term with
                              | .jump e => .jump { target := fastMap.getD e.target e.target, args := [] }
                              | t => renameTerm renameMap t
                        { params := [], body := body', term := term', cold := blk.cold }
                      some { F with blocks := bs1 ++ #[origRelayBlk, origExitHopBlk] ++ fastBlks.toArray }
              | _ => none

/-- Iteratively hoist straight-line constant-index `len ≥ K` bounds-check chains (up to 8 chains). -/
def hoistConstBceFunc (F : Func) : Func :=
  let rec go : Nat → Func → Func
    | 0, cur => cur
    | fuel + 1, cur =>
        match hoistConstBceOnce cur with
        | some cur' => go fuel cur'
        | none => cur
  go 8 F

/-- Extract `(arr, evenEdge)` from a 64-bit pointer-tag test `br .tnz/.tz arr, 1`. -/
private def extractArrTagCheck : Term → Option (VReg × Edge)
  | .br .tnz .w64 (.v arr) (.imm 1) _ f => some (arr, f)
  | .br .tnz .w64 (.imm 1) (.v arr) _ f => some (arr, f)
  | .br .tz .w64 (.v arr) (.imm 1) t _ => some (arr, t)
  | .br .tz .w64 (.imm 1) (.v arr) t _ => some (arr, t)
  | _ => none

/-- Peel 1 iteration of one call-free natural loop `h` that performs a loop-invariant pointer-tag
check `br tnz/tz arr, 1` and `load.64 [arr + 8]` inside the loop (with no dominating length load
outside `h` yet). Guards `tz arr, 1` (and `limit < 2^58` when scaled stores exist) in the
preheader, runs 1 peeled iteration (`h_peel`, placed after `h_even` so backedges charge the clock)
to non-speculatively load `[arr + 8]`, and routes `bLoad`-dominated backedges into `h_even` where
`load.64 [arr + 8]` and `2*len + 1` strictly dominate the loop for LICM/CSE/BCE. -/
private def peelArrayLoopOnce (F : Func) : Option Func :=
  let n := F.blocks.size
  if n ≤ 1 then none
  else
    let doms := F.dominators
    let preds := F.preds
    let defMap := defBlockMap F
    let headers := ((List.range n).filter fun h =>
      h > 0 && (preds[h]!).any fun b => Lir.Func.dominates doms h b).reverse
    headers.findSome? fun h =>
      let backSrcs := (preds[h]!).filter fun b => Lir.Func.dominates doms h b
      if backSrcs.isEmpty then none
      else
        let loopNodes := naturalLoopNodes n preds h backSrcs
        let loopList := (loopNodes.toList.map Prod.fst).mergeSort (· ≤ ·)
        let outsidePreds := (preds[h]!).filter fun p => !loopNodes.contains p
        let hasCall := loopList.any fun b =>
          match F.blocks[b]? with
          | some blk => blk.body.any fun | .call .. => true | _ => false
          | none => false
        let backsSingleSucc := backSrcs.all fun b =>
          (F.blocks[b]?.map (·.term.edges.length)).getD 0 == 1
        if outsidePreds.isEmpty || loopList.length > 32 || hasCall ||
           !loopList.all (h ≤ ·) || !backsSingleSucc ||
           n + 2 * loopList.length + 16 > 1200 then none
        else
          let hdr := F.blocks[h]!
          -- Defer peeling when the loop still tests odd-fixnum tags on a non-array parameter
          -- so odd-fixnum loop versioning can prove IV parity before peeling/BCE.
          let isMemBaseInLoop (x : VReg) : Bool :=
            loopList.any fun b =>
              match F.blocks[b]? with
              | some blk => blk.body.any fun
                  | .assign _ (.load _ _ m) | .store _ m _ => m.base == some (.v x)
                  | _ => false
              | none => false
          let hasUnversionedFixnumTag : Bool :=
            loopList.any fun b =>
              match F.blocks[b]? with
              | some blk =>
                  match extractArrTagCheck blk.term with
                  | some (x, _) => (hdr.params.contains x || F.params.contains x) && !isMemBaseInLoop x
                  | none => false
              | none => false
          if hdr.cold || hasUnversionedFixnumTag then none
          else
            let domStrictH (x : VReg) : Bool :=
              match defMap.get? x with
              | some db => db != h && Lir.Func.dominates doms db h
              | none => false
            let domStrictHArg : Arg → Bool
              | .imm _ => true
              | .v x => domStrictH x
            -- Arrays that already have a dominating `load.64 [arr + 8]` outside `h`
            let domLenArrays : Src.NatSet :=
              (List.range n).foldl (init := .leaf) fun acc b =>
                if b != h && Lir.Func.dominates doms b h then
                  match F.blocks[b]? with
                  | some blk =>
                      blk.body.foldl (init := acc) fun s st =>
                        match st with
                        | .assign _ (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
                            s.insert arr
                        | _ => s
                  | none => acc
                else acc
            -- Map loop-invariant header params `p ↦ outer` when every backedge passes `.v p`
            -- and every outside predecessor passes the same strictly-dominating `.v outer`.
            let invParamOuter : Src.NatMap VReg :=
              hdr.params.zipIdx.foldl (init := .leaf) fun acc (p, idx) =>
                let backSame := backSrcs.all fun b =>
                  match F.blocks[b]? with
                  | some blk => blk.term.edges.all fun e => e.target != h || e.args[idx]? == some (.v p)
                  | none => false
                if !backSame then acc
                else
                  let outArgs : List Arg := outsidePreds.flatMap fun pr =>
                    match F.blocks[pr]? with
                    | some blk => blk.term.edges.filterMap fun e => if e.target == h then e.args[idx]? else none
                    | none => []
                  match outArgs with
                  | .v outer :: rest =>
                      if domStrictH outer && rest.all (· == .v outer) then acc.insert p outer else acc
                  | _ => acc
            -- Arrays already known even (`arr & 1 == 0`) from a dominating tag check outside `h`
            let domArrEven : Src.NatSet :=
              (List.range n).foldl (init := .leaf) fun acc b =>
                if b != h && Lir.Func.dominates doms b h then
                  match F.blocks[b]? >>= (fun blk => extractArrTagCheck blk.term) with
                  | some (arr, evenE) =>
                      if Lir.Func.dominates doms evenE.target h then acc.insert arr else acc
                  | none => acc
                else acc
            -- Find a loop-invariant array `arr` (either strictly dominating `h` or an invariant
            -- header parameter) tested by `br tnz/tz arr, 1` (inside `loopList` or already
            -- dominating `h`) and loaded at `[arr + 8]`.
            let candArr? : Option (VReg × VReg × Label) :=
              (loopList.findSome? fun bTag =>
                match F.blocks[bTag]? >>= (fun blk => extractArrTagCheck blk.term) with
                | none => none
                | some (arr, evenE) =>
                    let guardReg? : Option VReg :=
                      if domStrictH arr then some arr else invParamOuter.get? arr
                    match guardReg? with
                    | none => none
                    | some arrGuard =>
                        if domLenArrays.contains arr || domLenArrays.contains arrGuard ||
                           !loopNodes.contains evenE.target then none
                        else
                          -- Find a block `bLoad` in `loopList` loading `[arr + 8]`
                          loopList.findSome? fun bLoad =>
                            match F.blocks[bLoad]? with
                            | none => none
                            | some lBlk =>
                                let loadsArr := lBlk.body.any fun
                                  | .assign _ (.load .w64 .zero { base := some (.v a), index := none, disp := 8 }) =>
                                      a == arr
                                  | _ => false
                                if loadsArr then some (arr, arrGuard, bLoad) else none).orElse fun _ =>
                loopList.findSome? fun bLoad =>
                  match F.blocks[bLoad]? with
                  | none => none
                  | some lBlk =>
                      lBlk.body.findSome? fun
                        | .assign _ (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
                            let guardReg? : Option VReg :=
                              if domStrictH arr then some arr else invParamOuter.get? arr
                            match guardReg? with
                            | none => none
                            | some arrGuard =>
                                if (domArrEven.contains arr || domArrEven.contains arrGuard) &&
                                   !domLenArrays.contains arr && !domLenArrays.contains arrGuard then
                                  some (arr, arrGuard, bLoad)
                                else none
                        | _ => none
            match candArr? with
            | none => none
            | some (arr, arrGuard, bLoad) =>
                -- Defer multi-array writing loops to `TagUnswitch` + `GuardPeel`/`peelAndBceFastLoops`,
                -- which version all arrays together with base-disjointness guards (`ringGapDisjoint`/
                -- `diffBaseDisjoint`). Half-peeling one array here without disjointness guards leaves
                -- other arrays' `[arr + 8]` reloads and bounds checks inside the loop and starves
                -- `TagUnswitch`/`GuardPeel`.
                let loopStoresArr : Bool := loopList.any fun b =>
                  match F.blocks[b]? with
                  | some blk => blk.body.any fun
                      | .store _ m _ => match m.base with | some (.v _) => true | _ => false
                      | _ => false
                  | none => false
                let loopLoadsOtherHdr : Bool := loopList.any fun b =>
                  match F.blocks[b]? with
                  | some blk => blk.body.any fun
                      | .assign _ (.load .w64 .zero { base := some (.v a), index := none, disp := 8 }) => a != arr
                      | _ => false
                  | none => false
                if loopStoresArr && loopLoadsOtherHdr then none
                else
                -- Fold `br tnz/tz arr, 1` inside `loopList` and find reachable loop blocks `peelList`
                let foldedEdges (b : Label) : List Edge :=
                  match F.blocks[b]? with
                  | none => []
                  | some blk =>
                      match extractArrTagCheck blk.term with
                      | some (a, evenE) => if a == arr then [evenE] else blk.term.edges
                      | none => blk.term.edges
                let rec bfsLoop (skipBlk? : Option Label) : Nat → List Label → Src.NatSet → Src.NatSet
                  | 0, _, seen => seen
                  | _, [], seen => seen
                  | fuel + 1, b :: work, seen =>
                      if skipBlk? == some b || seen.contains b || !loopNodes.contains b then
                        bfsLoop skipBlk? fuel work seen
                      else
                        let nexts := (foldedEdges b).filterMap fun e =>
                          if e.target != h && loopNodes.contains e.target then some e.target else none
                        bfsLoop skipBlk? fuel (nexts ++ work) (seen.insert b)
                let peelSet := bfsLoop none (loopList.length * 4 + 4) [h] .leaf
                let peelList := (peelSet.toList.map Prod.fst).mergeSort (· ≤ ·)
                if !peelSet.contains bLoad || peelList.isEmpty then none
                else
                  let reachWithoutLoad := bfsLoop (some bLoad) (loopList.length * 4 + 4) [h] .leaf
                  let hotBackSet : Src.NatSet :=
                    backSrcs.foldl (init := .leaf) fun s b =>
                      if peelSet.contains b && !reachWithoutLoad.contains b then s.insert b else s
                  if hotBackSet.toList.isEmpty then none
                  else
                    -- Check if scaled stores with non-narrow indices require `limit < 2^58` before peeling
                    let narrowConsts : Src.NatSet :=
                      (List.range n).foldl (init := .leaf) fun acc b =>
                        match F.blocks[b]? with
                        | none => acc
                        | some blk =>
                            blk.body.foldl (init := acc) fun s st =>
                              match st with
                              | .assign r (.arg (.imm k)) => if k.toNat < 2 ^ 58 then s.insert r else s
                              | _ => s
                    let narrowDefs : Src.NatSet :=
                      peelList.foldl (init := .leaf) fun acc b =>
                        match F.blocks[b]? with
                        | none => acc
                        | some blk =>
                            blk.body.foldl (init := acc) fun s st =>
                              match st with
                              | .assign r (.load w .zero _) => if w != .w64 then s.insert r else s
                              | .assign r (.bin .and .w64 _ (.imm k))
                              | .assign r (.bin .and .w64 (.imm k) _) =>
                                  if k.toNat < 2 ^ 58 then s.insert r else s
                              | .assign r (.bin .and .w64 (.v a) (.v b)) =>
                                  if narrowConsts.contains a || narrowConsts.contains b then s.insert r else s
                              | .assign r (.bin _ w _ _) => if w != .w64 then s.insert r else s
                              | _ => s
                    let hasUnboundedScaledStore : Bool :=
                      peelList.any fun b =>
                        match F.blocks[b]? with
                        | some blk =>
                            blk.body.any fun
                              | .store _ m _ =>
                                  m.disp ≥ 24 &&
                                  match m.index with
                                  | some (idx, _) => !narrowDefs.contains idx
                                  | none => false
                              | _ => false
                        | none => false
                    let guards? : Option (List (Cond × Arg × Arg)) :=
                      if !hasUnboundedScaledStore then
                        some [(.tz, .v arrGuard, .imm 1)]
                      else
                        match findLoopUpper F preds loopNodes domStrictHArg h 6 with
                        | none => none
                        | some (_, ivReg, limitArg, _) =>
                            let limOk : Bool := match limitArg with | .imm k => decide (k.toNat < 2 ^ 58) | .v _ => false
                            let baseGuards :=
                              if limOk then [(.tz, .v arrGuard, .imm 1)]
                              else [(.tz, .v arrGuard, .imm 1), (.ult, limitArg, .imm (UInt64.ofNat (2 ^ 58)))]
                            let ovfStep? : Option VReg :=
                              peelList.findSome? fun b =>
                                match F.blocks[b]? with
                                | some blk =>
                                    match blk.term with
                                    | .brOvf .addC _ (.v a) (.v s) _ _ =>
                                        if a == ivReg && domStrictHArg (.v s) then some s
                                        else if s == ivReg && domStrictHArg (.v a) then some a
                                        else none
                                    | _ => none
                                | none => none
                            let guards := match ovfStep? with
                              | some s =>
                                  if baseGuards.length < 3 then
                                    baseGuards ++ [(.ult, .v s, .imm (UInt64.ofNat (2 ^ 58)))]
                                  else baseGuards
                              | none => baseGuards
                            some guards
                    match guards? with
                    | none => none
                    | some guards =>
                        -- Check SSA live-out dominance safety (same discipline as `bceVersionLoopWith`)
                        let loopDefs := (loopList.flatMap fun b =>
                          match F.blocks[b]? with | some blk => blockAllDefs blk | none => []).eraseDups
                        let loopDefSet := Src.NatSet.ofList loopDefs
                        let outsideUses := ((List.range n).flatMap fun u =>
                          if loopNodes.contains u then []
                          else match F.blocks[u]? with
                            | some blk => (blockAllUses blk).filter loopDefSet.contains
                            | none => []).eraseDups
                        let nonTrapExits := (loopList.flatMap fun b =>
                          match F.blocks[b]? with
                          | some blk =>
                              blk.term.edges.filterMap fun e =>
                                if !loopNodes.contains e.target && !isTrapOrFailEdge F e then some e.target
                                else none
                          | none => []).eraseDups
                        let nonTrapSet := Src.NatSet.ofList nonTrapExits
                        let cloneAllExits : Bool :=
                          !nonTrapExits.isEmpty &&
                          nonTrapExits.all (fun ex =>
                            (preds[ex]!).all loopNodes.contains &&
                            match F.blocks[ex]? with
                            | some exBlk =>
                                exBlk.params.isEmpty && exBlk.body.isEmpty &&
                                match exBlk.term with | .ret _ | .tail _ _ => true | _ => false
                            | none => false) &&
                          !((List.range n).any fun u =>
                            !nonTrapSet.contains u && !loopNodes.contains u &&
                            match F.blocks[u]? with
                            | some blk => (blockAllUses blk).any loopDefSet.contains
                            | none => false)
                        let exitSpecs? : Option (List (Label × List VReg)) :=
                          if outsideUses.isEmpty || cloneAllExits then some []
                          else if !nonTrapExits.isEmpty && nonTrapExits.all (fun ex => (preds[ex]!).all loopNodes.contains) then
                            let uniqueDomOk := (List.range n).all fun u =>
                              loopNodes.contains u ||
                              !((F.blocks[u]?.map blockAllUses).getD []).any loopDefSet.contains ||
                              (nonTrapExits.filter fun ex => Lir.Func.dominates doms ex u).length == 1
                            if uniqueDomOk then
                              let specs := nonTrapExits.filterMap fun ex =>
                                let us := outsideUses.filter fun v =>
                                  (List.range n).any fun u =>
                                    !loopNodes.contains u && Lir.Func.dominates doms ex u &&
                                    ((F.blocks[u]?.map blockAllUses).getD []).contains v
                                if us.isEmpty then none else some (ex, us)
                              some specs
                            else none
                          else none
                        match exitSpecs? with
                        | none => none
                        | some exitSpecs =>
                            -- Ensure a dedicated preheader `ph < h`
                            let uniqueOutside := outsidePreds.eraseDups
                            let dedicatedPh? : Option Label :=
                              match uniqueOutside with
                              | [ph] =>
                                  match F.blocks[ph]? with
                                  | some phBlk =>
                                      match phBlk.term with
                                      | .jump e => if e.target == h && ph < h then some ph else none
                                      | _ => none
                                  | none => none
                              | _ => none
                            let (F2, ph, h2, loopList2, peelList2, hotBackList2, rmFn) :=
                              match dedicatedPh? with
                              | some ph =>
                                  (F, ph, h, loopList, peelList, hotBackSet.toList.map Prod.fst, (fun l : Label => l))
                              | none =>
                                  let (Fins, phNew) := insertPreheader F h loopNodes
                                  let rm (l : Label) : Label := if l ≥ h then l + 1 else l
                                  (Fins, phNew, h + 1, loopList.map rm, peelList.map rm,
                                   (hotBackSet.toList.map Prod.fst).map rm, rm)
                            let phBlk := F2.blocks[ph]!
                            match phBlk.term with
                            | .jump eToH =>
                                let k := guards.length
                                let delta := 2 * k - 1
                                let cut := ph + 1
                                let shift (l : Label) : Label := if l ≥ cut then l + delta else l
                                let n2 := F2.blocks.size
                                let nShifted := n2 + delta
                                let hOrig := shift h2
                                let loopList3 := loopList2.map shift
                                let loopSet3 := Src.NatSet.ofList loopList3
                                let peelList3 := peelList2.map shift
                                let hotBackSet3 := Src.NatSet.ofList (hotBackList2.map shift)
                                let eToHOrig := shiftEdgeTargets cut delta eToH
                                -- Layout:
                                -- [0 .. nShifted - 1]: shifted orig blocks with preheader guard chain
                                -- [evenBase .. evenBase + peelK - 1]: `h_even` loop copy
                                -- [hopPeelIdx]: `.jump { eToHOrig with target := peelBase }`
                                -- [peelBase .. peelBase + peelK - 1]: `h_peel` 1-iter peel (backedges < peelBase!)
                                -- [nextAuxStart ..]: cloned leaf exits + exit trampolines
                                let peelK := peelList3.length
                                let evenBase := nShifted
                                let hopPeelIdx := evenBase + peelK
                                let peelBase := hopPeelIdx + 1
                                let nextAuxStart := peelBase + peelK
                                let evenMap : Src.NatMap Label :=
                                  peelList3.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (evenBase + i)
                                let peelMap : Src.NatMap Label :=
                                  peelList3.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (peelBase + i)
                                let hEven := evenMap.getD hOrig evenBase
                                let hPeel := peelMap.getD hOrig peelBase
                                let eToHPeel : Edge := { eToHOrig with target := hPeel }
                                -- Fresh VRegs for `h_even`, `h_peel`, and optional per-exit `exitParams`
                                let fr0 := nextFreshVReg F2
                                let (renameEven, fr1) := loopDefs.foldl (init := (.leaf, fr0)) fun (m, fr) v =>
                                  (m.insert v fr, fr + 1)
                                let (renamePeel, fr2) := loopDefs.foldl (init := (.leaf, fr1)) fun (m, fr) v =>
                                  (m.insert v fr, fr + 1)
                                let (exParamsMap, exUsesMap, domSubMap, _) :=
                                  exitSpecs.foldl
                                    (init := ((.leaf : Src.NatMap (List VReg)), (.leaf : Src.NatMap (List VReg)),
                                              (.leaf : Src.NatMap (Src.NatMap Arg)), fr2))
                                    fun (pm, um, dm, fr) (exOrig, us) =>
                                      let (ps, sub, fr') := us.foldl
                                        (init := ([], (.leaf : Src.NatMap Arg), fr)) fun (pAcc, sAcc, frC) v =>
                                          (pAcc ++ [frC], sAcc.insert v (.v frC), frC + 1)
                                      let exSh := shift (rmFn exOrig)
                                      let dm' := (List.range n).foldl (init := dm) fun acc u =>
                                        if !loopNodes.contains u && Lir.Func.dominates doms exOrig u then
                                          acc.insert (shift (rmFn u)) sub
                                        else acc
                                      (pm.insert exSh ps, um.insert exSh us, dm', fr')
                                let gLabel (i : Nat) : Label := if i == 0 then ph else cut + i - 1
                                let hopOrigLabel (i : Nat) : Label := cut + (k - 1) + i
                                let mkGuardBlock (i : Nat) (baseBody : Array Stmt) (baseParams : List VReg)
                                    (baseCold : Bool) : Block :=
                                  let (gc, ga, gb) := guards[i]!
                                  let trueTgt := if i + 1 < k then gLabel (i + 1) else hopPeelIdx
                                  let falseTgt := hopOrigLabel i
                                  { params := baseParams
                                    body := baseBody
                                    term := .br gc .w64 ga gb { target := trueTgt, args := [] } { target := falseTgt, args := [] }
                                    cold := baseCold }
                                let phNewBlk := mkGuardBlock 0 phBlk.body phBlk.params phBlk.cold
                                let extraGuards : List Block :=
                                  (List.range (k - 1)).map fun j => mkGuardBlock (j + 1) #[] [] phBlk.cold
                                let origHops : List Block :=
                                  (List.range k).map fun _ =>
                                    { params := [], body := #[], term := .jump eToHOrig, cold := true }
                                let shiftBlk (oldIdx : Label) (blk : Block) : Block :=
                                  let newIdx := shift oldIdx
                                  let blk1 := { blk with term := shiftTermTargets cut delta blk.term }
                                  if !loopSet3.contains newIdx then
                                    let blk2 := match domSubMap.get? newIdx with
                                      | some sub => substBlock sub blk1
                                      | none => blk1
                                    match exParamsMap.get? newIdx with
                                    | some ps => { blk2 with params := blk2.params ++ ps }
                                    | none => blk2
                                  else blk1
                                let before := (List.range cut).filterMap fun i =>
                                  if i == ph then some phNewBlk
                                  else (F2.blocks[i]?).map (shiftBlk i)
                                let after := (List.range (n2 - cut)).filterMap fun d =>
                                  let i := cut + d
                                  (F2.blocks[i]?).map (shiftBlk i)
                                let baseBlocks : Array Block :=
                                  (before ++ extraGuards ++ origHops ++ after).toArray
                                let hopPeelBlk : Block :=
                                  { params := [], body := #[], term := .jump eToHPeel, cold := phBlk.cold }
                                -- Rewrite edges for `mode = 0 (orig) | 1 (even) | 2 (peel)`
                                let rewriteEdges (mode : Nat) (bOrig : Label) (rmap : Src.NatMap VReg)
                                    (bsAcc : Array Block) (auxAcc : List Block)
                                    (term : Term) : Term × List Block :=
                                  let edges := term.edges
                                  let isMultiSucc := edges.length > 1
                                  let (edgesRev, aux') := edges.foldl (init := ([], auxAcc)) fun (es, aux) e =>
                                    let tgt := e.target
                                    if loopSet3.contains tgt then
                                      let tgt' :=
                                        if mode == 0 then tgt
                                        else if mode == 1 then
                                          if tgt == hOrig then hEven else evenMap.getD tgt tgt
                                        else
                                          if tgt == hOrig then
                                            if hotBackSet3.contains bOrig then hEven else hOrig
                                          else peelMap.getD tgt tgt
                                      ({ e with target := tgt' } :: es, aux)
                                    else
                                      let eAdj :=
                                        match exUsesMap.get? tgt with
                                        | some us =>
                                            let extraArgs :=
                                              if mode == 0 then us.map .v
                                              else us.map fun v => .v (renameV rmap v)
                                            { e with args := e.args ++ extraArgs }
                                        | none => e
                                      let isCloneableTerm := match bsAcc[tgt]? with
                                        | some tb =>
                                            e.args.isEmpty && tb.params.isEmpty && tb.body.isEmpty &&
                                            (match tb.term with | .trap | .fail _ | .ret _ | .tail _ _ => true | _ => false)
                                        | none => false
                                      if isCloneableTerm then
                                        if mode != 0 then
                                          let newTgt := nextAuxStart + aux.length
                                          let tb := bsAcc[tgt]!
                                          let cloneBlk : Block :=
                                            { params := [], body := #[], term := renameTerm rmap tb.term, cold := tb.cold }
                                          ({ target := newTgt, args := [] } :: es, aux ++ [cloneBlk])
                                        else (eAdj :: es, aux)
                                      else if isMultiSucc then
                                        let hopTgt := nextAuxStart + aux.length
                                        let hopBlk : Block := { params := [], body := #[], term := .jump eAdj, cold := mode == 0 }
                                        ({ target := hopTgt, args := [] } :: es, aux ++ [hopBlk])
                                      else (eAdj :: es, aux)
                                  (term.setEdges edgesRev.reverse, aux')
                                -- 1. Rewrite `orig` loop exit edges (and mark cold fallback `hOrig` so it is not re-peeled/re-versioned)
                                let (baseBlocks2, aux1) := loopList3.foldl (init := (baseBlocks, ([] : List Block)))
                                  fun (bs, aux) b =>
                                    let blk := bs[b]!
                                    let (t', aux') := rewriteEdges 0 b .leaf bs aux blk.term
                                    let c' := if b == hOrig then true else blk.cold
                                    (bs.set! b { blk with term := t', cold := c' }, aux')
                                -- Helper to fold `br tnz/tz arr, 1` to `.jump evenEdge` in cloned copies
                                let foldTagTerm (rmap : Src.NatMap VReg) (t : Term) : Term :=
                                  let t1 := match extractArrTagCheck t with
                                    | some (a, evenE) => if a == arr then .jump evenE else t
                                    | none => t
                                  renameTerm rmap t1
                                -- 2. Build `h_even` blocks
                                let (evenBlksRev, aux2) := peelList3.foldl (init := (([] : List Block), aux1))
                                  fun (acc, aux) b =>
                                    let blk := baseBlocks[b]!
                                    let rBlk : Block :=
                                      { params := blk.params.map (renameV renameEven)
                                        body := blk.body.map (renameStmt renameEven)
                                        term := foldTagTerm renameEven blk.term
                                        cold := blk.cold }
                                    let (t', aux') := rewriteEdges 1 b renameEven baseBlocks2 aux rBlk.term
                                    ({ rBlk with term := t' } :: acc, aux')
                                -- 3. Build `h_peel` blocks
                                let (peelBlksRev, aux3) := peelList3.foldl (init := (([] : List Block), aux2))
                                  fun (acc, aux) b =>
                                    let blk := baseBlocks[b]!
                                    let rBlk : Block :=
                                      { params := blk.params.map (renameV renamePeel)
                                        body := blk.body.map (renameStmt renamePeel)
                                        term := foldTagTerm renamePeel blk.term
                                        cold := blk.cold }
                                    let (t', aux') := rewriteEdges 2 b renamePeel baseBlocks2 aux rBlk.term
                                    ({ rBlk with term := t' } :: acc, aux')
                                let allBlocks :=
                                  baseBlocks2 ++ evenBlksRev.reverse.toArray ++ #[hopPeelBlk] ++
                                  peelBlksRev.reverse.toArray ++ aux3.toArray
                                some { F2 with blocks := allBlocks }
                            | _ => none

/-- Peel up to 2 call-free natural loops whose invariant array pointer-tag check and length load
live inside the loop body. -/
def peelArrayLoops (F : Func) : Func :=
  let rec go : Nat → Func → Func
    | 0, cur => cur
    | fuel + 1, cur =>
        match peelArrayLoopOnce cur with
        | some cur' => go fuel cur'
        | none => cur
  go 2 F

/-- Version one acyclic entry diamond-BCE site: a non-cold block `L0` that loads `len := [arr + 8]`,
tags `tagLen := 2*len + 1`, and jumps to a 1-parameter merge `M` whose reachable acyclic DAG `R`
performs `≥ 4` constant-index bounds checks on `arr` (max raw index `maxK < 256`). Guards
`len ≥ maxK + 1 ∧ len < 2^58` at `L0` and clones `R` into a fast path where all constant-index
bounds checks and diamonds fold away, enabling straight-line store-to-load forwarding and DSE! -/
private def hoistDiamondBceOnce (F : Func) : Option Func :=
  let n := F.blocks.size
  if n ≤ 4 || n > 2000 then none
  else
    let preds := F.preds
    let hotReach := hotReachable F
    -- Scan `blk.body` for `[arr + 8]` length loads and `2*len + 1` tagged length definitions.
    let scanTagLenLoads (blk : Block) : Src.NatMap VReg × Src.NatMap VReg × Option (VReg × VReg × VReg) :=
      let (lenArr, _, tagOfLen, lastFound) := blk.body.foldl
        (init := ((Src.NatMap.leaf : Src.NatMap VReg), (Src.NatMap.leaf : Src.NatMap VReg),
                  (Src.NatMap.leaf : Src.NatMap VReg), (none : Option (VReg × VReg × VReg))))
        fun (la, sm, tl, last) st =>
          let addTag (r l1 : VReg) :=
            let last' := match la.get? l1 with | some arr => some (arr, l1, r) | none => last
            (la, sm, tl.insert r l1, last')
          match st with
          | .assign r (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
              (la.insert r arr, sm, tl, last)
          | .assign r (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
              if l1 == l2 then addTag r l1 else (la, sm, tl, last)
          | .assign r (.bin .shl .w64 (.v l1) (.imm 1)) =>
              (la, sm.insert r l1, tl, last)
          | .assign r (.bin .or .w64 (.v sh) (.imm 1))
          | .assign r (.bin .or .w64 (.imm 1) (.v sh))
          | .assign r (.bin .add .w64 (.v sh) (.imm 1))
          | .assign r (.bin .add .w64 (.imm 1) (.v sh)) =>
              match sm.get? sh with
              | some l1 => addTag r l1
              | none => (la, sm, tl, last)
          | _ => (la, sm, tl, last)
      (lenArr, tagOfLen, lastFound)
    -- Extract `(arr, lenReg)` from `L0`'s body when `argReg` is `2*len + 1` for `len = [arr+8]`
    let extractTagLenLoad (blk : Block) (argReg : VReg) : Option (VReg × VReg) :=
      let (lenArr, tagOfLen, _) := scanTagLenLoads blk
      match tagOfLen.get? argReg with
      | some lenReg =>
          match lenArr.get? lenReg with
          | some arr => some (arr, lenReg)
          | none => none
      | none => none
    -- Collect reachable strictly-forward DAG `R` from `start` (returns `none` if any back-edge or too large)
    let collectDag (start : Label) : Option (List Label) :=
      let rec bfs : Nat → List Label → Src.NatSet → Nat → Option Src.NatSet
        | 0, _, _, _ => none
        | _, [], seen, _ => some seen
        | fuel + 1, b :: work, seen, cnt =>
            if seen.contains b then bfs fuel work seen cnt
            else if cnt ≥ 1000 then none
            else match F.blocks[b]? with
            | none => none
            | some blk =>
                let es := blk.term.edges
                if es.any (fun e => e.target ≤ b) then none
                else bfs fuel ((es.map (·.target)) ++ work) (seen.insert b) (cnt + 1)
      match bfs 3000 [start] .leaf 0 with
      | none => none
      | some s => some ((s.toList.map Prod.fst).mergeSort (· ≤ ·))
    -- Evaluate candidate sites and pick the one with the most constant-index checks
    let scoreCand (L0 : Label) : Option (Nat × Label × VReg × Edge × List Label × Nat) :=
      if !hotReach.contains L0 then none
      else match F.blocks[L0]? with
      | none => none
      | some blk0 =>
          if blk0.cold then none
          else match blk0.term with
          | .jump eToM =>
              let M := eToM.target
              if M ≤ L0 then none
              else match F.blocks[M]? with
              | none => none
              | some mBlk =>
                  let site? : Option (VReg × VReg × VReg) :=
                    match eToM.args, mBlk.params with
                    | [.v tagLen], [tagParam] =>
                        if (preds[M]?.getD []).length == 2 then
                          (extractTagLenLoad blk0 tagLen).map fun (arr, lenReg) => (arr, lenReg, tagParam)
                        else none
                    | [], [] =>
                        if (preds[M]?.getD []).length == 1 then
                          (scanTagLenLoads blk0).2.2
                        else none
                    | _, _ => none
                  match site? with
                  | none => none
                  | some (arr, lenReg, initTag) =>
                      match collectDag M with
                      | none => none
                      | some dag =>
                          if n + dag.length + 8 > 2500 then none
                          else
                            -- Propagate `arrFlow`, `tagLenSet`, `rawLenSet` forward along `dag`
                            let (_, tagSet, rawSet) := dag.foldl
                              (init := (Src.NatSet.ofList [arr], Src.NatSet.ofList [initTag], Src.NatSet.ofList [lenReg]))
                              fun (af, ts, rs) b =>
                                match F.blocks[b]? with
                                | none => (af, ts, rs)
                                | some blk =>
                                    let (af1, ts1, rs1) := blk.body.foldl (init := (af, ts, rs))
                                      fun (aS, tS, rS) st =>
                                        match st with
                                        | .assign r (.arg (.v x)) =>
                                            (if aS.contains x then aS.insert r else aS,
                                             if tS.contains x then tS.insert r else tS,
                                             if rS.contains x then rS.insert r else rS)
                                        | .assign r (.bin .shr .w64 (.v x) (.imm 1)) =>
                                            (aS, tS, if tS.contains x then rS.insert r else rS)
                                        | .assign r (.load .w64 .zero { base := some (.v a), index := none, disp := 8 }) =>
                                            (aS, tS, if aS.contains a then rS.insert r else rS)
                                        | .assign r (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
                                            (aS, if l1 == l2 && rS.contains l1 then tS.insert r else tS, rS)
                                        | _ => (aS, tS, rS)
                                    blk.term.edges.foldl (init := (af1, ts1, rs1)) fun (aS, tS, rS) e =>
                                      match F.blocks[e.target]? with
                                      | none => (aS, tS, rS)
                                      | some tb =>
                                          (tb.params.zip e.args).foldl (init := (aS, tS, rS)) fun (aS', tS', rS') (p, arg) =>
                                            match arg with
                                            | .v x =>
                                                (if aS'.contains x then aS'.insert p else aS',
                                                 if tS'.contains x then tS'.insert p else tS',
                                                 if rS'.contains x then rS'.insert p else rS')
                                            | _ => (aS', tS', rS')
                            -- Count constant-index checks in `dag`
                            let (cnt, maxK) := dag.foldl (init := (0, 0)) fun (c, mk) b =>
                              match F.blocks[b]? with
                              | none => (c, mk)
                              | some blk =>
                                  let k? : Option Nat := match blk.term with
                                    | .br .ult .w64 (.imm k) (.v r) _ _
                                    | .br .ugt .w64 (.v r) (.imm k) _ _ =>
                                        if tagSet.contains r then some (k.toNat / 2)
                                        else if rawSet.contains r then some k.toNat
                                        else none
                                    | .br .uge .w64 (.imm k) (.v r) _ _
                                    | .br .ule .w64 (.v r) (.imm k) _ _ =>
                                        if rawSet.contains r then some k.toNat else none
                                    | _ => none
                                  match k? with
                                  | some kv => if kv < 256 then (c + 1, max mk kv) else (c, mk)
                                  | none => (c, mk)
                            if cnt ≥ 4 && maxK < 256 then some (cnt, L0, lenReg, eToM, dag, maxK)
                            else none
          | _ => none
    let best? := (List.range n).foldl (init := (none : Option (Nat × Label × VReg × Edge × List Label × Nat)))
      fun acc L0 =>
        match scoreCand L0 with
        | none => acc
        | some cand =>
            match acc with
            | none => some cand
            | some prev => if cand.1 > prev.1 then some cand else acc
    match best? with
    | none => none
    | some (_, L0, lenReg, eToM, dag, maxK) =>
        let g2Idx := n
        let origHopIdx := n + 1
        let origHop2Idx := n + 2
        let fastStart := n + 3
        let fastMap : Src.NatMap Label :=
          dag.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (fastStart + i)
        let dagDefs := (dag.flatMap fun b =>
          match F.blocks[b]? with | some blk => blockAllDefs blk | none => []).eraseDups
        let fr0 := nextFreshVReg F
        let (renameMap, _) := dagDefs.foldl (init := (.leaf, fr0)) fun (m, fr) v =>
          (m.insert v fr, fr + 1)
        let blk0 := F.blocks[L0]!
        let blk0' : Block :=
          { blk0 with
            term := .br .uge .w64 (.v lenReg) (.imm (UInt64.ofNat (maxK + 1)))
              { target := g2Idx, args := [] } { target := origHopIdx, args := [] } }
        let g2Blk : Block :=
          { params := [], body := #[],
            term := .br .ult .w64 (.v lenReg) (.imm (UInt64.ofNat (2 ^ 58)))
              { target := fastStart, args := eToM.args } { target := origHop2Idx, args := [] },
            cold := blk0.cold }
        let origHopBlk : Block := { params := [], body := #[], term := .jump eToM, cold := true }
        let origHop2Blk : Block := { params := [], body := #[], term := .jump eToM, cold := true }
        let fastBlks : List Block := dag.map fun b =>
          let blk := F.blocks[b]!
          let t1 := renameTerm renameMap blk.term
          let t2 := t1.setEdges (t1.edges.map fun e => { e with target := fastMap.getD e.target e.target })
          { params := blk.params.map (renameV renameMap)
            body := blk.body.map (renameStmt renameMap)
            term := t2
            cold := blk.cold }
        let bs1 := F.blocks.set! L0 blk0'
        some { F with blocks := bs1 ++ #[g2Blk, origHopBlk, origHop2Blk] ++ fastBlks.toArray }

/-- Version one acyclic `.br`-terminated constant-index diamond-BCE site: a hot non-cold block
`L0` ending in `br ult k0, r` or `br ugt r, k0` whose in-bounds strictly-forward DAG `R`
performs `≥ 4` constant-index checks against `r` (max constant `maxK > k0`, `maxK < 512`).
Inserts a single guard `br uge r, (maxK + 1) -> fastStart, origRelay`, where `fastStart` clones
`R` directly and `origRelay` (`cold := true`) runs `L0`'s original branch. Validated fail-closed
by `Check.checkBrSplitArm`. -/
private def hoistBrDiamondBceOnce (F : Func) : Option Func :=
  let n := F.blocks.size
  if n ≤ 4 || n > 2000 then none
  else
    let hotReach := hotReachable F
    let collectDag (start : Label) : Option (List Label) :=
      let rec bfs : Nat → List Label → Src.NatSet → Nat → Option Src.NatSet
        | 0, _, _, _ => none
        | _, [], seen, _ => some seen
        | fuel + 1, b :: work, seen, cnt =>
            if seen.contains b then bfs fuel work seen cnt
            else if cnt ≥ 1000 then none
            else match F.blocks[b]? with
            | none => none
            | some blk =>
                let es := blk.term.edges
                if es.any (fun e => e.target ≤ b) then none
                else bfs fuel ((es.map (·.target)) ++ work) (seen.insert b) (cnt + 1)
      match bfs 3000 [start] .leaf 0 with
      | none => none
      | some s => some ((s.toList.map Prod.fst).mergeSort (· ≤ ·))
    let matchConstGt (t : Term) : Option (Nat × VReg × Edge × Edge) :=
      match t with
      | .br .ult .w64 (.imm k) (.v r) te fe
      | .br .ugt .w64 (.v r) (.imm k) te fe =>
          if k.toNat < 512 then some (k.toNat, r, te, fe) else none
      | _ => none
    let scoreCand (L0 : Label) : Option (Nat × Label × VReg × List Label × Nat) :=
      if !hotReach.contains L0 then none
      else match F.blocks[L0]? with
      | none => none
      | some blk0 =>
          if blk0.cold then none
          else match matchConstGt blk0.term with
          | none => none
          | some (k0, r0, tEdge, fEdge) =>
              if !tEdge.args.isEmpty || !fEdge.args.isEmpty ||
                 tEdge.target ≤ L0 || fEdge.target ≤ L0 then none
              else match collectDag tEdge.target with
              | none => none
              | some dag =>
                  if n + dag.length + 4 > 2500 then none
                  else
                    let rSet := dag.foldl (init := Src.NatSet.ofList [r0]) fun rs b =>
                      match F.blocks[b]? with
                      | none => rs
                      | some blk =>
                          let rs1 := blk.body.foldl (init := rs) fun s st =>
                            match st with
                            | .assign r (.arg (.v x)) => if s.contains x then s.insert r else s
                            | _ => s
                          blk.term.edges.foldl (init := rs1) fun s e =>
                            match F.blocks[e.target]? with
                            | none => s
                            | some tb =>
                                (tb.params.zip e.args).foldl (init := s) fun s' (p, arg) =>
                                  match arg with
                                  | .v x => if s'.contains x then s'.insert p else s'
                                  | _ => s'
                    let (cnt, maxK) := dag.foldl (init := (0, k0)) fun (c, mk) b =>
                      match F.blocks[b]? with
                      | none => (c, mk)
                      | some blk =>
                          match matchConstGt blk.term with
                          | some (kv, r, _, _) =>
                              if rSet.contains r then (c + 1, max mk kv) else (c, mk)
                          | none => (c, mk)
                    if cnt ≥ 4 && maxK > k0 && maxK < 512 then
                      some (cnt, L0, r0, dag, maxK)
                    else none
    let best? := (List.range n).foldl (init := (none : Option (Nat × Label × VReg × List Label × Nat)))
      fun acc L0 =>
        match scoreCand L0 with
        | none => acc
        | some cand =>
            match acc with
            | none => some cand
            | some prev => if cand.1 > prev.1 then some cand else acc
    match best? with
    | none => none
    | some (_, L0, r0, dag, maxK) =>
        let origRelayIdx := n
        let fastStart := n + 1
        let fastMap : Src.NatMap Label :=
          dag.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (fastStart + i)
        let dagDefs := (dag.flatMap fun b =>
          match F.blocks[b]? with | some blk => blockAllDefs blk | none => []).eraseDups
        let fr0 := nextFreshVReg F
        let (renameMap, _) := dagDefs.foldl (init := (.leaf, fr0)) fun (m, fr) v =>
          (m.insert v fr, fr + 1)
        let blk0 := F.blocks[L0]!
        let blk0' : Block :=
          { blk0 with
            term := .br .uge .w64 (.v r0) (.imm (UInt64.ofNat (maxK + 1)))
              { target := fastStart, args := [] } { target := origRelayIdx, args := [] } }
        let origRelayBlk : Block := { params := [], body := #[], term := blk0.term, cold := true }
        let fastBlks : List Block := dag.map fun b =>
          let blk := F.blocks[b]!
          let t1 := renameTerm renameMap blk.term
          let t2 := t1.setEdges (t1.edges.map fun e => { e with target := fastMap.getD e.target e.target })
          { params := blk.params.map (renameV renameMap)
            body := blk.body.map (renameStmt renameMap)
            term := t2
            cold := blk.cold }
        let bs1 := F.blocks.set! L0 blk0'
        some { F with blocks := bs1 ++ #[origRelayBlk] ++ fastBlks.toArray }

/-- Hoist one dominating cold-exit guard (`br c .w64 a b -> cold, ok` or `brOvf .addC _ r k -> ok, cold`)
out of a hot 2-way pure diamond (`br c0 w0 a0 b0 -> tEdge, fEdge` where both hot arms compute only
pure ALU/select/addr ops and converge at the same join `J`, e.g. Collatz's 50/50 even/odd branch).
Versions `L0` with `br gc .w64 ga gb -> fastB0, origRelay` so `gvnFunc` folds the hoisted guard in
`fastB0` and `IfConv` can convert the resulting guard-free diamond to branchless `select`/`cmov`.
Validated fail-closed by `Check.checkBrSplitArm`. -/
private def hoistColdDiamondGuardsOnce (F : Func) : Option Func :=
  let n := F.blocks.size
  if n ≤ 4 || n > 2000 then none
  else
    let doms := F.dominators
    let defMap := defBlockMap F
    let hotReach := hotReachable F
    let isPureStmt : Stmt → Bool
      | .assign _ (.arg _) | .assign _ (.bin ..) | .assign _ (.addr _)
      | .assign _ (.select ..) | .assign _ (.test ..) | .assign _ (.bsr64 _) => true
      | _ => false
    let rec traceArm (L0 : Label) (domsL0Arg : Arg → Bool) (prev : Label) :
        Nat → Label → List Label → List (Cond × Arg × Arg) →
        Option (List Label × Label × List (Cond × Arg × Arg))
      | 0, _, _, _ => none
      | fuel + 1, cur, vis, gs =>
          if cur ≤ prev || cur ≥ n || vis.contains cur then none
          else match F.blocks[cur]? with
          | none => none
          | some blk =>
              if blk.cold || !blk.params.isEmpty || !blk.body.all isPureStmt then none
              else
                let vis' := cur :: vis
                match blk.term with
                | .jump e =>
                    if e.args.isEmpty && e.target > cur &&
                       (match F.blocks[e.target]? with
                        | some tb => !tb.cold && tb.params.isEmpty
                        | none => false) then
                      traceArm L0 domsL0Arg cur fuel e.target vis' gs
                    else
                      some (vis'.reverse, e.target, gs.reverse)
                | .br cg .w64 ag bg te fe =>
                    let coldT := (F.blocks[te.target]?.map (·.cold)).getD false
                    let coldF := (F.blocks[fe.target]?.map (·.cold)).getD false
                    if coldT && !coldF && fe.args.isEmpty && fe.target > cur &&
                       domsL0Arg ag && domsL0Arg bg then
                      traceArm L0 domsL0Arg cur fuel fe.target vis' ((condNegate cg, ag, bg) :: gs)
                    else if coldF && !coldT && te.args.isEmpty && te.target > cur &&
                            domsL0Arg ag && domsL0Arg bg then
                      traceArm L0 domsL0Arg cur fuel te.target vis' ((cg, ag, bg) :: gs)
                    else none
                | .brOvf .addC _ oa ob okE ovfE =>
                    let coldOvf := (F.blocks[ovfE.target]?.map (·.cold)).getD false
                    let coldOk := (F.blocks[okE.target]?.map (·.cold)).getD false
                    if coldOvf && !coldOk && okE.args.isEmpty && okE.target > cur then
                      let guard? : Option (Cond × Arg × Arg) :=
                        match oa, ob with
                        | .v r, .imm k | .imm k, .v r =>
                            if 0 < k.toNat && k.toNat < 2 ^ 62 && domsL0Arg (.v r) then
                              some (.ule, .v r, .imm (0xffffffffffffffff - k))
                            else none
                        | _, _ => none
                      match guard? with
                      | some g => traceArm L0 domsL0Arg cur fuel okE.target vis' (g :: gs)
                      | none => none
                    else none
                | _ => none
    (List.range n).findSome? fun L0 =>
      if !hotReach.contains L0 then none
      else match F.blocks[L0]? with
      | none => none
      | some blk0 =>
          if blk0.cold then none
          else match blk0.term with
          | .br c0 w0 a0 b0 tEdge fEdge =>
              if !tEdge.args.isEmpty || !fEdge.args.isEmpty ||
                 tEdge.target ≤ L0 || fEdge.target ≤ L0 || tEdge.target == fEdge.target then none
              else
                let domsL0Arg : Arg → Bool
                  | .imm _ => true
                  | .v x =>
                      match defMap.get? x with
                      | some db => Lir.Func.dominates doms db L0
                      | none => false
                match traceArm L0 domsL0Arg L0 10 tEdge.target [] [],
                      traceArm L0 domsL0Arg L0 10 fEdge.target [] [] with
                | some (tBlks, jT, tGs), some (fBlks, jF, fGs) =>
                    let allGs := (tGs ++ fGs).eraseDups
                    let tSet := Src.NatSet.ofList tBlks
                    let disjointArms := fBlks.all fun b => !tSet.contains b
                    let region := (tBlks ++ fBlks).mergeSort (· ≤ ·)
                    let regSet := Src.NatSet.ofList region
                    if jT != jF || jT == L0 || regSet.contains jT || !disjointArms ||
                       allGs.isEmpty || region.length > 24 || n + region.length + 12 > 2500 then none
                    else
                      let defBlkOfReg : List (Label × List VReg) := region.map fun b =>
                        (b, match F.blocks[b]? with | some blk => blockAllDefs blk | none => [])
                      let regDefs := (defBlkOfReg.flatMap Prod.snd).eraseDups
                      let outsideUsedDefBlks : List Label :=
                        (defBlkOfReg.filter fun (_, defs) =>
                          let ds := Src.NatSet.ofList defs
                          (List.range n).any fun u =>
                            !regSet.contains u &&
                            match F.blocks[u]? with
                            | some blk => (blockAllUses blk).any ds.contains
                            | none => false).map Prod.fst
                      let origRelayIdx := n
                      let fastB0Idx := n + 1
                      let fastStart := n + 2
                      let fastMap : Src.NatMap Label :=
                        region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (fastStart + i)
                      let fr0 := nextFreshVReg F
                      let (renameMap, _) := regDefs.foldl (init := (.leaf, fr0)) fun (m, fr) v =>
                        (m.insert v fr, fr + 1)
                      let mapFastE (e : Edge) : Edge :=
                        { target := fastMap.getD e.target e.target
                          args := e.args.map (renameArg renameMap) }
                      -- Try each candidate guard: fold its occurrences inside `fastBlks`, check
                      -- that no outside-used region def dominates any remaining external target
                      -- of `fastBlks` (preserving SSA dominance), and split any shared cold edges
                      -- via empty cold relay blocks so no critical edges are introduced.
                      allGs.findSome? fun g =>
                        let (gc, ga, gb) := g
                        let buildFastBlock (b : Label) : Block × List Label :=
                          let blk := F.blocks[b]!
                          let body1 := blk.body.map (renameStmt renameMap)
                          let params1 := blk.params.map (renameV renameMap)
                          match blk.term with
                          | .br cg .w64 ag bg te fe =>
                              if (cg, ag, bg) == g then
                                let e' := mapFastE te
                                let ext := if fastMap.contains te.target then [] else [te.target]
                                ({ params := params1, body := body1, term := .jump e', cold := blk.cold }, ext)
                              else if (condNegate cg, ag, bg) == g then
                                let e' := mapFastE fe
                                let ext := if fastMap.contains fe.target then [] else [fe.target]
                                ({ params := params1, body := body1, term := .jump e', cold := blk.cold }, ext)
                              else
                                let t1 := renameTerm renameMap blk.term
                                let t2 := t1.setEdges (t1.edges.map fun e =>
                                  { e with target := fastMap.getD e.target e.target })
                                let ext := blk.term.edges.filterMap fun e =>
                                  if fastMap.contains e.target then none else some e.target
                                ({ params := params1, body := body1, term := t2, cold := blk.cold }, ext)
                          | .brOvf .addC x oa ob okE _ =>
                              let matched : Bool :=
                                match oa, ob with
                                | .v r, .imm k | .imm k, .v r =>
                                    decide (0 < k.toNat && k.toNat < 2 ^ 62) &&
                                    gc == .ule && ga == .v r && gb == .imm (0xffffffffffffffff - k)
                                | _, _ => false
                              if matched then
                                let addStmt := Stmt.assign (renameV renameMap x)
                                  (.bin .add .w64 (renameArg renameMap oa) (renameArg renameMap ob))
                                let e' := mapFastE okE
                                let ext := if fastMap.contains okE.target then [] else [okE.target]
                                ({ params := params1, body := body1.push addStmt, term := .jump e', cold := blk.cold }, ext)
                              else
                                let t1 := renameTerm renameMap blk.term
                                let t2 := t1.setEdges (t1.edges.map fun (e : Edge) =>
                                  { e with target := fastMap.getD e.target e.target })
                                let ext := blk.term.edges.filterMap fun (e : Edge) =>
                                  if fastMap.contains e.target then none else some e.target
                                ({ params := params1, body := body1, term := t2, cold := blk.cold }, ext)
                          | _ =>
                              let t1 := renameTerm renameMap blk.term
                              let t2 := t1.setEdges (t1.edges.map fun e =>
                                { e with target := fastMap.getD e.target e.target })
                              let ext := blk.term.edges.filterMap fun e =>
                                if fastMap.contains e.target then none else some e.target
                              ({ params := params1, body := body1, term := t2, cold := blk.cold }, ext)
                        let built := region.map buildFastBlock
                        let fastBlks0 := built.map Prod.fst
                        let extTgts := (built.flatMap Prod.snd).eraseDups
                        let ssaSafe := outsideUsedDefBlks.all fun db =>
                          !extTgts.any fun t => Lir.Func.dominates doms db t
                        if !ssaSafe then none
                        else
                          let blk0' : Block :=
                            { blk0 with
                              term := .br gc .w64 ga gb
                                { target := fastB0Idx, args := [] }
                                { target := origRelayIdx, args := [] } }
                          let origRelayBlk : Block :=
                            { params := [], body := #[], term := blk0.term, cold := true }
                          let fastB0Blk : Block :=
                            { params := [], body := #[],
                              term := .br c0 w0 a0 b0
                                { target := fastMap.getD tEdge.target tEdge.target, args := [] }
                                { target := fastMap.getD fEdge.target fEdge.target, args := [] },
                              cold := blk0.cold }
                          -- Split any remaining multi-edge external exits (unfolded cold guards)
                          -- on both original and fast blocks via empty cold relay blocks so no
                          -- critical edges are created when `fastBlks` shares a cold target.
                          let relayBase := fastStart + region.length
                          let (bs1, fastBlks, extraRelays) := (region.zip fastBlks0).foldl
                            (init := (F.blocks.set! L0 blk0', (#[] : Array Block), (#[] : Array Block)))
                            fun (bsAcc, fbAcc, relAcc) (origB, fb) =>
                              if fb.term.edges.length < 2 then
                                (bsAcc, fbAcc.push fb, relAcc)
                              else
                                let origBlk := bsAcc[origB]!
                                let (fbEdges', relAcc1) := fb.term.edges.foldl
                                  (init := ([], relAcc)) fun (es, rs) e =>
                                    if e.target ≥ fastStart then (es ++ [e], rs)
                                    else
                                      let rLbl := relayBase + rs.size
                                      let rBlk : Block := { params := [], body := #[], term := .jump e, cold := true }
                                      (es ++ [{ target := rLbl, args := [] }], rs.push rBlk)
                                let (origEdges', relAcc2) := origBlk.term.edges.foldl
                                  (init := ([], relAcc1)) fun (es, rs) e =>
                                    if regSet.contains e.target then (es ++ [e], rs)
                                    else
                                      let rLbl := relayBase + rs.size
                                      let rBlk : Block := { params := [], body := #[], term := .jump e, cold := true }
                                      (es ++ [{ target := rLbl, args := [] }], rs.push rBlk)
                                let bsAcc' := bsAcc.set! origB { origBlk with term := origBlk.term.setEdges origEdges' }
                                let fb' := { fb with term := fb.term.setEdges fbEdges' }
                                (bsAcc', fbAcc.push fb', relAcc2)
                          some { F with blocks := bs1 ++ #[origRelayBlk, fastB0Blk] ++ fastBlks ++ extraRelays }
                | _, _ => none
          | _ => none

/-- Run entry diamond-BCE versioning once per `licmFunc` call (subsequent passes after GVN pruning
can version a second array if needed without inflating intermediate block counts). -/
def hoistDiamondBceFunc (F : Func) : Func :=
  (((hoistDiamondBceOnce F).orElse fun _ => hoistBrDiamondBceOnce F).orElse
    fun _ => hoistColdDiamondGuardsOnce F).getD F

/-- Pure natural-loop LICM across all loops of `F` (invariant block-param substitution, pure
loop-invariant hoisting, and invariant `.fail` guard hoisting, without peeling or BCE cloning). -/
def licmPureFunc (F : Func) : Func :=
  let n := F.blocks.size
  if n ≤ 1 then F
  else
    let doms := F.dominators
    let preds := F.preds
    let headers := ((List.range n).filter fun h =>
      h > 0 && (preds[h]!).any fun b => Lir.Func.dominates doms h b).reverse
    let rec go : Nat → List Label → Func → Func
      | 0, _, cur => cur
      | _, [], cur => cur
      | fuel + 1, h :: rest, cur =>
          let (cur', remap) := optimizeLoop cur h
          go fuel (rest.map remap) cur'
    go (headers.length + 1) headers F

/-- Run LICM across all natural loops of `F` (innermost first, by descending header index),
followed by 1-iteration array-loop peeling, 2-way preheader BCE loop versioning,
straight-line constant-index BCE hoisting, and entry diamond-BCE versioning. -/
def licmFunc (F : Func) : Func :=
  if F.blocks.size ≤ 1 then F
  else
    let F1 := licmPureFunc F
    let F2 := peelArrayLoops F1
    let F3 := bceVersionLoops F2
    let F4 := hoistConstBceFunc F3
    hoistDiamondBceFunc F4

/-- Whether `k` is a 64-bit immediate that does not fit signed 32-bit (requiring 10-byte `movabs`
on x86-64 whenever materialized in an ALU/compare/test/select instruction). -/
def isLargeImm64 (k : Lir.Word) : Bool :=
  k.toNat ≥ 0x80000000 && k.toNat < 0xffffffff80000000

private def collectLargeArg (acc : List Lir.Word) : Arg → List Lir.Word
  | .imm k => if isLargeImm64 k && !acc.contains k then acc ++ [k] else acc
  | .v _ => acc

private def collectLargeLimb (acc : List Lir.Word) : LimbOp → List Lir.Word
  | .mulWide64 a b => collectLargeArg (collectLargeArg acc a) b
  | .divWide64 hi lo d => collectLargeArg (collectLargeArg (collectLargeArg acc hi) lo) d
  | .addCarry64 a b c => collectLargeArg (collectLargeArg (collectLargeArg acc a) b) c
  | .subBorrow64 a b c => collectLargeArg (collectLargeArg (collectLargeArg acc a) b) c
  | .mulAddCarry64 a b acc0 carry =>
      collectLargeArg (collectLargeArg (collectLargeArg (collectLargeArg acc a) b) acc0) carry

private def collectLargeBlock (acc : List Lir.Word) (blk : Block) : List Lir.Word :=
  if blk.cold then acc
  else
    let acc1 := blk.body.foldl (init := acc) fun a s =>
      match s with
      | .assign _ (.bin _ .w64 x y) => collectLargeArg (collectLargeArg a x) y
      | .assign _ (.test _ .w64 x y) => collectLargeArg (collectLargeArg a x) y
      | .assign _ (.select _ .w64 x y t f) =>
          collectLargeArg (collectLargeArg (collectLargeArg (collectLargeArg a x) y) t) f
      | .limb _ _ op => collectLargeLimb a op
      | .store .w64 _ x => collectLargeArg a x
      | _ => a
    match blk.term with
    | .br _ .w64 x y _ _ => collectLargeArg (collectLargeArg acc1 x) y
    | _ => acc1

private def replLargeArg (tbl : List (Lir.Word × VReg)) : Arg → Arg
  | .imm k => match tbl.find? (fun p => p.1 == k) with | some (_, r) => .v r | none => .imm k
  | .v x => .v x

private def replLargeLimb (tbl : List (Lir.Word × VReg)) : LimbOp → LimbOp
  | .mulWide64 a b => .mulWide64 (replLargeArg tbl a) (replLargeArg tbl b)
  | .divWide64 hi lo d => .divWide64 (replLargeArg tbl hi) (replLargeArg tbl lo) (replLargeArg tbl d)
  | .addCarry64 a b c => .addCarry64 (replLargeArg tbl a) (replLargeArg tbl b) (replLargeArg tbl c)
  | .subBorrow64 a b c => .subBorrow64 (replLargeArg tbl a) (replLargeArg tbl b) (replLargeArg tbl c)
  | .mulAddCarry64 a b acc0 carry =>
      .mulAddCarry64 (replLargeArg tbl a) (replLargeArg tbl b)
        (replLargeArg tbl acc0) (replLargeArg tbl carry)

private def replLargeStmt (tbl : List (Lir.Word × VReg)) : Stmt → Stmt
  | .assign d (.bin o .w64 x y) => .assign d (.bin o .w64 (replLargeArg tbl x) (replLargeArg tbl y))
  | .assign d (.test c .w64 x y) => .assign d (.test c .w64 (replLargeArg tbl x) (replLargeArg tbl y))
  | .assign d (.select c .w64 x y t f) =>
      .assign d (.select c .w64 (replLargeArg tbl x) (replLargeArg tbl y)
        (replLargeArg tbl t) (replLargeArg tbl f))
  | .limb r1 r2 op => .limb r1 r2 (replLargeLimb tbl op)
  | .store .w64 m x => .store .w64 m (replLargeArg tbl x)
  | s => s

private def replLargeTerm (tbl : List (Lir.Word × VReg)) : Term → Term
  | .br c .w64 x y t f => .br c .w64 (replLargeArg tbl x) (replLargeArg tbl y) t f
  | t => t

private def countLargeInBlock (blk : Block) : List (Lir.Word × Nat) :=
  if blk.cold then []
  else
    let addW (acc : List (Lir.Word × Nat)) : Arg → List (Lir.Word × Nat)
      | .imm k =>
          if isLargeImm64 k then
            if acc.any (·.1 == k) then acc.map fun (w, n) => if w == k then (w, n + 1) else (w, n)
            else acc ++ [(k, 1)]
          else acc
      | .v _ => acc
    let addLimb (acc : List (Lir.Word × Nat)) : LimbOp → List (Lir.Word × Nat)
      | .mulWide64 a b => addW (addW acc a) b
      | .divWide64 hi lo d => addW (addW (addW acc hi) lo) d
      | .addCarry64 a b c => addW (addW (addW acc a) b) c
      | .subBorrow64 a b c => addW (addW (addW acc a) b) c
      | .mulAddCarry64 a b acc0 carry => addW (addW (addW (addW acc a) b) acc0) carry
    let acc1 := blk.body.foldl (init := []) fun a s =>
      match s with
      | .assign _ (.bin _ .w64 x y) => addW (addW a x) y
      | .assign _ (.test _ .w64 x y) => addW (addW a x) y
      | .assign _ (.select _ .w64 x y t f) => addW (addW (addW (addW a x) y) t) f
      | .limb _ _ op => addLimb a op
      | .store .w64 _ x => addW a x
      | _ => a
    match blk.term with
    | .br _ .w64 x y _ _ => addW (addW acc1 x) y
    | _ => acc1

/-- Hoist up to 6 large 64-bit immediates (requiring 10-byte `movabs`, e.g. 64-bit Proth primes,
bitmasks, or magic multipliers, up to 4 when a cold block contains a slow-path call) out of
hot-call-free natural loops into their preheader, including `.limb` and `.store .w64` operands,
and hoist large immediates repeated ≥ 2 times within a single call-free non-cold block to the top
of that block. Runs after GVN so GVN does not copy-propagate the constants back; validated by
`Lir.Opt.check`. -/
def hoistLargeConstsFunc (F : Func) : Func :=
  let n := F.blocks.size
  if n == 0 then F
  else
    let doms := F.dominators
    let preds := F.preds
    let headers := ((List.range n).filter fun h =>
      h > 0 && (preds[h]!).any fun b => Lir.Func.dominates doms h b).reverse
    let F1 := headers.foldl (init := F) fun cur h =>
      let backSrcs := (preds[h]!).filter fun b => Lir.Func.dominates doms h b
      let loopNodes := naturalLoopNodes n preds h backSrcs
      let hasHotCall := (loopNodes.toList.map Prod.fst).any fun b =>
        match cur.blocks[b]? with
        | some blk => !blk.cold && blk.body.any (fun | .call .. => true | _ => false)
        | none => false
      let hasColdCall := (loopNodes.toList.map Prod.fst).any fun b =>
        match cur.blocks[b]? with
        | some blk => blk.cold && blk.body.any (fun | .call .. => true | _ => false)
        | none => false
      if hasHotCall then cur
      else
        let outsidePreds := ((preds[h]!).filter fun p => !loopNodes.contains p).eraseDups
        match outsidePreds with
        | [ph] =>
            if !Lir.Func.dominates doms ph h then cur
            else match cur.blocks[ph]? with
            | some phBlk =>
                match phBlk.term with
                | .jump e =>
                    if e.target != h then cur
                    else
                      let cap := if hasColdCall then 4 else 6
                      let consts := ((loopNodes.toList.map Prod.fst).foldl (init := ([] : List Lir.Word)) fun acc b =>
                        match cur.blocks[b]? with
                        | some blk => collectLargeBlock acc blk
                        | none => acc).take cap
                      if consts.isEmpty then cur
                      else
                        let fr0 := nextFreshVReg cur
                        let tbl := consts.zipIdx.map fun (k, i) => (k, fr0 + i)
                        let hoistStmts := tbl.map fun (k, r) => Stmt.assign r (.arg (.imm k))
                        let bs1 := (List.range n).toArray.map fun b =>
                          let blk := cur.blocks[b]!
                          if b == ph then { blk with body := blk.body ++ hoistStmts.toArray }
                          else if loopNodes.contains b && !blk.cold then
                            { blk with body := blk.body.map (replLargeStmt tbl), term := replLargeTerm tbl blk.term }
                          else blk
                        { cur with blocks := bs1 }
                | _ => cur
            | none => cur
        | _ => cur
    -- Also hoist large immediates repeated ≥ 2 times inside any single call-free non-cold block!
    let (bs2, _) := (List.range F1.blocks.size).foldl (init := (F1.blocks, nextFreshVReg F1)) fun (bs, fr) b =>
      let blk := bs[b]!
      let hasCall := blk.body.any (fun | .call .. => true | _ => false)
      if blk.cold || hasCall then (bs, fr)
      else
        let repConsts := ((countLargeInBlock blk).filter (·.2 ≥ 2)).map (·.1) |>.take 4
        if repConsts.isEmpty then (bs, fr)
        else
          let tbl := repConsts.zipIdx.map fun (k, i) => (k, fr + i)
          let hoistStmts := tbl.map fun (k, r) => Stmt.assign r (.arg (.imm k))
          let blk' :=
            { blk with
              body := hoistStmts.toArray ++ blk.body.map (replLargeStmt tbl)
              term := replLargeTerm tbl blk.term }
          (bs.set! b blk', fr + repConsts.length)
    { F1 with blocks := bs2 }


/-! ## Loop-Invariant Load PRE (`hoistInvariantLoadsFunc`) -/

/-- Whether a load `(wl, ml)` is provably byte-disjoint from store `(ws, ms)` inside a loop. -/
private def loadDisjointFromStore (_boundedRegs : Src.NatSet) (wl : Width) (ml : Addr)
    (ws : Width) (ms : Addr) : Bool :=
  if ml.base == ms.base && ml.index == ms.index then
    let d1 := ml.disp
    let d2 := ms.disp
    d1 + Int.ofNat wl.bytes ≤ d2 || d2 + Int.ofNat ws.bytes ≤ d1
  else false

/-- Also prove disjointness between an array header load `[arr + 0..23]` and an element store
`[arr + idx·s + disp]` with `disp ≥ 24` when `idx` is provably `< 2^58` (no 64-bit wrap). -/
private def headerLoadDisjointFromElemStore (boundedRegs : Src.NatSet) (wl : Width) (ml : Addr)
    (ws : Width) (ms : Addr) : Bool :=
  match ml.base, ml.index, ms.base, ms.index with
  | some (.v a1), none, some (.v a2), some (idx, _) =>
      a1 == a2 && decide (0 ≤ ml.disp) && decide (ml.disp + Int.ofNat wl.bytes ≤ 24) &&
        decide (24 ≤ ms.disp) && boundedRegs.contains idx
  | some (.v a1), none, some (.v a2), none =>
      a1 == a2 && decide (ml.disp + Int.ofNat wl.bytes ≤ ms.disp ||
        ms.disp + Int.ofNat ws.bytes ≤ ml.disp)
  | _, _, _, _ => false

/-- Collect registers provably `< 2^58` inside a natural loop (narrow loads, `and` masks,
`shr ≥ 6`). -/
private def loopBounded58Regs (F : Func) (doms : Array Nat) (ph : Label) (loopNodes : Src.NatSet) : Src.NatSet :=
  let blocks := (List.range F.blocks.size).filter fun b =>
    loopNodes.contains b || Lir.Func.dominates doms b ph
  blocks.foldl (init := .leaf) fun acc b =>
    match F.blocks[b]? with
    | none => acc
    | some blk =>
        blk.body.foldl (init := acc) fun s st =>
          match st with
          | .assign r (.load w .zero _) => if w != .w64 then s.insert r else s
          | .assign r (.bin .shr .w64 _ (.imm sh)) =>
              if (sh &&& 63).toNat ≥ 6 then s.insert r else s
          | .assign r (.bin .and .w64 _ (.imm k))
          | .assign r (.bin .and .w64 (.imm k) _) =>
              if k.toNat < 2 ^ 58 then s.insert r else s
          | .assign r (.bin _ w _ _) => if w != .w64 then s.insert r else s
          | _ => s

/-- Remap a register through `m`, leaving unmapped registers unchanged. -/
private def preRv (m : Src.NatMap VReg) (x : VReg) : VReg :=
  m.get? x |>.getD x

private def preRa (m : Src.NatMap VReg) : Arg → Arg
  | .v x => .v (preRv m x)
  | .imm k => .imm k

private def preRb (m : Src.NatMap VReg) : Base → Base
  | .v x => .v (preRv m x)
  | .ctx => .ctx

private def preRm (m : Src.NatMap VReg) (a : Addr) : Addr :=
  { base := a.base.map (preRb m)
    index := a.index.map fun (x, s) => (preRv m x, s)
    disp := a.disp }

private def preRr (m : Src.NatMap VReg) : Rhs → Rhs
  | .arg a => .arg (preRa m a)
  | .bin o w a b => .bin o w (preRa m a) (preRa m b)
  | .load w e a => .load w e (preRm m a)
  | .addr a => .addr (preRm m a)
  | .select c w a b t f => .select c w (preRa m a) (preRa m b) (preRa m t) (preRa m f)
  | .test c w a b => .test c w (preRa m a) (preRa m b)
  | .bsr64 a => .bsr64 (preRa m a)

private def preRs (m : Src.NatMap VReg) : Stmt → Stmt
  | .assign x r => .assign (preRv m x) (preRr m r)
  | .limb x y op =>
      let op' := match op with
        | .mulWide64 a b => .mulWide64 (preRa m a) (preRa m b)
        | .divWide64 hi lo d => .divWide64 (preRa m hi) (preRa m lo) (preRa m d)
        | .addCarry64 a b c => .addCarry64 (preRa m a) (preRa m b) (preRa m c)
        | .subBorrow64 a b c => .subBorrow64 (preRa m a) (preRa m b) (preRa m c)
        | .mulAddCarry64 a b acc c => .mulAddCarry64 (preRa m a) (preRa m b) (preRa m acc) (preRa m c)
      .limb (preRv m x) (preRv m y) op'
  | .store w a v => .store w (preRm m a) (preRa m v)
  | .call rs g as => .call (rs.map (preRv m)) g (as.map (preRa m))

private def preRe (lbl : Label → Label) (m : Src.NatMap VReg) (e : Edge) : Edge :=
  { target := lbl e.target, args := e.args.map (preRa m) }

private def preRt (lbl : Label → Label) (m : Src.NatMap VReg) : Term → Term
  | .jump e => .jump (preRe lbl m e)
  | .br c w a b t f => .br c w (preRa m a) (preRa m b) (preRe lbl m t) (preRe lbl m f)
  | .brOvf op r a b ok bad =>
      .brOvf op (preRv m r) (preRa m a) (preRa m b) (preRe lbl m ok) (preRe lbl m bad)
  | .ret as => .ret (as.map (preRa m))
  | .tail g as => .tail g (as.map (preRa m))
  | .fail r => .fail r
  | .trap => .trap

/-- Collect all SSA registers defined inside a block (params, body, terminator). -/
private def blockDefRegs (blk : Block) : List VReg :=
  blk.params ++ blk.body.toList.flatMap Stmt.defs ++ blk.term.defs

/-- Loop Load PRE via zero-speculation 1-iteration peel: for a small call-free natural loop whose
header `h` (or unconditional entry prefix) loads invariant `.zero`-extended values `(wl, ml)`
provably byte-disjoint from every store in the loop, keep the original loop body as the peeled
first iteration (redirecting its back-edges to a fresh steady-state clone `fast`) and replace the
redundant invariant loads inside `fast` with the registers produced by iteration 1.
Because iteration 1 executes only the source program's own loads, `checkFuncWithPlan` validates
the transform with zero speculation and zero TCB expansion. -/
def hoistInvariantLoadsFunc (F : Func) : Func :=
  let n := F.blocks.size
  if n == 0 || n > 64 then F
  else
    let doms := F.dominators
    let preds := F.preds
    let headers := ((List.range n).filter fun h =>
      h > 0 && (preds[h]!).any fun b => Lir.Func.dominates doms h b).reverse
    headers.foldl (init := F) fun cur h =>
      let nCur := cur.blocks.size
      if nCur > 64 || h ≥ nCur then cur
      else
        let doms := cur.dominators
        let preds := cur.preds
        let backSrcs := (preds[h]!).filter fun b => Lir.Func.dominates doms h b
        if backSrcs.isEmpty then cur
        else
          let loopNodes := naturalLoopNodes nCur preds h backSrcs
          let loopList := (loopNodes.toList.map Prod.fst).mergeSort (· ≤ ·)
          if loopList.length > 8 then cur
          else
            let hasCall := loopList.any fun b =>
              match cur.blocks[b]? with
              | some blk => blk.body.any (fun | .call .. => true | _ => false)
              | none => false
            if hasCall then cur
            else
              let outsidePreds := ((preds[h]!).filter fun p => !loopNodes.contains p).eraseDups
              match outsidePreds with
              | [ph] =>
                  if !Lir.Func.dominates doms ph h then cur
                  else
                    -- Ensure no outside edge jumps into any non-header loop block, so `h`
                    -- strictly dominates the entire `fast` clone.
                    let singleEntry := loopList.all fun b =>
                      b == h || (preds[b]!).all loopNodes.contains
                    if !singleEntry then cur
                    else
                      let defMap := defBlockMap cur
                      let avail : Src.NatSet :=
                        Src.NatSet.ofList <| defMap.toList.filterMap fun (x, db) =>
                          if Lir.Func.dominates doms db ph then some x else none
                      let stores := loopList.flatMap fun b =>
                        match cur.blocks[b]? with
                        | some blk => blk.body.toList.filterMap fun
                            | .store ws ms _ => some (ws, ms)
                            | _ => none
                        | none => []
                      let bounded58 := loopBounded58Regs cur doms ph loopNodes
                      let loadSafe (wl : Width) (ml : Addr) : Bool :=
                        ml.uses.all avail.contains &&
                        stores.all fun (ws, ms) =>
                          loadDisjointFromStore bounded58 wl ml ws ms ||
                          headerLoadDisjointFromElemStore bounded58 wl ml ws ms
                      -- Unconditional entry blocks (excluding blocks with prior stores/calls).
                      let unconds := unconditionalLoopBlocks cur loopNodes h
                      -- Pick the first occurrence `(wl, ml) -> r_peel` for each safe invariant load.
                      let candidates := unconds.foldl
                        (init := ([] : List (Width × Addr × VReg))) fun acc b =>
                          match cur.blocks[b]? with
                          | none => acc
                          | some blk =>
                              blk.body.foldl (init := acc) fun a st =>
                                match st with
                                | .assign x (.load wl .zero ml) =>
                                    if loadSafe wl ml &&
                                       !a.any (fun (w', m', _) => w' == wl && m' == ml) then
                                      a ++ [(wl, ml, x)]
                                    else a
                                | _ => a
                      let hoisted := candidates.take 4
                      if hoisted.isEmpty then cur
                      else
                        -- Every hoisted load must stay defined in `h` or an unconditional block
                        -- that dominates all back-edge sources so it is live across `fast`.
                        let allLive := hoisted.all fun (_, _, r) =>
                          match defMap.get? r with
                          | some db => backSrcs.all fun bs => Lir.Func.dominates doms db bs
                          | none => false
                        if !allLive then cur
                        else
                          -- Collect loop-defined registers referenced by outside blocks; we only
                          -- handle exits whose outside blocks have all predecessors inside `loopNodes`
                          -- (adding pass-through params for any loop-defined free vars so `peel` and
                          -- `fast` can share the exit block cleanly).
                          let loopDefs := (loopList.flatMap fun b =>
                            match cur.blocks[b]? with
                            | some blk => blockDefRegs blk
                            | none => []).eraseDups
                          let loopDefSet := Src.NatSet.ofList loopDefs
                          let exitTargets := (loopList.flatMap fun b =>
                            match cur.blocks[b]? with
                            | some blk => blk.term.succs.filter (!loopNodes.contains ·)
                            | none => []).eraseDups
                          let exitOk := exitTargets.all fun ex =>
                            (preds[ex]!).all loopNodes.contains
                          if !exitOk then cur
                          else
                            -- Compute fresh pass-through params for each exit block using loop defs.
                            let fr0 := nextFreshVReg cur
                            let (exitPassMap, exitParamMap, fr1) :=
                              exitTargets.foldl
                                (init := (Src.NatMap.empty, Src.NatMap.empty, fr0))
                                fun (pMap, npMap, fr) ex =>
                                  match cur.blocks[ex]? with
                                  | none => (pMap, npMap, fr)
                                  | some exBlk =>
                                      let exDefs := Src.NatSet.ofList (blockDefRegs exBlk)
                                      let usedInEx :=
                                        (exBlk.body.toList.flatMap Stmt.uses ++ exBlk.term.uses).filter
                                          (fun x => loopDefSet.contains x && !exDefs.contains x)
                                          |>.eraseDups
                                      -- Also ensure no downstream block outside `loopNodes` reads a
                                      -- loop def without going through `ex`; restrict to exits with
                                      -- no outgoing non-exit edges if `usedInEx` is non-empty, or
                                      -- pass `usedInEx` when `ex` terminates (ret/tail/fail/trap).
                                      let pass :=
                                        if exBlk.term.succs.isEmpty then usedInEx else []
                                      if pass.isEmpty then (pMap, npMap, fr)
                                      else
                                        let newPs := (List.range pass.length).map (fr + ·)
                                        (pMap.insert ex pass, npMap.insert ex newPs, fr + pass.length)
                            -- Check that no other outside block reachable from `exitTargets` uses loop defs.
                            let exitOk2 := exitTargets.all fun ex =>
                              match cur.blocks[ex]? with
                              | none => false
                              | some exBlk =>
                                  if exBlk.term.succs.isEmpty then true
                                  else
                                    let exDefs := Src.NatSet.ofList (blockDefRegs exBlk)
                                    let used := (exBlk.body.toList.flatMap Stmt.uses ++ exBlk.term.uses).filter
                                      (fun x => loopDefSet.contains x && !exDefs.contains x)
                                    used.isEmpty
                            if !exitOk2 then cur
                            else
                              -- Build label map for peeled iteration 1: `loopList[i] ↦ nCur + i`.
                              -- Steady-state `fast` loop keeps the ORIGINAL labels `loopList` so
                              -- `peel -> fast` (`loopList[0] ≤ nCur + ...`) and `fast -> fast` are
                              -- both strictly backward (charged) edges in `Lir.Opt.Check`.
                              let peelLblMap : Src.NatMap Label :=
                                (loopList.zipIdx).foldl (init := Src.NatMap.empty) fun m (b, i) =>
                                  m.insert b (nCur + i)
                              let peelLblFn (b : Label) : Label := peelLblMap.get? b |>.getD b
                              -- Allocate fresh SSA names for `fast` (keeping `peel` using original
                              -- loop register names so hoisted `rPeel` dominates `fast` cleanly).
                              let vMap : Src.NatMap VReg :=
                                (loopDefs.zipIdx).foldl (init := Src.NatMap.empty) fun m (x, i) =>
                                  m.insert x (fr1 + i)
                              let mapTermEdges (f : Edge → Edge) : Term → Term
                                | .jump e => .jump (f e)
                                | .br c w a x t e => .br c w a x (f t) (f e)
                                | .brOvf op r a x ok bad => .brOvf op r a x (f ok) (f bad)
                                | t => t
                              let trampBase := nCur + loopList.length
                              let exitArg (e : Edge) : Edge :=
                                match exitPassMap.get? e.target with
                                | some ps => { e with args := e.args ++ ps.map .v }
                                | none => e
                              let splitTramps (tramps : Array Block) (t : Term) : Array Block × Term :=
                                if t.succs.length ≤ 1 then (tramps, mapTermEdges exitArg t)
                                else
                                  let step (acc : Array Block) (e : Edge) : Array Block × Edge :=
                                    if loopNodes.contains e.target then (acc, e)
                                    else
                                      let tl := trampBase + acc.size
                                      let tramp : Block :=
                                        { params := [], body := #[], term := .jump (exitArg e) }
                                      (acc.push tramp, { target := tl, args := [] })
                                  match t with
                                  | .br c w a x t1 f1 =>
                                      let (a1, t1') := step tramps t1
                                      let (a2, f1') := step a1 f1
                                      (a2, .br c w a x t1' f1')
                                  | .brOvf op r a x ok bad =>
                                      let (a1, ok') := step tramps ok
                                      let (a2, bad') := step a1 bad
                                      (a2, .brOvf op r a x ok' bad')
                                  | other => (tramps, other)
                              -- 1. Existing blocks: `ph` -> `peel(h)`, `loopNodes` -> `fast`,
                              --    `exitTargets` gain pass-through params for any used loop defs.
                              let (bs1', trampsA) :=
                                (List.range nCur).foldl (init := (#[], #[])) fun (accB, accT) b =>
                                  let blk := cur.blocks[b]!
                                  if b == ph then
                                    let redirPh (e : Edge) : Edge :=
                                      if e.target == h then { e with target := peelLblFn h } else e
                                    (accB.push { blk with term := mapTermEdges redirPh blk.term }, accT)
                                  else if loopNodes.contains b then
                                    let body' := blk.body.map fun st =>
                                      match st with
                                      | .assign x (.load wl .zero ml) =>
                                          match hoisted.find? (fun (w', m', _) => w' == wl && m' == ml) with
                                          | some (_, _, rPeel) => .assign (preRv vMap x) (.arg (.v rPeel))
                                          | none => preRs vMap st
                                      | _ => preRs vMap st
                                    let exitArgF (e : Edge) : Edge :=
                                      match exitPassMap.get? e.target with
                                      | some ps => { e with args := e.args ++ ps.map (fun x => .v (preRv vMap x)) }
                                      | none => e
                                    let splitF (tramps : Array Block) (t : Term) : Array Block × Term :=
                                      if t.succs.length ≤ 1 then (tramps, mapTermEdges exitArgF t)
                                      else
                                        let step (acc : Array Block) (e : Edge) : Array Block × Edge :=
                                          if loopNodes.contains e.target then (acc, e)
                                          else
                                            let tl := trampBase + acc.size
                                            (acc.push { params := [], body := #[], term := .jump (exitArgF e) },
                                             { target := tl, args := [] })
                                        match t with
                                        | .br c w a x t1 f1 =>
                                            let (a1, t1') := step tramps t1
                                            let (a2, f1') := step a1 f1
                                            (a2, .br c w a x t1' f1')
                                        | .brOvf op r a x ok bad =>
                                            let (a1, ok') := step tramps ok
                                            let (a2, bad') := step a1 bad
                                            (a2, .brOvf op r a x ok' bad')
                                        | other => (tramps, other)
                                    let (accT', term1) := splitF accT (preRt id vMap blk.term)
                                    (accB.push { params := blk.params.map (preRv vMap), body := body', term := term1, cold := blk.cold }, accT')
                                  else
                                    match exitPassMap.get? b, exitParamMap.get? b with
                                    | some ps, some nps =>
                                        let exMap := (ps.zip nps).foldl (init := Src.NatMap.empty)
                                          fun m (x, nx) => m.insert x nx
                                        (accB.push { params := blk.params ++ nps, body := blk.body.map (preRs exMap), term := preRt id exMap blk.term, cold := blk.cold }, accT)
                                    | _, _ => (accB.push blk, accT)
                              let (peelBlocks', trampsB) :=
                                loopList.foldl (init := (#[], trampsA)) fun (accP, accT) b =>
                                  let blk := cur.blocks[b]!
                                  let redirPeel (e : Edge) : Edge :=
                                    if e.target == h then e
                                    else if loopNodes.contains e.target then
                                      { e with target := peelLblFn e.target }
                                    else e
                                  let (accT', term1) := splitTramps accT blk.term
                                  (accP.push { params := blk.params, body := blk.body, term := mapTermEdges redirPeel term1, cold := blk.cold }, accT')
                              { cur with blocks := bs1' ++ peelBlocks' ++ trampsB }
              | _ => cur

end IxCC.Lir.Opt
