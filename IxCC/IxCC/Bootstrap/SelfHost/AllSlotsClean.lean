import IxCC.Xv.Alloc.Liveness
import IxCC.Xv.Alloc.ParMove
import IxCC.Xv.Alloc.Output
import IxCC.Xv.Alloc.Apply
import IxCC.Xv.XlSemantics
import IxCC.Src.NatMap

/-!
# Clean First-Order All-Slots Register Allocator (`IxCC.Bootstrap.SelfHost.AllSlotsClean`)

Self-hostable, zero-`StateT`, zero-`for`-loop, first-order mirror of
`IxCC.Xv.Alloc.AllSlots.run` + `IxCC.Xv.Alloc.applyProgram`.

Keeps every virtual register in its own home frame slot (or incoming stack-argument
cell for stack parameters) across instruction boundaries, loading register/tied/fixed
uses before each instruction and storing live definitions afterwards via `ParMove.resolve`.
Replaces `StateT St (Except String)` and monadic `for` loops with explicit concrete
state passing (`AllSlotsSt → AllSlotsRes α`) and `IxCC.Src.NatMap`, cutting P8
closure keys from ~750 down to ~0.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.AllSlotsClean

open IxCC.Lir (VReg Label Operand Kind Pos Con)
open IxCC.Xv
open IxCC.Xv.Alloc

abbrev NatMap (α : Type) := IxCC.Src.NatMap α

private structure St where
  homes    : NatMap Loc := .leaf
  nextSlot : Nat := 0
  edits    : Array (Array (Nat × Edit))
  head     : Array (Array Edit)
  locs     : Array (Array (List Loc))
  termLocs : Array (List Loc)

private inductive Res (α : Type) where
  | ok (val : α) (st : St)
  | err (msg : String)

private def homeOf (v : VReg) (st : St) : Loc × St :=
  match st.homes.get? v with
  | some l => (l, st)
  | none =>
      let l : Loc := .slot st.nextSlot
      (l, { st with homes := st.homes.insert v l, nextSlot := st.nextSlot + 1 })

private def regsOfLocs : List Loc → List IxCC.X86.GPR
  | [] => []
  | .reg r :: rest => r :: regsOfLocs rest
  | _ :: rest => regsOfLocs rest

private def moveRegs : List (Loc × Loc) → List IxCC.X86.GPR
  | [] => []
  | (d, s) :: rest =>
      let r1 := match d with | .reg r => [r] | _ => []
      let r2 := match s with | .reg r => [r] | _ => []
      r1 ++ r2 ++ moveRegs rest

private def resolveMoves (moves : Array (Loc × Loc)) (busy : List IxCC.X86.GPR) :
    Except String (Array Edit) :=
  if moves.isEmpty then .ok #[]
  else
    let used := moveRegs moves.toList
    let free := IxCC.Xv.scratch.filter fun r => !busy.contains r && !used.contains r
    let (edits, u) := ParMove.resolve moves
      { free, cycleSlot := .slot 1000000000, victim := .r11, saveSlot := .slot 1000000001 }
    if u.cycleSlot || u.saveSlot then
      .error "all slots: no scratch register for a parallel move"
    else
      .ok edits

private def fixedRegsOf : List (Operand VReg) → List IxCC.X86.GPR
  | [] => []
  | o :: rest =>
      match o.con with
      | .fixed r => r :: fixedRegsOf rest
      | _ => fixedRegsOf rest

private def tiedIndicesOf : List (Operand VReg) → List Nat
  | [] => []
  | o :: rest =>
      match o.con with
      | .reuse k => k :: tiedIndicesOf rest
      | _ => tiedIndicesOf rest

private def assignTies (opsA : Array (Operand VReg)) :
    List Nat → List IxCC.X86.GPR → NatMap IxCC.X86.GPR → Array (Loc × Loc) → St →
    Res (List IxCC.X86.GPR × NatMap IxCC.X86.GPR × Array (Loc × Loc))
  | [], pool, tieReg, loads, st => .ok (pool, tieReg, loads) st
  | k :: rest, pool, tieReg, loads, st =>
      match pool with
      | [] => .err "all slots: out of registers"
      | r :: pool' =>
          match opsA[k]? with
          | none => .err "all slots: tied operand index out of range"
          | some op =>
              let (h, st1) := homeOf op.v st
              assignTies opsA rest pool' (tieReg.insert k r) (loads.push (.reg r, h)) st1

private def isLiveAfter (liveOutB : Std.HashSet VReg) (usesB : Std.HashMap VReg (Array Nat))
    (i : Nat) (v : VReg) : Bool :=
  liveOutB.contains v || ((usesB[v]?).map (·.any (· > i))).getD false

private def placeLoop (isMove : Bool) (liveOutB : Std.HashSet VReg)
    (usesB : Std.HashMap VReg (Array Nat)) (instIdx : Nat) (tieReg : NatMap IxCC.X86.GPR) :
    List (Operand VReg) → Nat → List IxCC.X86.GPR → NatMap IxCC.X86.GPR →
    Array Loc → Array (Loc × Loc) → Array (Loc × Loc) → St →
    Res (List Loc × Array (Loc × Loc) × Array (Loc × Loc))
  | [], _, _, _, locs, loads, stores, st => .ok (locs.toList, loads, stores) st
  | o :: rest, j, pool, loaded, locs, loads, stores, st =>
      let v := o.v
      match o.kind with
      | .use =>
          match o.con with
          | .fixed r =>
              let (h, st1) := homeOf v st
              placeLoop isMove liveOutB usesB instIdx tieReg rest (j + 1) pool loaded
                (locs.push (.reg r)) (loads.push (.reg r, h)) stores st1
          | .stack =>
              let (h, st1) := homeOf v st
              let al := Xl.argLoc j
              placeLoop isMove liveOutB usesB instIdx tieReg rest (j + 1) pool loaded
                (locs.push al) (loads.push (al, h)) stores st1
          | _ =>
              match tieReg.get? j with
              | some r =>
                  placeLoop isMove liveOutB usesB instIdx tieReg rest (j + 1) pool loaded
                    (locs.push (.reg r)) loads stores st
              | none =>
                  let needReg := match o.con with | .reg => true | _ => isMove
                  if needReg then
                    match loaded.get? v with
                    | some r =>
                        placeLoop isMove liveOutB usesB instIdx tieReg rest (j + 1) pool loaded
                          (locs.push (.reg r)) loads stores st
                    | none =>
                        match pool with
                        | [] => .err "all slots: out of registers"
                        | r :: pool' =>
                            let (h, st1) := homeOf v st
                            placeLoop isMove liveOutB usesB instIdx tieReg rest (j + 1) pool' (loaded.insert v r)
                              (locs.push (.reg r)) (loads.push (.reg r, h)) stores st1
                  else
                    let (h, st1) := homeOf v st
                    placeLoop isMove liveOutB usesB instIdx tieReg rest (j + 1) pool loaded
                      (locs.push h) loads stores st1
      | _ =>
          match o.con with
          | .fixed r =>
              if isLiveAfter liveOutB usesB instIdx v then
                let (h, st1) := homeOf v st
                placeLoop isMove liveOutB usesB instIdx tieReg rest (j + 1) pool loaded
                  (locs.push (.reg r)) loads (stores.push (h, .reg r)) st1
              else
                placeLoop isMove liveOutB usesB instIdx tieReg rest (j + 1) pool loaded
                  (locs.push (.reg r)) loads stores st
          | .reuse k =>
              match tieReg.get? k with
              | none => .err "all slots: missing tied register"
              | some r =>
                  if isLiveAfter liveOutB usesB instIdx v then
                    let (h, st1) := homeOf v st
                    placeLoop isMove liveOutB usesB instIdx tieReg rest (j + 1) pool loaded
                      (locs.push (.reg r)) loads (stores.push (h, .reg r)) st1
                  else
                    placeLoop isMove liveOutB usesB instIdx tieReg rest (j + 1) pool loaded
                      (locs.push (.reg r)) loads stores st
          | .any =>
              let (h, st1) := homeOf v st
              placeLoop isMove liveOutB usesB instIdx tieReg rest (j + 1) pool loaded
                (locs.push h) loads stores st1
          | .reg =>
              match pool with
              | [] => .err "all slots: out of registers"
              | r :: pool' =>
                  if isLiveAfter liveOutB usesB instIdx v then
                    let (h, st1) := homeOf v st
                    placeLoop isMove liveOutB usesB instIdx tieReg rest (j + 1) pool' loaded
                      (locs.push (.reg r)) loads (stores.push (h, .reg r)) st1
                  else
                    placeLoop isMove liveOutB usesB instIdx tieReg rest (j + 1) pool' loaded
                      (locs.push (.reg r)) loads stores st
          | .stack => .err "all slots: a stack definition (more than two results)"

private def place (ops : List (Operand VReg)) (isMove : Bool) (liveOutB : Std.HashSet VReg)
    (usesB : Std.HashMap VReg (Array Nat)) (instIdx : Nat) (st : St) :
    Res (List Loc × Array (Loc × Loc) × Array (Loc × Loc)) :=
  let opsA := ops.toArray
  let fixedRegs := fixedRegsOf ops
  let pool0 := IxCC.Xv.scratch.filter fun r => !fixedRegs.contains r
  let tied := tiedIndicesOf ops
  match assignTies opsA tied pool0 .leaf #[] st with
  | .err e => .err e
  | .ok (pool1, tieReg, loads0) st1 =>
      placeLoop isMove liveOutB usesB instIdx tieReg ops 0 pool1 .leaf #[] loads0 #[] st1

private def initParamHomes : List VReg → Nat → NatMap Loc → NatMap Loc
  | [], _, homes => homes
  | p :: rest, i, homes =>
      let homes' := if i ≥ Xl.nArgRegs then homes.insert p (Xl.paramLoc i) else homes
      initParamHomes rest (i + 1) homes'

private def entryMovesLoop (liveIn0 : Std.HashSet VReg) :
    List VReg → Nat → Array (Loc × Loc) → St → Array (Loc × Loc) × St
  | [], _, moves, st => (moves, st)
  | p :: rest, i, moves, st =>
      if liveIn0.contains p then
        let (h, st1) := homeOf p st
        let pl := Xl.paramLoc i
        let moves' := if h != pl then moves.push (h, pl) else moves
        entryMovesLoop liveIn0 rest (i + 1) moves' st1
      else
        entryMovesLoop liveIn0 rest (i + 1) moves st

private def exitLocOf (pending : Array (Loc × Loc)) (v : VReg) (st : St) : Loc × Loc × St :=
  let (h, st1) := homeOf v st
  match pending.find? (fun p => p.1 == h) with
  | some (_, r) => (r, h, st1)
  | none => (h, h, st1)

private def collectLiveMoves (targetParams : List VReg) (pending : Array (Loc × Loc)) :
    List VReg → Array (Loc × Loc) → St → Array (Loc × Loc) × St
  | [], moves, st => (moves, st)
  | v :: rest, moves, st =>
      if targetParams.contains v then
        collectLiveMoves targetParams pending rest moves st
      else
        let (src, h, st1) := exitLocOf pending v st
        let moves' := if src != h then moves.push (h, src) else moves
        collectLiveMoves targetParams pending rest moves' st1

private def collectParamMoves (live : Std.HashSet VReg) (pending : Array (Loc × Loc)) :
    List VReg → List VReg → Array (Loc × Loc) → St → Array (Loc × Loc) × St
  | p :: ps, a :: as, moves, st =>
      if !live.contains p then
        collectParamMoves live pending ps as moves st
      else
        let (src, _, st1) := exitLocOf pending a st
        let (h, st2) := homeOf p st1
        let moves' := if src != h then moves.push (h, src) else moves
        collectParamMoves live pending ps as moves' st2
  | _, _, moves, st => (moves, st)

private def allocEdges (f : Func VReg) (info : Info) (b nb : Nat)
    (edgesLen : Nat) (pending : Array (Loc × Loc)) :
    List (Edge VReg) → St → Res Unit
  | [], st => .ok () st
  | e :: rest, st =>
      let s := e.target
      match f.blocks[s]? with
      | none => .err s!"block {b}: edge to missing block {s}"
      | some target =>
          let unique := (info.preds[s]?.getD []).length == 1
          if !unique && edgesLen != 1 then
            .err s!"block {b}: critical edge to block {s}"
          else
            let live := info.liveIn[s]?.getD {}
            let (moves1, st1) := collectLiveMoves target.params pending live.toList #[] st
            let (moves2, st2) := collectParamMoves live pending target.params e.args moves1 st1
            let busy := regsOfLocs (pending.toList.map (·.2))
            match resolveMoves moves2 busy with
            | .error err => .err err
            | .ok es =>
                let st3 :=
                  if unique then
                    { st2 with head := st2.head.set! s es }
                  else
                    { st2 with edits := st2.edits.modify b fun a => a ++ es.map ((nb, ·)) }
                allocEdges f info b nb edgesLen pending rest st3

private def allocInsts (liveOutB : Std.HashSet VReg) (usesB : Std.HashMap VReg (Array Nat))
    (b nb : Nat) (block : Block VReg) :
    Nat → Nat → Array (Loc × Loc) → List IxCC.X86.GPR → Array (List Loc) → St →
    Res (Array (Loc × Loc))
  | 0, _, pending, _, _, st => .ok pending st
  | fuel + 1, i, pending, pendingRegs, locs, st =>
      let (ops, isMove) :=
        if h : i < block.body.size then
          (block.body[i].operands, match block.body[i] with | .move .. => true | _ => false)
        else
          (block.term.operands, false)
      match place ops isMove liveOutB usesB i st with
      | .err e => .err e
      | .ok (ls, loads, stores) st1 =>
          let lsRegs := regsOfLocs ls
          match resolveMoves pending (pendingRegs ++ lsRegs) with
          | .error e => .err e
          | .ok stored =>
              match resolveMoves loads lsRegs with
              | .error e => .err e
              | .ok loadedEs =>
                  let es := stored ++ loadedEs
                  let st2 := { st1 with edits := st1.edits.modify b fun a => a ++ es.map ((i, ·)) }
                  if i < nb then
                    allocInsts liveOutB usesB b nb block fuel (i + 1) stores lsRegs (locs.push ls) st2
                  else
                    let st3 := { st2 with locs := st2.locs.set! b locs, termLocs := st2.termLocs.set! b ls }
                    .ok stores st3

private def allocBlocks (f : Func VReg) (info : Info) (uses : Array (Std.HashMap VReg (Array Nat))) :
    List Label → St → Res Unit
  | [], st => .ok () st
  | b :: rest, st =>
      match f.blocks[b]? with
      | none => .err s!"missing block {b}"
      | some block =>
          let nb := block.body.size
          let liveOutB := info.liveOut[b]?.getD {}
          let usesB := uses[b]?.getD {}
          match allocInsts liveOutB usesB b nb block (nb + 1) 0 #[] [] #[] st with
          | .err e => .err e
          | .ok pending st1 =>
              let edges := block.term.edges
              match allocEdges f info b nb edges.length pending edges st1 with
              | .err e => .err e
              | .ok () st2 => allocBlocks f info uses rest st2

private def buildBlockOuts (st : St) : Nat → Nat → List BlockOut → List BlockOut
  | 0, _, acc => acc.reverse
  | fuel + 1, b, acc =>
      let bo : BlockOut :=
        { locs := (st.locs[b]?.getD #[]).toList
          termLocs := st.termLocs[b]?.getD []
          edits := ((st.head[b]?.getD #[]).map ((0, ·))).toList ++ (st.edits[b]?.getD #[]).toList
          cert := [] }
      buildBlockOuts st fuel (b + 1) (bo :: acc)

private def leafRegPool : Array IxCC.X86.GPR :=
  #[.rdi, .rsi, .rdx, .rcx, .r8, .r9, .r10, .r11]

private def collectVRegsList (ops : List (Operand VReg)) (acc : List VReg) : List VReg :=
  ops.foldl (fun xs o => if xs.contains o.v then xs else xs ++ [o.v]) acc

private def leafBlockCheck (b : Block VReg) (acc : List VReg) : Option (List VReg) :=
  if !b.params.isEmpty then none
  else
    let res := b.body.foldl (init := some acc) fun st? inst =>
      match st? with
      | none => none
      | some xs =>
        match inst with
        | .call .. => none
        | _ =>
          let ops := inst.operands
          let okOps := ops.all fun o =>
            match o.con with
            | .fixed _ => false
            | _ => true
          if !okOps then none
          else some (collectVRegsList ops xs)
    match res with
    | none => none
    | some xs =>
      match b.term with
      | .tail .. => none
      | _ =>
        let tops := b.term.operands
        let okTops := tops.all fun o =>
          match o.con with
          | .fixed r => r == .rax && o.kind == .use
          | _ => true
        if !okTops then none
        else some (collectVRegsList tops xs)

private def assignLeafHomes (params : List VReg) (allVs : List VReg) : Option (NatMap IxCC.X86.GPR) :=
  if params.length > 6 then none
  else
    let init : NatMap IxCC.X86.GPR × List IxCC.X86.GPR :=
      params.zipIdx.foldl (init := (.leaf, [])) fun (m, used) (v, i) =>
        match leafRegPool[i]? with
        | some r => (m.insert v r, r :: used)
        | none => (m, used)
    let remPool := leafRegPool.toList.filter fun r => !init.2.contains r
    let rec go : List VReg → List IxCC.X86.GPR → NatMap IxCC.X86.GPR → Option (NatMap IxCC.X86.GPR)
      | [], _, m => some m
      | v :: vs, pool, m =>
        if (m.get? v).isSome then go vs pool m
        else match pool with
          | [] => none
          | r :: rest => go vs rest (m.insert v r)
    go allVs remPool init.1

private def leafPlaceOps (homes : NatMap IxCC.X86.GPR) (i : Nat) (ops : List (Operand VReg)) :
    Option (List Loc × List (Nat × Edit)) :=
  let opsA := ops.toArray
  let tieInfo : Option (NatMap IxCC.X86.GPR × List (Nat × Edit)) :=
    ops.foldl (init := some (.leaf, [])) fun st? o =>
      match st? with
      | none => none
      | some (tm, eds) =>
        match o.kind, o.con with
        | .define, .reuse k =>
          match homes.get? o.v, opsA[k]? with
          | some rd, some uo =>
            match homes.get? uo.v with
            | some ru =>
              if (tm.get? k).isSome then none
              else
                let eds' := if rd == ru then eds else (i, Edit.move (.reg rd) (.reg ru)) :: eds
                some (tm.insert k rd, eds')
            | none => none
          | _, _ => none
        | _, .reuse _ => none
        | _, _ => some (tm, eds)
  match tieInfo with
  | none => none
  | some (tm, edsRev) =>
    let locsRes : Option (List Loc × List (Nat × Edit)) :=
      ops.zipIdx.foldl (init := some ([], edsRev)) fun acc? (o, j) =>
        match acc? with
        | none => none
        | some (ls, eds) =>
          match o.kind with
          | .use =>
            match o.con with
            | .fixed fr =>
              match homes.get? o.v with
              | none => none
              | some r =>
                let eds' := if fr == r then eds else (i, Edit.move (.reg fr) (.reg r)) :: eds
                some (Loc.reg fr :: ls, eds')
            | _ =>
              match tm.get? j with
              | some rd => some (Loc.reg rd :: ls, eds)
              | none => (homes.get? o.v).map fun r => (Loc.reg r :: ls, eds)
          | .define => (homes.get? o.v).map fun r => (Loc.reg r :: ls, eds)
    match locsRes with
    | none => none
    | some (locsRev, allEdsRev) => some (locsRev.reverse, allEdsRev.reverse)

private def leafAllocBlock (homes : NatMap IxCC.X86.GPR) (b : Block VReg) : Option BlockOut :=
  let bodyRes : Option (List (List Loc) × List (Nat × Edit)) :=
    b.body.toList.zipIdx.foldl (init := some ([], [])) fun st? (inst, i) =>
      match st? with
      | none => none
      | some (locsAcc, edsAcc) =>
        match leafPlaceOps homes i inst.operands with
        | none => none
        | some (ls, eds) => some (ls :: locsAcc, edsAcc ++ eds)
  match bodyRes with
  | none => none
  | some (locsRev, bodyEds) =>
    match leafPlaceOps homes b.body.size b.term.operands with
    | none => none
    | some (tlocs, termEds) =>
      some { locs := locsRev.reverse, termLocs := tlocs,
             edits := bodyEds ++ termEds, cert := [] }

/-- Zero-slot caller-saved register allocation for small leaf functions (crucially `cx_init`,
which initializes the stack-budget header field and must have an empty frame with no stack check). -/
private def tryLeafRegAlloc (f : Func VReg) : Option Output :=
  if f.blocks.isEmpty then none
  else
    let vsOpt := f.blocks.foldl (init := some f.params) fun acc? b =>
      match acc? with
      | none => none
      | some xs => leafBlockCheck b xs
    match vsOpt with
    | none => none
    | some allVs =>
      if allVs.length > leafRegPool.size then none
      else match assignLeafHomes f.params allVs with
        | none => none
        | some homes =>
          let blksOpt := f.blocks.toList.foldl (init := some []) fun acc? b =>
            match acc? with
            | none => none
            | some bs => (leafAllocBlock homes b).map (· :: bs)
          match blksOpt with
          | none => none
          | some bsRev => some { blocks := bsRev.reverse, numSlots := 0 }

/-- Clean first-order all-slots allocator (`Func VReg → Except String Output`). -/
def run (f : Func VReg) : Except String Output :=
  match tryLeafRegAlloc f with
  | some out =>
    match IxCC.Xv.Alloc.apply f out with
    | .ok _ => .ok out
    | .error _ => runAllSlots f
  | none => runAllSlots f
where
  runAllSlots (f : Func VReg) : Except String Output :=
    let n := f.blocks.size
    if n == 0 then .error "a function without blocks"
    else
      let info := analyse f
      if info.order.size != n then .error "unreachable blocks"
      else
        let uses := f.blocks.map usePositions
        let homes0 := initParamHomes f.params 0 .leaf
        let st0 : St :=
          { homes := homes0
            edits := Array.replicate n #[]
            head := Array.replicate n #[]
            locs := Array.replicate n #[]
            termLocs := Array.replicate n [] }
        let liveIn0 := info.liveIn[0]?.getD {}
        let (entryMoves, st1) := entryMovesLoop liveIn0 f.params 0 #[] st0
        match resolveMoves entryMoves [] with
        | .error e => .error e
        | .ok es =>
            let st2 := { st1 with head := st1.head.set! 0 es }
            match allocBlocks f info uses info.order.toList st2 with
            | .err e => .error e
            | .ok () stFinal =>
                .ok { blocks := buildBlockOuts stFinal n 0 [], numSlots := stFinal.nextSlot }

/-- Allocate and apply every function in `p` (`VProgram → Except String LProgram`). -/
def allocProgram (p : VProgram) : Except String LProgram :=
  let rec go : List (Func VReg) → Nat → List (Func Loc) → Except String (List (Func Loc))
    | [], _, acc => .ok acc.reverse
    | fn :: rest, fi, acc =>
        match run fn with
        | .error e => .error s!"alloc f{fi}: {e}"
        | .ok out =>
            match IxCC.Xv.Alloc.apply fn out with
            | .error e => .error s!"apply f{fi}: {e}"
            | .ok lfn => go rest (fi + 1) (lfn :: acc)
  match go p.funcs.toList 0 [] with
  | .error e => .error e
  | .ok funcs => .ok { funcs := funcs.toArray, main := p.main }

end IxCC.Bootstrap.SelfHost.AllSlotsClean
