import IxCC.Lir.Opt.Unroll
import IxCC.Lir.Opt.Sym
import IxCC.Lir.WellFormed

/-!
# Directly-verified diamond if-conversion (`Lir.Opt.IfConv`)

Converts unpredictable diamond branches `b → (armT, armF) → join` (with pure total
arm bodies and zero or more `brOvf → .fail res` or `br → .fail res` fail-guards,
e.g. `collatz`'s 50/50 even/odd step!) into branchless `select` (`cmov`) plus a
single predicated fail guard.

Arm-defined registers are shifted above `off = nextFreshVReg F` so speculative
execution of both arms never clobbers any register `< off` and creates zero
critical edges.

Soundness is proved directly via `Sem.Forward` in `IxCC.Lir.Proof.Opt.IfConv`
(`ifConvDiamondSite_sim : Sem.Sim Eq id`).
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (VReg Label FunId Width Ext Base Addr Arg Cond BinOp Ovf LimbOp
  Rhs Stmt Edge Term Block Func Program Word)

/-! ## Per-block dominating register availability (computed untrusted, verified decidably) -/

/-- All registers defined by block `blk` (params, body statements, terminator). -/
def blkDefRegs (blk : Block) : List VReg :=
  blk.params ++ blk.body.toList.flatMap (·.defs) ++ blk.term.defs

/-- Untrusted forward intersection dataflow computing registers guaranteed defined at each block entry. -/
def computeAvail (F : Func) : Array (List VReg) :=
  let n := F.blocks.size
  if n == 0 then #[]
  else
    let preds : Array (List Label) :=
      (List.range n).foldl (init := Array.replicate n []) fun acc u =>
        match F.blocks[u]? with
        | none => acc
        | some blk =>
            blk.term.edges.foldl (fun a e =>
              if e.target < n then a.set! e.target (u :: a[e.target]!) else a) acc
    let step (cur : Array (Option (List VReg))) : Array (Option (List VReg)) :=
      (List.range n).foldl (init := cur) fun acc u =>
        if u == 0 then acc
        else
          let pOuts := (preds[u]!).filterMap fun p =>
            match acc[p]?, F.blocks[p]? with
            | some (some avP), some pBlk =>
                some (avP ++ blkDefRegs pBlk)
            | _, _ => none
          match pOuts with
          | [] => acc
          | [onlyList] =>
              let (_, dedup) := onlyList.foldl (init := ((.leaf : Src.NatSet), ([] : List VReg))) fun (seen, out) x =>
                if seen.contains x then (seen, out) else (Src.NatSet.insert seen x, x :: out)
              acc.set! u (some dedup.reverse)
          | firstList :: rest =>
              let restSets := rest.map Src.NatSet.ofList
              let inter := firstList.filter fun x => restSets.all fun s => s.contains x
              let (_, dedup) := inter.foldl (init := ((.leaf : Src.NatSet), ([] : List VReg))) fun (seen, out) x =>
                if seen.contains x then (seen, out) else (Src.NatSet.insert seen x, x :: out)
              acc.set! u (some dedup.reverse)
    let init : Array (Option (List VReg)) := (Array.replicate n none).set! 0 (some F.params)
    let rec fixLoop : Nat → Array (Option (List VReg)) → Array (Option (List VReg))
      | 0, cur => cur
      | fuel + 1, cur =>
          let nxt := step cur
          if nxt == cur then cur else fixLoop fuel nxt
    let final := fixLoop 10 init
    final.map fun o => o.getD []

/-- Decidable certificate check: every register in `avail[u]` is guaranteed defined on every
path from function entry `0` to block `u`. -/
def checkAvailMap (F : Func) (avail : Array (List VReg)) : Bool :=
  let n := F.blocks.size
  avail.size == n &&
  (match F.blocks[0]? with | some b0 => b0.params.isEmpty | none => false) &&
  (let fp := Src.NatSet.ofList F.params
   (avail.getD 0 []).all fun x => fp.contains x) &&
  (List.range n).all fun u =>
    match F.blocks[u]? with
    | none => false
    | some blk =>
        let outU := Src.NatSet.ofList (avail.getD u [] ++ blkDefRegs blk)
        blk.term.edges.all fun e =>
          match avail[e.target]? with
          | none => false
          | some avT => avT.all fun x => outU.contains x

/-! ## Extracting straight-line / fail-guarded diamond arms -/

/-- A fail-guard terminator at an intermediate block of a diamond arm: either an overflow
check `brOvf o x a b -> ok, fail(res)` or a branch-to-fail check `br c w a b -> fail(res), ok`
(normalized so `c.holds w a b = true` is the failing condition). -/
inductive ArmGuard where
  | ovf (o : Ovf) (x : VReg) (a b : Arg) (res : Sem.Resource)
  | brFail (c : Cond) (w : Width) (a b : Arg) (res : Sem.Resource)
  deriving DecidableEq, Repr, Inhabited

def ArmGuard.res : ArmGuard → Sem.Resource
  | .ovf _ _ _ _ r => r
  | .brFail _ _ _ _ r => r

def ArmGuard.uses : ArmGuard → List VReg
  | .ovf _ _ a b _ => a.uses ++ b.uses
  | .brFail _ _ a b _ => a.uses ++ b.uses

def ArmGuard.def? : ArmGuard → Option VReg
  | .ovf _ x _ _ _ => some x
  | .brFail _ _ _ _ _ => none

/-- One block in a linear diamond arm (either intermediate fail-guard or final `.jump join`). -/
structure ArmStep where
  label : Label
  body : List Stmt
  guard? : Option ArmGuard
  deriving DecidableEq, Repr, Inhabited

/-- A validated linear arm from entry label to `join` with final jump arguments `joinArgs`. -/
structure DiamondArm where
  steps : List ArmStep
  join : Label
  joinArgs : List Arg
  deriving DecidableEq, Repr, Inhabited

/-- Collect all labels visited by an arm. -/
def DiamondArm.labels (arm : DiamondArm) : List Label :=
  arm.steps.map (·.label)

/-- Collect all virtual registers defined by an arm's statements and `brOvf` results. -/
def DiamondArm.defs (arm : DiamondArm) : Src.NatSet :=
  arm.steps.foldl (init := .leaf) fun acc st =>
    let acc1 := st.body.foldl (fun s stmt => stmt.defs.foldl (fun a x => a.insert x) s) acc
    match st.guard?.bind ArmGuard.def? with
    | some x => acc1.insert x
    | none => acc1

/-- Whether an arm contains any fail-guards, returning the common `.fail` resource if uniform. -/
def DiamondArm.failRes? (arm : DiamondArm) : Option Sem.Resource :=
  arm.steps.findSome? fun st => st.guard?.map ArmGuard.res

/-- Check whether every statement in an arm is pure and total (never traps, reads/writes memory,
or calls), and every register in `armDefs` is defined before use inside the arm. -/
def checkArmPure (arm : DiamondArm) (armDefs : Src.NatSet) : Bool :=
  let rec go (av : Src.NatSet) : List ArmStep → Bool
    | [] => arm.joinArgs.all fun a => a.uses.all fun x => !armDefs.contains x || av.contains x
    | st :: rest =>
        if !st.body.all isHoistableStmt then false
        else match checkStmtsAvail armDefs av st.body with
        | none => false
        | some av1 =>
            match st.guard? with
            | none => go av1 rest
            | some g =>
                if g.uses.all (fun u => !armDefs.contains u || av1.contains u) then
                  let av2 := match g.def? with | some x => av1.insert x | none => av1
                  go av2 rest
                else false
  go .leaf arm.steps

/-- Untrusted extractor: follow a chain of 0-param blocks starting at `start` (up to `fuel` steps)
where every intermediate block ends in a `brOvf` or `br` fail-guard to `.fail res`,
terminating at `.jump ⟨join, joinArgs⟩`. -/
def extractDiamondArm (F : Func) (origB minLbl : Label) : Nat → Label → Option DiamondArm
  | 0, _ => none
  | fuel + 1, l =>
      if l ≤ minLbl then none
      else match F.blocks[l]? with
      | none => none
      | some blk =>
          if !blk.params.isEmpty then none
          else match blk.term with
          | .jump e =>
              if e.target ≤ origB || l < e.target then
                some { steps := [{ label := l, body := blk.body.toList, guard? := none }]
                       join := e.target
                       joinArgs := e.args }
              else none
          | .brOvf o x a b okEdge ovfEdge =>
              if !okEdge.args.isEmpty then none
              else match failEdgeResource? F ovfEdge with
              | none => none
              | some res =>
                  match extractDiamondArm F origB l fuel okEdge.target with
                  | none => none
                  | some tail =>
                      some { tail with
                        steps := { label := l, body := blk.body.toList,
                                   guard? := some (.ovf o x a b res) } :: tail.steps }
          | .br c w a b eT eF =>
              match failEdgeResource? F eT with
              | some res =>
                  if !eF.args.isEmpty then none
                  else match extractDiamondArm F origB l fuel eF.target with
                  | none => none
                  | some tail =>
                      some { tail with
                        steps := { label := l, body := blk.body.toList,
                                   guard? := some (.brFail c w a b res) } :: tail.steps }
              | none =>
                  match failEdgeResource? F eF with
                  | some res =>
                      if !eT.args.isEmpty then none
                      else match extractDiamondArm F origB l fuel eT.target with
                      | none => none
                      | some tail =>
                          some { tail with
                            steps := { label := l, body := blk.body.toList,
                                       guard? := some (.brFail (condNegate c) w a b res) } :: tail.steps }
                  | none => none
          | _ => none

/-- Verify that an extracted `DiamondArm` faithfully matches `F`'s actual blocks starting at `start`,
with strictly increasing labels and clock-compatible exit (`join ≤ b ∨ last < join`), and uniform `.fail` resource `commonRes?`. -/
def verifyArmMatches (F : Func) (b start join : Label) (commonRes? : Option Sem.Resource)
    (arm : DiamondArm) : Bool :=
  let rec go (cur : Label) : List ArmStep → Bool
    | [] => false
    | [st] =>
        st.label == cur &&
        decide (join ≤ b || cur < join) &&
        st.guard?.isNone &&
        match F.blocks[cur]? with
        | none => false
        | some blk =>
            blk.params.isEmpty &&
            blk.body.toList == st.body &&
            blk.term == .jump { target := join, args := arm.joinArgs }
    | st :: next :: rest =>
        st.label == cur &&
        decide (cur < next.label) &&
        match st.guard?, F.blocks[cur]? with
        | some (.ovf o x oa ob res), some blk =>
            (match commonRes? with | some r0 => res == r0 | none => false) &&
            blk.params.isEmpty &&
            blk.body.toList == st.body &&
            match blk.term with
            | .brOvf o' x' oa' ob' okEdge ovfEdge =>
                o' == o && x' == x && oa' == oa && ob' == ob &&
                okEdge == { target := next.label, args := [] } &&
                failEdgeResource? F ovfEdge == some res &&
                go next.label (next :: rest)
            | _ => false
        | some (.brFail c w oa ob res), some blk =>
            (match commonRes? with | some r0 => res == r0 | none => false) &&
            blk.params.isEmpty &&
            blk.body.toList == st.body &&
            match blk.term with
            | .br c' w' oa' ob' eT eF =>
                w' == w && oa' == oa && ob' == ob &&
                ((c' == c && eF == { target := next.label, args := [] } &&
                  failEdgeResource? F eT == some res) ||
                 (c' == condNegate c && eT == { target := next.label, args := [] } &&
                  failEdgeResource? F eF == some res)) &&
                go next.label (next :: rest)
            | _ => false
        | _, _ => false
  arm.join == join && go start arm.steps

/-- `ifConvDiamondOk` given the registers available at each block entry (`computeAvail F`). -/
def ifConvDiamondOkWith (avail : Array (List VReg)) (F : Func) (b : Label) (armT armF : DiamondArm)
    (off : VReg) : Bool :=
  match F.blocks[b]? with
  | none => false
  | some blk =>
      match blk.term with
      | .br _ _ a bArg eT eF =>
          let join := armT.join
          let n := F.blocks.size
          let commonRes? := armT.failRes?.orElse fun _ => armF.failRes?
          let armTDefs := armT.defs
          let armFDefs := armF.defs
          let tLbls := Src.NatSet.ofList armT.labels
          let fLbls := Src.NatSet.ofList armF.labels
          let bNoOverlap := !tLbls.contains b && !fLbls.contains b &&
            !tLbls.contains join && !fLbls.contains join &&
            armT.labels.all (fun l => !fLbls.contains l)
          let guaranteedList : List VReg :=
            avail.getD b [] ++ F.params ++ blk.params ++
            blk.body.toList.flatMap (fun s => s.uses ++ s.defs) ++
            a.uses ++ bArg.uses
          let guaranteedDef : Src.NatSet := Src.NatSet.ofList guaranteedList
          let guarDisjoint : Bool :=
            guaranteedList.all fun x => decide (x < off) && !armTDefs.contains x && !armFDefs.contains x
          let joinAvailOk : Bool :=
            (avail.getD join []).all fun x => guaranteedDef.contains x
          let armOuterUsesOk (arm : DiamondArm) (armDefs : Src.NatSet) : Bool :=
            arm.steps.all fun st =>
              st.body.all (fun s => s.uses.all fun x => armDefs.contains x || guaranteedDef.contains x) &&
              match st.guard? with
              | none => true
              | some g =>
                  g.uses.all fun x => armDefs.contains x || guaranteedDef.contains x
          let diffJoinArgsOk : Bool :=
            (armT.joinArgs.zip armF.joinArgs).all fun (at_, af_) =>
              let at' := loopMapArg armTDefs off 1 at_
              let af' := loopMapArg armFDefs off 2 af_
              if at' == af' then true
              else
                at_.uses.all (fun x => armTDefs.contains x || guaranteedDef.contains x) &&
                af_.uses.all (fun x => armFDefs.contains x || guaranteedDef.contains x)
          checkAvailMap F avail &&
          (b != 0 || blk.params.isEmpty) &&
          decide (b < eT.target) &&
          decide (b < eF.target) &&
          decide (join < n) &&
          eT.args.isEmpty &&
          eF.args.isEmpty &&
          armT.join == armF.join &&
          armT.joinArgs.length == armF.joinArgs.length &&
          (match F.blocks[join]? with
           | some jBlk => armT.joinArgs.length == jBlk.params.length
           | none => false) &&
          bNoOverlap &&
          guarDisjoint &&
          joinAvailOk &&
          funcRegsLt F off &&
          verifyArmMatches F b eT.target join commonRes? armT &&
          verifyArmMatches F b eF.target join commonRes? armF &&
          checkArmPure armT armTDefs &&
          checkArmPure armF armFDefs &&
          armOuterUsesOk armT armTDefs &&
          armOuterUsesOk armF armFDefs &&
          diffJoinArgsOk &&
          -- No block outside `armT` (resp. `armF`) uses `armTDefs` (resp. `armFDefs`),
          -- and no block other than `b` enters `armT` or `armF` from outside
          (List.range n).all fun u =>
            match F.blocks[u]? with
            | none => false
            | some uBlk =>
                let uUses := uBlk.body.toList.flatMap (·.uses) ++ uBlk.term.uses ++ uBlk.term.edgeUses
                let noOutsideEnter :=
                  if u == b then true
                  else uBlk.term.edges.all fun e =>
                    (tLbls.contains u || !tLbls.contains e.target) &&
                    (fLbls.contains u || !fLbls.contains e.target)
                noOutsideEnter &&
                (tLbls.contains u || uUses.all fun x => !armTDefs.contains x) &&
                (fLbls.contains u || uUses.all fun x => !armFDefs.contains x)
      | _ => false

/-- Decidable soundness check for diamond if-conversion at block `b` with arms `armT, armF`. -/
def ifConvDiamondOk (F : Func) (b : Label) (armT armF : DiamondArm) (off : VReg) : Bool :=
  ifConvDiamondOkWith (computeAvail F) F b armT armF off

/-! ## Emitting speculative arm statements + branchless `select` + predicated guard -/

/-- Emit a pure total limb operation computing `(x, flag)` where `flag ≠ 0 ↔ (o.eval a b).2 = true`. -/
def emitOvfLimb (o : Ovf) (x flag : VReg) (a b : Arg) : Stmt :=
  match o with
  | .addC => .limb x flag (.addCarry64 a b (.imm 0))
  | .subB => .limb x flag (.subBorrow64 a b (.imm 0))
  | .mulOvf => .limb x flag (.mulWide64 a b)

/-- Emit a single pure total statement for a fail-guard `g`, writing its nonzero-on-fail flag
to `fReg` (and for `.ovf`, writing the primary arithmetic result to shifted `x'`). -/
def emitGuardStmt (armDefs : Src.NatSet) (off shiftMul : Nat) (fReg : VReg) : ArmGuard → Stmt
  | .ovf o x oa ob _ =>
      emitOvfLimb o (loopMapReg armDefs off shiftMul x) fReg
        (loopMapArg armDefs off shiftMul oa) (loopMapArg armDefs off shiftMul ob)
  | .brFail c w oa ob _ =>
      .assign fReg (.test c w (loopMapArg armDefs off shiftMul oa) (loopMapArg armDefs off shiftMul ob))

/-- Emit all statements of `arm` shifted by `shiftMul * off`, accumulating the bitwise-OR of all
fail-guard flags into a single `Arg` (`.imm 0` if the arm has no fail-guards). -/
def emitSpeculativeArm (armDefs : Src.NatSet) (off shiftMul : Nat) (arm : DiamondArm)
    (flagBase : VReg) : List Stmt × Arg × VReg :=
  arm.steps.foldl (init := ([], Arg.imm 0, flagBase)) fun (acc, curFlag, nextReg) st =>
    let bodyShifted := st.body.map (loopMapStmt armDefs off shiftMul)
    match st.guard? with
    | none => (acc ++ bodyShifted, curFlag, nextReg)
    | some g =>
        let fReg := nextReg
        let gSt := emitGuardStmt armDefs off shiftMul fReg g
        match curFlag with
        | .imm 0 =>
            (acc ++ bodyShifted ++ [gSt], .v fReg, nextReg + 1)
        | _ =>
            let orReg := nextReg + 1
            let orSt := Stmt.assign orReg (.bin .or .w64 curFlag (.v fReg))
            (acc ++ bodyShifted ++ [gSt, orSt], .v orReg, nextReg + 2)

/-- Select-merge fold step for one join parameter pair `(at_, af_)`: collapses identical arms
and constant-condition `select`s directly without emitting a `.select` statement. -/
def selStep (c : Cond) (w : Width) (a bArg : Arg)
    (acc : List Stmt × List Arg × VReg) (pair : Arg × Arg) : List Stmt × List Arg × VReg :=
  let (ss, out, fr) := acc
  let (at_, af_) := pair
  if at_ == af_ then (ss, at_ :: out, fr)
  else match a, bArg with
    | .imm va, .imm vb => (ss, (if c.holds w va vb then at_ else af_) :: out, fr)
    | _, _ => (ss ++ [.assign fr (.select c w a bArg at_ af_)], .v fr :: out, fr + 1)

/-- Build the if-converted function for validated diamond `(b, armT, armF)`. -/
def buildIfConvFunc (F : Func) (b : Label) (armT armF : DiamondArm) (off : VReg) : Func :=
  let blk := F.blocks[b]!
  match blk.term with
  | .br c w a bArg _ _ =>
      let join := armT.join
      let armTDefs := armT.defs
      let armFDefs := armF.defs
      -- Shift armT defs by `1 * off`, armF defs by `2 * off`, and allocate flags/selects at `3 * off + ...`
      let (stmtsT, flagT, fr1) := emitSpeculativeArm armTDefs off 1 armT (3 * off)
      let (stmtsF, flagF, fr2) := emitSpeculativeArm armFDefs off 2 armF fr1
      let argsT := armT.joinArgs.map (loopMapArg armTDefs off 1)
      let argsF := armF.joinArgs.map (loopMapArg armFDefs off 2)
      let (selStmts, selArgsRev, fr3) : List Stmt × List Arg × VReg :=
        (argsT.zip argsF).foldl (selStep c w a bArg) ([], [], fr2)
      let selArgs := selArgsRev.reverse
      let commonRes? := armT.failRes?.orElse fun _ => armF.failRes?
      match commonRes? with
      | none =>
          -- Shape 1: pure total diamond — zero extra blocks needed!
          let blk' : Block :=
            { blk with
              body := (blk.body.toList ++ stmtsT ++ stmtsF ++ selStmts).toArray
              term := .jump { target := join, args := selArgs } }
          { F with blocks := F.blocks.set! b blk' }
      | some res =>
          -- Shape 2: predicated `.fail res` guard + 0-stmt forward hop to `join + 1`!
          let predReg := fr3
          let predStmt := Stmt.assign predReg (.select c w a bArg flagT flagF)
          let cut := b + 1
          let n := F.blocks.size
          let hopLbl := cut
          let failLbl := n + 1
          let blk' : Block :=
            { blk with
              body := (blk.body.toList ++ stmtsT ++ stmtsF ++ selStmts ++ [predStmt]).toArray
              term := .br .ne .w64 (.v predReg) (.imm 0)
                { target := failLbl, args := [] }
                { target := hopLbl, args := [] } }
          let remapLbl (l : Label) : Label := if l < cut then l else l + 1
          let hopBlk : Block :=
            { params := []
              body := #[]
              term := .jump { target := remapLbl join, args := selArgs }
              cold := blk.cold }
          let failBlk : Block := { params := [], body := #[], term := .fail res, cold := true }
          let remapBlk (blk0 : Block) : Block :=
            { blk0 with term := blk0.term.setEdges (blk0.term.edges.map fun (e : Edge) => { e with target := remapLbl e.target }) }
          let before := (List.range b).map fun i => remapBlk F.blocks[i]!
          let after := (List.range (n - cut)).map fun d => remapBlk F.blocks[cut + d]!
          { F with blocks := (before ++ [blk', hopBlk] ++ after ++ [failBlk]).toArray }
  | _ => F

/-- Apply diamond if-conversion at `(fi, b)` if all soundness preconditions hold, with `avail F` as
the registers available at each block entry of the function `F` at `fi` (checked by
`checkAvailMap` inside `ifConvDiamondOkWith`). -/
def ifConvDiamondSiteWith (avail : Func → Array (List VReg)) (p : Program) (fi : FunId) (b : Label) :
    Option Program :=
  match p.funcs[fi]? with
  | none => none
  | some F =>
      match F.blocks[b]? with
      | none => none
      | some blk =>
          match blk.term with
          | .br _ _ _ _ eT eF =>
              match extractDiamondArm F b b 5 eT.target, extractDiamondArm F b b 5 eF.target with
              | some armT, some armF =>
                  let off := nextFreshVReg F
                  if ifConvDiamondOkWith (avail F) F b armT armF off then
                    let F' := buildIfConvFunc F b armT armF off
                    some { p with funcs := p.funcs.set! fi F' }
                  else none
              | _, _ => none
          | _ => none

/-- Apply diamond if-conversion at `(fi, b)` if all soundness preconditions hold, computing the
available registers (`computeAvail`). -/
def ifConvDiamondSite (p : Program) (fi : FunId) (b : Label) : Option Program :=
  ifConvDiamondSiteWith computeAvail p fi b

/-- Checked single-site diamond if-conversion preserving `WellFormed`. -/
def ifConvDiamondSiteChecked (p : Program) (fi : FunId) (b : Label) : Program × Bool :=
  match ifConvDiamondSite p fi b with
  | none => (p, false)
  | some q => if !p.wellFormed || q.wellFormed then (q, true) else (p, false)

/-! ## Heuristic site picker (hot small diamonds inside loops) -/

/-- Find a small pure/fail-guarded diamond branch inside a loop of `F` suitable for
branchless if-conversion (including multi-parameter joins and narrow `.w8`/`.w16`/`.w32`/`.w64`
pure ALU diamonds in loop functions up to 1024 blocks). -/
def findIfConvDiamondSite (F : Func) : Option Label :=
  let n := F.blocks.size
  if n < 4 || n > 1024 then none
  else
    let armHasMul (arm : DiamondArm) : Bool :=
      arm.steps.any fun st =>
        st.body.any (fun | .assign _ (.bin .mul ..) | .limb _ _ (.mulWide64 ..) => true | _ => false) ||
        match st.guard? with | some (.ovf .mulOvf ..) => true | _ => false
    let armAllHoistable (arm : DiamondArm) : Bool :=
      arm.steps.all fun st => st.body.all isHoistableStmt
    -- O(n) pre-filter before computing dominators / `computeAvail`: collect only small pure
    -- non-cold diamond branches so functions without candidates cost zero dataflow work.
    let cands : List (Label × DiamondArm × DiamondArm) :=
      (List.range n).filterMap fun b =>
        match F.blocks[b]? with
        | none => none
        | some blk =>
            if blk.cold then none
            else match blk.term with
            | .br _ _ _ _ eT eF =>
                if !eT.args.isEmpty || !eF.args.isEmpty || !(b < eT.target) || !(b < eF.target) then none
                else match extractDiamondArm F b b 5 eT.target, extractDiamondArm F b b 5 eF.target with
                | some armT, some armF =>
                    if armT.join != armF.join then none
                    else
                      let stT := armT.steps.foldl (fun acc s => acc + s.body.length) 0
                      let stF := armF.steps.foldl (fun acc s => acc + s.body.length) 0
                      -- Keep diamonds small and non-trivial (≤ 10 stmts total, differing join args),
                      -- and never serialize an asymmetric constant-reset vs multiply diamond where a
                      -- predictable reset branch breaks a loop-carried multiply latency chain.
                      if stT + stF ≤ 10 && armT.steps.length ≤ 4 && armF.steps.length ≤ 4 &&
                         !((stT == 0 && armHasMul armF) || (stF == 0 && armHasMul armT)) &&
                         !armT.joinArgs.isEmpty && armT.joinArgs != armF.joinArgs &&
                         armAllHoistable armT && armAllHoistable armF then
                        some (b, armT, armF)
                      else none
                | _, _ => none
            | _ => none
    if cands.isEmpty then none
    else
      let doms := F.dominators
      let preds := F.preds
      let inLoop : Src.NatSet := (List.range n).foldl (init := .leaf) fun acc h =>
        if h == 0 then acc
        else
          let backSrcs := (preds[h]!).filter fun b => Lir.Func.dominates doms h b
          if backSrcs.isEmpty then acc
          else
            let ns := naturalLoopNodes n preds h backSrcs
            (List.range n).foldl (init := acc) fun s x =>
              if ns.contains x then Src.NatSet.insert s x else s
      let loopCands := cands.filter fun (b, _, _) => inLoop.contains b
      if loopCands.isEmpty then none
      else
        let off := nextFreshVReg F
        let emptyAvail := Array.replicate n ([] : List VReg)
        match loopCands.findSome? fun (b, armT, armF) =>
            if ifConvDiamondOkWith emptyAvail F b armT armF off then some b else none with
        | some b => some b
        | none =>
            let avail := computeAvail F
            loopCands.findSome? fun (b, armT, armF) =>
              if ifConvDiamondOkWith avail F b armT armF off then some b else none

end IxCC.Lir.Opt
