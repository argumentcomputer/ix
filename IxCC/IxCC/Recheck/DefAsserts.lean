import IxCC.Recheck.Run
import IxCC.Recheck.Rc.Replay
import IxCC.Src.KernelFront.Reading
import IxCC.Recheck.Proof.UnboxedCheck

/-! # `EM-0`: Certified enforcement of Ixon v5 `DefAsserts` in `Recheck`

Ixon v5 definitions carry three compiler-checked resource assertions
(`_root_.Ixon.DefAsserts`):

* **`@[no_rc]`** (`alloc = .noRc` or `.noAlloc`): no reference-counting
  operations (`inc`, `dec`, RC markers, or calls to RC runtime procedures)
  anywhere in the transitive call graph `Reach(f)`.
* **`@[no_alloc]`** (`alloc = .noAlloc`): implies `@[no_rc]`, plus no dynamic
  heap allocation (`Own.Rhs.alloc` with `arity > 0`, `Lir.Term.fail .heap`,
  bump-pointer stores to `ctx + Rt.bumpOff`, or calls to RC allocation
  procedures) anywhere in `Reach(f)`.
* **`@[bounded_stack]`** (`boundedStack = true`): a certified `StackWitness`
  (`B : Src.NatMap Nat`) over `Reach(f)` using the checked `FrameLayout` sizes
  such that for every `g ∈ Reach(f)`:
  - `l(g).size + 8 ≤ B(g)` (accounting for the 8-byte pushed return address),
  - for every non-tail call `g →_call h`, `l(g).size + 8 + B(h) ≤ B(g)`,
  - for every tail call `g →_tail h`, `B(h) ≤ B(g)`.

Because `l(g).size + 8 ≥ 8 > 0`, any valid `StackWitness` mathematically
precludes all non-tail call cycles (direct, mutual, or mixed tail/non-tail)
in `Reach(f)` (`stackWitness_no_nontail_cycle`) while accepting pure tail
recursion (such as `gcd` or mutual `even`/`odd`), and yields a formal upper
bound `B(f)` on total active frame bytes along every dynamic call stack
starting from `f` (`stackWitness_depth_bound`).

The checker is written in kernel-evaluable style (`D17`: structural recursion
on lists/fuel and `Src.NatMap`/`NatSet`) and exposes standalone entry points
for both `Recheck.Artifact` and `Recheck.RcReplay.Artifact` (taking decoded
`DefAsserts` either directly as a `Src.NatMap` or via `KernelFront.Reading`). -/

set_option autoImplicit false

namespace IxCC.Recheck.DefAsserts

open IxCC.Src (CId NatMap NatSet)

/-! ## Mapping compiled globals back to source constants -/

export Own.Plain.CopyGate (gkeyOrigin? keyAsserts allocRank assertsLe)

/-- How a refusal names a global with key `k`: `constant <c>` for its source constant `c` (the
CLI replaces this with the constant's name and address), else `fallback`. -/
def keyLabel (k : Key.GKey) (fallback : String) : String :=
  match gkeyOrigin? k with
  | some c => s!"constant {c}"
  | none => fallback

/-- Look up the Ixon v5 `DefAsserts` governing `Cfg.Fun` `fd`. -/
def funAsserts (asserts : NatMap _root_.Ixon.DefAsserts) (fd : Cfg.Fun) :
    _root_.Ixon.DefAsserts :=
  keyAsserts asserts fd.key

/-- The copy gate `Lir.Opt.run` takes, for a Lir program of `n` functions whose first ones are
those of `cfg` under the same ids (the functions after them, runtime procedures, carry no
assertions): each function of an asserted constant may not be copied into a function whose
assertions do not subsume its own (`assertsLe`). Empty when no function is asserted. -/
def lirCopyDeny (asserts : NatMap _root_.Ixon.DefAsserts) (cfg : Cfg.Program) (n : Nat) :
    Lir.Opt.CopyDeny :=
  let assertsOf (h : Nat) : _root_.Ixon.DefAsserts :=
    match cfg.fun? h with
    | some hd => funAsserts asserts hd
    | none => {}
  cfg.funList.foldl (fun D (g, gd) =>
    let a := funAsserts asserts gd
    if a == ({} : _root_.Ixon.DefAsserts) then D
    else D.insert g ((List.range n).foldl
      (fun s h => if assertsLe a (assertsOf h) then s else s.insert h) .leaf)) .leaf

/-! ## Pre-ANF reachability & inline-preservation checks (`H-7`) -/

mutual

/-- Direct global references in a pre-ANF `Lam.Term` (`D17` structural). -/
def lamTermRefs : Lam.Term → List Lam.GlobalId
  | .glob g => [g]
  | .lam _ _ b | .tick b | .proj _ _ b => lamTermRefs b
  | .app f a _ | .letE _ f a => lamTermRefs f ++ lamTermRefs a
  | .con _ fs | .prim _ fs => lamTermListRefs fs
  | .case s alts d => lamTermRefs s ++ lamAltRefs alts ++ lamOptRefs d
  | .var _ | .lit _ | .box | .trap => []
  termination_by structural t => t

def lamTermListRefs : List Lam.Term → List Lam.GlobalId
  | [] => []
  | t :: ts => lamTermRefs t ++ lamTermListRefs ts
  termination_by structural ts => ts

def lamAltRefs : List Lam.Alt → List Lam.GlobalId
  | [] => []
  | .mk _ _ b :: as => lamTermRefs b ++ lamAltRefs as
  termination_by structural as => as

def lamOptRefs : Option Lam.Term → List Lam.GlobalId
  | none => []
  | some t => lamTermRefs t
  termination_by structural o => o

end

/-- Enqueue each `GlobalId` in `gs` into `todo` at most once, tracking membership in `queued`. -/
def lamReachEnqueue :
    List Lam.GlobalId → NatSet → List Lam.GlobalId → NatSet × List Lam.GlobalId
  | [], queued, todo => (queued, todo)
  | h :: hs, queued, todo =>
    if queued.contains h then lamReachEnqueue hs queued todo
    else lamReachEnqueue hs (queued.insert h) (h :: todo)

/-- Worklist reachability from `L.roots` in pre-ANF `Lam.Program` (`D17` fuel-bounded).
Every `GlobalId` enters `queued` and `todo` at most once, so `L.size + 1` steps suffice. -/
def lamReachLoop (L : Lam.Program) :
    Nat → List Lam.GlobalId → NatSet → List Lam.GlobalId → Option (List Lam.GlobalId)
  | 0, _ :: _, _, _ => none
  | _, [], _, acc => some acc
  | fuel + 1, g :: todo, queued, acc =>
    match L.global? g with
    | none => none
    | some gd =>
      let (queued', todo') := lamReachEnqueue (lamTermRefs gd.body) queued todo
      lamReachLoop L fuel todo' queued' (g :: acc)

/-- Compute all globals reachable from `L.roots` in pre-ANF `Lam.Program`. -/
def lamReachable (L : Lam.Program) : Option (List Lam.GlobalId) :=
  let (queued0, todo0) := lamReachEnqueue L.roots .leaf []
  lamReachLoop L (L.size + L.globals.toList.length + 1) todo0 queued0 []

/-- Whether an Ixon v5 `BinderMode` carries an enforced written contract
(`@borrowed` or `@unique`). -/
def hasWrittenBinder (m : Ixon.V3.BinderMode) : Bool :=
  m.isBorrowed || m.isUnique

/-- Whether source constant `c` carries any written `@borrowed`/`@unique`
parameter contract or `@unique` result contract (`srcConstContracts` / `srcKeyResult`). -/
def constHasWrittenContract (src : Src.Program) (c : CId) : Bool :=
  (Own.Plain.srcKeyResult src (.const c [])).isUnique ||
  (Own.Plain.srcConstContracts src c).any hasWrittenBinder

/-- Collect all source `CId`s in `src.consts` carrying a written `@borrowed` or
`@unique` parameter/result contract (`D17` structural, zero `HashMap`). -/
def writtenContractOrigins (src : Src.Program) : NatSet :=
  NatSet.ofList <|
    src.consts.toList.filterMap fun (c, _) =>
      if constHasWrittenContract src c then some c else none

/-- Whether a pre-ANF `Lam.Term`'s leading λ-telescope carries a written `@borrowed`
or `@unique` binder contract (`D17` structural). -/
def lamLeadingHasWrittenContract : Lam.Term → Bool
  | .lam _ c b => hasWrittenBinder c || lamLeadingHasWrittenContract b
  | _ => false
  termination_by structural t => t

/-- Whether a pre-ANF `Lam.Global` directly carries a written `@borrowed`/`@unique`
parameter or `@unique` result contract. -/
def lamGlobalHasWrittenContract (gd : Lam.Global) : Bool :=
  gd.result.isUnique || lamLeadingHasWrittenContract gd.body

/-- Whether any global in `L` directly carries a written contract. -/
def lamHasWrittenContracts (L : Lam.Program) : Bool :=
  L.globals.toList.any fun (_, gd) => lamGlobalHasWrittenContract gd

/-- Whether a `Lam.Global` is protected by a written contract (either directly on `gd`
or via its non-`.lam` originating `Src.CId` in `writtenOrigins`). -/
def lamGlobalProtectedWritten (writtenOrigins : NatSet) (gd : Lam.Global) : Bool :=
  lamGlobalHasWrittenContract gd ||
  match gd.key with
  | .lam .. => false
  | _ =>
    match gkeyOrigin? gd.key with
    | some c => writtenOrigins.contains c
    | none => false

/-- Whether an `Anf.GDef` directly carries a written `@borrowed`/`@unique`
parameter or `@unique` result contract. -/
def anfGlobalDirectWritten (gd : Anf.GDef) : Bool :=
  gd.result.isUnique || gd.ps.any hasWrittenBinder

/-- Whether an `Anf.GDef` is protected by a written contract (either directly on `gd`,
including lifted `.lam` functions, or via its non-`.lam` originating `Src.CId` in
`writtenOrigins`). -/
def anfGlobalProtectedWritten (writtenOrigins : NatSet) (gd : Anf.GDef) : Bool :=
  anfGlobalDirectWritten gd ||
  match gd.key with
  | .lam .. => false
  | _ =>
    match gkeyOrigin? gd.key with
    | some c => writtenOrigins.contains c
    | none => false

/-- Whether inlining `calleeGd` into `callerKey` is forbidden to protect written
`@borrowed`/`@unique` contracts:
- a lifted `.lam` carrying its own written contract is never inlined (even same-origin);
- any other global carrying a written contract (directly or via `writtenOrigins`) is
  never inlined cross-origin (or when its origin is unknown). -/
def writtenInlineForbidden (writtenOrigins : NatSet) (callerKey : Key.GKey)
    (calleeGd : Anf.GDef) : Bool :=
  match calleeGd.key with
  | .lam .. => anfGlobalDirectWritten calleeGd
  | _ =>
    anfGlobalProtectedWritten writtenOrigins calleeGd &&
      match gkeyOrigin? calleeGd.key with
      | none => true
      | some c => gkeyOrigin? callerKey != some c

/-- Reject inlining any callee with non-default `DefAsserts` into a caller whose
`DefAsserts` do not subsume the callee's, and reject any forbidden inlining of a
callee carrying written `@borrowed`/`@unique` contracts (`D17` structural). -/
def checkInlineRoundCallees (asserts : NatMap _root_.Ixon.DefAsserts)
    (writtenOrigins : NatSet) (P : Anf.Program)
    (callerId : Anf.GlobalId) (callerKey : Key.GKey) (callerA : _root_.Ixon.DefAsserts) :
    List Anf.GlobalId → Except Err Unit
  | [] => pure ()
  | calleeId :: rest => do
    match P.global? calleeId with
    | some gd =>
      let calleeA := keyAsserts asserts gd.key
      let callee := keyLabel gd.key s!"global {calleeId}"
      let caller := keyLabel callerKey s!"global {callerId}"
      if calleeA != ({} : _root_.Ixon.DefAsserts) && !assertsLe calleeA callerA then
        throw { stage := .rt, code := "assert.inline",
                message := s!"{callee}: inlined into {caller}, whose assertions do not subsume \
                  the callee's" }
      if writtenInlineForbidden writtenOrigins callerKey gd then
        throw { stage := .cert, code := "assert.contract.written",
                message := s!"{callee}: a written @[borrowed]/@[unique] contract cannot be \
                  inlined into {caller}" }
    | none => pure ()
    checkInlineRoundCallees asserts writtenOrigins P callerId callerKey callerA rest

def checkInlineRound (asserts : NatMap _root_.Ixon.DefAsserts)
    (writtenOrigins : NatSet) (P : Anf.Program) :
    Anf.Inline.Round → Except Err Unit
  | [] => pure ()
  | (callerId, callees) :: rest => do
    match P.global? callerId with
    | some gd =>
      checkInlineRoundCallees asserts writtenOrigins P callerId gd.key (keyAsserts asserts gd.key) callees
    | none => pure ()
    checkInlineRound asserts writtenOrigins P rest

def checkMidSteps (asserts : NatMap _root_.Ixon.DefAsserts)
    (writtenOrigins : NatSet) (p : Anf.Shrink.Params) :
    List Anf.Pipeline.Step → Anf.Program → Except Err Anf.Program
  | [], P => pure P
  | s :: rest, P => do
    match s with
    | .inline r => checkInlineRound asserts writtenOrigins P r
    | _ => pure ()
    let P' ← (s.run p P).mapError fun msg =>
      { stage := .anf, code := "anf.replay", message := msg }
    checkMidSteps asserts writtenOrigins p rest P'

def checkPostSteps (asserts : NatMap _root_.Ixon.DefAsserts)
    (writtenOrigins : NatSet) (p : Anf.Shrink.Params) :
    List Anf.Pipeline.PostStep → Anf.Program → Except Err Unit
  | [], _ => pure ()
  | s :: rest, P => do
    match s with
    | .inline r => checkInlineRound asserts writtenOrigins P r
    | _ => pure ()
    let P' ← (s.run p P).mapError fun msg =>
      { stage := .anf, code := "anf.replay", message := msg }
    checkPostSteps asserts writtenOrigins p rest P'

/-- Trusted middle-end check: whenever `asserts` is non-empty or any source constant /
pre-ANF global carries written `@borrowed`/`@unique` contracts, verify that no
`Step.inline` or `PostStep.inline` inlines a callee carrying `DefAsserts` into a weaker
caller or performs a forbidden inline of a written-contract callee. -/
def checkMidNoUnsafeInline (asserts : NatMap _root_.Ixon.DefAsserts)
    (src : Src.Program) (lam : Lam.Program) (mid : Anf.Pipeline.Cert) : Except Err Unit := do
  let writtenOrigins := writtenContractOrigins src
  if asserts.toList.isEmpty && writtenOrigins.toList.isEmpty && !lamHasWrittenContracts lam then
    return ()
  let P0 ← (Anf.Pipeline.checkLamNodes lam >>= Anf.convert >>= Anf.Pipeline.checkGlobalNodes).mapError
    fun msg => { stage := .anf, code := "anf.replay", message := msg }
  let P1 ← checkMidSteps asserts writtenOrigins mid.shrink mid.steps P0
  match declaredCounts src with
  | none => throw { stage := .anf, code := "anf.entry", message := "a root has no declaration" }
  | some decl =>
    if Anf.Pipeline.plain decl P1 then
      pure ()
    else
      let E ← (Anf.Entry.run decl P1).mapError fun msg =>
        { stage := .anf, code := "anf.entry", message := msg }
      let Q8 ← (Anf.defun E).mapError Err.ofClosures
      let pc :=
        open IxCC.Anf.Pipeline (producePost) in
        match mid.post with
        | some c => if E.size == c.baseSize then c else producePost E.size Q8
        | none => producePost E.size Q8
      checkPostSteps asserts writtenOrigins pc.shrink pc.steps Q8

/-! ## LIR call-graph extraction & transitive reachability -/

/-- Direct non-tail callees of a LIR block (`Lir.Stmt.call`). -/
def blockNonTailCallees (b : Lir.Block) : List Lir.FunId :=
  b.body.toList.filterMap fun
    | .call _ h _ => some h
    | _ => none

/-- Direct tail callee of a LIR block (`Lir.Term.tail`), if any. -/
def blockTailCallee (b : Lir.Block) : Option Lir.FunId :=
  match b.term with
  | .tail h _ => some h
  | _ => none

/-- All direct non-tail callees of LIR function `fn`. -/
def nonTailCallees (fn : Lir.Func) : List Lir.FunId :=
  fn.blocks.toList.flatMap blockNonTailCallees

/-- All direct tail callees of LIR function `fn`. -/
def tailCallees (fn : Lir.Func) : List Lir.FunId :=
  fn.blocks.toList.filterMap blockTailCallee

/-- All direct callees (non-tail and tail) of LIR function `fn`. -/
def callees (fn : Lir.Func) : List Lir.FunId :=
  nonTailCallees fn ++ tailCallees fn

/-- Non-tail call edge `g →_call h` in `P`. -/
def NonTailEdge (P : Lir.Program) (g h : Lir.FunId) : Prop :=
  ∃ fn, P.funcs[g]? = some fn ∧ h ∈ nonTailCallees fn

/-- Tail call edge `g →_tail h` in `P`. -/
def TailEdge (P : Lir.Program) (g h : Lir.FunId) : Prop :=
  ∃ fn, P.funcs[g]? = some fn ∧ h ∈ tailCallees fn

/-- Any call edge (non-tail or tail) in `P`. -/
def CallEdge (P : Lir.Program) (g h : Lir.FunId) : Prop :=
  NonTailEdge P g h ∨ TailEdge P g h

/-- Transitive call-graph reachability `Reach P f g` in LIR program `P`. -/
inductive Reach (P : Lir.Program) (f : Lir.FunId) : Lir.FunId → Prop where
  | refl : Reach P f f
  | step {g h : Lir.FunId} : Reach P f g → CallEdge P g h → Reach P f h

/-- Worklist computation of `Reach(f)` in `P` (structural on `fuel`).
Returns `none` if fuel runs out or an out-of-range callee is encountered. -/
def computeReachLoop (P : Lir.Program) :
    Nat → List Lir.FunId → NatSet → List Lir.FunId → Option (List Lir.FunId)
  | 0, _ :: _, _, _ => none
  | _, [], _, acc => some acc
  | fuel + 1, g :: todo, seen, acc =>
    if seen.contains g then
      computeReachLoop P fuel todo seen acc
    else
      match P.funcs[g]? with
      | none => none
      | some fn =>
        let cs := callees fn
        let next := cs.filter fun h => !seen.contains h && !todo.contains h
        computeReachLoop P fuel (next ++ todo) (seen.insert g) (g :: acc)

/-- Compute the list of functions reachable from `f` in `P`. -/
def computeReach (P : Lir.Program) (f : Lir.FunId) : Option (List Lir.FunId) :=
  computeReachLoop P (P.funcs.size * 2 + 16) [f] .leaf []

/-- Boolean check that `reach` contains `f`, lies within `P.funcs.size`, and is
closed under all direct callees in `P`. -/
def checkReachClosed (P : Lir.Program) (f : Lir.FunId) (reach : List Lir.FunId) : Bool :=
  reach.contains f &&
  reach.all fun g =>
    match P.funcs[g]? with
    | none => false
    | some fn => (callees fn).all fun h => reach.contains h

/-! ## Local RC and heap-allocation predicates -/

/-- Whether a Cfg function `fd` (with optional `Cfg.Rc.ActionTable`) contains
any RC operation (`Own.Plain.Action` entries, reserved RC markers, or `ensureUnique` markers). -/
def cfgHasRc (cfgSize : Nat) (fd : Cfg.Fun) (actions? : Option Cfg.Rc.ActionTable) : Bool :=
  let hasAction := match actions? with
    | some tbl => !tbl.toList.isEmpty
    | none => false
  let hasMarker := fd.blocks.any fun blk =>
    blk.body.any fun i => Cfg.Rc.reserved cfgSize i || Cfg.Rc.isEnsureUniqOp cfgSize i
  hasAction || hasMarker

/-- Whether a LIR statement writes a dynamic register value to a heap cell's
reference-count header word (`[v + 4]` at `.w32`, emitted by inline `inc`/`dec`
in `Cfg.Rc.{Inline,ArrayInline,InlineWrappers,FastDec}`).
Matches ONLY a register RHS (`.v _`), NOT an immediate RHS (`.imm _`), because
zero-RC and BigNat constructor allocation initializes headers with
`.store .w32 [v + 4] (.imm immortalRc)`. Checked on every route. -/
def stmtWritesRcHeader : Lir.Stmt → Bool
  | .store .w32 { base := some (.v _), index := none, disp } (.v _) => disp == 4
  | _ => false

/-- Whether a LIR function `fn` contains any inline RC header store
(`.store .w32 [v + 4] (.v _)`). -/
def lirHasInlineRcStore (fn : Lir.Func) : Bool :=
  fn.blocks.toList.any fun blk => blk.body.toList.any stmtWritesRcHeader

/-- Whether a LIR statement writes anything to an object's 32-bit reference-count header
slot (`[v + 4]`), register or immediate, excluding immortal header initialization
(`Rt.immortalRc`) used only by bump allocation on zero-RC/immortal routes. Broader than
`stmtWritesRcHeader`; consulted only on RC-enabled routes (`funcHasRc`). -/
def stmtWritesRcHeaderSlot : Lir.Stmt → Bool
  | .store .w32 { base := some (.v _), index := none, disp := 4 } (.imm w) =>
    w != UInt64.ofNat Rt.immortalRc
  | .store .w32 { base := some (.v _), index := none, disp := 4 } _ => true
  | _ => false

/-- Whether a LIR function `fn` contains any RC header-slot store (`stmtWritesRcHeaderSlot`)
in any block (including `cold` blocks). -/
def lirHasRcHeaderStore (fn : Lir.Func) : Bool :=
  fn.blocks.toList.any fun blk => blk.body.toList.any stmtWritesRcHeaderSlot

/-- Whether a LIR function `fn` invokes any RC runtime procedure (`incWrapper`,
`decWrapper`, `incProc`, `decProc`, `drop`). -/
def lirHasRcCall (rcProcs : List Lir.FunId) (fn : Lir.Func) : Bool :=
  (callees fn).any rcProcs.contains

/-- Whether a LIR function `fn` performs any RC operation: invoking an RC runtime
procedure (`rcProcs`) or executing an inline RC header mutation (`stmtWritesRcHeader`). -/
def lirHasRc (rcProcs : List Lir.FunId) (fn : Lir.Func) : Bool :=
  lirHasRcCall rcProcs fn || lirHasInlineRcStore fn

/-- Whether a function `g` performs any RC operation (either in Cfg/RC, by
calling an RC runtime procedure in LIR, via an inline register store to an RC header in
LIR, or — on RC-enabled routes where `rcActions.isSome || !rcProcs.isEmpty` — via any
non-immortal store to an RC header slot). Gating the broader header-slot heuristic on
RC-enabled routes avoids false positives on zero-RC/immortal/`--bignat` routes (which emit
no RC operations, only immortal/limb header writes). -/
def funcHasRc (cfg : Cfg.Program) (rcActions : Option (NatMap Cfg.Rc.ActionTable))
    (rcProcs : List Lir.FunId) (P : Lir.Program) (g : Lir.FunId) : Bool :=
  let hasRcRuntime := rcActions.isSome || !rcProcs.isEmpty
  let inCfg := match cfg.fun? g with
    | some fd => cfgHasRc cfg.size fd (rcActions.bind (·.get? g))
    | none => false
  let inLir := match P.funcs[g]? with
    | some fn =>
      rcProcs.contains g || lirHasRc rcProcs fn ||
        (hasRcRuntime && lirHasRcHeaderStore fn)
    | none => true
  inCfg || inLir

/-- Whether a Cfg function `fd` performs any dynamic heap allocation
(`Own.Rhs.alloc` of a constructor with `arity > 0`). -/
def cfgHasAlloc (fd : Cfg.Fun) : Bool :=
  fd.blocks.any fun blk =>
    blk.body.any fun
      | .bind _ (.alloc c _ _) => c.arity > 0
      | _ => false

export Own.Plain.InPlace (stmtWritesBump)

/-- Whether a LIR function `fn` has any heap allocation indicator:
* `.fail .heap` terminator,
* store to `ctx + Rt.bumpOff`, or
* call/tail-call to any allocation runtime procedure (`allocProc`/`allocWrapper`). -/
def lirHasAlloc (allocProcs : List Lir.FunId) (fn : Lir.Func) : Bool :=
  fn.blocks.any (fun blk =>
    (blk.term == .fail .heap) ||
    blk.body.toList.any stmtWritesBump) ||
  (callees fn).any allocProcs.contains

/-- Whether a function `g` performs any dynamic heap allocation (at Cfg or LIR). -/
def funcHasAlloc (cfg : Cfg.Program) (allocProcs : List Lir.FunId)
    (P : Lir.Program) (g : Lir.FunId) : Bool :=
  let inCfg := match cfg.fun? g with
    | some fd => cfgHasAlloc fd
    | none => false
  let inLir := match P.funcs[g]? with
    | some fn => allocProcs.contains g || lirHasAlloc allocProcs fn
    | none => true
  inCfg || inLir

/-- Certified check for `@[no_rc]` over a closed reachable set `reach` from `f`. -/
def checkNoRc (cfg : Cfg.Program) (rcActions : Option (NatMap Cfg.Rc.ActionTable))
    (rcProcs : List Lir.FunId) (P : Lir.Program) (f : Lir.FunId) (reach : List Lir.FunId) : Bool :=
  checkReachClosed P f reach &&
  reach.all fun g => !funcHasRc cfg rcActions rcProcs P g

/-- Certified check for `@[no_alloc]` over a closed reachable set `reach` from `f`.
Per Ixon v5 (`AllocAssert.noAlloc`), `@[no_alloc]` implies `@[no_rc]`. -/
def checkNoAlloc (cfg : Cfg.Program) (rcActions : Option (NatMap Cfg.Rc.ActionTable))
    (rcProcs allocProcs : List Lir.FunId) (P : Lir.Program) (f : Lir.FunId)
    (reach : List Lir.FunId) : Bool :=
  checkNoRc cfg rcActions rcProcs P f reach &&
  reach.all fun g => !funcHasAlloc cfg allocProcs P g

/-! ## Certified `@[bounded_stack]` witness checker and producer -/

/-- A stack-depth certificate mapping each reachable `Lir.FunId` `g` to an
upper bound `B(g)` (in bytes) on stack usage for any execution rooted at `g`. -/
abbrev StackWitness := NatMap Nat

/-- Check one function `g` against its `FrameLayout` and witness `B`:
* `fl.size + 8 ≤ B(g)` (own frame + 8-byte return address),
* for every non-tail callee `h`: `fl.size + 8 + B(h) ≤ B(g)`,
* for every tail callee `h`: `B(h) ≤ B(g)`. -/
def checkStackNode (P : Lir.Program) (frames : List Xv.Stacking.FrameLayout)
    (B : StackWitness) (g : Lir.FunId) : Bool :=
  match P.funcs[g]?, frames[g]?, B.get? g with
  | some fn, some fl, some bg =>
    let step := fl.size + 8
    decide (step ≤ bg) &&
    (nonTailCallees fn).all (fun h =>
      match B.get? h with
      | some bh => decide (step + bh ≤ bg)
      | none => false) &&
    (tailCallees fn).all (fun h =>
      match B.get? h with
      | some bh => decide (bh ≤ bg)
      | none => false)
  | _, _, _ => false

/-- Linear-time certified validator for `@[bounded_stack]` over `Reach(f)`
using checked `FrameLayout` sizes (`frames`). -/
def checkStackWitness (P : Lir.Program) (frames : List Xv.Stacking.FrameLayout)
    (f : Lir.FunId) (reach : List Lir.FunId) (B : StackWitness) : Bool :=
  checkReachClosed P f reach &&
  reach.all (checkStackNode P frames B)

/-- One Bellman-Ford relaxation pass over `reach`. -/
def relaxStackOnce (P : Lir.Program) (frames : List Xv.Stacking.FrameLayout)
    (reach : List Lir.FunId) (B : StackWitness) : StackWitness :=
  reach.foldl (fun acc g =>
    match P.funcs[g]?, frames[g]? with
    | some fn, some fl =>
      let step := fl.size + 8
      let cur := (acc.get? g).getD step
      let cur := Nat.max cur step
      let cur := (nonTailCallees fn).foldl (fun m h =>
        match acc.get? h with
        | some bh => Nat.max m (step + bh)
        | none => m) cur
      let cur := (tailCallees fn).foldl (fun m h =>
        match acc.get? h with
        | some bh => Nat.max m bh
        | none => m) cur
      acc.insert g cur
    | _, _ => acc) B

/-- Repeat Bellman-Ford relaxation `k` times (structural on `k`). -/
def relaxStackLoop (P : Lir.Program) (frames : List Xv.Stacking.FrameLayout)
    (reach : List Lir.FunId) : Nat → StackWitness → StackWitness
  | 0, B => B
  | k + 1, B => relaxStackLoop P frames reach k (relaxStackOnce P frames reach B)

/-- Untrusted producer for a `StackWitness` over `reach`: initializes every
`g ∈ reach` to `fl(g).size + 8`, runs `reach.length` relaxation rounds, and
returns `some B` iff `checkStackWitness` accepts `B` (returns `none` whenever
a non-tail call cycle exists in `Reach(f)`). -/
def produceStackWitness (P : Lir.Program) (frames : List Xv.Stacking.FrameLayout)
    (f : Lir.FunId) (reach : List Lir.FunId) : Option StackWitness :=
  let init : StackWitness := reach.foldl (fun acc g =>
    match frames[g]? with
    | some fl => acc.insert g (fl.size + 8)
    | none => acc) .leaf
  let B := relaxStackLoop P frames reach reach.length init
  if checkStackWitness P frames f reach B then some B else none

/-! ## Top-level `EM-0` checker for compiled artifacts -/

/-- Plain-RC ownership witness bundled into `CheckCtx` for:
1. O1 written-contract verification (`Own.Plain.writtenHonouredE`, DO-25), and
2. O2 semantic `@[no_rc]` verification (`Own.Plain.checkSemanticNoRcE`, T3 / D-P1b)
   for functions carrying `@[no_rc]` (and NOT `@[no_alloc]`, which remains strictly
   allocation- and free-free per D-P1c). -/
structure RcOwnCtx where
  /-- Contract-enriched `Fir.Program` (preserving written `@borrowed`/`@unique` modes). -/
  fir : Fir.Program
  /-- Checked `Own.Plain.Program` admitted on the plain-RC route. -/
  own : Own.Plain.Program
  /-- LIR runtime procedures performing *dynamic* RC operations (`inc`, `isUnique`, dynamic
  `reset`/`reuse`, `ensureUnique`, counted array ops) — forbidden even under semantic `@[no_rc]`. -/
  dynRcProcs : List Lir.FunId := []

/-- All `Cfg` function IDs whose source constant carries `@[in_place]`. -/
def inPlaceSet (cfg : Cfg.Program) (asserts : NatMap _root_.Ixon.DefAsserts) : Src.NatSet :=
  cfg.funList.foldl (fun s (f, fd) =>
    if (funAsserts asserts fd).inPlace then Src.NatSet.insert s f else s) .leaf

/-- All `Cfg` function IDs whose source constant carries `@[no_rc]` or `@[no_alloc]`. -/
def semanticNoRcSet (cfg : Cfg.Program) (asserts : NatMap _root_.Ixon.DefAsserts) : Src.NatSet :=
  cfg.funList.foldl (fun s (f, fd) =>
    match (funAsserts asserts fd).alloc with
    | .noRc | .noAlloc => Src.NatSet.insert s f
    | .unrestricted => s) .leaf

/-- Whether LIR function `g` is or calls a dynamic RC runtime procedure (`dynRcProcs`). -/
def funcHasDynRc (dynRcProcs : List Lir.FunId) (P : Lir.Program) (g : Lir.FunId) : Bool :=
  match P.funcs[g]? with
  | some fn => dynRcProcs.contains g || lirHasRcCall dynRcProcs fn
  | none => true

/-- Certified semantic `@[no_rc]` gate (O2, T3 / D-P1b) over a closed LIR call-graph reach
set `reach` from `f`:
1. `reach` is closed in `P` and contains `f`;
2. NO reachable function invokes or is any dynamic RC runtime procedure (`dynRcProcs`);
3. Every reachable user function (`g < cfgSize`) is marked in `noRcFuns` (`@[no_rc]`/`@[no_alloc]`);
4. The ownership map passes `Own.Plain.checkSemanticNoRcE` over `noRcFuns` under deterministically
   inferred deep-uniqueness signatures (`inferDeepAuto`), certifying `checkDeepOwnedHonoured`
   (deep uniqueness `dun ⊆ uniq` + `writtenHonoured`), zero `.inc`, zero `.ensureUnique`,
   every `.dec` on `dun`, every `.reset` on `dun` with `uniq = true`, every `.reuse`/`dropSlot`
   static-unique, and call-graph closure under `noRcFuns`. -/
def checkSemanticNoRcGate (cfgSize : Nat) (rcOwn : RcOwnCtx) (noRcFuns : Src.NatSet)
    (P : Lir.Program) (f : Lir.FunId) (reach : List Lir.FunId) : Except String Unit := do
  unless checkReachClosed P f reach do
    throw "call graph is not closed"
  match reach.find? (funcHasDynRc rcOwn.dynRcProcs P) with
  | some g => throw s!"function {g} calls a dynamic RC runtime procedure"
  | none => pure ()
  match reach.find? (fun g => g < cfgSize && !noRcFuns.contains g) with
  | some g => throw s!"function {g} is reachable from @[no_rc] function {f} without @[no_rc]"
  | none => pure ()
  let (duns, jUniqsMap, jDunsMap) :=
    Own.Plain.inferDeepAuto rcOwn.fir rcOwn.own.bodies rcOwn.own.borrows rcOwn.own.uniqs
  Own.Plain.checkSemanticNoRcE rcOwn.fir rcOwn.own.bodies noRcFuns
    rcOwn.own.borrows rcOwn.own.uniqs duns jUniqsMap jDunsMap

/-- Context bundled for checking all `DefAsserts` on a compiled program. -/
structure CheckCtx where
  cfg : Cfg.Program
  rcActions : Option (NatMap Cfg.Rc.ActionTable) := none
  rcProcs : List Lir.FunId := []
  allocProcs : List Lir.FunId := []
  lir : Lir.Program
  frames : List Xv.Stacking.FrameLayout
  /-- Optional pre-ANF `Lam.Program`, used to reject annotated definitions that
  were erased (inlined/pruned away) before `Cfg`. -/
  lam : Option Lam.Program := none
  /-- The Cfg program the count and allocation checks read, when it differs from `cfg`
  (`countCfg`: the certified RC array route's, with the count markers the lowering emits no
  code for already replaced by what it emits). `cfg` stays the one the erasure check reads. -/
  countCfg : Option Cfg.Program := none
  /-- Optional plain-RC ownership context for O1 written-contract verification and O2 semantic
  `@[no_rc]` checking (`ctxOfRcFront` populates this; zero-RC/immortal routes leave it `none`). -/
  rcOwn : Option RcOwnCtx := none
  /-- Optional contract-enriched `Fir.Program` on zero-RC / immortal / BigNat routes
  (where `rcOwn = none`), used by `DefAsserts.check` to enforce written `@borrowed`/`@unique`
  contracts fail-closed against empty verified signatures `(.leaf, .leaf)` — refusing
  uncertified zero-RC / immortal certificates whenever written contracts are present. -/
  writtenFir : Option Fir.Program := none
  /-- Source `CId`s carrying written `@borrowed`/`@unique` parameter/result contracts,
  checked by `checkPreAnfAsserts` so annotated helpers cannot be erased or `.trap`-stubbed
  before `Cfg` (even when `asserts` is empty). -/
  writtenOrigins : NatSet := .leaf
  /-- The size of the FIR program `FirOpt` started from (`Fir.lower` of the ANF program) and the
  functions reachable from its exports, on routes that run `FirOpt`: `checkPreAnfAsserts` lets a
  stub through when its function is below that size and unreachable there. -/
  preOptReach : Option (Nat × NatSet) := none
  /-- On routes that run `FirOpt`: the FIR program it started from (`none` when the ANF program
  does not lower again) and the one it produced (`checkFirInline`). -/
  firOpt : Option (Option Fir.Program × Fir.Program) := none
  /-- Plain-RC ownership witness and forbidden fallback procedures for `@[in_place]` and
  `@[unboxed]` (`ctxOfRcFront` populates it; zero-RC/immortal routes leave it `none`, which
  refuses both assertions). -/
  inPlaceOwn : Option Own.Plain.InPlace.InPlaceOwnCtx := none
  /-- The boxed constructor/array/reuse runtime procedures `@[unboxed]` forbids. -/
  boxedProcs : List Lir.FunId := []
  /-- The layout `@[unboxed]` is validated against (`arrLayoutOk` re-checks it): the array
  route's verified array layout, or the scalar route's raw layout as an `ArrLayout`
  (`UnboxedCheck.scalarArrLayout`). -/
  arrLayout : Option Cfg.Rc.Raw.ArrLayout := none
  /-- On the scalar route, the raw layout the lowering uses; `@[unboxed]` requires `arrLayout` to
  agree with it (`UnboxedCheck.rawAgrees`). -/
  scalarRaw : Option Cfg.Rc.RawLayout := none

/-- `CheckCtx.preOptReach` of an ANF program: the size of its FIR lowering and the functions
reachable from the exports there. -/
def preOptReachOf (anf : Anf.Program) : Option (Nat × NatSet) :=
  match Fir.lower anf with
  | .ok P => some (P.size, Own.Plain.SmallInline.reachable P)
  | .error _ => none

/-- The Cfg program the `@[no_rc]`/`@[no_alloc]` checks read. -/
def CheckCtx.rcCfg (ctx : CheckCtx) : Cfg.Program := ctx.countCfg.getD ctx.cfg

/-- The source constant compiled function `f` originates from, if any. -/
def CheckCtx.origin? (ctx : CheckCtx) (f : Lir.FunId) : Option CId :=
  (ctx.cfg.fun? f).bind fun fd => gkeyOrigin? fd.key

/-- How a refusal names the function `f` carrying an assertion: `constant <c>` when it is source
constant `c`'s own body, `function <f> (constant <c>)` when it is derived from `c`, else
`function <f>`. The CLI replaces `constant <c>` with the constant's name and address. -/
def CheckCtx.funLabel (ctx : CheckCtx) (f : Lir.FunId) : String :=
  match ((ctx.cfg.fun? f).map (·.key) : Option Key.GKey), ctx.origin? f with
  | some (.const c _), _ => s!"constant {c}"
  | _, some c => s!"function {f} (constant {c})"
  | _, none => s!"function {f}"

/-- How a refusal names a function `g` reached from an asserted one: its id, and its source
constant when it has one. -/
def CheckCtx.reachLabel (ctx : CheckCtx) (g : Lir.FunId) : String :=
  match ctx.origin? g with
  | some c => s!"function {g} (constant {c})"
  | none => s!"function {g}"

/-- Diagnostic only (messages): why `g` fails `funcHasRc` (and, with `alloc`, `funcHasAlloc`),
named by the first predicate that holds. Never consulted by the checks. -/
def violationReason (ctx : CheckCtx) (alloc : Bool) (g : Lir.FunId) : String :=
  let who := ctx.reachLabel g
  let actions := ctx.rcActions.bind (·.get? g)
  let cfgFn := ctx.rcCfg.fun? g
  let rcCallees := match ctx.lir.funcs[g]? with
    | some fn => (callees fn).filter ctx.rcProcs.contains
    | none => []
  let allocCallees := match ctx.lir.funcs[g]? with
    | some fn => (callees fn).filter ctx.allocProcs.contains
    | none => []
  if ctx.lir.funcs[g]?.isNone then s!"{who} is missing from the program"
  else if ctx.rcProcs.contains g then s!"{who} is a reference-counting procedure"
  else if (actions.map (fun t => !t.toList.isEmpty)).getD false then
    s!"{who} has {(actions.map (·.toList.length)).getD 0} count action(s) (inc/dec) in Cfg"
  else if (cfgFn.map fun fd => cfgHasRc ctx.rcCfg.size fd none).getD false then
    s!"{who} has a reserved count or ensureUnique marker in Cfg"
  else if !rcCallees.isEmpty then s!"{who} calls reference-counting procedure(s) {rcCallees}"
  else if (ctx.lir.funcs[g]?.map lirHasInlineRcStore).getD false then
    s!"{who} writes a reference-count header inline"
  else if (ctx.rcActions.isSome || !ctx.rcProcs.isEmpty) &&
      (ctx.lir.funcs[g]?.map lirHasRcHeaderStore).getD false then
    s!"{who} writes an object reference-count header slot"
  else if !alloc then s!"{who}"
  else if ctx.allocProcs.contains g then s!"{who} is an allocation procedure"
  else if (cfgFn.map cfgHasAlloc).getD false then s!"{who} allocates a constructor in Cfg"
  else if !allocCallees.isEmpty then s!"{who} calls allocation procedure(s) {allocCallees}"
  else match ctx.lir.funcs[g]? with
    | some fn =>
      if fn.blocks.any (·.term == .fail .heap) then s!"{who} has a heap-failure exit"
      else if fn.blocks.any (fun b => b.body.toList.any stmtWritesBump) then
        s!"{who} writes the bump pointer"
      else s!"{who}"
    | none => s!"{who}"

/-- Diagnostic only: the first function of `reach` that fails the check, and why. -/
def firstViolation (ctx : CheckCtx) (alloc : Bool) (reach : List Lir.FunId) : String :=
  match reach.find? (fun g => funcHasRc ctx.rcCfg ctx.rcActions ctx.rcProcs ctx.lir g ||
      (alloc && funcHasAlloc ctx.rcCfg ctx.allocProcs ctx.lir g)) with
  | some g => violationReason ctx alloc g
  | none => "the call graph is not closed"

/-- Enforce `@[in_place]` (`Own.Plain.InPlace.checkInPlaceLir` over `reach`, every reachable
user function in `inPlaceFuns`) and `@[unboxed]` (`UnboxedCheck.checkUnboxedRoute` against
`ctx.arrLayout`, and on the scalar route its agreement with `ctx.scalarRaw`; refused where there is
no layout) of function `f`'s `DefAsserts` `a`. -/
def checkExtAsserts (ctx : CheckCtx) (f : Lir.FunId) (a : _root_.Ixon.DefAsserts)
    (reach : List Lir.FunId) (inPlaceFuns : Src.NatSet) : Except Err Unit := do
  if a.inPlace then
    match Own.Plain.InPlace.checkInPlaceLir ctx.cfg.size ctx.inPlaceOwn inPlaceFuns ctx.lir f
        reach with
    | .ok () => pure ()
    | .error msg =>
      throw { stage := .rt, code := "assert.in_place",
              message := s!"{ctx.funLabel f} @[in_place]: {msg}" }
  if a.unboxed then
    if ctx.arrLayout.isNone then
      throw { stage := .rt, code := "assert.unboxed",
              message := s!"{ctx.funLabel f} @[unboxed]: requires a verified layout" }
    match UnboxedCheck.checkUnboxedRoute ctx.cfg.size ctx.arrLayout ctx.scalarRaw ctx.inPlaceOwn
        ctx.boxedProcs ctx.lir f reach with
    | .ok () => pure ()
    | .error msg =>
      throw { stage := .rt, code := "assert.unboxed",
              message := s!"{ctx.funLabel f} @[unboxed]: {msg}" }

/-- Enforce a single function `f`'s decoded `DefAsserts` (`a`). For `@[no_rc]` (and NOT
`@[no_alloc]`, which strictly forbids both allocations and frees per D-P1c), accepts either
syntactic RC-freedom (`checkNoRc`) or certified semantic `@[no_rc]` (`checkSemanticNoRcGate`)
when a plain-RC ownership witness `ctx.rcOwn` is present. `@[in_place]` and `@[unboxed]` are
checked first (`checkExtAsserts`). -/
def checkFunAsserts (ctx : CheckCtx) (f : Lir.FunId) (a : _root_.Ixon.DefAsserts)
    (witness? : Option StackWitness := none) (noRcFuns : Src.NatSet := .leaf)
    (inPlaceFuns : Src.NatSet := .leaf) : Except Err Unit := do
  if a == ({} : _root_.Ixon.DefAsserts) then
    return ()
  let some reach := computeReach ctx.lir f
    | throw { stage := .rt, code := "assert.reach",
              message := s!"{ctx.funLabel f}: call-graph reachability failed" }
  checkExtAsserts ctx f a reach inPlaceFuns
  match a.alloc with
  | .unrestricted => pure ()
  | .noRc =>
    if checkNoRc ctx.rcCfg ctx.rcActions ctx.rcProcs ctx.lir f reach then
      pure ()
    else
      match ctx.rcOwn with
      | some rcOwn =>
        match checkSemanticNoRcGate ctx.cfg.size rcOwn noRcFuns ctx.lir f reach with
        | .ok () => pure ()
        | .error semMsg =>
          throw { stage := .rt, code := "assert.no_rc",
                  message := s!"{ctx.funLabel f} @[no_rc]: RC operation reachable in call graph (\
                    {firstViolation ctx false reach}; semantic check: {semMsg})" }
      | none =>
        throw { stage := .rt, code := "assert.no_rc",
                message := s!"{ctx.funLabel f} @[no_rc]: RC operation reachable in call graph (\
                  {firstViolation ctx false reach})" }
  | .noAlloc =>
    unless checkNoAlloc ctx.rcCfg ctx.rcActions ctx.rcProcs ctx.allocProcs ctx.lir f reach do
      throw { stage := .rt, code := "assert.no_alloc",
              message := s!"{ctx.funLabel f} @[no_alloc]: allocation or RC reachable in call graph (\
                {firstViolation ctx true reach})" }
  if a.boundedStack then
    match witness? with
    | some B =>
      unless checkStackWitness ctx.lir ctx.frames f reach B do
        throw { stage := .rt, code := "assert.bounded_stack",
                message := s!"{ctx.funLabel f} @[bounded_stack]: stack witness rejected" }
    | none =>
      match produceStackWitness ctx.lir ctx.frames f reach with
      | some _ => pure ()
      | none =>
        throw { stage := .rt, code := "assert.bounded_stack",
                message := s!"{ctx.funLabel f} @[bounded_stack]: non-tail call cycle or missing frame layout" }

/-- Enforce all `DefAsserts` across every function of `ctx.cfg` (structural on
the function list, `D17`). -/
def checkAllLoop (ctx : CheckCtx) (asserts : NatMap _root_.Ixon.DefAsserts)
    (witness? : Option StackWitness) (noRcFuns : Src.NatSet := semanticNoRcSet ctx.cfg asserts)
    (inPlaceFuns : Src.NatSet := inPlaceSet ctx.cfg asserts) :
    List (Lir.FunId × Cfg.Fun) → Except Err Unit
  | [] => pure ()
  | (f, fd) :: rest => do
    checkFunAsserts ctx f (funAsserts asserts fd) witness? noRcFuns inPlaceFuns
    checkAllLoop ctx asserts witness? noRcFuns inPlaceFuns rest

/-- Strip `boundedStack`, `inPlace` and `unboxed` from a `DefAsserts` map, retaining only
`@[no_rc]` / `@[no_alloc]` assertions (used to check pre-opt LIR call graphs before post-opt `frames` exist). -/
def onlyAllocAsserts (asserts : NatMap _root_.Ixon.DefAsserts) : NatMap _root_.Ixon.DefAsserts :=
  asserts.map fun a => { a with boundedStack := false, inPlace := false, unboxed := false }

/-- Enforce only `@[no_rc]` / `@[no_alloc]` assertions across every function of `ctx.cfg`
(without checking `@[bounded_stack]` or duplicating `checkPreAnfAsserts`). -/
def checkAllocOnly (ctx : CheckCtx) (asserts : NatMap _root_.Ixon.DefAsserts) : Except Err Unit :=
  checkAllLoop ctx (onlyAllocAsserts asserts) none
    (semanticNoRcSet ctx.cfg (onlyAllocAsserts asserts)) .leaf ctx.cfg.funList

/-- Whether a pre-ANF `Lam.Term` body is inherently `.trap` (under any leading lambdas/ticks). -/
def lamBodyIsTrap : Lam.Term → Bool
  | .lam _ _ b | .tick b => lamBodyIsTrap b
  | .trap => true
  | _ => false
  termination_by structural t => t

/-- Whether a `Cfg.Fun` is a bare `.trap` stub (such as produced by
`Own.Plain.SmallInline.stubFun` / `pruneUnreachable`), containing a single block
terminating in `.trap` with no non-marker instructions. -/
def cfgFunIsTrapStub (cfgSize : Nat) (fd : Cfg.Fun) : Bool :=
  match fd.blocks with
  | [b] =>
    b.term == .trap &&
    b.body.all fun i => Cfg.Rc.reserved cfgSize i || Cfg.Rc.isEnsureUniqOp cfgSize i
  | _ => false

/-- Verify that every pre-ANF reachable `Lam.Global` carrying non-default `DefAsserts`
or written `@borrowed`/`@unique` contracts still has at least one non-stub surviving
`Cfg.Fun` in `ctx.cfg.funList` (and no `.trap`-stubbed function that could have run) with the
same originating `Src.CId` whenever the source body is not inherently `.trap`. Fails closed
(`assert.contract.written` / `assert.erased`) if an annotated definition disappeared or
was stubbed by ANF inlining/pruning or `FirOpt`/`SmallInline` before `Cfg`. A stub counts
unless `ctx.preOptReach` shows its function unreachable in the FIR program `FirOpt` started
from: such a function ran no code, so no caller can have absorbed its body (a specialised
copy took its calls before `FirOpt`, and `pruneUnreachable` stubbed the original). -/
def checkPreAnfLoop (L : Lam.Program) (asserts : NatMap _root_.Ixon.DefAsserts)
    (writtenOrigins surviving stubbed : NatSet) : List Lam.GlobalId → Except Err Unit
  | [] => pure ()
  | g :: rest => do
    match L.global? g with
    | some gd =>
      match gkeyOrigin? gd.key with
      | some c =>
        let a := (asserts.get? c).getD {}
        let hasAssert := a != ({} : _root_.Ixon.DefAsserts)
        let hasWritten := lamGlobalProtectedWritten writtenOrigins gd
        if (hasAssert || hasWritten) && !lamBodyIsTrap gd.body &&
            (!surviving.contains c || stubbed.contains c) then
          if hasWritten && !hasAssert then
            throw { stage := .cert, code := "assert.contract.written",
                    message := s!"constant {c}: definition carrying a written @[borrowed]/@[unique] contract was erased or stubbed before Cfg" }
          else
            throw { stage := .rt, code := "assert.erased",
                    message := s!"constant {c}: definition carrying assertions was erased or stubbed before Cfg" }
      | none => pure ()
    | none => pure ()
    checkPreAnfLoop L asserts writtenOrigins surviving stubbed rest

def checkPreAnfAsserts (ctx : CheckCtx) (asserts : NatMap _root_.Ixon.DefAsserts) :
    Except Err Unit := do
  match ctx.lam with
  | none => pure ()
  | some L =>
    if asserts.toList.isEmpty && ctx.writtenOrigins.toList.isEmpty && !lamHasWrittenContracts L then
      return ()
    let some reach := lamReachable L
      | throw { stage := .rt, code := "assert.reach",
                message := "pre-ANF call-graph reachability failed" }
    let couldRun (f : Nat) : Bool := match ctx.preOptReach with
      | some (size, reach) => size ≤ f || reach.contains f
      | none => true
    -- with `checkFirInline` in force, a stub that could run held code `FirOpt` moved into its
    -- callers, which that check holds to the constant's assertions; it is a copy, not erasure
    let absorbs (c : CId) : Bool := match ctx.firOpt with
      | some (some _, _) => !ctx.writtenOrigins.contains c
      | _ => false
    let (surviving, stubbed) : NatSet × NatSet :=
      ctx.cfg.funList.foldl (fun (surv, stub) (f, fd) =>
        match gkeyOrigin? fd.key with
        | some c =>
          if cfgFunIsTrapStub ctx.cfg.size fd then
            if !couldRun f then (surv, stub)
            else if absorbs c then (NatSet.insert surv c, stub)
            else (surv, NatSet.insert stub c)
          else (NatSet.insert surv c, stub)
        | none => (surv, stub)) (.leaf, .leaf)
    checkPreAnfLoop L asserts ctx.writtenOrigins surviving stubbed reach

/-! ## Calls into asserted code across `FirOpt` -/

/-- The source constant FIR function `f` of `P` originates from. -/
def firOrigin? (P : Fir.Program) (f : Fir.FunId) : Option CId :=
  (P.fun? f).bind fun fd => gkeyOrigin? fd.key

/-- Whether FIR function `f` of `P` runs no code: missing, or a `.trap` stub. -/
def firStub (P : Fir.Program) (f : Fir.FunId) : Bool :=
  match P.fun? f with
  | some fd => match fd.body with
    | .trap => true
    | _ => false
  | none => true

/-- Whether caller `h` of `P` needs no call into constant `c` to keep `c`'s code checked: `h`
is `c`'s own (checked under `a`) or its assertions subsume `a` (`checkFunAsserts` reads a copy
of `c`'s code there under assertions at least as strong). -/
def firCovers (asserts : NatMap _root_.Ixon.DefAsserts) (P : Fir.Program) (c : CId)
    (a : _root_.Ixon.DefAsserts) (h : Fir.FunId) : Bool :=
  match P.fun? h with
  | some fd => gkeyOrigin? fd.key == some c || assertsLe a (keyAsserts asserts fd.key)
  | none => false

mutual
/-- The direct call sites (`call`, `tcall`) in `code` whose callee is a function of constant `c`
in `P`. -/
def firCallsInto (P : Fir.Program) (c : CId) : Fir.Code → Nat
  | .bind _ (.call g _) k => (if firOrigin? P g == some c then 1 else 0) + firCallsInto P c k
  | .bind _ _ k => firCallsInto P c k
  | .jp _ _ _ b k => firCallsInto P c b + firCallsInto P c k
  | .case _ alts d => firCallsIntoAlts P c alts + firCallsIntoOpt P c d
  | .tcall g _ => if firOrigin? P g == some c then 1 else 0
  | .jmp .. | .ret _ | .trap => 0
def firCallsIntoAlts (P : Fir.Program) (c : CId) : List Fir.Alt → Nat
  | [] => 0
  | .mk _ b :: r => firCallsInto P c b + firCallsIntoAlts P c r
def firCallsIntoOpt (P : Fir.Program) (c : CId) : Option Fir.Code → Nat
  | none => 0
  | some b => firCallsInto P c b
end

/-- The direct call sites into constant `c` in the body of function `h` of `P`. -/
def firFunCallsInto (P : Fir.Program) (c : CId) (h : Fir.FunId) : Nat :=
  match P.fun? h with
  | some fd => firCallsInto P c fd.body
  | none => 0

/-- The responsibility walk of `checkFirInline` for constant `c` (assertions `a`): each `h` of
`todo` that runs no code in `post` hands its place to its reachable callers in `pre`
(`preRev`), its code having moved there or died; one that runs code must be covered
(`firCovers`) or keep in `post` at least as many direct call sites into `c` as it had in `pre`,
and at least one. -/
def firInlineWalk (asserts : NatMap _root_.Ixon.DefAsserts) (pre post : Fir.Program)
    (preReach : NatSet) (preRev : NatMap (List Fir.FunId)) (c : CId)
    (a : _root_.Ixon.DefAsserts) : Nat → NatSet → List Fir.FunId → Except Err Unit
  | 0, _, [] => pure ()
  | 0, _, _ :: _ =>
    throw { stage := .rt, code := "assert.reach",
            message := s!"constant {c}: the walk over calls into its code ran out of fuel" }
  | _ + 1, _, [] => pure ()
  | fuel + 1, seen, h :: rest => do
    if seen.contains h then
      firInlineWalk asserts pre post preReach preRev c a fuel seen rest
    else if firStub post h then
      let callers := (preRev.getD h []).filter preReach.contains
      firInlineWalk asserts pre post preReach preRev c a fuel (seen.insert h)
        (callers ++ rest)
    else if firCovers asserts pre c a h then
      firInlineWalk asserts pre post preReach preRev c a fuel (seen.insert h) rest
    else if decide (max (firFunCallsInto pre c h) 1 ≤ firFunCallsInto post c h) then
      firInlineWalk asserts pre post preReach preRev c a fuel (seen.insert h) rest
    else
      throw { stage := .rt, code := "assert.inline",
              message := s!"constant {c}: FIR optimisation removed a call into its code from \
                function {h}, whose assertions do not subsume the callee's" }

/-- The asserted constants checked by `checkFirInline`, one at a time. -/
def checkFirInlineLoop (asserts : NatMap _root_.Ixon.DefAsserts) (pre post : Fir.Program)
    (preReach : NatSet) (preEdges preRev : NatMap (List Fir.FunId)) (fuel : Nat) :
    List (CId × _root_.Ixon.DefAsserts) → Except Err Unit
  | [] => pure ()
  | (c, a) :: rest => do
    if a != ({} : _root_.Ixon.DefAsserts) then
      let seeds := pre.funList.filterMap fun (h, _) =>
        if preReach.contains h &&
            (preEdges.getD h []).any (fun f => firOrigin? pre f == some c) then some h else none
      firInlineWalk asserts pre post preReach preRev c a fuel .leaf seeds
    checkFirInlineLoop asserts pre post preReach preEdges preRev fuel rest

/-- **Calls into asserted code survive `FirOpt`.** `checkFunAsserts` reads each function of an
asserted constant `c`; code of `c` that `FirOpt` copies into a function of another constant
escapes it. `FirOpt`'s copy gate (`Own.Plain.CopyGate`, from `Config.copyGate`) makes no such
copy; this check does not trust it. For each `c` with assertions `a`: every function `h`
reachable in the FIR program `FirOpt` started from that calls a function of `c` directly, and is
neither `c`'s own nor carries assertions subsuming `a`, has in the program `FirOpt` produced at
least as many direct call sites into functions of `c` as before, and at least one: losing any
of them is refused, whether a copy of `c`'s code replaced it or not. Any `h` on the way, covered
or not, that runs no code there (a stub: inlined or pruned) hands the obligation to its
reachable callers, up to the exports, which are never stubbed: a copy of `c`'s code in a
covered function that was itself inlined elsewhere is followed to where it went. Function ids
are stable across `FirOpt` (new functions are numbered from the old size).

Not proved: that an accepted program holds no copy of `c`'s code outside functions of `c` and
of subsuming constants. The count is a necessary condition for a copy, not a provenance
argument: a pass that duplicated one call site into `c` while inlining another (none of
`FirOpt`'s does across functions under the gate) would balance the count; and a stub's callers
are held to one call site, not to the number they inherited from it. Incomplete: a pass that
proves a call site dead (a folded `case`) in a non-subsuming caller is refused too. -/
def checkFirInline (ctx : CheckCtx) (asserts : NatMap _root_.Ixon.DefAsserts) :
    Except Err Unit :=
  match ctx.firOpt with
  | none => pure ()
  | some (none, _) =>
    if asserts.toList.any (fun (_, a) => a != ({} : _root_.Ixon.DefAsserts)) then
      throw { stage := .rt, code := "assert.reach",
              message := "the FIR program FirOpt started from could not be rebuilt" }
    else pure ()
  | some (some pre, post) =>
    let (preEdges, preRev, _, preTotal) := Own.Plain.SmallInline.buildCallGraph pre
    checkFirInlineLoop asserts pre post (Own.Plain.SmallInline.reachable pre) preEdges preRev
      (2 * (pre.size + preTotal) + 1) asserts.toList

/-- Enforce decoded Ixon v5 `DefAsserts` and (on plain-RC routes carrying `ctx.rcOwn`)
written `@borrowed`/`@unique` contracts (`Own.Plain.writtenHonouredE`, DO-25) over a
`CheckCtx` (both pre-ANF survival of annotated constants and post-lowering RC/allocation/stack
checks). -/
def check (ctx : CheckCtx) (asserts : NatMap _root_.Ixon.DefAsserts)
    (witness? : Option StackWitness := none) : Except Err Unit := do
  match ctx.rcOwn with
  | some rcOwn =>
    (Own.Plain.writtenHonouredE rcOwn.fir rcOwn.own.borrows rcOwn.own.uniqs).mapError
      fun message => { stage := .cert, code := "assert.contract.written", message }
  | none =>
    match ctx.writtenFir with
    | some fir =>
      (Own.Plain.writtenHonouredE fir .leaf .leaf).mapError
        fun message => { stage := .cert, code := "assert.contract.written", message }
    | none => pure ()
  checkPreAnfAsserts ctx asserts
  checkFirInline ctx asserts
  let noRcFuns := semanticNoRcSet ctx.cfg asserts
  checkAllLoop ctx asserts witness? noRcFuns (inPlaceSet ctx.cfg asserts) ctx.cfg.funList

/-- Build a `CheckCtx` for a Phase 1 `Recheck.Artifact` and its frame layouts
(defaulting to `Xv.Stacking.produce art.xl` when `frames?` is `none`). -/
def ctxOfArtifact (art : Recheck.Artifact)
    (frames? : Option (List Xv.Stacking.FrameLayout) := none) : CheckCtx :=
  { cfg := art.cfg
    rcActions := none
    rcProcs := []
    allocProcs := []
    lir := art.lowered.program
    frames := frames?.getD (Xv.Stacking.produce art.xl)
    lam := some art.lam
    writtenFir := some (Own.Plain.enrichWrittenContractsFrom art.src art.anf art.fir)
    writtenOrigins := writtenContractOrigins art.src }

/-- Whether an array operation wrapper performs reference counting or heap allocation
(all ops except pure read-only `empty`, `size`, and `get`; the representation primitives of `Nat`
count as both, conservatively: they have no wrapper on the RC route yet). -/
def arrOpMutatesOrAllocs : Src.ArrOp → Bool
  | .toLimbs | .ofLimbs => true
  | .empty | .size | .get => false
  | .replicate | .set | .push | .pop | .append | .extract | .copySlice | .ofList | .toList => true

/-- Whether a static packed raw-ABI array wrapper performs a count operation (lane D): every
mutating or allocating one except `replicate` and `extract`. `replicate` allocates a packed cell
through `ops.alloc` and stores raw words (`packedReplicate_callees`, `packedAlloc_callees`: its call
graph is `ops.alloc`, `classFor`, `classWords`); `extract` reads the size and copies raw words into a
fresh cell (`packedExtract_callees`, `packedOpsExtract_callees`, `opsCopy_callees`: `size`,
`Ops.extract`, `alloc`, `copy`). None of them reads, writes or tests a count; `alloc` writes the new
cell's header. Both stay allocation procedures. -/
def packedOpCounts (op : Src.ArrOp) : Bool :=
  arrOpMutatesOrAllocs op && op != .replicate && op != .extract

/-- The packed `replicate` wrapper's only callee is its kind's `ops.alloc` (lane D). -/
theorem packedReplicate_callees (t : Rt.Rc.Array.ArrWrapperFns) (k : Rt.Rc.Array.ElemKind) :
    callees (Rt.Rc.Array.wrapReplicateRawK t k) = [t.ops.alloc] := rfl

/-- An array allocation's only callees are the size-class procedures (lane D). -/
theorem packedAlloc_callees (t : Rt.Rc.Array.Ops.Fns) (k : Rt.Rc.Array.ElemKind) :
    callees (Rt.Rc.Array.Ops.alloc t k) = [t.classFor, t.classWords] := rfl

/-- The static drop calls nothing (lane D). -/
theorem freeLeaf_callees : callees Rt.Rc.Gen.freeLeaf = [] := rfl

/-- The packed `extract` wrapper calls the size procedure and its kind's `Ops.extract` (lane D). -/
theorem packedExtract_callees (t : Rt.Rc.Array.ArrWrapperFns) (k : Rt.Rc.Array.ElemKind) :
    callees (Rt.Rc.Array.wrapExtractRawK t k) = [t.size, t.extract] := rfl

/-- A packed `Ops.extract` allocates and copies: no element increment (`keepStmts` is empty for a
packed kind), no count (lane D). -/
theorem packedOpsExtract_callees (t : Rt.Rc.Array.Ops.Fns) (pw : X86.Width) :
    callees (Rt.Rc.Array.Ops.extract t (.packed pw)) = [t.alloc, t.copy] := rfl

/-- The element copy calls nothing (lane D). -/
theorem opsCopy_callees (k : Rt.Rc.Array.ElemKind) : callees (Rt.Rc.Array.Ops.copy k) = [] := rfl

/-- The count-free push wrapper calls its kind's `ops.alloc` (the empty array) and `Ops.pushUniq`
(lane D, D3). -/
theorem pushUniqWrap_callees (t : Rt.Rc.Array.ArrWrapperFns) (k : Rt.Rc.Array.ElemKind)
    (f : Lir.FunId) : callees (Rt.Rc.Array.wrapPushUniqRawK t k f) = [t.ops.alloc, f] := rfl

/-- `Ops.pushUniq` allocates and copies (growth), with no count load, test or write (lane D, D3). -/
theorem opsPushUniq_callees (t : Rt.Rc.Array.Ops.Fns) (k : Rt.Rc.Array.ElemKind) :
    callees (Rt.Rc.Array.Ops.pushUniq t k) = [t.alloc, t.copy] := rfl

/-- All packed widths in `Cfg.Rc.ArrayNative`'s layout order. -/
def allPackedWidths : List X86.Width := [.w8, .w32, .w64, .w16]

/-- All `ElemKind`s in `Cfg.Rc.ArrayUniq`'s layout order. -/
def allElemKinds : List Rt.Rc.Array.ElemKind :=
  .boxed :: allPackedWidths.map .packed

/-- Whether `Cfg.Rc.ArrayUniq.setUniqId layout k` performs RC (`.boxed` releases overwritten
elements via `decProc`; packed widths are pure in-place stores). -/
def setUniqDoesRc : Rt.Rc.Array.ElemKind → Bool
  | .boxed => true
  | .packed _ => false

/-- Exact `(rcProcs, allocProcs)` runtime `Lir.FunId` lists for the array-RC route
(`front.fir.hasArrPrim = true`), derived programmatically from `Rt.Rc.Array.{supportedArrOps,
packedArrOps}`, `arrOpMutatesOrAllocs`, `allPackedWidths`, and `allElemKinds`. -/
def arrayRcProcIds (layout : Cfg.Rc.Native.Layout) (drop : Lir.FunId) :
    List Lir.FunId × List Lir.FunId :=
  let ctorIdxs := List.range layout.ctors.length
  let ops := Cfg.Rc.ArrayNative.opsFns layout
  let wf := Cfg.Rc.ArrayNative.wrapperFns layout
  -- Boxed array op wrappers that perform RC or allocation (derived from `supportedArrOps`).
  let mutArrWrappers : List Lir.FunId :=
    (Rt.Rc.Array.supportedArrOps.filter arrOpMutatesOrAllocs).filterMap fun op =>
      (Rt.Rc.Array.arrOpIndex op).map (Cfg.Rc.ArrayNative.arrOpWrapperId layout)
  -- Static packed `Ops` procedures that perform RC or allocation (excluding pure
  -- `copy` and `get`; `ops.alloc` allocates only, matching boxed `ops.alloc`).
  let packedMutOps : List Lir.FunId :=
    allPackedWidths.flatMap fun pw =>
      let pf := Cfg.Rc.ArrayNative.packedKindFns layout pw
      [pf.set, pf.push, pf.pop, pf.extract, pf.copySlice, pf.ofList, pf.toList]
  -- Of those, the ones that count (lane D): all but `extract`, a fresh cell and a copy of raw words
  -- (`packedOpsExtract_callees`, `opsCopy_callees`). It stays an allocation procedure.
  let packedCountOps : List Lir.FunId :=
    allPackedWidths.flatMap fun pw =>
      let pf := Cfg.Rc.ArrayNative.packedKindFns layout pw
      [pf.set, pf.push, pf.pop, pf.copySlice, pf.ofList, pf.toList]
  let packedAllocOps : List Lir.FunId :=
    allPackedWidths.flatMap fun pw =>
      [(Cfg.Rc.ArrayNative.packedKindFns layout pw).ops.alloc]
  -- Static packed raw-ABI wrappers that perform RC or allocation (derived from `packedArrOps`).
  let mutPackedWrappers : List Lir.FunId :=
    allPackedWidths.flatMap fun pw =>
      (Rt.Rc.Array.packedArrOps.filter arrOpMutatesOrAllocs).filterMap fun op =>
        (Rt.Rc.Array.packedOpIndex op).map (Cfg.Rc.ArrayNative.arrPackedWrapperId layout pw)
  -- Of those, the ones that count (lane D): all but `replicate`, whose packed wrapper allocates a
  -- cell (`ops.alloc`) and stores raw words, with no count operation (`packedReplicate_callees`).
  let countPackedWrappers : List Lir.FunId :=
    allPackedWidths.flatMap fun pw =>
      (Rt.Rc.Array.packedArrOps.filter packedOpCounts).filterMap fun op =>
        (Rt.Rc.Array.packedOpIndex op).map (Cfg.Rc.ArrayNative.arrPackedWrapperId layout pw)
  -- Pillar 3 uniqueness wrappers (`+107..116`):
  -- * `setUniqId layout .boxed` (`+107`) releases overwritten elements via `decProc` (RC only).
  -- * `setUniqId layout (.packed pw)` (`+108..111`) is a pure in-place store (neither RC nor alloc).
  -- * `ensureUniqId layout k` (`+112..116`, all 5 `ElemKind`s) clones shared cells via `Ops.extract`
  --   and releases the old cell via `decProc` (both RC and alloc).
  let setUniqRcWrappers : List Lir.FunId :=
    (allElemKinds.filter setUniqDoesRc).map (Cfg.Rc.ArrayUniq.setUniqId layout)
  let ensureUniqWrappers : List Lir.FunId :=
    allElemKinds.map (Cfg.Rc.ArrayUniq.ensureUniqId layout)
  -- The count-free push (lane D, D3; `+118..125`): `Ops.pushUniq` and its wrapper allocate (the
  -- empty array, growth) and count nothing (`pushUniqWrap_callees`, `opsPushUniq_callees`,
  -- `packedAlloc_callees`, `opsCopy_callees`): allocation procedures only.
  let pushUniqProcs : List Lir.FunId :=
    allPackedWidths.flatMap fun pw =>
      [Cfg.Rc.ArrayNative.opsPushUniqId layout pw, Cfg.Rc.ArrayNative.pushUniqWrapId layout pw]
  -- Constructor reset/reuse runtime procedures appended after `arrayProcs` (`arrReuseBase layout`):
  -- `arrIsUniqueProc`, `arrResetWrapper`, `arrResetUWrapper`, `arrReuseWrapper`, `arrReuseUWrapper`
  -- all perform RC; `arrReuseWrapper` and `arrReuseUWrapper` also allocate/reuse constructor cells.
  let arrReuseRcProcs : List Lir.FunId :=
    [Cfg.Rc.ArrayNative.arrIsUniqueProc layout] ++
    ctorIdxs.flatMap fun i =>
      [Cfg.Rc.ArrayNative.arrResetWrapper layout i,
       Cfg.Rc.ArrayNative.arrResetUWrapper layout i,
       Cfg.Rc.ArrayNative.arrReuseWrapper layout i,
       Cfg.Rc.ArrayNative.arrReuseUWrapper layout i]
  let arrReuseAllocProcs : List Lir.FunId :=
    ctorIdxs.flatMap fun i =>
      [Cfg.Rc.ArrayNative.arrReuseWrapper layout i,
       Cfg.Rc.ArrayNative.arrReuseUWrapper layout i]
  let rcProcs :=
    [layout.incWrapper, layout.decWrapper, layout.incProc, layout.decProc,
     drop, ops.incs,
     wf.set, wf.push, wf.pop, wf.extract, wf.copySlice, wf.ofList, wf.toList] ++
    mutArrWrappers ++ packedCountOps ++ countPackedWrappers ++ setUniqRcWrappers ++
    ensureUniqWrappers ++ arrReuseRcProcs
  let allocProcs :=
    (ctorIdxs.flatMap fun i => [layout.allocProc i, layout.allocWrapper i]) ++
    [ops.alloc, wf.set, wf.push, wf.pop, wf.extract, wf.copySlice,
     wf.ofList, wf.consCell, wf.toList] ++
    mutArrWrappers ++ packedAllocOps ++ packedMutOps ++ mutPackedWrappers ++ ensureUniqWrappers ++
    pushUniqProcs ++ arrReuseAllocProcs
  (rcProcs, allocProcs)

/-- Exact `(rcProcs, allocProcs)` runtime `Lir.FunId` lists for a plain-RC
`Recheck.RcReplay.Front`:
* When `front.fir.hasArrPrim = true`, delegates to `arrayRcProcIds` (all
  `ArrayNative.arrayProcs` `+0..125` plus constructor reuse procedures at
  `ArrayNative.arrReuseBase layout`).
* When `front.fir.hasArrPrim = false`, uses the native layout including
  `layout.isUniqueProc` and Track A4 `reset*`/`reuse*` wrappers. -/
def rcProcIds (front : Recheck.RcReplay.Front) : List Lir.FunId × List Lir.FunId :=
  let layout := front.layout
  let ctorIdxs := List.range layout.ctors.length
  if front.fir.hasArrPrim then
    arrayRcProcIds layout front.drop
  else
    let rcProcs :=
      [layout.incWrapper, layout.decWrapper, layout.incProc, layout.decProc,
       front.drop, layout.isUniqueProc] ++
      ctorIdxs.flatMap fun i =>
        [layout.resetWrapper i, layout.resetUWrapper i,
         layout.reuseWrapper i, layout.reuseUWrapper i]
    let allocProcs :=
      ctorIdxs.flatMap fun i =>
        [layout.allocProc i, layout.allocWrapper i,
         layout.reuseWrapper i, layout.reuseUWrapper i]
    (rcProcs, allocProcs)

/-! ### Counts the certified RC array lowering emits no code for

On the certified RC array route, `Cfg.Rc.ArrayNative.consume` rewrites the marker of an `inc 1` or
a `dec` of a register that the verified raw layout (`ArrayNative.verifiedArrLayout`, the layout
the lowering uses) proves to hold an untagged 64-bit word to `.bind dummy (.fir (.arg (.lit (.nat
0))))`: no count operation is emitted for it. Such actions (a loaded limb's `inc`, a carry's `dec`)
are in every IxMP kernel loop; the checks below read the program with them replaced by what the
lowering emits, so `@[no_rc]`/`@[no_alloc]` judge the counts the code performs. -/

/-- Whether count action `a` of source function `f` is one the array lowering emits no code for
(`ArrayNative.consume`'s first case). -/
def rawElided (L : Cfg.Rc.Raw.ArrLayout) (f : Nat) : Cfg.Rc.Action → Bool
  | .inc x n => n == 1 && (L.varWidth f x).isSome
  | .dec x => (L.varWidth f x).isSome

/-- Whether count action `a` of source function `f` is one the array lowering emits no count
operation for: a raw elision (`rawElided`), or a static drop (lane D: a release the classification
`uniqSets.decs` proves unique, of a value of packed array shape, `ArrayNative.staticDrop`), which the
lowering emits as a call of `Rt.Rc.Gen.freeLeaf`, a procedure that reads no count and is in neither
list. `uniqSets` is the lowering's own classification, recomputed here from the replayed front
(`DropUniq.collectAll`), never read from a certificate. -/
def countElided (L : Cfg.Rc.Raw.ArrLayout) (uniqSets : Cfg.Rc.ArrayUniq.ProgramUniqSets) (f : Nat) :
    Cfg.Rc.Action → Bool
  | .inc x n => rawElided L f (.inc x n)
  | .dec x => rawElided L f (.dec x) || Cfg.Rc.ArrayNative.staticDrop L uniqSets f x

/-- An instruction of source function `f` as the array lowering emits it, for the count checks:
an elided count marker becomes the binding `consume` emits for a raw elision (a static drop's call
of the free is no count operation either); every other instruction is kept. -/
def elideRawInstr (cfgSize : Nat) (L : Cfg.Rc.Raw.ArrLayout) (f : Nat) (i : Cfg.Instr)
    (uniqSets : Cfg.Rc.ArrayUniq.ProgramUniqSets := .leaf) : Cfg.Instr :=
  if Cfg.Rc.reserved cfgSize i then
    match Cfg.Rc.decode cfgSize i with
    | some (dummy, a) =>
      if countElided L uniqSets f a then .bind dummy (.fir (.arg (.lit (.nat 0)))) else i
    | none => i
  else i

/-- The Cfg program with every elided count marker replaced (`elideRawInstr`). -/
def elideRawCfg (L : Cfg.Rc.Raw.ArrLayout) (cfg : Cfg.Program)
    (uniqSets : Cfg.Rc.ArrayUniq.ProgramUniqSets := .leaf) : Cfg.Program :=
  { cfg with funs := Src.NatMap.ofList (cfg.funList.map fun (f, fd) =>
      (f, { fd with blocks := fd.blocks.map fun b =>
        { b with body := b.body.map (elideRawInstr cfg.size L f · uniqSets) } })) }

/-- The action tables without the elided actions. -/
def elideRawActions (L : Cfg.Rc.Raw.ArrLayout) (actions : NatMap Cfg.Rc.ActionTable)
    (uniqSets : Cfg.Rc.ArrayUniq.ProgramUniqSets := .leaf) : NatMap Cfg.Rc.ActionTable :=
  Src.NatMap.ofList (actions.toList.map fun (f, tbl) =>
    (f, Src.NatMap.ofList (tbl.toList.filter fun (_, a) => !countElided L uniqSets f a)))

/-- Dynamic RC runtime procedure IDs for a plain-RC `Recheck.RcReplay.Front` — procedures
that perform dynamic reference counting (`inc`, `isUnique`, dynamic `reset`/`reuse`,
`ensureUnique`, counted array ops) and remain strictly forbidden even under semantic `@[no_rc]`. -/
def dynRcProcIds (front : Recheck.RcReplay.Front) : List Lir.FunId :=
  let layout := front.layout
  let ctorIdxs := List.range layout.ctors.length
  if front.fir.hasArrPrim then
    let staticReuseProcs : List Lir.FunId :=
      ctorIdxs.flatMap fun i =>
        [Cfg.Rc.ArrayNative.arrResetUWrapper layout i,
         Cfg.Rc.ArrayNative.arrReuseUWrapper layout i]
    (arrayRcProcIds layout front.drop).1.filter fun p =>
      p != layout.decWrapper && p != layout.decProc && p != front.drop &&
      !staticReuseProcs.contains p
  else
    [layout.incWrapper, layout.incProc, layout.isUniqueProc] ++
    ctorIdxs.flatMap fun i => [layout.resetWrapper i, layout.reuseWrapper i]

/-- Build a `CheckCtx` for a plain-RC `Recheck.RcReplay.Front` paired with a
target `Lir.Program` (`front.lowered.program` or an optimized `optLir`) and
frame layouts, dispatching on `front.fir.hasArrPrim` via `rcProcIds`. On the array route the count
checks read the Cfg program and action tables without the counts the lowering elides or turns into
static drops (`elideRawCfg`, `elideRawActions`, with the lowering's classification recomputed from
the front's checked ownership bodies and signatures, `DropUniq.collectAll`). -/
def ctxOfRcFront (front : Recheck.RcReplay.Front) (lir : Lir.Program)
    (frames : List Xv.Stacking.FrameLayout) : CheckCtx :=
  let (rcProcs, allocProcs) := rcProcIds front
  let L := Cfg.Rc.ArrayNative.verifiedArrLayout front.fir
  let uniqSets := Cfg.Rc.DropUniq.collectAll front.fir front.own.bodies front.own.borrows
    front.own.uniqs
  { cfg := front.cfg.base
    rcActions := some (if front.fir.hasArrPrim then elideRawActions L front.cfg.actions uniqSets
      else front.cfg.actions)
    rcProcs
    allocProcs
    lir
    frames
    lam := some front.lam
    countCfg := if front.fir.hasArrPrim then some (elideRawCfg L front.cfg.base uniqSets) else none
    rcOwn := some {
      fir := Own.Plain.enrichWrittenContractsFrom front.src front.anf front.fir
      own := front.own
      dynRcProcs := dynRcProcIds front }
    inPlaceOwn := some {
      fir := Own.Plain.enrichWrittenContractsFrom front.src front.anf front.fir
      own := front.own
      forbiddenProcs :=
        Own.Plain.InPlace.inPlaceForbiddenProcs front.layout front.fir.hasArrPrim
      growthProcs := Own.Plain.InPlace.inPlaceGrowthProcs front.layout front.fir.hasArrPrim }
    boxedProcs := UnboxedCheck.boxedOrTaggedProcs front.layout front.fir.hasArrPrim
    arrLayout := if front.fir.hasArrPrim then some L
      else some (UnboxedCheck.scalarArrLayout front.fir front.cfg.raw)
    scalarRaw := if front.fir.hasArrPrim then none else some front.cfg.raw
    writtenOrigins := writtenContractOrigins front.src
    preOptReach := preOptReachOf front.anf
    firOpt := some ((Fir.lowerArr front.anf).toOption <|> (Fir.lower front.anf).toOption, front.fir) }

/-- Build a `CheckCtx` for a plain-RC `Recheck.RcReplay.Artifact` and its
frame layouts (identifying all RC, allocation, and array/reuse runtime
procedures via `rcProcIds`). -/
def ctxOfRcArtifact (art : Recheck.RcReplay.Artifact)
    (frames : List Xv.Stacking.FrameLayout) : CheckCtx :=
  ctxOfRcFront art.front art.front.lowered.program frames

/-- Enforce `asserts` on a Phase 1 `Recheck.Artifact`. -/
def checkArtifact (asserts : NatMap _root_.Ixon.DefAsserts) (art : Recheck.Artifact)
    (frames? : Option (List Xv.Stacking.FrameLayout) := none)
    (witness? : Option StackWitness := none) : Except Err Unit :=
  check (ctxOfArtifact art frames?) asserts witness?

/-- Enforce `asserts` on a plain-RC `Recheck.RcReplay.Artifact`. -/
def checkRcArtifact (asserts : NatMap _root_.Ixon.DefAsserts)
    (art : Recheck.RcReplay.Artifact) (frames : List Xv.Stacking.FrameLayout)
    (witness? : Option StackWitness := none) : Except Err Unit :=
  check (ctxOfRcArtifact art frames) asserts witness?

/-- Enforce decoded Ixon v5 `Definition.asserts` from `KernelFront.Reading` on
a Phase 1 `Recheck.Artifact` and its `Recheck.Cert` (including middle-end
inline-preservation checks). -/
def checkWithReading (rd : Src.KernelFront.Reading) (art : Recheck.Artifact)
    (cert : Recheck.Cert) (witness? : Option StackWitness := none) : Except Err Unit := do
  let asserts := rd.assertsMap art.src
  checkMidNoUnsafeInline asserts art.src art.lam cert.mid
  checkArtifact asserts art (some cert.frames) witness?

/-- Enforce decoded Ixon v5 `Definition.asserts` from `KernelFront.Reading` on
a plain-RC `Recheck.RcReplay.Artifact` and its `Recheck.RcReplay.Cert` (including
middle-end inline-preservation checks). -/
def checkRcWithReading (rd : Src.KernelFront.Reading) (art : Recheck.RcReplay.Artifact)
    (cert : Recheck.RcReplay.Cert) (witness? : Option StackWitness := none) : Except Err Unit := do
  let asserts := rd.assertsMap art.front.src
  checkMidNoUnsafeInline asserts art.front.src art.front.lam cert.base.mid
  checkRcArtifact asserts art cert.base.frames witness?

/-- Run `Recheck.run` and enforce decoded Ixon v5 `Definition.asserts` from `rd`. -/
def runWithReading (cfg : Config) (P : Src.Program) (rd : Src.KernelFront.Reading)
    (c : Cert) (witness? : Option StackWitness := none) : Except Err Artifact := do
  let art ← Recheck.run cfg P c
  checkWithReading rd art c witness?
  pure art

/-- Run unified 12/12 `RcReplay.runUnified` and enforce decoded Ixon v5 `Definition.asserts` from `rd`. -/
def runRcWithReading (cfg : Config) (P : Src.Program) (rd : Src.KernelFront.Reading)
    (c : RcReplay.Cert) (witness? : Option StackWitness := none) : Except Err RcReplay.Artifact := do
  let art ← RcReplay.runUnified cfg P c
  checkRcWithReading rd art c witness?
  pure art

theorem runWithReading_ok {cfg : Config} {P : Src.Program} {rd : Src.KernelFront.Reading}
    {c : Cert} {witness? : Option StackWitness} {art : Artifact}
    (h : runWithReading cfg P rd c witness? = .ok art) :
    Recheck.run cfg P c = .ok art ∧ checkWithReading rd art c witness? = .ok () := by
  unfold runWithReading at h
  simp only [bind, Except.bind] at h
  cases hr : Recheck.run cfg P c with
  | error e => simp [hr] at h
  | ok a =>
    simp only [hr] at h
    cases hc : checkWithReading rd a c witness? with
    | error e => simp [hc] at h
    | ok u =>
      cases u
      simp only [hc, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, hc⟩

theorem runRcWithReading_ok {cfg : Config} {P : Src.Program} {rd : Src.KernelFront.Reading}
    {c : RcReplay.Cert} {witness? : Option StackWitness} {art : RcReplay.Artifact}
    (h : runRcWithReading cfg P rd c witness? = .ok art) :
    RcReplay.runUnified cfg P c = .ok art ∧ checkRcWithReading rd art c witness? = .ok () := by
  unfold runRcWithReading at h
  simp only [bind, Except.bind] at h
  cases hr : RcReplay.runUnified cfg P c with
  | error e => simp [hr] at h
  | ok a =>
    simp only [hr] at h
    cases hc : checkRcWithReading rd a c witness? with
    | error e => simp [hc] at h
    | ok u =>
      cases u
      simp only [hc, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, hc⟩

/-! ## Soundness proofs -/

/-- If `checkReachClosed P f reach = true`, every `g` transitively reachable
from `f` (`Reach P f g`) lies in `reach`. -/
theorem reach_mem_of_closed {P : Lir.Program} {f : Lir.FunId} {reach : List Lir.FunId}
    (hcl : checkReachClosed P f reach = true) :
    ∀ {g : Lir.FunId}, Reach P f g → g ∈ reach := by
  unfold checkReachClosed at hcl
  rw [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at hcl
  obtain ⟨hf, hclosed⟩ := hcl
  intro g hr
  induction hr with
  | refl => exact hf
  | step _ hedge ih =>
    have hg := hclosed _ ih
    rcases hedge with ⟨fn, hfn, hmem⟩ | ⟨fn, hfn, hmem⟩
    · rw [hfn] at hg
      rw [List.all_eq_true] at hg
      exact List.contains_iff_mem.1 (hg _ (List.mem_append_left _ hmem))
    · rw [hfn] at hg
      rw [List.all_eq_true] at hg
      exact List.contains_iff_mem.1 (hg _ (List.mem_append_right _ hmem))

/-- Zero-RC / BigNat constructor header initialization (`[v + 4] := imm`) is NOT
flagged as an inline RC header mutation. -/
theorem stmtWritesRcHeader_imm_false (v : Lir.VReg) (w : Lir.Word) :
    stmtWritesRcHeader (.store .w32 { base := some (.v v), index := none, disp := 4 } (.imm w)) =
      false := rfl

theorem stmtWritesRcHeader_eq_true_iff (s : Lir.Stmt) :
    stmtWritesRcHeader s = true ↔
      ∃ v1 v2, s = .store .w32 { base := some (.v v1), index := none, disp := 4 } (.v v2) := by
  constructor
  · intro h
    cases s with
    | assign _ _ => simp [stmtWritesRcHeader] at h
    | limb _ _ _ => simp [stmtWritesRcHeader] at h
    | call _ _ _ => simp [stmtWritesRcHeader] at h
    | store w m a =>
      cases w with
      | w8 | w16 | w64 => simp [stmtWritesRcHeader] at h
      | w32 =>
        rcases m with ⟨base, idx, disp⟩
        cases base with
        | none => simp [stmtWritesRcHeader] at h
        | some b =>
          cases b with
          | ctx => simp [stmtWritesRcHeader] at h
          | v v1 =>
            cases idx with
            | some _ => simp [stmtWritesRcHeader] at h
            | none =>
              cases a with
              | imm _ => simp [stmtWritesRcHeader] at h
              | v v2 =>
                simp only [stmtWritesRcHeader, beq_iff_eq] at h
                subst h
                exact ⟨v1, v2, rfl⟩
  · rintro ⟨v1, v2, rfl⟩
    rfl

theorem funcHasRc_eq_false_spec {cfg : Cfg.Program} {rcActions : Option (NatMap Cfg.Rc.ActionTable)}
    {rcProcs : List Lir.FunId} {P : Lir.Program} {g : Lir.FunId}
    (h : funcHasRc cfg rcActions rcProcs P g = false) :
    ∃ fn,
      P.funcs[g]? = some fn ∧
      g ∉ rcProcs ∧
      (∀ c ∈ callees fn, c ∉ rcProcs) ∧
      (∀ b ∈ fn.blocks.toList, ∀ s ∈ b.body.toList,
        ∀ v1 v2, s ≠ .store .w32 { base := some (.v v1), index := none, disp := 4 } (.v v2)) := by
  unfold funcHasRc at h
  simp only [Bool.or_eq_false_iff] at h
  have hlir := h.2
  cases hfn : P.funcs[g]? with
  | none => simp [hfn] at hlir
  | some fn =>
    simp only [hfn, Bool.or_eq_false_iff] at hlir
    obtain ⟨⟨hgNot, hlirRc⟩, -⟩ := hlir
    simp only [Bool.or_eq_false_iff, lirHasRc, lirHasRcCall, lirHasInlineRcStore] at hlirRc
    obtain ⟨hcallNot, hstoreNot⟩ := hlirRc
    refine ⟨fn, rfl, ?_, ?_, ?_⟩
    · intro hmem
      have : rcProcs.contains g = true := List.contains_iff_mem.2 hmem
      rw [this] at hgNot
      cases hgNot
    · intro c hc hmem
      have h1 : (callees fn).any rcProcs.contains = true :=
        List.any_eq_true.2 ⟨c, hc, List.contains_iff_mem.2 hmem⟩
      rw [h1] at hcallNot
      cases hcallNot
    · intro b hb s hs v1 v2 hEq
      have hst : stmtWritesRcHeader s = true := (stmtWritesRcHeader_eq_true_iff s).2 ⟨v1, v2, hEq⟩
      have hb' : b.body.toList.any stmtWritesRcHeader = true :=
        List.any_eq_true.2 ⟨s, hs, hst⟩
      have ha : (fn.blocks.toList.any fun blk => blk.body.toList.any stmtWritesRcHeader) = true :=
        List.any_eq_true.2 ⟨b, hb, hb'⟩
      rw [ha] at hstoreNot
      cases hstoreNot

/-- **Soundness of `@[no_rc]`**: if `checkNoRc` accepts, NO function `g`
transitively reachable from `f` performs any RC operation (`funcHasRc = false`):
every reachable `g` exists in `P.funcs`, is not itself in `rcProcs`, invokes no
procedure in `rcProcs`, and contains no inline RC header store
`.store .w32 { base := some (.v _), index := none, disp := 4 } (.v _)`. -/
theorem checkNoRc_sound {cfg : Cfg.Program} {rcActions : Option (NatMap Cfg.Rc.ActionTable)}
    {rcProcs : List Lir.FunId} {P : Lir.Program} {f : Lir.FunId} {reach : List Lir.FunId}
    (h : checkNoRc cfg rcActions rcProcs P f reach = true) :
    ∀ g, Reach P f g →
      funcHasRc cfg rcActions rcProcs P g = false ∧
      ∃ fn, P.funcs[g]? = some fn ∧
        g ∉ rcProcs ∧
        (∀ c ∈ callees fn, c ∉ rcProcs) ∧
        (∀ b ∈ fn.blocks.toList, ∀ s ∈ b.body.toList,
          ∀ v1 v2, s ≠ .store .w32 { base := some (.v v1), index := none, disp := 4 } (.v v2)) := by
  unfold checkNoRc at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  intro g hrg
  have hmem := reach_mem_of_closed h.1 hrg
  have hok : funcHasRc cfg rcActions rcProcs P g = false := by
    simpa using h.2 g hmem
  exact ⟨hok, funcHasRc_eq_false_spec hok⟩

/-- **Soundness of `@[no_alloc]`**: if `checkNoAlloc` accepts, every `g`
transitively reachable from `f` has BOTH `funcHasRc = false` (no `rcProcs` calls
and no inline RC header stores, since `noAlloc` implies `noRc`) AND
`funcHasAlloc = false` (no Cfg dynamic `alloc`, no `.fail .heap`, no `bumpOff`
store, no allocation runtime calls). -/
theorem checkNoAlloc_sound {cfg : Cfg.Program} {rcActions : Option (NatMap Cfg.Rc.ActionTable)}
    {rcProcs allocProcs : List Lir.FunId} {P : Lir.Program} {f : Lir.FunId}
    {reach : List Lir.FunId}
    (h : checkNoAlloc cfg rcActions rcProcs allocProcs P f reach = true) :
    ∀ g, Reach P f g →
      funcHasRc cfg rcActions rcProcs P g = false ∧
      funcHasAlloc cfg allocProcs P g = false ∧
      ∃ fn, P.funcs[g]? = some fn ∧
        g ∉ rcProcs ∧
        (∀ c ∈ callees fn, c ∉ rcProcs) ∧
        (∀ b ∈ fn.blocks.toList, ∀ s ∈ b.body.toList,
          ∀ v1 v2, s ≠ .store .w32 { base := some (.v v1), index := none, disp := 4 } (.v v2)) := by
  unfold checkNoAlloc at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have hrc := checkNoRc_sound h.1
  unfold checkNoRc at h
  rw [Bool.and_eq_true] at h
  intro g hrg
  have hmem := reach_mem_of_closed h.1.1 hrg
  have halloc := h.2 g hmem
  obtain ⟨hrcF, hspec⟩ := hrc g hrg
  exact ⟨hrcF, by simpa using halloc, hspec⟩

/-- Properties extracted from `checkStackNode P frames B g = true`. -/
theorem checkStackNode_spec {P : Lir.Program} {frames : List Xv.Stacking.FrameLayout}
    {B : StackWitness} {g : Lir.FunId} (h : checkStackNode P frames B g = true) :
    ∃ fn fl bg,
      P.funcs[g]? = some fn ∧
      frames[g]? = some fl ∧
      B.get? g = some bg ∧
      fl.size + 8 ≤ bg ∧
      (∀ h ∈ nonTailCallees fn, ∃ bh, B.get? h = some bh ∧ fl.size + 8 + bh ≤ bg) ∧
      (∀ h ∈ tailCallees fn, ∃ bh, B.get? h = some bh ∧ bh ≤ bg) := by
  unfold checkStackNode at h
  cases hfn : P.funcs[g]? with
  | none => simp [hfn] at h
  | some fn =>
    cases hfl : frames[g]? with
    | none => simp [hfn, hfl] at h
    | some fl =>
      cases hbg : B.get? g with
      | none => simp [hfn, hfl, hbg] at h
      | some bg =>
        simp only [hfn, hfl, hbg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        obtain ⟨⟨hself, hnt⟩, ht⟩ := h
        refine ⟨fn, fl, bg, rfl, rfl, rfl, hself, ?_, ?_⟩
        · intro c hc
          have h1 := hnt c hc
          cases hbh : B.get? c with
          | none => simp [hbh] at h1
          | some bh =>
            simp only [hbh, decide_eq_true_eq] at h1
            exact ⟨bh, rfl, h1⟩
        · intro c hc
          have h1 := ht c hc
          cases hbh : B.get? c with
          | none => simp [hbh] at h1
          | some bh =>
            simp only [hbh, decide_eq_true_eq] at h1
            exact ⟨bh, rfl, h1⟩

/-- **Soundness of `checkStackWitness`**: every `g` transitively reachable
from `f` carries a witness bound `B(g)` satisfying `fl(g).size + 8 ≤ B(g)`,
strict decrease `fl(g).size + 8 + B(h) ≤ B(g)` across every non-tail call, and
non-increase `B(h) ≤ B(g)` across every tail call. -/
theorem checkStackWitness_sound {P : Lir.Program} {frames : List Xv.Stacking.FrameLayout}
    {f : Lir.FunId} {reach : List Lir.FunId} {B : StackWitness}
    (h : checkStackWitness P frames f reach B = true) :
    ∀ g, Reach P f g →
      ∃ fn fl bg,
        P.funcs[g]? = some fn ∧
        frames[g]? = some fl ∧
        B.get? g = some bg ∧
        fl.size + 8 ≤ bg ∧
        (∀ h ∈ nonTailCallees fn, ∃ bh, B.get? h = some bh ∧ fl.size + 8 + bh ≤ bg) ∧
        (∀ h ∈ tailCallees fn, ∃ bh, B.get? h = some bh ∧ bh ≤ bg) := by
  unfold checkStackWitness at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  intro g hrg
  exact checkStackNode_spec (h.2 g (reach_mem_of_closed h.1 hrg))

/-- A finite call path from `g` to `h` in `P`, accumulating the total active
stack bytes pushed along non-tail edges (`bytes`). -/
inductive CallPath (P : Lir.Program) (frames : List Xv.Stacking.FrameLayout) :
    Lir.FunId → Lir.FunId → Nat → Prop where
  | nil (g : Lir.FunId) : CallPath P frames g g 0
  | nonTail {g m h n : Lir.FunId} {fl : Xv.Stacking.FrameLayout} :
      NonTailEdge P g m →
      frames[g]? = some fl →
      CallPath P frames m h n →
      CallPath P frames g h (fl.size + 8 + n)
  | tail {g m h n : Lir.FunId} :
      TailEdge P g m →
      CallPath P frames m h n →
      CallPath P frames g h n

/-- **Quantitative stack-depth bound**: along ANY dynamic call path from `g`
(reachable from `f`) to `h`, the accumulated frame bytes `bytes` plus `B(h)`
never exceed `B(g)`. In particular, total active stack bytes along any chain
from `f` are bounded by `B(f)`. -/
theorem stackWitness_depth_bound {P : Lir.Program} {frames : List Xv.Stacking.FrameLayout}
    {f : Lir.FunId} {reach : List Lir.FunId} {B : StackWitness}
    (hw : checkStackWitness P frames f reach B = true) :
    ∀ {g h bytes}, Reach P f g → CallPath P frames g h bytes →
      ∃ bg bh, B.get? g = some bg ∧ B.get? h = some bh ∧ bytes + bh ≤ bg := by
  intro g h bytes hrg hpath
  induction hpath with
  | nil g =>
    obtain ⟨_, _, bg, _, _, hbg, _, _, _⟩ := checkStackWitness_sound hw g hrg
    exact ⟨bg, bg, hbg, hbg, by omega⟩
  | @nonTail g m h n fl hedge hfl hrest ih =>
    obtain ⟨fn, fl', bg, hfn, hfl', hbg, _, hnt, _⟩ := checkStackWitness_sound hw g hrg
    obtain ⟨fn', hfn', hmem⟩ := hedge
    rw [hfn] at hfn'; cases hfn'
    rw [hfl] at hfl'; cases hfl'
    obtain ⟨bm, hbm, hle⟩ := hnt m hmem
    have hrm : Reach P f m := Reach.step hrg (Or.inl ⟨fn, hfn, hmem⟩)
    obtain ⟨bm', bh, hbm', hbh, hih⟩ := ih hrm
    rw [hbm] at hbm'; cases hbm'
    exact ⟨bg, bh, hbg, hbh, by omega⟩
  | @tail g m h n hedge hrest ih =>
    obtain ⟨fn, fl, bg, hfn, _, hbg, _, _, ht⟩ := checkStackWitness_sound hw g hrg
    obtain ⟨fn', hfn', hmem⟩ := hedge
    rw [hfn] at hfn'; cases hfn'
    obtain ⟨bm, hbm, hle⟩ := ht m hmem
    have hrm : Reach P f m := Reach.step hrg (Or.inr ⟨fn, hfn, hmem⟩)
    obtain ⟨bm', bh, hbm', hbh, hih⟩ := ih hrm
    rw [hbm] at hbm'; cases hbm'
    exact ⟨bg, bh, hbg, hbh, by omega⟩

/-- **Acyclicity of non-tail calls**: under a valid `StackWitness`, NO cycle
in `Reach(f)` can contain a non-tail call (ruling out direct non-tail
recursion, mutual non-tail recursion, and mixed tail/non-tail cycles). -/
theorem stackWitness_no_nontail_cycle {P : Lir.Program} {frames : List Xv.Stacking.FrameLayout}
    {f : Lir.FunId} {reach : List Lir.FunId} {B : StackWitness}
    (hw : checkStackWitness P frames f reach B = true)
    {g m bytes : Nat} (hrg : Reach P f g)
    (hedge : NonTailEdge P g m) (hback : CallPath P frames m g bytes) : False := by
  obtain ⟨_, fl, _, _, hfl, _, _, _, _⟩ := checkStackWitness_sound hw g hrg
  have hcyc : CallPath P frames g g (fl.size + 8 + bytes) :=
    CallPath.nonTail hedge hfl hback
  obtain ⟨bg, bg', hbg, hbg', hle⟩ := stackWitness_depth_bound hw hrg hcyc
  rw [hbg] at hbg'; cases hbg'
  omega

/-- **Soundness of semantic `@[no_rc]` gate (`checkSemanticNoRcGate`, O2 / T3)**:
when `checkSemanticNoRcGate` accepts, NO function transitively reachable from `f` in `P`
invokes any dynamic RC runtime procedure (`dynRcProcs`), every reachable user function
(`g < cfgSize`) is in `noRcFuns`, and the whole-program ownership map passes
`Own.Plain.checkSemanticNoRc` under `inferDeepAuto` (which itself guarantees
`checkDeepOwnedHonoured`, `writtenHonoured`, zero `.inc`/`.ensureUnique`, static-unique
`reset`/`reuse`/`dropSlot`, and static deep drops of `dun` values). -/
theorem checkSemanticNoRcGate_sound {cfgSize : Nat} {rcOwn : RcOwnCtx} {noRcFuns : Src.NatSet}
    {P : Lir.Program} {f : Lir.FunId} {reach : List Lir.FunId}
    (h : checkSemanticNoRcGate cfgSize rcOwn noRcFuns P f reach = .ok ()) :
    (∀ g, Reach P f g → funcHasDynRc rcOwn.dynRcProcs P g = false) ∧
    (∀ g, Reach P f g → g < cfgSize → noRcFuns.contains g = true) ∧
    (let (duns, jUniqsMap, jDunsMap) :=
      Own.Plain.inferDeepAuto rcOwn.fir rcOwn.own.bodies rcOwn.own.borrows rcOwn.own.uniqs
     Own.Plain.checkSemanticNoRc rcOwn.fir rcOwn.own.bodies noRcFuns
      rcOwn.own.borrows rcOwn.own.uniqs duns jUniqsMap jDunsMap = true) := by
  unfold checkSemanticNoRcGate at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  cases hcl : checkReachClosed P f reach with
  | false => simp [hcl] at h
  | true =>
    simp only [hcl, ↓reduceIte] at h
    cases hdyn : reach.find? (funcHasDynRc rcOwn.dynRcProcs P) with
    | some g => simp [hdyn] at h
    | none =>
      simp only [hdyn] at h
      cases husr : reach.find? (fun g => g < cfgSize && !noRcFuns.contains g) with
      | some g => simp [husr] at h
      | none =>
        simp only [husr] at h
        refine ⟨?_, ?_, ?_⟩
        · intro g hrg
          have hmem := reach_mem_of_closed hcl hrg
          have hnf := List.find?_eq_none.mp hdyn g hmem
          simpa using hnf
        · intro g hrg hlt
          have hmem := reach_mem_of_closed hcl hrg
          have hnf := List.find?_eq_none.mp husr g hmem
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hnf
          cases hc : noRcFuns.contains g with
          | true => rfl
          | false => exact absurd ⟨hlt, hc⟩ hnf
        · dsimp only
          simp only [Own.Plain.checkSemanticNoRc, h, Except.isOk, Except.toBool]

/-- **O1 Written-contract soundness of `DefAsserts.check`**: whenever `DefAsserts.check`
accepts a plain-RC context carrying `ctx.rcOwn = some rcOwn`, every written `@borrowed`
and `@unique` mode contract in `rcOwn.fir` is honoured (`Own.Plain.writtenHonoured = true`). -/
theorem check_writtenHonoured {ctx : CheckCtx} {asserts : NatMap _root_.Ixon.DefAsserts}
    {witness? : Option StackWitness} {rcOwn : RcOwnCtx}
    (h : check ctx asserts witness? = .ok ()) (hown : ctx.rcOwn = some rcOwn) :
    Own.Plain.writtenHonoured rcOwn.fir rcOwn.own.borrows rcOwn.own.uniqs = true := by
  unfold check at h
  rw [hown] at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hw : Own.Plain.writtenHonouredE rcOwn.fir rcOwn.own.borrows rcOwn.own.uniqs with
  | error e => simp [hw] at h
  | ok u => simp [Own.Plain.writtenHonoured, hw, Except.isOk, Except.toBool]

/-- **O1 Written-contract fail-closed soundness on zero-RC / immortal / BigNat routes**:
whenever `DefAsserts.check` accepts a context with `ctx.rcOwn = none` and
`ctx.writtenFir = some fir`, `fir` carries no enforced written `@borrowed` or `@unique`
contract (`Own.Plain.writtenHonoured fir .leaf .leaf = true`). -/
theorem check_writtenHonoured_zeroRc {ctx : CheckCtx} {asserts : NatMap _root_.Ixon.DefAsserts}
    {witness? : Option StackWitness} {fir : Fir.Program}
    (h : check ctx asserts witness? = .ok ()) (hown : ctx.rcOwn = none)
    (hwf : ctx.writtenFir = some fir) :
    Own.Plain.writtenHonoured fir .leaf .leaf = true := by
  unfold check at h
  rw [hown, hwf] at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hw : Own.Plain.writtenHonouredE fir .leaf .leaf with
  | error e => simp [hw] at h
  | ok u => simp [Own.Plain.writtenHonoured, hw, Except.isOk, Except.toBool]

/-- **Verifier-side zero-RC written-contract guarantee for `DefAsserts.checkWithReading`**:
any `ixcc/cert/1` accepted by `checkWithReading` carries no enforced written
`@borrowed`/`@unique` contract in its contract-enriched FIR. -/
theorem checkWithReading_writtenHonoured_zeroRc {rd : Src.KernelFront.Reading}
    {art : Recheck.Artifact} {cert : Recheck.Cert} {witness? : Option StackWitness}
    (h : checkWithReading rd art cert witness? = .ok ()) :
    Own.Plain.writtenHonoured
      (Own.Plain.enrichWrittenContractsFrom art.src art.anf art.fir) .leaf .leaf = true := by
  unfold checkWithReading checkArtifact at h
  simp only [bind, Except.bind] at h
  cases hm : checkMidNoUnsafeInline (rd.assertsMap art.src) art.src art.lam cert.mid with
  | error e => simp [hm] at h
  | ok u =>
    cases u
    simp only [hm] at h
    exact check_writtenHonoured_zeroRc h rfl rfl

/-- **Soundness of `checkFunAsserts` on `@[no_rc]`**: acceptance guarantees EITHER
syntactic RC-freedom (`∀ g, Reach → funcHasRc = false`) OR certified semantic `@[no_rc]`
(`checkSemanticNoRcGate_sound`: zero dynamic RC procs reachable, every reachable user
function in `noRcFuns`, and `Own.Plain.checkSemanticNoRc = true`). -/
theorem checkFunAsserts_noRc_sound {ctx : CheckCtx} {f : Lir.FunId} {a : _root_.Ixon.DefAsserts}
    {witness? : Option StackWitness} {noRcFuns : Src.NatSet}
    {inPlaceFuns : Src.NatSet}
    (h : checkFunAsserts ctx f a witness? noRcFuns inPlaceFuns = .ok ()) (ha : a.alloc = .noRc) :
    (∀ g, Reach ctx.lir f g → funcHasRc ctx.rcCfg ctx.rcActions ctx.rcProcs ctx.lir g = false) ∨
    (∃ rcOwn, ctx.rcOwn = some rcOwn ∧
      (∀ g, Reach ctx.lir f g → funcHasDynRc rcOwn.dynRcProcs ctx.lir g = false) ∧
      (∀ g, Reach ctx.lir f g → g < ctx.cfg.size → noRcFuns.contains g = true) ∧
      (let (duns, jUniqsMap, jDunsMap) :=
        Own.Plain.inferDeepAuto rcOwn.fir rcOwn.own.bodies rcOwn.own.borrows rcOwn.own.uniqs
       Own.Plain.checkSemanticNoRc rcOwn.fir rcOwn.own.bodies noRcFuns
        rcOwn.own.borrows rcOwn.own.uniqs duns jUniqsMap jDunsMap = true)) := by
  unfold checkFunAsserts at h
  have hne : (a == ({} : _root_.Ixon.DefAsserts)) = false := by
    cases a with
    | mk alloc bs =>
      simp only at ha
      subst ha
      rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  cases hreach : computeReach ctx.lir f with
  | none => simp [hreach] at h
  | some reach =>
    simp only [hreach, ha] at h
    obtain ⟨u, hext⟩ : ∃ u, checkExtAsserts ctx f a reach inPlaceFuns = .ok u := by
      cases hx : checkExtAsserts ctx f a reach inPlaceFuns with
      | error e => simp [hx] at h
      | ok u => exact ⟨u, rfl⟩
    simp only [hext] at h
    cases hsyn : checkNoRc ctx.rcCfg ctx.rcActions ctx.rcProcs ctx.lir f reach with
    | true => exact Or.inl fun g hg => (checkNoRc_sound hsyn g hg).1
    | false =>
      simp only [hsyn, Bool.false_eq_true, ↓reduceIte] at h
      cases hown : ctx.rcOwn with
      | none => simp [hown] at h
      | some rcOwn =>
        simp only [hown] at h
        cases hsem : checkSemanticNoRcGate ctx.cfg.size rcOwn noRcFuns ctx.lir f reach with
        | error e => simp [hsem] at h
        | ok u =>
          cases u
          exact Or.inr ⟨rcOwn, rfl, checkSemanticNoRcGate_sound hsem⟩

/-- **Soundness of `checkFunAsserts` on `@[no_alloc]` (D-P1c)**: `@[no_alloc]` NEVER takes
the semantic `@[no_rc]` path — acceptance strictly guarantees zero RC operations AND zero
allocations/frees across the entire transitive call graph `Reach(f)`. -/
theorem checkFunAsserts_noAlloc_sound {ctx : CheckCtx} {f : Lir.FunId} {a : _root_.Ixon.DefAsserts}
    {witness? : Option StackWitness} {noRcFuns : Src.NatSet}
    {inPlaceFuns : Src.NatSet}
    (h : checkFunAsserts ctx f a witness? noRcFuns inPlaceFuns = .ok ()) (ha : a.alloc = .noAlloc) :
    ∀ g, Reach ctx.lir f g →
      funcHasRc ctx.rcCfg ctx.rcActions ctx.rcProcs ctx.lir g = false ∧
      funcHasAlloc ctx.rcCfg ctx.allocProcs ctx.lir g = false := by
  unfold checkFunAsserts at h
  have hne : (a == ({} : _root_.Ixon.DefAsserts)) = false := by
    cases a with
    | mk alloc bs =>
      simp only at ha
      subst ha
      rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  cases hreach : computeReach ctx.lir f with
  | none => simp [hreach] at h
  | some reach =>
    simp only [hreach, ha] at h
    obtain ⟨u, hext⟩ : ∃ u, checkExtAsserts ctx f a reach inPlaceFuns = .ok u := by
      cases hx : checkExtAsserts ctx f a reach inPlaceFuns with
      | error e => simp [hx] at h
      | ok u => exact ⟨u, rfl⟩
    simp only [hext] at h
    cases hna : checkNoAlloc ctx.rcCfg ctx.rcActions ctx.rcProcs ctx.allocProcs ctx.lir f reach with
    | false => simp [hna] at h
    | true => exact fun g hg => ⟨(checkNoAlloc_sound hna g hg).1, (checkNoAlloc_sound hna g hg).2.1⟩

/-- An accepted `checkExtAsserts` with `inPlace` set has an accepted `checkInPlaceLir`. -/
theorem checkExtAsserts_inPlace {ctx : CheckCtx} {f : Lir.FunId} {a : _root_.Ixon.DefAsserts}
    {reach : List Lir.FunId} {inPlaceFuns : Src.NatSet}
    (h : checkExtAsserts ctx f a reach inPlaceFuns = .ok ()) (ha : a.inPlace = true) :
    Own.Plain.InPlace.checkInPlaceLir ctx.cfg.size ctx.inPlaceOwn inPlaceFuns ctx.lir f reach =
      .ok () := by
  unfold checkExtAsserts at h
  simp only [ha, ↓reduceIte, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  cases hc : Own.Plain.InPlace.checkInPlaceLir ctx.cfg.size ctx.inPlaceOwn inPlaceFuns ctx.lir f
      reach with
  | error e => simp [hc] at h
  | ok u => rfl

/-- **Soundness of `checkFunAsserts` on `@[in_place]`**: acceptance yields the conclusion of
`Own.Plain.InPlace.checkInPlace_sound` over the asserted function's reach, on the context's
plain-RC ownership witness (`ctx.inPlaceOwn`, so zero-RC/immortal routes never accept). A
structural statement about the checker's conjuncts, not an execution-level one. -/
theorem checkFunAsserts_inPlace_sound {ctx : CheckCtx} {f : Lir.FunId}
    {a : _root_.Ixon.DefAsserts} {witness? : Option StackWitness} {noRcFuns : Src.NatSet}
    {inPlaceFuns : Src.NatSet}
    (h : checkFunAsserts ctx f a witness? noRcFuns inPlaceFuns = .ok ()) (ha : a.inPlace = true) :
    ∃ rcOwn : Own.Plain.InPlace.InPlaceOwnCtx,
      ctx.inPlaceOwn = some rcOwn ∧
      (∀ g, Own.Plain.InPlace.LirReach ctx.lir f g →
        Own.Plain.InPlace.funcHasInPlaceFallback rcOwn.forbiddenProcs ctx.lir g = false) ∧
      (∀ g, Own.Plain.InPlace.LirReach ctx.lir f g → g < ctx.cfg.size →
        inPlaceFuns.contains g = true) ∧
      (let (duns, jUniqsMap, jDunsMap) :=
        Own.Plain.inferDeepAuto rcOwn.fir rcOwn.own.bodies rcOwn.own.borrows rcOwn.own.uniqs
       Own.Plain.checkDeepOwnedHonoured rcOwn.fir rcOwn.own.bodies
         rcOwn.own.borrows rcOwn.own.uniqs duns jUniqsMap jDunsMap false = true ∧
       ∀ g, g < rcOwn.fir.size → inPlaceFuns.contains g = true →
         ∃ fd body,
           rcOwn.fir.fun? g = some fd ∧
           rcOwn.own.bodies.get? g = some body ∧
           Own.Plain.erases body fd.body = true ∧
           Own.Plain.InPlace.checkInPlaceCode inPlaceFuns .leaf
             (Own.Plain.DeepCtx.entryWith (fd.params.map (·.1)) (rcOwn.own.borrows.getD g [])
               (rcOwn.own.uniqs.getD g ([], false)).1 (duns.getD g ([], false)).1)
             body rcOwn.own.borrows rcOwn.own.uniqs duns
             (rcOwn.own.uniqs.getD g ([], false)).2 (duns.getD g ([], false)).2
             rcOwn.fir.ctors rcOwn.fir.known (jUniqsMap.getD g .leaf) (jDunsMap.getD g .leaf)
             false = .ok () ∧
           Own.Plain.InPlace.InPlaceCodeSafe inPlaceFuns body) := by
  unfold checkFunAsserts at h
  have hne : (a == ({} : _root_.Ixon.DefAsserts)) = false := by
    cases hb : a == ({} : _root_.Ixon.DefAsserts) with
    | false => rfl
    | true =>
      have hab := eq_of_beq hb
      subst hab
      exact absurd ha (by decide)
  simp only [hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  cases hreach : computeReach ctx.lir f with
  | none => simp [hreach] at h
  | some reach =>
    simp only [hreach] at h
    obtain ⟨u, hext⟩ : ∃ u, checkExtAsserts ctx f a reach inPlaceFuns = .ok u := by
      cases hx : checkExtAsserts ctx f a reach inPlaceFuns with
      | error e => simp [hx] at h
      | ok u => exact ⟨u, rfl⟩
    exact Own.Plain.InPlace.checkInPlace_sound (checkExtAsserts_inPlace hext ha)

/-- An accepted `checkExtAsserts` with `unboxed` set has an accepted `checkUnboxedRoute`. -/
theorem checkExtAsserts_unboxed {ctx : CheckCtx} {f : Lir.FunId} {a : _root_.Ixon.DefAsserts}
    {reach : List Lir.FunId} {inPlaceFuns : Src.NatSet}
    (h : checkExtAsserts ctx f a reach inPlaceFuns = .ok ()) (hu : a.unboxed = true) :
    UnboxedCheck.checkUnboxedRoute ctx.cfg.size ctx.arrLayout ctx.scalarRaw ctx.inPlaceOwn
      ctx.boxedProcs ctx.lir f reach = .ok () := by
  cases hcu : UnboxedCheck.checkUnboxedRoute ctx.cfg.size ctx.arrLayout ctx.scalarRaw
      ctx.inPlaceOwn ctx.boxedProcs ctx.lir f reach with
  | ok u => cases u; rfl
  | error e =>
    exfalso
    unfold checkExtAsserts at h
    cases hip : a.inPlace <;>
      cases hc : Own.Plain.InPlace.checkInPlaceLir ctx.cfg.size ctx.inPlaceOwn inPlaceFuns ctx.lir
        f reach <;>
      cases hl : ctx.arrLayout.isNone <;>
      simp [hip, hu, hc, hl, hcu, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- **Soundness of `checkFunAsserts` on `@[unboxed]`**: acceptance yields the conclusion of
`UnboxedCheck.checkUnboxed_sound` over the asserted function's reach, against the context's
layout (`ctx.arrLayout`: the array route's verified array layout, or the scalar route's raw
layout as an `ArrLayout`) and plain-RC ownership witness; and on the scalar route that layout
places every register and result of each reachable user function exactly as the raw layout the
lowering uses (`ctx.scalarRaw`, `UnboxedCheck.rawAgrees_sound`). A structural statement about the
checker's conjuncts, not an execution-level one. -/
theorem checkFunAsserts_unboxed_sound {ctx : CheckCtx} {f : Lir.FunId}
    {a : _root_.Ixon.DefAsserts} {witness? : Option StackWitness} {noRcFuns : Src.NatSet}
    {inPlaceFuns : Src.NatSet}
    (h : checkFunAsserts ctx f a witness? noRcFuns inPlaceFuns = .ok ()) (hu : a.unboxed = true) :
    ∃ (L : Cfg.Rc.Raw.ArrLayout) (rcOwn : Own.Plain.InPlace.InPlaceOwnCtx),
      ctx.arrLayout = some L ∧
      ctx.inPlaceOwn = some rcOwn ∧
      Cfg.Rc.Raw.arrLayoutOk rcOwn.fir L = true ∧
      (∀ g, Own.Plain.InPlace.LirReach ctx.lir f g →
        UnboxedCheck.funcHasBoxedOrTaggedFallback ctx.boxedProcs ctx.lir g = false) ∧
      (∀ g, Own.Plain.InPlace.LirReach ctx.lir f g → g < ctx.cfg.size →
        UnboxedCheck.funUnboxedFir rcOwn.fir L g = true) ∧
      (∀ R, ctx.scalarRaw = some R → ∀ g, Own.Plain.InPlace.LirReach ctx.lir f g →
        g < ctx.cfg.size → UnboxedCheck.rawAgrees rcOwn.fir L R g = true) := by
  unfold checkFunAsserts at h
  have hne : (a == ({} : _root_.Ixon.DefAsserts)) = false := by
    cases hb : a == ({} : _root_.Ixon.DefAsserts) with
    | false => rfl
    | true =>
      have hab := eq_of_beq hb
      subst hab
      exact absurd hu (by decide)
  simp only [hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  cases hreach : computeReach ctx.lir f with
  | none => simp [hreach] at h
  | some reach =>
    simp only [hreach] at h
    obtain ⟨u, hext⟩ : ∃ u, checkExtAsserts ctx f a reach inPlaceFuns = .ok u := by
      cases hx : checkExtAsserts ctx f a reach inPlaceFuns with
      | error e => simp [hx] at h
      | ok u => exact ⟨u, rfl⟩
    cases u
    obtain ⟨hcu, hagree⟩ := UnboxedCheck.checkUnboxedRoute_sound (checkExtAsserts_unboxed hext hu)
    obtain ⟨L, rcOwn, hL, hO, hok, hfb, hfir⟩ := UnboxedCheck.checkUnboxed_sound hcu
    exact ⟨L, rcOwn, hL, hO, hok, hfb, hfir, fun R hR => hagree R L rcOwn hR hL hO⟩

/-- **Soundness of `checkInlineRoundCallees` for written contracts**: acceptance guarantees
that no callee in `callees` triggers `writtenInlineForbidden` (neither cross-origin inlining
of a written-contract global nor any inlining of a lifted `.lam` carrying written contracts). -/
theorem checkInlineRoundCallees_no_written_inline
    {asserts : NatMap _root_.Ixon.DefAsserts} {writtenOrigins : NatSet} {P : Anf.Program}
    {callerId : Anf.GlobalId} {callerKey : Key.GKey} {callerA : _root_.Ixon.DefAsserts}
    {callees : List Anf.GlobalId}
    (h : checkInlineRoundCallees asserts writtenOrigins P callerId callerKey callerA callees = .ok ()) :
    ∀ calleeId ∈ callees, ∀ gd, P.global? calleeId = some gd →
      writtenInlineForbidden writtenOrigins callerKey gd = false := by
  induction callees with
  | nil =>
    intro _ hmem
    cases hmem
  | cons cid rest ih =>
    unfold checkInlineRoundCallees at h
    simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    intro x hx gd hgd
    cases hpg : P.global? cid with
    | none =>
      simp only [hpg] at h
      rcases List.mem_cons.mp hx with rfl | hrest
      · rw [hpg] at hgd; cases hgd
      · exact ih h x hrest gd hgd
    | some cgd =>
      simp only [hpg] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hnw
          rcases List.mem_cons.mp hx with rfl | hrest
          · rw [hpg] at hgd; cases hgd
            cases hwf : writtenInlineForbidden writtenOrigins callerKey gd with
            | false => rfl
            | true => exact absurd hwf hnw
          · exact ih h x hrest gd hgd

/-- **Soundness of `checkPreAnfLoop` for written contracts**: acceptance guarantees that
every pre-ANF reachable global carrying a written contract (and not inherently `.trap`)
survives in `Cfg` without being erased or `.trap`-stubbed. -/
theorem checkPreAnfLoop_written_survives
    {L : Lam.Program} {asserts : NatMap _root_.Ixon.DefAsserts}
    {writtenOrigins surviving stubbed : NatSet} {reach : List Lam.GlobalId}
    (h : checkPreAnfLoop L asserts writtenOrigins surviving stubbed reach = .ok ()) :
    ∀ g ∈ reach, ∀ gd, L.global? g = some gd → ∀ c, gkeyOrigin? gd.key = some c →
      lamGlobalProtectedWritten writtenOrigins gd = true →
      lamBodyIsTrap gd.body = false →
      surviving.contains c = true ∧ stubbed.contains c = false := by
  induction reach with
  | nil =>
    intro _ hmem
    cases hmem
  | cons g0 rest ih =>
    unfold checkPreAnfLoop at h
    simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    intro g hg gd hgd c hc hw hnt
    cases hlg : L.global? g0 with
    | none =>
      simp only [hlg] at h
      rcases List.mem_cons.mp hg with rfl | hrest
      · rw [hlg] at hgd; cases hgd
      · exact ih h g hrest gd hgd c hc hw hnt
    | some gd0 =>
      simp only [hlg] at h
      cases ho : gkeyOrigin? gd0.key with
      | none =>
        simp only [ho] at h
        rcases List.mem_cons.mp hg with rfl | hrest
        · rw [hlg] at hgd; cases hgd; rw [ho] at hc; cases hc
        · exact ih h g hrest gd hgd c hc hw hnt
      | some c0 =>
        simp only [ho] at h
        split at h
        · split at h <;> cases h
        · rename_i hok
          rcases List.mem_cons.mp hg with rfl | hrest
          · rw [hlg] at hgd; cases hgd; rw [ho] at hc; cases hc
            have hcond : ((surviving.contains c == false) || stubbed.contains c) = false := by
              cases hs : surviving.contains c <;> cases hst : stubbed.contains c
              · exfalso; exact hok (by simp [hw, hnt, hs, hst])
              · exfalso; exact hok (by simp [hw, hnt, hs, hst])
              · simp
              · exfalso; exact hok (by simp [hw, hnt, hs, hst])
            cases hs : surviving.contains c <;> cases hst : stubbed.contains c <;>
              simp [hs, hst] at hcond ⊢
          · exact ih h g hrest gd hgd c hc hw hnt

end IxCC.Recheck.DefAsserts
