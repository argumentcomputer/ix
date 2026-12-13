import IxCC.Recheck.Run
import IxCC.Recheck.Rc.Replay
import IxCC.Src.KernelFront.Reading
import IxCC.Cfg.Rc.RawGate
import IxCC.Own.Plain.CopyGate
import IxCC.Lir.Opt.Inline
import IxCC.Recheck.Proof.UnboxedCheck

/-! # `EM-0`: Certified enforcement of Ixon v5 `DefAsserts` in `Recheck`

Ixon v5 definitions carry five compiler-checked assertions
(`_root_.Ixon.DefAsserts`):

* **`@[no_rc]`** (`alloc = .noRc`) and **`@[no_alloc]`** (`alloc = .noAlloc`, which implies
  `@[no_rc]`). On the plain-RC route they are checked on the raw program
  (`Cfg.Rc.ArrayNative.rawProgram`, what the lowering builds before `ArrayInline` and before
  `Lir.Opt`; recomputed from the replayed front by `rawLower`): every function the raw call graph
  reaches from `f` is a source function or a runtime procedure the annotation admits
  (`Cfg.Rc.RawGate.allowProcs`); any other reachable procedure is refused by id and role
  (`checkRaw`, `checkRaw_sound`). `@[no_rc]` is also accepted on the semantic route
  (`checkSemanticNoRcGate`): the raw call graph may in addition reach the static release
  procedures (`Cfg.Rc.RawGate.staticReleaseProcs`), and the Own-level check proves every release
  frees a unique cell. Everything after the raw program (`ArrayInline`, `Lir.Opt`) is covered by
  the compiler's behaviour-preservation theorems. On the routes without reference counts
  (zero-RC, immortal, BigNat) `@[no_rc]` requires a closed call graph free of count markers, and
  `@[no_alloc]` in addition no constructor allocation in Cfg and no `Lir.Term.fail .heap` or
  bump-pointer store (`ctx + Rt.bumpOff`) in `Reach(f)`, the inline allocation those routes emit.
* **`@[in_place]`** (`inPlace = true`) and **`@[unboxed]`** (`unboxed = true`), plain-RC route
  only: on the same raw program, every function the raw call graph reaches from `f` is a source
  function or a runtime procedure `Cfg.Rc.RawGate.allow` admits for the annotation, and the
  Own-level checks hold: `Own.Plain.InPlace.checkInPlaceLir` (every reachable source function
  carries `@[in_place]`, every reset/reuse is static, no allocation, no copy-on-write, no growth)
  and `UnboxedCheck.checkUnboxed` against the array layout the raw program was lowered with
  (`RawProg.arrLayout`), which also bans a `.fail .natOverflow` exit in `Reach(f)`
  (`checkFunAsserts_inPlace_sound`, `checkFunAsserts_unboxed_sound`). The routes without
  reference counts have no raw program and refuse both.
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

/-! ## Count and allocation predicates on the routes without reference counts

The zero-RC, immortal and BigNat routes have no reference counts and allocate inline (a bump of
`ctx + Rt.bumpOff` guarded by a `.fail .heap` exit). Their `@[no_rc]`/`@[no_alloc]` checks read
the Cfg program and the LIR program those routes emit. -/

/-- Whether a Cfg function `fd` carries a reserved count marker or an `ensureUnique` marker. -/
def cfgHasRc (cfgSize : Nat) (fd : Cfg.Fun) : Bool :=
  fd.blocks.any fun blk =>
    blk.body.any fun i => Cfg.Rc.reserved cfgSize i || Cfg.Rc.isEnsureUniqOp cfgSize i

/-- Whether function `g` is missing from `P` or carries a count marker in Cfg. -/
def funcHasRc (cfg : Cfg.Program) (P : Lir.Program) (g : Lir.FunId) : Bool :=
  let inCfg := match cfg.fun? g with
    | some fd => cfgHasRc cfg.size fd
    | none => false
  inCfg || P.funcs[g]?.isNone

/-- Whether a Cfg function `fd` performs any dynamic heap allocation
(`Own.Rhs.alloc` of a constructor with `arity > 0`). -/
def cfgHasAlloc (fd : Cfg.Fun) : Bool :=
  fd.blocks.any fun blk =>
    blk.body.any fun
      | .bind _ (.alloc c _ _) => c.arity > 0
      | _ => false

/-- Whether a LIR statement writes to the runtime bump pointer (`ctx + Rt.bumpOff`). -/
def stmtWritesBump : Lir.Stmt → Bool
  | .store _ { base := some .ctx, index := none, disp } _ => disp == Rt.bumpOff
  | _ => false

/-- Whether a LIR function `fn` allocates inline: a `.fail .heap` terminator or a store to
`ctx + Rt.bumpOff`. -/
def lirHasAlloc (fn : Lir.Func) : Bool :=
  fn.blocks.any fun blk =>
    (blk.term == .fail .heap) || blk.body.toList.any stmtWritesBump

/-- Whether function `g` is missing from `P` or allocates (in Cfg or in LIR). -/
def funcHasAlloc (cfg : Cfg.Program) (P : Lir.Program) (g : Lir.FunId) : Bool :=
  let inCfg := match cfg.fun? g with
    | some fd => cfgHasAlloc fd
    | none => false
  let inLir := match P.funcs[g]? with
    | some fn => lirHasAlloc fn
    | none => true
  inCfg || inLir

/-- `@[no_rc]` on a route without reference counts, over a closed reachable set `reach`. -/
def checkNoRc (cfg : Cfg.Program) (P : Lir.Program) (f : Lir.FunId) (reach : List Lir.FunId) :
    Bool :=
  checkReachClosed P f reach &&
  reach.all fun g => !funcHasRc cfg P g

/-- `@[no_alloc]` on a route without reference counts, over a closed reachable set `reach`. -/
def checkNoAlloc (cfg : Cfg.Program) (P : Lir.Program) (f : Lir.FunId) (reach : List Lir.FunId) :
    Bool :=
  checkNoRc cfg P f reach &&
  reach.all fun g => !funcHasAlloc cfg P g

/-! ## The raw-program gate (plain-RC route) -/

/-- The raw program the certified plain-RC lowering builds before `ArrayInline`
(`ArrayInline.lowerNative`'s `ArrayNative.rawProgram l funcs main ll`), recomputed from the
lowering's inputs and its roots. `RawGate.lowerNative_rawLower` proves it is the program the
lowering inlined. -/
def rawLower (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (P : Cfg.Rc.Program)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (ll : Rt.Rc.Array.ListLayout)
    (roots : List (Lir.FunId × String)) : Except String Lir.Program := do
  let some main := P.base.exports.head? | throw "no exports"
  let l : Cfg.Rc.Native.Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  let arrL := Cfg.Rc.ArrayNative.verifiedArrLayout F
  let uniqSets :=
    Cfg.Rc.DropUniq.collectAll F bodies borrows uniqs (Own.Plain.ownSigs F bodies borrows uniqs)
  let pairs ← Cfg.Rc.ArrayNative.consumeAll P arrL uniqSets
  let consumed : Cfg.Program := { P.base with funs := Src.NatMap.ofList pairs }
  let funcs ← (Rt.LowerRaw.functions (Cfg.Rc.ArrayNative.rawTables l arrL consumed) consumed roots
    (List.range P.base.size)).mapError Rt.Error.render
  pure (Cfg.Rc.ArrayNative.rawProgram l funcs main ll)

/-- A raw program with the layout, list layout and array layout it was built with. -/
structure RawProg where
  layout : Cfg.Rc.Native.Layout
  ll : Rt.Rc.Array.ListLayout := {}
  /-- The array layout `rawLower` lowered array primitives with (`verifiedArrLayout` of the FIR
  program). -/
  arrLayout : Cfg.Rc.Raw.ArrLayout
  program : Lir.Program

/-- The inputs `rawLower` rebuilds the raw program from. -/
structure RawInput where
  fir : Fir.Program
  bodies : Src.NatMap Own.Plain.Code
  cfg : Cfg.Rc.Program
  borrows : Own.Plain.BorrowSigs
  uniqs : Own.Plain.UniqSigs
  ll : Rt.Rc.Array.ListLayout := {}
  roots : List (Lir.FunId × String)

/-- The layout of the raw program of `I`: its source functions, then the runtime procedures of
its constructors with fields. -/
def RawInput.layout (I : RawInput) : Cfg.Rc.Native.Layout :=
  ⟨I.cfg.base.size, I.cfg.base.ctors.filter (fun c => c.arity > 0)⟩

/-- The raw program of `I`. -/
def RawInput.lower (I : RawInput) : Except String RawProg := do
  let program ← rawLower I.fir I.bodies I.cfg I.borrows I.uniqs I.ll I.roots
  pure
    { layout := I.layout, ll := I.ll, arrLayout := Cfg.Rc.ArrayNative.verifiedArrLayout I.fir,
      program }

/-- The raw-program inputs of a replayed plain-RC front (the list layout of
`RcReplay.runUnified`). -/
def RawInput.ofFront (front : Recheck.RcReplay.Front) : RawInput :=
  { fir := front.fir, bodies := front.own.bodies, cfg := front.cfg, borrows := front.own.borrows
    uniqs := front.own.uniqs, roots := front.lowered.roots }

/-- The fail-closed raw gate with an explicit admitted list: `f`'s call graph in `raw` is
computed and closed, and every function it reaches is a source function or in `allowed`;
otherwise the first other procedure is named, with its role in the layout and the annotation
(`label`) that refuses it. -/
def checkRawWith (label : String) (l : Cfg.Rc.Native.Layout) (allowed : List Lir.FunId)
    (raw : Lir.Program) (f : Lir.FunId) : Except String Unit := do
  let some reach := computeReach raw f | throw s!"function {f}: raw call graph reachability failed"
  unless checkReachClosed raw f reach do
    throw s!"function {f}: raw call graph is not closed"
  match Cfg.Rc.RawGate.firstRefused l.sourceCount allowed reach with
  | some g =>
    throw s!"function {f}: {label} refused: it reaches runtime procedure {g} \
      ({Cfg.Rc.RawGate.procRole l g}), which {label} does not admit"
  | none => pure ()

/-- The raw gate for annotation `a`: `checkRawWith` over `Cfg.Rc.RawGate.allow l ll a`. -/
def checkRaw (l : Cfg.Rc.Native.Layout) (ll : Rt.Rc.Array.ListLayout) (raw : Lir.Program)
    (a : Cfg.Rc.RawGate.Annot) (f : Lir.FunId) : Except String Unit :=
  checkRawWith a.name l (Cfg.Rc.RawGate.allow l ll a) raw f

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

/-- The Own-level part of semantic `@[no_rc]` (O2, T3 / D-P1b) over a closed call-graph reach
set `reach` from `f` in the raw program `P`:
1. `reach` is closed in `P` and contains `f`;
2. every reachable source function (`g < cfgSize`) is marked in `noRcFuns`
   (`@[no_rc]`/`@[no_alloc]`);
3. the ownership map passes `Own.Plain.checkSemanticNoRcE` over `noRcFuns` under
   deterministically inferred deep-uniqueness signatures (`inferDeepAuto`), certifying
   `checkDeepOwnedHonoured` (deep uniqueness `dun ⊆ uniq` + `writtenHonoured`), zero `.inc`,
   zero `.ensureUnique`, every `.dec` on `dun`, every `.reset` on `dun` with `uniq = true`,
   every `.reuse`/`dropSlot` static-unique, and call-graph closure under `noRcFuns`.
The runtime procedures the raw call graph may reach are checked separately
(`checkRawWith` over `Cfg.Rc.RawGate.allowStaticRelease`). -/
def checkSemanticNoRcGate (cfgSize : Nat) (rcOwn : RcOwnCtx) (noRcFuns : Src.NatSet)
    (P : Lir.Program) (f : Lir.FunId) (reach : List Lir.FunId) : Except String Unit := do
  unless checkReachClosed P f reach do
    throw "call graph is not closed"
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
  /-- The program `@[bounded_stack]` reads (the emitted LIR), and the program the
  `@[no_rc]`/`@[no_alloc]` checks of the routes without reference counts read. -/
  lir : Lir.Program
  frames : List Xv.Stacking.FrameLayout
  /-- Optional pre-ANF `Lam.Program`, used to reject annotated definitions that
  were erased (inlined/pruned away) before `Cfg`. -/
  lam : Option Lam.Program := none
  /-- The raw program the `@[no_rc]`, `@[no_alloc]`, `@[in_place]` and `@[unboxed]` checks read on
  the plain-RC route (`ctxOfRcFront`: `RawInput.lower` of the front), built only when an
  annotation needs it; `none` on the routes without reference counts. -/
  rawProg : Option (Unit → Except String RawProg) := none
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
  /-- On routes that run `FirOpt`: the FIR program it started from (`none` when the ANF program
  does not lower again; on the plain-RC route, `Fir.lowerArr` of the replayed ANF program, as in
  `RcReplay.runFrontUnified`) and the one it produced (`checkFirInline`). -/
  firOpt : Option (Option Fir.Program × Fir.Program) := none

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

/-- Diagnostic only (messages): why `g` fails `funcHasRc` (and, with `alloc`, `funcHasAlloc`)
on a route without reference counts. Never consulted by the checks. -/
def violationReason (ctx : CheckCtx) (alloc : Bool) (g : Lir.FunId) : String :=
  let who := ctx.reachLabel g
  if ctx.lir.funcs[g]?.isNone then s!"{who} is missing from the program"
  else if (ctx.cfg.fun? g |>.map (cfgHasRc ctx.cfg.size)).getD false then
    s!"{who} has a count or ensureUnique marker in Cfg"
  else if !alloc then s!"{who}"
  else if (ctx.cfg.fun? g |>.map cfgHasAlloc).getD false then
    s!"{who} allocates a constructor in Cfg"
  else match ctx.lir.funcs[g]? with
    | some fn =>
      if fn.blocks.any (·.term == .fail .heap) then s!"{who} has a heap-failure exit"
      else if fn.blocks.any (fun b => b.body.toList.any stmtWritesBump) then
        s!"{who} writes the bump pointer"
      else s!"{who}"
    | none => s!"{who}"

/-- Diagnostic only: the first function of `reach` that fails the check, and why. -/
def firstViolation (ctx : CheckCtx) (alloc : Bool) (reach : List Lir.FunId) : String :=
  match reach.find? (fun g => funcHasRc ctx.cfg ctx.lir g ||
      (alloc && funcHasAlloc ctx.cfg ctx.lir g)) with
  | some g => violationReason ctx alloc g
  | none => "the call graph is not closed"

/-- `@[no_rc]` of `f`: on the plain-RC route (`raw? = some R`) the raw gate for `@[no_rc]`, else
the raw gate over `Cfg.Rc.RawGate.allowStaticRelease` together with the Own-level semantic
check; on the routes without reference counts (`raw? = none`) `checkNoRc` over `reach`. -/
def checkNoRcAssert (ctx : CheckCtx) (f : Lir.FunId) (noRcFuns : Src.NatSet)
    (raw? : Option RawProg) (reach : List Lir.FunId) : Except Err Unit :=
  match raw? with
  | some R =>
    match checkRaw R.layout R.ll R.program .noRc f with
    | .ok () => pure ()
    | .error msg =>
      let fail (detail : String) : Except Err Unit :=
        throw { stage := .rt, code := "assert.no_rc", message := detail }
      match ctx.rcOwn with
      | none => fail msg
      | some rcOwn =>
        match checkRawWith "@[no_rc] (semantic route)" R.layout
            (Cfg.Rc.RawGate.allowStaticRelease R.layout R.ll) R.program f with
        | .error msg' => fail s!"{msg}; {msg'}"
        | .ok () =>
          match computeReach R.program f with
          | none => fail s!"{msg}; function {f}: raw call graph reachability failed"
          | some rawReach =>
            match checkSemanticNoRcGate ctx.cfg.size rcOwn noRcFuns R.program f rawReach with
            | .ok () => pure ()
            | .error semMsg => fail s!"{msg}; semantic check: {semMsg}"
  | none =>
    if checkNoRc ctx.cfg ctx.lir f reach then pure ()
    else throw { stage := .rt, code := "assert.no_rc",
                 message := s!"function {f}: @[no_rc] violated ({firstViolation ctx false reach})" }

/-- `@[no_alloc]` of `f`: the raw gate for `@[no_alloc]` on the plain-RC route, `checkNoAlloc`
over `reach` on the routes without reference counts. Never the semantic route (D-P1c). -/
def checkNoAllocAssert (ctx : CheckCtx) (f : Lir.FunId) (raw? : Option RawProg)
    (reach : List Lir.FunId) : Except Err Unit :=
  match raw? with
  | some R =>
    (checkRaw R.layout R.ll R.program .noAlloc f).mapError fun message =>
      { stage := .rt, code := "assert.no_alloc", message }
  | none =>
    if checkNoAlloc ctx.cfg ctx.lir f reach then pure ()
    else throw { stage := .rt, code := "assert.no_alloc",
                 message := s!"function {f}: @[no_alloc] violated ({firstViolation ctx true reach})" }

/-! ## `@[no_rc]` / `@[no_alloc]` on the `--bignat` route -/

/-- Whether a statement writes the 32-bit count word of a cell (`[p + 4]`) with anything other
than the immortal header value the lowering initialises it with. -/
def stmtWritesCountWord : Lir.Stmt → Bool
  | .store .w32 { base := some (.v _), index := none, disp := 4 } (.imm w) =>
    w != UInt64.ofNat Rt.immortalRc
  | .store .w32 { base := some (.v _), index := none, disp := 4 } (.v _) => true
  | _ => false

/-- The first function of `reach` that is a runtime procedure of `ctx.lir` (`g ≥ ctx.cfg.size`)
or writes a count word (`stmtWritesCountWord`), with what it is. -/
def bigNatRuntimeViolation (ctx : CheckCtx) (reach : List Lir.FunId) : Option String :=
  match reach.find? (· ≥ ctx.cfg.size) with
  | some g => some s!"it reaches runtime procedure {g}"
  | none =>
    (reach.find? fun g => match ctx.lir.funcs[g]? with
      | some fn => fn.blocks.any fun blk => blk.body.toList.any stmtWritesCountWord
      | none => true).map fun g => s!"function {g} writes a reference-count word"

/-- `@[no_rc]` and `@[no_alloc]` on the `--bignat` route. That route has no raw program, so
`checkNoRc` / `checkNoAlloc` see only `Cfg` count markers: they do not inspect runtime procedures
(the big-number helpers, which compact limbs and write cell headers, and the embedded array
procedures) nor LIR stores. A function carrying either assertion is therefore refused, by name and
with the assertion's code (`assert.no_rc` / `assert.no_alloc`), when its call graph in `ctx.lir`
reaches any runtime procedure (`g ≥ ctx.cfg.size`) or any function that writes a count word. -/
def checkBigNatNoRuntime (ctx : CheckCtx) (asserts : NatMap _root_.Ixon.DefAsserts) :
    Except Err Unit :=
  ctx.cfg.funList.forM fun (f, fd) =>
    match (funAsserts asserts fd).alloc with
    | .unrestricted => pure ()
    | alloc => do
      let (name, code) :=
        if alloc == .noRc then ("@[no_rc]", "assert.no_rc") else ("@[no_alloc]", "assert.no_alloc")
      let some reach := computeReach ctx.lir f
        | throw { stage := .rt, code := "assert.reach",
                  message := s!"function {f}: call-graph reachability failed" }
      match bigNatRuntimeViolation ctx reach with
      | none => pure ()
      | some why =>
        throw { stage := .rt, code,
                message := s!"{ctx.funLabel f} {name} refused on --bignat: {why}; this route does not inspect runtime procedures or LIR stores" }

/-- The ownership context `@[in_place]` and `@[unboxed]` are checked against on raw program
`R`: the plain-RC ownership witness, with `R`'s layout and list layout. -/
def RawProg.ownCtx (R : RawProg) (rcOwn : RcOwnCtx) : Own.Plain.InPlace.InPlaceOwnCtx :=
  { fir := rcOwn.fir, own := rcOwn.own, layout := R.layout, ll := R.ll }

/-- `@[in_place]` of `f`: on the plain-RC route (`raw? = some R`),
`Own.Plain.InPlace.checkInPlaceLir` over the raw call graph of `f` in `R` (runtime procedures
through `Cfg.Rc.RawGate.allow … .inPlace`, every reachable source function in `inPlaceFuns`, and
the Own-level in-place check); refused on the routes without reference counts. -/
def checkInPlaceAssert (ctx : CheckCtx) (f : Lir.FunId) (inPlaceFuns : Src.NatSet)
    (raw? : Option RawProg) : Except Err Unit :=
  match raw? with
  | none =>
    throw { stage := .rt, code := "assert.in_place",
            message := s!"{ctx.funLabel f} @[in_place]: in_place: requires the plain-RC route" }
  | some R =>
    match computeReach R.program f with
    | none =>
      throw { stage := .rt, code := "assert.in_place",
              message := s!"{ctx.funLabel f} @[in_place]: raw call graph reachability failed" }
    | some rawReach =>
      match Own.Plain.InPlace.checkInPlaceLir ctx.cfg.size (ctx.rcOwn.map R.ownCtx) inPlaceFuns
          R.program f rawReach with
      | .ok () => pure ()
      | .error msg =>
        throw { stage := .rt, code := "assert.in_place",
                message := s!"{ctx.funLabel f} @[in_place]: {msg}" }

/-- `@[unboxed]` of `f`: on the plain-RC route (`raw? = some R`), `UnboxedCheck.checkUnboxed`
over the raw call graph of `f` in `R`, against the array layout `R` was lowered with
(`RawProg.arrLayout`); refused on the routes without reference counts. -/
def checkUnboxedAssert (ctx : CheckCtx) (f : Lir.FunId) (raw? : Option RawProg) :
    Except Err Unit :=
  match raw? with
  | none =>
    throw { stage := .rt, code := "assert.unboxed",
            message := s!"{ctx.funLabel f} @[unboxed]: unboxed: requires the plain-RC route" }
  | some R =>
    match computeReach R.program f with
    | none =>
      throw { stage := .rt, code := "assert.unboxed",
              message := s!"{ctx.funLabel f} @[unboxed]: raw call graph reachability failed" }
    | some rawReach =>
      match UnboxedCheck.checkUnboxed ctx.cfg.size (some R.arrLayout) (ctx.rcOwn.map R.ownCtx)
          R.program f rawReach with
      | .ok () => pure ()
      | .error msg =>
        throw { stage := .rt, code := "assert.unboxed",
                message := s!"{ctx.funLabel f} @[unboxed]: {msg}" }

/-- `@[in_place]` (`a.inPlace`) and `@[unboxed]` (`a.unboxed`) of `f`, on the raw program. -/
def checkExtAsserts (ctx : CheckCtx) (f : Lir.FunId) (a : _root_.Ixon.DefAsserts)
    (inPlaceFuns : Src.NatSet) (raw? : Option RawProg) : Except Err Unit := do
  if a.inPlace then checkInPlaceAssert ctx f inPlaceFuns raw?
  if a.unboxed then checkUnboxedAssert ctx f raw?

/-- Enforce a single function `f`'s decoded `DefAsserts` (`a`); `raw?` is the raw program on
the plain-RC route (`rawForCheck`). `@[in_place]` and `@[unboxed]` are checked first
(`checkExtAsserts`). -/
def checkFunAsserts (ctx : CheckCtx) (f : Lir.FunId) (a : _root_.Ixon.DefAsserts)
    (witness? : Option StackWitness := none) (noRcFuns : Src.NatSet := .leaf)
    (inPlaceFuns : Src.NatSet := .leaf) (raw? : Option RawProg := none) : Except Err Unit := do
  if a == ({} : _root_.Ixon.DefAsserts) then
    return ()
  let some reach := computeReach ctx.lir f
    | throw { stage := .rt, code := "assert.reach",
              message := s!"function {f}: call-graph reachability failed" }
  checkExtAsserts ctx f a inPlaceFuns raw?
  match a.alloc with
  | .unrestricted => pure ()
  | .noRc => checkNoRcAssert ctx f noRcFuns raw? reach
  | .noAlloc => checkNoAllocAssert ctx f raw? reach
  if a.boundedStack then
    match witness? with
    | some B =>
      unless checkStackWitness ctx.lir ctx.frames f reach B do
        throw { stage := .rt, code := "assert.bounded_stack",
                message := s!"function {f}: @[bounded_stack] witness rejected" }
    | none =>
      match produceStackWitness ctx.lir ctx.frames f reach with
      | some _ => pure ()
      | none =>
        throw { stage := .rt, code := "assert.bounded_stack",
                message := s!"function {f}: @[bounded_stack] violated (non-tail call cycle or missing frame layout)" }

/-- Enforce all `DefAsserts` across every function of `ctx.cfg` (structural on
the function list, `D17`). -/
def checkAllLoop (ctx : CheckCtx) (asserts : NatMap _root_.Ixon.DefAsserts)
    (witness? : Option StackWitness) (noRcFuns : Src.NatSet := semanticNoRcSet ctx.cfg asserts)
    (inPlaceFuns : Src.NatSet := inPlaceSet ctx.cfg asserts) (raw? : Option RawProg := none) :
    List (Lir.FunId × Cfg.Fun) → Except Err Unit
  | [] => pure ()
  | (f, fd) :: rest => do
    checkFunAsserts ctx f (funAsserts asserts fd) witness? noRcFuns inPlaceFuns raw?
    checkAllLoop ctx asserts witness? noRcFuns inPlaceFuns raw? rest

/-- The raw program the `@[no_rc]`, `@[no_alloc]`, `@[in_place]` and `@[unboxed]` checks read: on
the plain-RC route, when some function carries one of them, the raw program `ctx.rawProg`
builds; otherwise `none`. -/
def rawForCheck (ctx : CheckCtx) (asserts : NatMap _root_.Ixon.DefAsserts) :
    Except Err (Option RawProg) :=
  match ctx.rawProg with
  | none => pure none
  | some mk =>
    if ctx.cfg.funList.any (fun (_, fd) =>
        let a := funAsserts asserts fd
        a.alloc != .unrestricted || a.inPlace || a.unboxed) then
      match mk () with
      | .ok R => pure (some R)
      | .error message => throw { stage := .rt, code := "assert.raw", message }
    else pure none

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

/-- Refuse every pre-ANF reachable `Lam.Global` carrying non-default `DefAsserts` whose source
body is inherently `.trap` (a safe `opaque` outside `opaqueByValue`, which the compiler lowers to
a trap): no compiled body exists for the assertions to be checked on (`assert.trap`). -/
def checkPreAnfTrapLoop (L : Lam.Program) (asserts : NatMap _root_.Ixon.DefAsserts) :
    List Lam.GlobalId → Except Err Unit
  | [] => pure ()
  | g :: rest => do
    match L.global? g with
    | some gd =>
      match gkeyOrigin? gd.key with
      | some c =>
        if (asserts.get? c).getD {} != ({} : _root_.Ixon.DefAsserts) && lamBodyIsTrap gd.body then
          throw { stage := .rt, code := "assert.trap",
                  message := s!"constant {c}: definition carrying assertions lowers to .trap (no runnable body)" }
      | none => pure ()
    | none => pure ()
    checkPreAnfTrapLoop L asserts rest

/-- Verify that every pre-ANF reachable `Lam.Global` carrying non-default `DefAsserts`
or written `@borrowed`/`@unique` contracts still has at least one non-stub surviving
`Cfg.Fun` in `ctx.cfg.funList` (and no `.trap`-stubbed function) with the same
originating `Src.CId` whenever the source body is not inherently `.trap`. Fails closed
(`assert.contract.written` / `assert.erased`) if an annotated definition disappeared or
was stubbed by ANF inlining/pruning or `FirOpt`/`SmallInline` before `Cfg`. -/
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
                    message := s!"constant {c}: definition carrying written @borrowed/@unique contract was erased or stubbed before Cfg" }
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
    let (surviving, stubbed) : NatSet × NatSet :=
      ctx.cfg.funList.foldl (fun (surv, stub) (_, fd) =>
        match gkeyOrigin? fd.key with
        | some c =>
          if cfgFunIsTrapStub ctx.cfg.size fd then (surv, NatSet.insert stub c)
          else (NatSet.insert surv c, stub)
        | none => (surv, stub)) (.leaf, .leaf)
    checkPreAnfTrapLoop L asserts reach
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
`CheckCtx`: pre-ANF survival of annotated constants, the `@[no_rc]`/`@[no_alloc]` gates (on the
raw program on the plain-RC route) and `@[bounded_stack]` on `ctx.lir`. -/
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
  let raw? ← rawForCheck ctx asserts
  checkAllLoop ctx asserts witness? noRcFuns (inPlaceSet ctx.cfg asserts) raw? ctx.cfg.funList

/-- Build a `CheckCtx` for a Phase 1 `Recheck.Artifact` and its frame layouts
(defaulting to `Xv.Stacking.produce art.xl` when `frames?` is `none`). -/
def ctxOfArtifact (art : Recheck.Artifact)
    (frames? : Option (List Xv.Stacking.FrameLayout) := none) : CheckCtx :=
  { cfg := art.cfg
    lir := art.lowered.program
    frames := frames?.getD (Xv.Stacking.produce art.xl)
    lam := some art.lam
    writtenFir := some (Own.Plain.enrichWrittenContractsFrom art.src art.anf art.fir)
    writtenOrigins := writtenContractOrigins art.src }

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

/-- Build a `CheckCtx` for a plain-RC `Recheck.RcReplay.Front` paired with the emitted
`Lir.Program` (`front.lowered.program`, or `optLir` on `--opt`) and its frame layouts: the
`@[no_rc]`/`@[no_alloc]` gates read the front's raw program (`RawInput.ofFront`),
`@[bounded_stack]` reads `lir`. -/
def ctxOfRcFront (front : Recheck.RcReplay.Front) (lir : Lir.Program)
    (frames : List Xv.Stacking.FrameLayout) : CheckCtx :=
  { cfg := front.cfg.base
    lir
    frames
    lam := some front.lam
    rawProg := some fun _ => (RawInput.ofFront front).lower
    rcOwn := some {
      fir := Own.Plain.enrichWrittenContractsFrom front.src front.anf front.fir
      own := front.own }
    writtenOrigins := writtenContractOrigins front.src
    firOpt := some ((Fir.lowerArr front.anf).toOption, front.fir) }

/-- Build a `CheckCtx` for a plain-RC `Recheck.RcReplay.Artifact` and its frame layouts. -/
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

/-- A function reachable in a closed reach set exists in the program. -/
theorem exists_fn_of_closed {P : Lir.Program} {f : Lir.FunId} {reach : List Lir.FunId}
    (hcl : checkReachClosed P f reach = true) {g : Lir.FunId} (hg : g ∈ reach) :
    ∃ fn, P.funcs[g]? = some fn := by
  unfold checkReachClosed at hcl
  rw [Bool.and_eq_true, List.all_eq_true] at hcl
  have h := hcl.2 g hg
  cases hfn : P.funcs[g]? with
  | none => rw [hfn] at h; cases h
  | some fn => exact ⟨fn, rfl⟩

/-- **Soundness of `@[no_rc]` on a route without reference counts**: every function reachable
from `f` exists and carries no count or `ensureUnique` marker in Cfg. -/
theorem checkNoRc_sound {cfg : Cfg.Program} {P : Lir.Program} {f : Lir.FunId}
    {reach : List Lir.FunId} (h : checkNoRc cfg P f reach = true) :
    ∀ g, Reach P f g → funcHasRc cfg P g = false := by
  unfold checkNoRc at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  intro g hrg
  simpa using h.2 g (reach_mem_of_closed h.1 hrg)

/-- **Soundness of `@[no_alloc]` on a route without reference counts**: every function reachable
from `f` carries no count marker, allocates no constructor in Cfg, and has no `.fail .heap` exit
and no bump-pointer store. -/
theorem checkNoAlloc_sound {cfg : Cfg.Program} {P : Lir.Program} {f : Lir.FunId}
    {reach : List Lir.FunId} (h : checkNoAlloc cfg P f reach = true) :
    ∀ g, Reach P f g → funcHasRc cfg P g = false ∧ funcHasAlloc cfg P g = false := by
  unfold checkNoAlloc at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have hrc := checkNoRc_sound h.1
  unfold checkNoRc at h
  rw [Bool.and_eq_true] at h
  intro g hrg
  exact ⟨hrc g hrg, by simpa using h.2 g (reach_mem_of_closed h.1.1 hrg)⟩

/-- **Soundness of the raw gate**: whenever `checkRawWith` accepts `f`, every function `g` the
call graph of `raw` reaches from `f` exists, is a source function or admitted, and so is every
callee of `g`. -/
theorem checkRawWith_sound {label : String} {l : Cfg.Rc.Native.Layout}
    {allowed : List Lir.FunId} {raw : Lir.Program} {f : Lir.FunId}
    (h : checkRawWith label l allowed raw f = .ok ()) :
    ∀ g, Reach raw f g → ∃ fn, raw.funcs[g]? = some fn ∧
      (g < l.sourceCount ∨ g ∈ allowed) ∧
      ∀ c ∈ callees fn, c < l.sourceCount ∨ c ∈ allowed := by
  unfold checkRawWith at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  cases hr : computeReach raw f with
  | none => simp [hr] at h
  | some reach =>
    simp only [hr] at h
    cases hcl : checkReachClosed raw f reach with
    | false => simp [hcl] at h
    | true =>
      simp only [hcl] at h
      cases hfr : Cfg.Rc.RawGate.firstRefused l.sourceCount allowed reach with
      | some g => simp [hfr] at h
      | none =>
        have hall := Cfg.Rc.RawGate.firstRefused_eq_none hfr
        intro g hrg
        obtain ⟨fn, hfn⟩ := exists_fn_of_closed hcl (reach_mem_of_closed hcl hrg)
        refine ⟨fn, hfn, hall g (reach_mem_of_closed hcl hrg), fun c hc => ?_⟩
        have hedge : CallEdge raw g c := by
          rcases List.mem_append.1 hc with hc | hc
          · exact Or.inl ⟨fn, hfn, hc⟩
          · exact Or.inr ⟨fn, hfn, hc⟩
        exact hall c (reach_mem_of_closed hcl (Reach.step hrg hedge))

/-- **Soundness of the raw gate for annotation `a`** (`checkRawWith_sound` over
`Cfg.Rc.RawGate.allow l ll a`). -/
theorem checkRaw_sound {l : Cfg.Rc.Native.Layout} {ll : Rt.Rc.Array.ListLayout}
    {raw : Lir.Program} {a : Cfg.Rc.RawGate.Annot} {f : Lir.FunId}
    (h : checkRaw l ll raw a f = .ok ()) :
    ∀ g, Reach raw f g → ∃ fn, raw.funcs[g]? = some fn ∧
      (g < l.sourceCount ∨ g ∈ Cfg.Rc.RawGate.allow l ll a) ∧
      ∀ c ∈ callees fn, c < l.sourceCount ∨ c ∈ Cfg.Rc.RawGate.allow l ll a :=
  checkRawWith_sound h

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
/-- **Soundness of the Own-level semantic `@[no_rc]` gate (`checkSemanticNoRcGate`, O2 / T3)**:
when it accepts, every reachable source function (`g < cfgSize`) is in `noRcFuns`, and the
whole-program ownership map passes `Own.Plain.checkSemanticNoRc` under `inferDeepAuto` (which
itself guarantees `checkDeepOwnedHonoured`, `writtenHonoured`, zero `.inc`/`.ensureUnique`,
static-unique `reset`/`reuse`/`dropSlot`, and static deep drops of `dun` values). -/
theorem checkSemanticNoRcGate_sound {cfgSize : Nat} {rcOwn : RcOwnCtx} {noRcFuns : Src.NatSet}
    {P : Lir.Program} {f : Lir.FunId} {reach : List Lir.FunId}
    (h : checkSemanticNoRcGate cfgSize rcOwn noRcFuns P f reach = .ok ()) :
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
    cases husr : reach.find? (fun g => g < cfgSize && !noRcFuns.contains g) with
    | some g => simp [husr] at h
    | none =>
      simp only [husr] at h
      refine ⟨?_, ?_⟩
      · intro g hrg hlt
        have hmem := reach_mem_of_closed hcl hrg
        have hnf := List.find?_eq_none.mp husr g hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hnf
        cases hc : noRcFuns.contains g with
        | true => rfl
        | false => exact absurd ⟨hlt, hc⟩ hnf
      · dsimp only
        simp only [Own.Plain.checkSemanticNoRc, h, Except.isOk, Except.toBool]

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

/-- The raw program `check` hands the gates is the one the context builds. -/
theorem rawForCheck_some {ctx : CheckCtx} {asserts : NatMap _root_.Ixon.DefAsserts}
    {R : RawProg} (h : rawForCheck ctx asserts = .ok (some R)) :
    ∃ mk, ctx.rawProg = some mk ∧ mk () = .ok R := by
  unfold rawForCheck at h
  cases hf : ctx.rawProg with
  | none => simp [hf, pure, Except.pure] at h
  | some mk =>
    simp only [hf] at h
    split at h
    · cases hr : mk () with
      | error e => simp [hr, throw, throwThe, MonadExceptOf.throw] at h
      | ok R' =>
        simp only [hr, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        exact ⟨mk, rfl, by rw [hr, h]⟩
    · simp [pure, Except.pure] at h

/-- What `checkNoRcAssert` establishes, before the soundness of the gates is applied. -/
theorem checkNoRcAssert_ok {ctx : CheckCtx} {f : Lir.FunId} {noRcFuns : Src.NatSet}
    {raw? : Option RawProg} {reach : List Lir.FunId}
    (h : checkNoRcAssert ctx f noRcFuns raw? reach = .ok ()) :
    (∀ R, raw? = some R →
      checkRaw R.layout R.ll R.program .noRc f = .ok () ∨
      ∃ rcOwn, ctx.rcOwn = some rcOwn ∧
        checkRawWith "@[no_rc] (semantic route)" R.layout
          (Cfg.Rc.RawGate.allowStaticRelease R.layout R.ll) R.program f = .ok () ∧
        ∃ rawReach, computeReach R.program f = some rawReach ∧
          checkSemanticNoRcGate ctx.cfg.size rcOwn noRcFuns R.program f rawReach = .ok ()) ∧
    (raw? = none → checkNoRc ctx.cfg ctx.lir f reach = true) := by
  cases raw? with
  | none =>
    refine ⟨(fun _ hR => by cases hR), fun _ => ?_⟩
    unfold checkNoRcAssert at h
    cases hc : checkNoRc ctx.cfg ctx.lir f reach with
    | true => rfl
    | false => simp [hc, throw, throwThe, MonadExceptOf.throw] at h
  | some R =>
    refine ⟨fun R' hR => ?_, (fun hn => by cases hn)⟩
    cases hR
    unfold checkNoRcAssert at h
    cases hg : checkRaw R.layout R.ll R.program .noRc f with
    | ok u => exact Or.inl (by cases u; rfl)
    | error msg =>
      right
      simp only [hg] at h
      cases ho : ctx.rcOwn with
      | none => simp [ho, throw, throwThe, MonadExceptOf.throw] at h
      | some rcOwn =>
        simp only [ho] at h
        cases hw : checkRawWith "@[no_rc] (semantic route)" R.layout
            (Cfg.Rc.RawGate.allowStaticRelease R.layout R.ll) R.program f with
        | error e => simp [hw, throw, throwThe, MonadExceptOf.throw] at h
        | ok u =>
          cases u
          simp only [hw] at h
          cases hr : computeReach R.program f with
          | none => simp [hr, throw, throwThe, MonadExceptOf.throw] at h
          | some rawReach =>
            simp only [hr] at h
            cases hs : checkSemanticNoRcGate ctx.cfg.size rcOwn noRcFuns R.program f rawReach with
            | error e => simp [hs, throw, throwThe, MonadExceptOf.throw] at h
            | ok u' => exact ⟨rcOwn, rfl, rfl, rawReach, rfl, by rw [hs]⟩

/-- What `checkNoAllocAssert` establishes, before the soundness of the gates is applied. -/
theorem checkNoAllocAssert_ok {ctx : CheckCtx} {f : Lir.FunId} {raw? : Option RawProg}
    {reach : List Lir.FunId} (h : checkNoAllocAssert ctx f raw? reach = .ok ()) :
    (∀ R, raw? = some R → checkRaw R.layout R.ll R.program .noAlloc f = .ok ()) ∧
    (raw? = none → checkNoAlloc ctx.cfg ctx.lir f reach = true) := by
  cases raw? with
  | none =>
    refine ⟨(fun _ hR => by cases hR), fun _ => ?_⟩
    unfold checkNoAllocAssert at h
    cases hc : checkNoAlloc ctx.cfg ctx.lir f reach with
    | true => rfl
    | false => simp [hc, throw, throwThe, MonadExceptOf.throw] at h
  | some R =>
    refine ⟨fun R' hR => ?_, (fun hn => by cases hn)⟩
    cases hR
    unfold checkNoAllocAssert at h
    cases hg : checkRaw R.layout R.ll R.program .noAlloc f with
    | ok u => cases u; rfl
    | error msg => simp [hg, Except.mapError] at h

/-- An accepted `checkFunAsserts` with an allocation assertion ran its `@[no_rc]` or
`@[no_alloc]` check over the reach set of `f` in `ctx.lir`, and that check accepted. -/
theorem checkFunAsserts_alloc_ok {ctx : CheckCtx} {f : Lir.FunId} {a : _root_.Ixon.DefAsserts}
    {witness? : Option StackWitness} {noRcFuns inPlaceFuns : Src.NatSet} {raw? : Option RawProg}
    (h : checkFunAsserts ctx f a witness? noRcFuns inPlaceFuns raw? = .ok ())
    (hne : a.alloc ≠ .unrestricted) :
    ∃ reach, computeReach ctx.lir f = some reach ∧
      (a.alloc = .noRc → checkNoRcAssert ctx f noRcFuns raw? reach = .ok ()) ∧
      (a.alloc = .noAlloc → checkNoAllocAssert ctx f raw? reach = .ok ()) := by
  unfold checkFunAsserts at h
  have hbeq : (a == ({} : _root_.Ixon.DefAsserts)) = false := by
    cases a with
    | mk alloc bs =>
      cases alloc with
      | unrestricted => exact absurd rfl hne
      | noRc => rfl
      | noAlloc => rfl
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  cases hreach : computeReach ctx.lir f with
  | none => simp [hreach] at h
  | some reach =>
    simp only [hreach] at h
    obtain ⟨u, hext⟩ : ∃ u, checkExtAsserts ctx f a inPlaceFuns raw? = .ok u := by
      cases hx : checkExtAsserts ctx f a inPlaceFuns raw? with
      | error e => simp [hx] at h
      | ok u => exact ⟨u, rfl⟩
    simp only [hext] at h
    refine ⟨reach, rfl, fun hr => ?_, fun hr => ?_⟩
    · simp only [hr] at h
      cases hc : checkNoRcAssert ctx f noRcFuns raw? reach with
      | error e => simp [hc] at h
      | ok u => cases u; rfl
    · simp only [hr] at h
      cases hc : checkNoAllocAssert ctx f raw? reach with
      | error e => simp [hc] at h
      | ok u => cases u; rfl

/-- **Soundness of `checkFunAsserts` on `@[no_rc]`**. On the plain-RC route (`raw? = some R`,
the raw program of the front, `rawForCheck_some`), either every function the raw call graph
reaches from `f` is a source function or a runtime procedure `@[no_rc]` admits, or (semantic
route) every one is a source function or admitted by `allowStaticRelease`, every reachable
source function carries `@[no_rc]`/`@[no_alloc]`, and `Own.Plain.checkSemanticNoRc` holds. On the
routes without reference counts (`raw? = none`), no function reachable in `ctx.lir` carries a
count marker. -/
theorem checkFunAsserts_noRc_sound {ctx : CheckCtx} {f : Lir.FunId} {a : _root_.Ixon.DefAsserts}
    {witness? : Option StackWitness} {noRcFuns inPlaceFuns : Src.NatSet} {raw? : Option RawProg}
    (h : checkFunAsserts ctx f a witness? noRcFuns inPlaceFuns raw? = .ok ()) (ha : a.alloc = .noRc) :
    (∀ R, raw? = some R →
      (∀ g, Reach R.program f g →
        g < R.layout.sourceCount ∨ g ∈ Cfg.Rc.RawGate.allow R.layout R.ll .noRc) ∨
      (∃ rcOwn, ctx.rcOwn = some rcOwn ∧
        (∀ g, Reach R.program f g →
          g < R.layout.sourceCount ∨ g ∈ Cfg.Rc.RawGate.allowStaticRelease R.layout R.ll) ∧
        (∀ g, Reach R.program f g → g < ctx.cfg.size → noRcFuns.contains g = true) ∧
        (let (duns, jUniqsMap, jDunsMap) :=
          Own.Plain.inferDeepAuto rcOwn.fir rcOwn.own.bodies rcOwn.own.borrows rcOwn.own.uniqs
         Own.Plain.checkSemanticNoRc rcOwn.fir rcOwn.own.bodies noRcFuns
          rcOwn.own.borrows rcOwn.own.uniqs duns jUniqsMap jDunsMap = true))) ∧
    (raw? = none → ∀ g, Reach ctx.lir f g → funcHasRc ctx.cfg ctx.lir g = false) := by
  obtain ⟨reach, -, hnr, -⟩ := checkFunAsserts_alloc_ok h (by rw [ha]; intro h'; cases h')
  have hok := checkNoRcAssert_ok (hnr ha)
  refine ⟨fun R hR => ?_, fun hn => checkNoRc_sound (hok.2 hn)⟩
  rcases hok.1 R hR with hg | ⟨rcOwn, hown, hw, rawReach, -, hs⟩
  · left
    intro g hrg
    obtain ⟨_, _, hm, _⟩ := checkRaw_sound hg g hrg
    exact hm
  · right
    refine ⟨rcOwn, hown, fun g hrg => ?_, (checkSemanticNoRcGate_sound hs).1,
      (checkSemanticNoRcGate_sound hs).2⟩
    obtain ⟨_, _, hm, _⟩ := checkRawWith_sound hw g hrg
    exact hm

/-- **Soundness of `checkFunAsserts` on `@[no_alloc]` (D-P1c)**: `@[no_alloc]` never takes the
semantic route. On the plain-RC route every function the raw call graph reaches from `f` is a
source function or a runtime procedure `@[no_alloc]` admits; on the routes without reference
counts no reachable function carries a count marker or allocates. -/
theorem checkFunAsserts_noAlloc_sound {ctx : CheckCtx} {f : Lir.FunId} {a : _root_.Ixon.DefAsserts}
    {witness? : Option StackWitness} {noRcFuns inPlaceFuns : Src.NatSet} {raw? : Option RawProg}
    (h : checkFunAsserts ctx f a witness? noRcFuns inPlaceFuns raw? = .ok ()) (ha : a.alloc = .noAlloc) :
    (∀ R, raw? = some R → ∀ g, Reach R.program f g →
      g < R.layout.sourceCount ∨ g ∈ Cfg.Rc.RawGate.allow R.layout R.ll .noAlloc) ∧
    (raw? = none → ∀ g, Reach ctx.lir f g →
      funcHasRc ctx.cfg ctx.lir g = false ∧ funcHasAlloc ctx.cfg ctx.lir g = false) := by
  obtain ⟨reach, -, -, hna⟩ := checkFunAsserts_alloc_ok h (by rw [ha]; intro h'; cases h')
  have hok := checkNoAllocAssert_ok (hna ha)
  refine ⟨fun R hR g hrg => ?_, fun hn => checkNoAlloc_sound (hok.2 hn)⟩
  obtain ⟨_, _, hm, _⟩ := checkRaw_sound (hok.1 R hR) g hrg
  exact hm

/-- An accepted `checkFunAsserts` with an assertion ran `checkExtAsserts`, which accepted. -/
theorem checkFunAsserts_ext_ok {ctx : CheckCtx} {f : Lir.FunId} {a : _root_.Ixon.DefAsserts}
    {witness? : Option StackWitness} {noRcFuns inPlaceFuns : Src.NatSet} {raw? : Option RawProg}
    (h : checkFunAsserts ctx f a witness? noRcFuns inPlaceFuns raw? = .ok ())
    (hne : (a == ({} : _root_.Ixon.DefAsserts)) = false) :
    checkExtAsserts ctx f a inPlaceFuns raw? = .ok () := by
  unfold checkFunAsserts at h
  simp only [hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  cases hreach : computeReach ctx.lir f with
  | none => simp [hreach] at h
  | some reach =>
    simp only [hreach] at h
    cases hx : checkExtAsserts ctx f a inPlaceFuns raw? with
    | error e => simp [hx] at h
    | ok u => cases u; rfl

/-- An accepted `checkExtAsserts` with `inPlace` set has an accepted `checkInPlaceAssert`. -/
theorem checkExtAsserts_inPlace {ctx : CheckCtx} {f : Lir.FunId} {a : _root_.Ixon.DefAsserts}
    {inPlaceFuns : Src.NatSet} {raw? : Option RawProg}
    (h : checkExtAsserts ctx f a inPlaceFuns raw? = .ok ()) (ha : a.inPlace = true) :
    checkInPlaceAssert ctx f inPlaceFuns raw? = .ok () := by
  unfold checkExtAsserts at h
  simp only [ha, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
  cases hc : checkInPlaceAssert ctx f inPlaceFuns raw? with
  | error e => simp [hc] at h
  | ok u => cases u; rfl

/-- An accepted `checkExtAsserts` with `unboxed` set has an accepted `checkUnboxedAssert`. -/
theorem checkExtAsserts_unboxed {ctx : CheckCtx} {f : Lir.FunId} {a : _root_.Ixon.DefAsserts}
    {inPlaceFuns : Src.NatSet} {raw? : Option RawProg}
    (h : checkExtAsserts ctx f a inPlaceFuns raw? = .ok ()) (hu : a.unboxed = true) :
    checkUnboxedAssert ctx f raw? = .ok () := by
  cases hcu : checkUnboxedAssert ctx f raw? with
  | ok u => cases u; rfl
  | error e =>
    exfalso
    unfold checkExtAsserts at h
    cases hip : a.inPlace <;>
      cases hc : checkInPlaceAssert ctx f inPlaceFuns raw? <;>
      simp [hip, hu, hc, hcu, bind, Except.bind] at h

/-- What `checkInPlaceAssert` establishes: the plain-RC route's raw program, its call graph
from `f`, and an accepted `checkInPlaceLir` there. -/
theorem checkInPlaceAssert_ok {ctx : CheckCtx} {f : Lir.FunId} {inPlaceFuns : Src.NatSet}
    {raw? : Option RawProg} (h : checkInPlaceAssert ctx f inPlaceFuns raw? = .ok ()) :
    ∃ R rawReach, raw? = some R ∧ computeReach R.program f = some rawReach ∧
      Own.Plain.InPlace.checkInPlaceLir ctx.cfg.size (ctx.rcOwn.map R.ownCtx) inPlaceFuns
        R.program f rawReach = .ok () := by
  cases raw? with
  | none => simp [checkInPlaceAssert, throw, throwThe, MonadExceptOf.throw] at h
  | some R =>
    unfold checkInPlaceAssert at h
    cases hr : computeReach R.program f with
    | none => simp [hr, throw, throwThe, MonadExceptOf.throw] at h
    | some rawReach =>
      simp only [hr] at h
      cases hc : Own.Plain.InPlace.checkInPlaceLir ctx.cfg.size (ctx.rcOwn.map R.ownCtx)
          inPlaceFuns R.program f rawReach with
      | error e => simp [hc, throw, throwThe, MonadExceptOf.throw] at h
      | ok u => cases u; exact ⟨R, rawReach, rfl, hr, hc⟩

/-- What `checkUnboxedAssert` establishes: the plain-RC route's raw program, its call graph from
`f`, and an accepted `checkUnboxed` there against the raw program's array layout. -/
theorem checkUnboxedAssert_ok {ctx : CheckCtx} {f : Lir.FunId} {raw? : Option RawProg}
    (h : checkUnboxedAssert ctx f raw? = .ok ()) :
    ∃ R rawReach, raw? = some R ∧ computeReach R.program f = some rawReach ∧
      UnboxedCheck.checkUnboxed ctx.cfg.size (some R.arrLayout) (ctx.rcOwn.map R.ownCtx)
        R.program f rawReach = .ok () := by
  cases raw? with
  | none => simp [checkUnboxedAssert, throw, throwThe, MonadExceptOf.throw] at h
  | some R =>
    unfold checkUnboxedAssert at h
    cases hr : computeReach R.program f with
    | none => simp [hr, throw, throwThe, MonadExceptOf.throw] at h
    | some rawReach =>
      simp only [hr] at h
      cases hc : UnboxedCheck.checkUnboxed ctx.cfg.size (some R.arrLayout)
          (ctx.rcOwn.map R.ownCtx) R.program f rawReach with
      | error e => simp [hc, throw, throwThe, MonadExceptOf.throw] at h
      | ok u => cases u; exact ⟨R, rawReach, rfl, hr, hc⟩

/-- `ctx.rcOwn.map R.ownCtx = some ip` pins the plain-RC witness `ip` is built from. -/
theorem rcOwn_map_ownCtx {ctx : CheckCtx} {R : RawProg} {ip : Own.Plain.InPlace.InPlaceOwnCtx}
    (h : ctx.rcOwn.map R.ownCtx = some ip) :
    ∃ rcOwn, ctx.rcOwn = some rcOwn ∧ ip = R.ownCtx rcOwn := by
  cases ho : ctx.rcOwn with
  | none => rw [ho] at h; cases h
  | some rcOwn =>
    rw [ho] at h
    exact ⟨rcOwn, rfl, (Option.some.inj h).symm⟩

/-- **Soundness of `checkFunAsserts` on `@[in_place]`**: the assertion is accepted only on the
plain-RC route, on the raw program `R` the gates read (`rawForCheck_some`), with the plain-RC
ownership witness `rcOwn`; and there the conclusion of `Own.Plain.InPlace.checkInPlace_sound`
holds for `ip = R.ownCtx rcOwn`: every function the raw call graph reaches from `f` is a source
function or a runtime procedure `@[in_place]` admits, every reachable source function carries
`@[in_place]`, and the Own-level in-place check holds. A structural statement about the
checker's conjuncts, not an execution-level one. -/
theorem checkFunAsserts_inPlace_sound {ctx : CheckCtx} {f : Lir.FunId}
    {a : _root_.Ixon.DefAsserts} {witness? : Option StackWitness}
    {noRcFuns inPlaceFuns : Src.NatSet} {raw? : Option RawProg}
    (h : checkFunAsserts ctx f a witness? noRcFuns inPlaceFuns raw? = .ok ())
    (ha : a.inPlace = true) :
    ∃ (R : RawProg) (rcOwn : RcOwnCtx) (ip : Own.Plain.InPlace.InPlaceOwnCtx),
      raw? = some R ∧ ctx.rcOwn = some rcOwn ∧ ip = R.ownCtx rcOwn ∧
      (∀ g, Own.Plain.InPlace.LirReach R.program f g → g < ip.layout.sourceCount ∨
        g ∈ Cfg.Rc.RawGate.allow ip.layout ip.ll .inPlace) ∧
      (∀ g, Own.Plain.InPlace.LirReach R.program f g → g < ctx.cfg.size →
        inPlaceFuns.contains g = true) ∧
      (let (duns, jUniqsMap, jDunsMap) :=
        Own.Plain.inferDeepAuto ip.fir ip.own.bodies ip.own.borrows ip.own.uniqs
       Own.Plain.checkDeepOwnedHonoured ip.fir ip.own.bodies
         ip.own.borrows ip.own.uniqs duns jUniqsMap jDunsMap false = true ∧
       ∀ g, g < ip.fir.size → inPlaceFuns.contains g = true →
         ∃ fd body,
           ip.fir.fun? g = some fd ∧
           ip.own.bodies.get? g = some body ∧
           Own.Plain.erases body fd.body = true ∧
           Own.Plain.InPlace.checkInPlaceCode inPlaceFuns .leaf
             (Own.Plain.DeepCtx.entryWith (fd.params.map (·.1)) (ip.own.borrows.getD g [])
               (ip.own.uniqs.getD g ([], false)).1 (duns.getD g ([], false)).1)
             body ip.own.borrows ip.own.uniqs duns
             (ip.own.uniqs.getD g ([], false)).2 (duns.getD g ([], false)).2
             ip.fir.ctors ip.fir.known (jUniqsMap.getD g .leaf) (jDunsMap.getD g .leaf)
             false = .ok () ∧
           Own.Plain.InPlace.InPlaceCodeSafe inPlaceFuns body) := by
  have hne : (a == ({} : _root_.Ixon.DefAsserts)) = false := by
    cases hb : a == ({} : _root_.Ixon.DefAsserts) with
    | false => rfl
    | true =>
      have hab := eq_of_beq hb
      subst hab
      exact absurd ha (by decide)
  obtain ⟨R, rawReach, hR, -, hc⟩ :=
    checkInPlaceAssert_ok (checkExtAsserts_inPlace (checkFunAsserts_ext_ok h hne) ha)
  obtain ⟨ip, hip, hrest⟩ := Own.Plain.InPlace.checkInPlace_sound hc
  obtain ⟨rcOwn, hO, hipEq⟩ := rcOwn_map_ownCtx hip
  exact ⟨R, rcOwn, ip, hR, hO, hipEq, hrest⟩

/-- **Soundness of `checkFunAsserts` on `@[unboxed]`**: the assertion is accepted only on the
plain-RC route, on the raw program `R` the gates read (`rawForCheck_some`), with the plain-RC
ownership witness `rcOwn`; and there the conclusion of `UnboxedCheck.checkUnboxed_sound` holds
for `ip = R.ownCtx rcOwn` against the array layout `R` was lowered with: the layout validates,
every function the raw call graph reaches from `f` is a source function or a runtime procedure
`@[unboxed]` admits, none has a `.fail .natOverflow` exit, and every reachable source function
passes `funUnboxedFir`. A structural statement about the checker's conjuncts, not an
execution-level one. -/
theorem checkFunAsserts_unboxed_sound {ctx : CheckCtx} {f : Lir.FunId}
    {a : _root_.Ixon.DefAsserts} {witness? : Option StackWitness}
    {noRcFuns inPlaceFuns : Src.NatSet} {raw? : Option RawProg}
    (h : checkFunAsserts ctx f a witness? noRcFuns inPlaceFuns raw? = .ok ())
    (hu : a.unboxed = true) :
    ∃ (R : RawProg) (rcOwn : RcOwnCtx) (ip : Own.Plain.InPlace.InPlaceOwnCtx),
      raw? = some R ∧ ctx.rcOwn = some rcOwn ∧ ip = R.ownCtx rcOwn ∧
      Cfg.Rc.Raw.arrLayoutOk ip.fir R.arrLayout = true ∧
      (∀ g, Own.Plain.InPlace.LirReach R.program f g → g < ip.layout.sourceCount ∨
        g ∈ Cfg.Rc.RawGate.allow ip.layout ip.ll .unboxed) ∧
      (∀ g, Own.Plain.InPlace.LirReach R.program f g →
        UnboxedCheck.funcHasNatOverflow R.program g = false) ∧
      (∀ g, Own.Plain.InPlace.LirReach R.program f g → g < ctx.cfg.size →
        UnboxedCheck.funUnboxedFir ip.fir R.arrLayout g = true) := by
  have hne : (a == ({} : _root_.Ixon.DefAsserts)) = false := by
    cases hb : a == ({} : _root_.Ixon.DefAsserts) with
    | false => rfl
    | true =>
      have hab := eq_of_beq hb
      subst hab
      exact absurd hu (by decide)
  obtain ⟨R, rawReach, hR, -, hc⟩ :=
    checkUnboxedAssert_ok (checkExtAsserts_unboxed (checkFunAsserts_ext_ok h hne) hu)
  obtain ⟨L, ip, hL, hip, hok, hgate, hovf, hfir⟩ := UnboxedCheck.checkUnboxed_sound hc
  obtain ⟨rcOwn, hO, hipEq⟩ := rcOwn_map_ownCtx hip
  have hL' : R.arrLayout = L := Option.some.inj hL
  subst hL'
  exact ⟨R, rcOwn, ip, hR, hO, hipEq, hok, hgate, hovf, hfir⟩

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
