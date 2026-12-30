import IxCC.Own.Plain.Check
import IxCC.Own.Rc.Unique

/-! # Static Mode-Driven Ownership & Region-Frame Checker (`IxCC.Own.ModeLower`)

Extends `Own.Plain.Check` beyond `isDefault` / `Kind.shared` with static
mode-and-kind verification over `Own.Plain.Code` / `Fir.Code`:

1. **Static uniqueness (`Kind.unique dup`):**
   - Every owned non-immediate `Kind.unique _` variable holds an exclusive token
     (`tokens = 1`, `isUniq = true`), proved to maintain `Own.Rc.uniqueOf H v = true`
     (i.e. `H.cell? l = some (.live 1 .dyn b)`, `external l = 0`, `edgeCount H l = 0`).
   - `Kind.unique false` additionally prohibits duplication (`inc`, second use),
     freezing, and storage inside `.shared` containers.
   - Constructor `FieldMode` / `fieldKinds` validate every field kind against its
     enclosing container kind (`Kind.fieldAllowedIn`).

2. **Non-escaping local borrows (`Mode.borrowed false` ≡ OxCaml `local_`):**
   - A `Mode.borrowed false` parameter or derived projection is tagged with its
     enclosing lexical frame `depth`.
   - It CANNOT be `inc`'d, consumed as owned, passed to an `owned` or escaping
     `borrowed true` parameter, stored into a constructor field of lower depth,
     or returned (`ret` / `tcall`).

3. **Frame-scoped region allocations (`Kind.region`):**
   - Inside a `regionFrame = true` function (or lexical region frame `depth`),
     `Kind.region` allocations require zero `inc`/`dec` and are bulk-reclaimed on
     frame exit (`RegionHeap.exitFrame`), preserving all outer cells of depth `< d`.
   - A `Kind.region` value CANNOT be `inc`'d, stored into an escaping `shared`/`unique`
     cell, passed to a non-`region` parameter, or returned from the frame.

All diagnostics use W1-C's typed `Own.Plain.ContractError` (zero JSON). -/

set_option autoImplicit false

namespace IxCC.Own.ModeLower

open IxCC.Fir (Var JoinId FunId Arg Rhs CtorInfo)
open IxCC.Own (Mode Kind)
open IxCC.Own.Plain (Code Alt Action ContractError)

/-! ## Converting Ixon v5 written modes to `Own.Mode` / `Own.Kind` -/

/-- Map a surface `Ixon.V3.BinderMode` to its `Own.Mode`. -/
def modeOfBinder (m : Ixon.V3.BinderMode) : Mode :=
  if m.isBorrowed then .borrowed false else .owned

/-- Map a surface `Ixon.V3.BinderMode` to its `Own.Kind` (`unique` maps to `unique true`;
use `Kind.unique false` explicitly for non-duplicable resources). -/
def kindOfBinder (m : Ixon.V3.BinderMode) : Kind :=
  if m.isUnique && !m.isBorrowed then .unique true else .shared

/-- Map a surface `Ixon.V3.ResultMode` to its `Own.Kind`. -/
def kindOfResult (m : Ixon.V3.ResultMode) : Kind :=
  if m.isUnique && !m.isBorrowed then .unique true else .shared

/-- Map a surface `Ixon.FieldMode` relative to an enclosing container kind. -/
def kindOfFieldMode (parentK : Kind) (fm : Ixon.V3.FieldMode) : Kind :=
  match fm with
  | .shared => .shared
  | .inherited =>
    match parentK with
    | .unique dup => .unique dup
    | .region => .region
    | .shared => .shared

/-! ## Region-framed abstract heap (`RegionHeap`) -/

/-- Abstract heap augmented with lexical frame depth metadata for `Kind.region` cells.
A cell with `depthOf.get? l = none` is an ordinary dynamic/static heap cell;
`depthOf.get? l = some d` is a region cell belonging to lexical frame `d`,
bulk-reclaimed on exit from frame `d`. -/
structure RegionHeap (nc : Bool := false) where
  heap : Own.Heap nc := {}
  depthOf : Src.NatMap Nat := .leaf
  deriving Inhabited

namespace RegionHeap

variable {nc : Bool}

def size (R : RegionHeap nc) : Nat := R.heap.size

def cell? (R : RegionHeap nc) (l : Nat) : Option Own.Cell := R.heap.cell? l

/-- Allocate a region cell at frame depth `d` with zero dynamic refcount overhead
(`rc = 1` tag reserved strictly for frame ownership tracking, never incremented/decremented). -/
def allocRegion (R : RegionHeap nc) (d : Nat) (b : Own.Body) : Own.RVal × RegionHeap nc :=
  let (v, H') := R.heap.alloc .rc b
  let l := R.heap.size
  (v, { heap := H', depthOf := R.depthOf.insert l d })

/-- Bulk-reclaim every region cell at depth `≥ d` in `H` while preserving every cell
at depth `< d` and every non-region cell untouched. -/
def sweepAt (d : Nat) (depthOf : Src.NatMap Nat) (cells : Array Own.Cell) : Array Own.Cell :=
  cells.mapIdx fun l c =>
    match depthOf.get? l with
    | some dl => if d ≤ dl then Own.Cell.dead else c
    | none => c

/-- Clear region depth entries at depth `≥ d`. -/
def pruneDepths (d : Nat) : Src.NatMap Nat → Src.NatMap Nat
  | .leaf => .leaf
  | .node v z o =>
    let v' := match v with
      | some dl => if d ≤ dl then none else some dl
      | none => none
    .node v' (pruneDepths d z) (pruneDepths d o)

/-- Exit lexical frame `d`: bulk-reclaim every region cell allocated at depth `≥ d`
in one frame drop with zero per-object `dec` calls. -/
def exitFrame (R : RegionHeap nc) (d : Nat) : RegionHeap nc :=
  { heap := { cells := sweepAt d R.depthOf R.heap.cells }
    depthOf := pruneDepths d R.depthOf }

end RegionHeap

/-! ## Per-function mode signatures -/

/-- Full mode signature for a function parameter. -/
structure ParamMode where
  mode : Mode := .owned
  kind : Kind := .shared
  deriving DecidableEq, Repr, Inhabited

/-- Full mode signature for a function. -/
structure FunModeSig where
  params : List ParamMode := []
  result : Kind := .shared
  resultMode : Mode := .owned
  regionFrame : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Validate a `FunModeSig` against parameter count and export status.
Exported entry points receive external ABI ownership (`owned`, `shared`, non-`region`). -/
def FunModeSig.valid (isExport : Bool) (arity : Nat) (sig : FunModeSig) : Bool :=
  decide (sig.params.length = arity) &&
  (!sig.result.isRegion) &&
  sig.resultMode.canEscape &&
  if isExport then
    sig.params.all fun pm => pm.mode.isOwned && pm.kind.isShared
  else
    sig.params.all fun pm =>
      !(pm.mode.isBorrowed && pm.kind.isUnique) &&
      !(pm.kind == .region && !sig.regionFrame && pm.mode.isOwned)

/-- Derive a `FunModeSig` from a `Fir.Fun`'s written surface contracts. -/
def funModeSigOfFir (fd : Fir.Fun) (regionFrame : Bool := false) : FunModeSig :=
  let params := (List.range fd.params.length).map fun i =>
    let bm := fd.contracts.getD i .many
    { mode := modeOfBinder bm, kind := kindOfBinder bm }
  { params, result := kindOfResult fd.result, resultMode := .owned, regionFrame }

/-- Program-wide mode signature table. -/
abbrev ModeSigMap := Src.NatMap FunModeSig

/-! ## Mode-checking context & rules -/

/-- Static mode metadata for one bound variable. -/
structure VarMode where
  mode : Mode := .owned
  kind : Kind := .shared
  /-- Lexical region frame depth at which this binding was introduced. -/
  depth : Nat := 0
  /-- Owned linear token count (`0` for borrowed/region/imm/consumed). -/
  tokens : Nat := 0
  /-- Statically known immediate (zero heap cell, zero RC). -/
  isImm : Bool := false
  /-- Statically known exclusive owner (`rc = 1`). -/
  isUniq : Bool := false
  /-- Statically known deeply unique owner (`rc = 1` transitively). -/
  isDun : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Whether a variable entry represents a live, usable value. -/
def VarMode.avail (vm : VarMode) : Bool :=
  vm.isImm || vm.mode.isBorrowed || vm.kind.isRegion || decide (0 < vm.tokens)

/-- Whether a variable entry may escape frame depth `targetDepth`. -/
def VarMode.canEscapeTo (vm : VarMode) (targetDepth : Nat) : Bool :=
  if vm.isImm then true
  else if !vm.mode.canEscape then false
  else if vm.kind.isRegion then decide (vm.depth ≤ targetDepth)
  else true

/-- Mode-checking environment for one control path. -/
structure ModeCtx where
  vars : Src.NatMap VarMode := .leaf
  /-- Current lexical region frame depth (`0` outside region frames). -/
  depth : Nat := 0
  /-- Active function has a `regionFrame = true` arena. -/
  hasRegion : Bool := false
  /-- Active reset slots: `slot ↦ (kind, uniq, depth)`. -/
  rset : Src.NatMap (Kind × Bool × Nat) := .leaf
  /-- Total live owned tokens across `vars`. -/
  total : Nat := 0
  /-- Label used in `ContractError` diagnostics. -/
  funLabel : String := "<fn>"
  deriving Inhabited

namespace ModeCtx

def get? (Γ : ModeCtx) (x : Var) : Option VarMode := Γ.vars.get? x

def known (Γ : ModeCtx) (x : Var) : Bool := (Γ.vars.get? x).isSome

def err (Γ : ModeCtx) (binder reason : String) (idx : Option Nat := none) : ContractError :=
  { funLabel := Γ.funLabel, binder, binderIdx := idx, reason }

def insertVar (Γ : ModeCtx) (x : Var) (vm : VarMode) : ModeCtx :=
  { Γ with vars := Γ.vars.insert x vm, total := Γ.total + vm.tokens }

def updateVar (Γ : ModeCtx) (x : Var) (old new : VarMode) : ModeCtx :=
  { Γ with vars := Γ.vars.insert x new, total := Γ.total - old.tokens + new.tokens }

/-- Build function entry `ModeCtx` from parameters and verified `FunModeSig`. -/
def entry (funLabel : String) (params : List Var) (sig : FunModeSig) : ModeCtx :=
  let d := if sig.regionFrame then 1 else 0
  let init : ModeCtx := { depth := d, hasRegion := sig.regionFrame, funLabel }
  (params.zip sig.params).foldl (init := init) fun Γ (x, pm) =>
    let owns := pm.mode.isOwned && !pm.kind.isRegion
    let vm : VarMode :=
      { mode := pm.mode
        kind := pm.kind
        depth := if pm.mode.isLocal then d else 0
        tokens := if owns then 1 else 0
        isImm := false
        isUniq := pm.kind.isUnique && owns
        isDun := pm.kind.isUnique && owns }
    Γ.insertVar x vm

/-- Reject any `inc` on a non-escaping `borrowed false` view, a `Kind.unique false`
non-duplicable resource, a `Kind.unique true` variable (which must remain `rc = 1`
without hidden aliasing), or a `Kind.region` frame-scoped value. -/
def inc (Γ : ModeCtx) (x : Var) (n : Nat) : Except ContractError ModeCtx :=
  match Γ.get? x with
  | none => .error (Γ.err s!"v{x}" "inc on unbound variable")
  | some vm =>
    if vm.isImm then .ok Γ
    else if vm.mode.isLocal then
      .error (Γ.err s!"v{x}" "cannot inc non-escaping Mode.borrowed false (local_) view")
    else if vm.kind.isRegion then
      .error (Γ.err s!"v{x}" "cannot inc Kind.region frame-scoped value")
    else if !vm.kind.canDup then
      .error (Γ.err s!"v{x}" "cannot inc non-duplicable Kind.unique false value")
    else if vm.kind.isUnique then
      .error (Γ.err s!"v{x}" "cannot inc Kind.unique value (would break static rc = 1)")
    else if !vm.avail then
      .error (Γ.err s!"v{x}" "cannot inc dead variable")
    else if n != 1 then
      .error (Γ.err s!"v{x}" s!"inc count {n} != 1")
    else
      let new : VarMode := { vm with tokens := vm.tokens + 1, isUniq := false, isDun := false }
      .ok (Γ.updateVar x vm new)

/-- Consume one token of `x` (no-op on `imm` or `Kind.region`).
Rejects consuming a `Mode.borrowed false` view as owned. -/
def take (Γ : ModeCtx) (x : Var) : Except ContractError (ModeCtx × VarMode) :=
  match Γ.get? x with
  | none => .error (Γ.err s!"v{x}" "use of unbound variable")
  | some vm =>
    if vm.isImm || vm.kind.isRegion then .ok (Γ, vm)
    else if vm.mode.isLocal then
      .error (Γ.err s!"v{x}" "cannot consume/move non-escaping Mode.borrowed false (local_) view")
    else if vm.mode.isBorrowed then
      .error (Γ.err s!"v{x}" "cannot consume borrowed variable without inc")
    else
      match vm.tokens with
      | 0 => .error (Γ.err s!"v{x}" "use of already-consumed variable")
      | t + 1 =>
        let new : VarMode := { vm with tokens := t, isUniq := false, isDun := false }
        .ok (Γ.updateVar x vm new, vm)

/-- Consume one token for `dec x`: rejects `dec` on `Mode.borrowed false` and `Kind.region`. -/
def dec (Γ : ModeCtx) (x : Var) : Except ContractError ModeCtx :=
  match Γ.get? x with
  | none => .error (Γ.err s!"v{x}" "dec on unbound variable")
  | some vm =>
    if vm.isImm then .ok Γ
    else if vm.mode.isBorrowed then
      .error (Γ.err s!"v{x}" "cannot dec borrowed variable")
    else if vm.kind.isRegion then
      .error (Γ.err s!"v{x}" "cannot dec Kind.region variable (bulk-reclaimed at frame exit)")
    else
      match Γ.take x with
      | .ok (Γ', _) => .ok Γ'
      | .error e => .error e

/-- Verify that constructor field kinds match `c.nobj`, have `nscalar = 0`, and are
allowed inside `parentK` (`Kind.fieldAllowedIn`). -/
def checkCtorFieldKinds (Γ : ModeCtx) (c : CtorInfo) (parentK : Kind) : Except ContractError Unit :=
  if c.nscalar != 0 then
    .error (Γ.err s!"ctor {reprStr c.key}" s!"nonzero scalar field count {c.nscalar}")
  else if c.fieldKinds.length != c.nobj then
    .error (Γ.err s!"ctor {reprStr c.key}"
      s!"fieldKinds length {c.fieldKinds.length} != nobj {c.nobj}")
  else
    let rec go (idx : Nat) : List Kind → Except ContractError Unit
      | [] => .ok ()
      | fk :: rest =>
        if !Kind.fieldAllowedIn fk parentK then
          .error (Γ.err s!"ctor field #{idx}"
            s!"field kind {reprStr fk} not allowed in container kind {reprStr parentK}")
        else go (idx + 1) rest
    go 0 c.fieldKinds

/-- Consume constructor arguments against `fieldKinds`, enforcing:
- non-escaping `Mode.borrowed false` values cannot be stored in any escaping constructor;
- `Kind.region` values cannot be stored in `.shared` / `.unique` containers;
- `Kind.unique false` fields cannot be duplicated or frozen into `.shared` containers;
- `Kind.unique _` fields require a statically unique argument. -/
def takeCtorArgs (Γ : ModeCtx) (parentK : Kind) (idx : Nat) :
    List Kind → List Arg → Except ContractError ModeCtx
  | [], [] => .ok Γ
  | fk :: fks, a :: as =>
    match a with
    | .var y =>
      match Γ.get? y with
      | none => .error (Γ.err s!"ctor field #{idx} (v{y})" "unbound constructor argument")
      | some vm =>
        if vm.isImm then
          takeCtorArgs Γ parentK (idx + 1) fks as
        else if !vm.mode.canEscape && !parentK.isRegion then
          .error (Γ.err s!"ctor field #{idx} (v{y})"
            "non-escaping Mode.borrowed false (local_) view cannot be stored in escaping constructor")
        else if vm.kind.isRegion && !parentK.isRegion then
          .error (Γ.err s!"ctor field #{idx} (v{y})"
            "Kind.region value cannot be stored in escaping non-region constructor")
        else if !vm.kind.canFreeze && parentK.isShared then
          .error (Γ.err s!"ctor field #{idx} (v{y})"
            s!"non-freezable kind {reprStr vm.kind} cannot be stored in Kind.shared constructor")
        else if fk.isUnique && !vm.isUniq then
          .error (Γ.err s!"ctor field #{idx} (v{y})"
            "non-unique value stored into Kind.unique constructor field")
        else if fk.isRegion && !vm.kind.isRegion then
          .error (Γ.err s!"ctor field #{idx} (v{y})"
            "non-region value stored into Kind.region constructor field")
        else
          match Γ.take y with
          | .ok (Γ', _) => takeCtorArgs Γ' parentK (idx + 1) fks as
          | .error e => .error e
    | _ => takeCtorArgs Γ parentK (idx + 1) fks as
  | _, _ => .error (Γ.err "ctor" "fieldKinds/argument length mismatch")

/-- Infer container kind of a constructor allocation from its `fieldKinds` and active frame. -/
def inferCtorKind (Γ : ModeCtx) (c : CtorInfo) : Kind :=
  if c.fieldKinds.any (·.isRegion) then
    if Γ.hasRegion then .region else .shared
  else if c.fieldKinds.any (· == .unique false) then .unique false
  else .unique true

/-- Check arguments against a callee's `FunModeSig`, enforcing non-escape for `borrowed false`
and `region`, static `isUniq` for `Kind.unique _`, and linearity for owned positions. -/
def checkCallArgs (Γ : ModeCtx) (calleeLabel : String) (isTail : Bool) (idx : Nat) :
    List ParamMode → List Arg → Except ContractError ModeCtx
  | [], [] => .ok Γ
  | pm :: pms, a :: as =>
    match a with
    | .var y =>
      match Γ.get? y with
      | none => .error (Γ.err s!"call {calleeLabel} arg #{idx} (v{y})" "unbound argument")
      | some vm =>
        if vm.isImm then
          checkCallArgs Γ calleeLabel isTail (idx + 1) pms as
        else if !Mode.compatArg vm.mode pm.mode then
          .error (Γ.err s!"call {calleeLabel} arg #{idx} (v{y})"
            "non-escaping Mode.borrowed false view cannot pass to owned/escaping parameter")
        else if !Kind.compatArg vm.kind pm.kind then
          .error (Γ.err s!"call {calleeLabel} arg #{idx} (v{y})"
            s!"argument kind {reprStr vm.kind} incompatible with parameter kind {reprStr pm.kind}")
        else if pm.kind.isUnique && !vm.isUniq then
          .error (Γ.err s!"call {calleeLabel} arg #{idx} (v{y})"
            "non-unique value passed to Kind.unique parameter")
        else if isTail && !vm.mode.canEscape then
          .error (Γ.err s!"tail call {calleeLabel} arg #{idx} (v{y})"
            "non-escaping Mode.borrowed false view cannot escape via tail call")
        else if isTail && vm.kind.isRegion then
          .error (Γ.err s!"tail call {calleeLabel} arg #{idx} (v{y})"
            "Kind.region value cannot escape via tail call")
        else if pm.mode.isBorrowed then
          if !vm.avail then
            .error (Γ.err s!"call {calleeLabel} arg #{idx} (v{y})" "dead variable passed as borrowed")
          else
            -- Passing a non-immediate variable as `borrowed` keeps caller's token but clears uniqueness
            -- unless callee is guaranteed non-escaping read-only (`borrowed false`).
            let Γ' :=
              if pm.mode.isLocal || vm.isImm then Γ
              else Γ.updateVar y vm { vm with isUniq := false, isDun := false }
            checkCallArgs Γ' calleeLabel isTail (idx + 1) pms as
        else
          match Γ.take y with
          | .ok (Γ', _) => checkCallArgs Γ' calleeLabel isTail (idx + 1) pms as
          | .error e => .error e
    | _ => checkCallArgs Γ calleeLabel isTail (idx + 1) pms as
  | _, _ => .error (Γ.err s!"call {calleeLabel}" "argument count does not match mode signature")

/-- Check that a return operand satisfies `retKind`, does not escape `Mode.borrowed false`
or `Kind.region`, and closes all owned tokens (`total = 0` and no open reset slots). -/
def checkReturn (Γ : ModeCtx) (retKind : Kind) (a : Arg) : Except ContractError Unit :=
  match a with
  | .var y =>
    match Γ.get? y with
    | none => .error (Γ.err s!"return v{y}" "unbound return variable")
    | some vm =>
      if vm.isImm then
        if Γ.total == 0 then .ok ()
        else .error (Γ.err s!"return v{y}" s!"{Γ.total} leaked owned token(s) on return")
      else if !vm.mode.canEscape then
        .error (Γ.err s!"return v{y}"
          "non-escaping Mode.borrowed false (local_) view cannot escape via return")
      else if vm.kind.isRegion then
        .error (Γ.err s!"return v{y}"
          "Kind.region frame-scoped value cannot escape via return")
      else if retKind.isUnique && !vm.isUniq then
        .error (Γ.err s!"return v{y}"
          "non-unique value returned from Kind.unique function")
      else if !Kind.compatArg vm.kind retKind then
        .error (Γ.err s!"return v{y}"
          s!"return kind {reprStr vm.kind} incompatible with declared result kind {reprStr retKind}")
      else
        match Γ.take y with
        | .error e => .error e
        | .ok (Γ', _) =>
          if Γ'.total == 0 then .ok ()
          else .error (Γ.err s!"return v{y}" s!"{Γ'.total} leaked owned token(s) on return")
  | _ =>
    if Γ.total == 0 then .ok ()
    else .error (Γ.err "return" s!"{Γ.total} leaked owned token(s) on return")

/-- Bind a projection `x := proj y c i`: inherits `Mode.borrowed false` and `Kind.region`
locality from `y` so local/region references can NEVER launder through projections! -/
def bindProj (Γ : ModeCtx) (x y : Var) : Except ContractError ModeCtx :=
  match Γ.get? y with
  | none => .error (Γ.err s!"v{x}" s!"projection from unbound variable v{y}")
  | some vm =>
    if !vm.avail then
      .error (Γ.err s!"v{x}" s!"projection from dead variable v{y}")
    else if vm.isImm then
      .ok (Γ.insertVar x { isImm := true, isUniq := true, isDun := true, depth := Γ.depth })
    else
      let inheritedMode : Mode := if vm.mode.isLocal then .borrowed false else .borrowed true
      let inheritedKind : Kind := if vm.kind.isRegion then .region else .shared
      .ok (Γ.insertVar x
        { mode := inheritedMode
          kind := inheritedKind
          depth := max Γ.depth vm.depth
          tokens := 0
          isImm := false
          isUniq := false
          isDun := false })

end ModeCtx

/-! ## Structural mode checker over `Own.Plain.Code` -/

mutual
/-- Verify static uniqueness (`rc = 1`), non-escape (`Mode.borrowed false`),
`Kind.region` frame scoping, and unique constructor `FieldMode`s on `c`. -/
def checkModeCode (sigs : ModeSigMap) (retKind : Kind) (Γ : ModeCtx) :
    Code → Except ContractError Unit
  | .act (.inc x n) k =>
    match Γ.inc x n with
    | .error e => .error e
    | .ok Γ' => checkModeCode sigs retKind Γ' k
  | .act (.dec x) k =>
    match Γ.dec x with
    | .error e => .error e
    | .ok Γ' => checkModeCode sigs retKind Γ' k
  | .bind x r k =>
    if Γ.known x then .error (Γ.err s!"v{x}" "variable rebound")
    else
      match r with
      | .arg (.var y) =>
        match Γ.get? y with
        | none => .error (Γ.err s!"v{x}" s!"alias of unbound variable v{y}")
        | some vm =>
          if vm.isImm then
            checkModeCode sigs retKind
              (Γ.insertVar x { isImm := true, isUniq := vm.isUniq, isDun := vm.isDun, depth := Γ.depth }) k
          else if vm.mode.isLocal then
            -- Rebinding a local view keeps it strictly local (no laundering!).
            checkModeCode sigs retKind (Γ.insertVar x { vm with tokens := 0 }) k
          else if vm.kind.isRegion then
            -- Rebinding a region pointer keeps its frame depth (no laundering!).
            checkModeCode sigs retKind (Γ.insertVar x { vm with tokens := 0 }) k
          else
            match Γ.take y with
            | .error e => .error e
            | .ok (Γ', old) =>
              let movedU := old.isUniq && old.tokens == 1
              let movedD := old.isDun && old.tokens == 1
              let vm' : VarMode :=
                { mode := .owned, kind := old.kind, depth := old.depth
                  tokens := 1, isImm := false, isUniq := movedU, isDun := movedD }
              checkModeCode sigs retKind (Γ'.insertVar x vm') k
      | .arg _ =>
        checkModeCode sigs retKind
          (Γ.insertVar x { isImm := true, isUniq := true, isDun := true, depth := Γ.depth }) k
      | .ctor c args =>
        if c.arity == 0 then
          checkModeCode sigs retKind
            (Γ.insertVar x { isImm := true, isUniq := true, isDun := true, depth := Γ.depth }) k
        else
          let parentK := Γ.inferCtorKind c
          match Γ.checkCtorFieldKinds c parentK with
          | .error e => .error e
          | .ok () =>
            match Γ.takeCtorArgs parentK 0 c.fieldKinds args with
            | .error e => .error e
            | .ok Γ' =>
              let vm' : VarMode :=
                { mode := .owned, kind := parentK
                  depth := if parentK.isRegion then Γ.depth else 0
                  tokens := if parentK.isRegion then 0 else 1
                  isImm := false
                  isUniq := parentK.isUnique
                  isDun := false }
              checkModeCode sigs retKind (Γ'.insertVar x vm') k
      | .proj y _ _ =>
        match Γ.bindProj x y with
        | .error e => .error e
        | .ok Γ' => checkModeCode sigs retKind Γ' k
      | .prim _ args =>
        if args.all (fun a => match a with | .var y => (Γ.get? y).any VarMode.avail | _ => true) then
          checkModeCode sigs retKind
            (Γ.insertVar x { isImm := true, isUniq := true, isDun := true, depth := Γ.depth }) k
        else .error (Γ.err s!"v{x}" "primitive reads unavailable variable")
      | .call g args =>
        let gsig := (sigs.get? g).getD { params := args.map (fun _ => {}) }
        match Γ.checkCallArgs s!"f{g}" false 0 gsig.params args with
        | .error e => .error e
        | .ok Γ' =>
          let vm' : VarMode :=
            { mode := .owned, kind := gsig.result, depth := 0
              tokens := 1, isImm := false
              isUniq := gsig.result.isUnique, isDun := false }
          checkModeCode sigs retKind (Γ'.insertVar x vm') k
  | .reset s x c _fields uniq k =>
    match Γ.get? x with
    | none => .error (Γ.err s!"reset s{s}" s!"unbound scrutinee v{x}")
    | some vm =>
      if uniq && !vm.isUniq then
        .error (Γ.err s!"reset s{s}" s!"static unique reset on non-unique v{x}")
      else if vm.mode.isBorrowed then
        .error (Γ.err s!"reset s{s}" s!"cannot reset borrowed v{x}")
      else if vm.kind.isRegion then
        .error (Γ.err s!"reset s{s}" s!"cannot reset Kind.region v{x}")
      else
        match Γ.take x with
        | .error e => .error e
        | .ok (Γ', old) =>
          let slotK := if uniq then old.kind else .shared
          let Γ'' := { Γ' with rset := Γ'.rset.insert s (slotK, uniq, old.depth) }
          let _ := c
          checkModeCode sigs retKind Γ'' k
  | .reuse x s c args uniq k =>
    if Γ.known x then .error (Γ.err s!"v{x}" "variable rebound by reuse")
    else
      match Γ.rset.get? s with
      | none => .error (Γ.err s!"reuse s{s}" "reset slot not live")
      | some (slotK, slotUniq, _sd) =>
        if uniq && !slotUniq then
          .error (Γ.err s!"reuse s{s}" "static unique reuse on non-unique slot")
        else
          match Γ.checkCtorFieldKinds c slotK with
          | .error e => .error e
          | .ok () =>
            match Γ.takeCtorArgs slotK 0 c.fieldKinds args with
            | .error e => .error e
            | .ok Γ' =>
              let vm' : VarMode :=
                { mode := .owned, kind := if uniq then .unique true else .shared
                  depth := 0, tokens := 1, isImm := false, isUniq := true, isDun := false }
              checkModeCode sigs retKind
                ({ Γ' with rset := Γ'.rset.erase s }.insertVar x vm') k
  | .dropSlot s k =>
    match Γ.rset.get? s with
    | none => .error (Γ.err s!"dropSlot s{s}" "reset slot not live")
    | some _ => checkModeCode sigs retKind { Γ with rset := Γ.rset.erase s } k
  | .ensureUnique dst src k =>
    if Γ.known dst then .error (Γ.err s!"v{dst}" "variable rebound by ensureUnique")
    else
      match Γ.get? src with
      | none => .error (Γ.err s!"ensureUnique v{dst}" s!"unbound source v{src}")
      | some vm =>
        if vm.mode.isBorrowed then
          .error (Γ.err s!"ensureUnique v{dst}" s!"cannot ensureUnique borrowed v{src}")
        else if vm.kind.isRegion then
          .error (Γ.err s!"ensureUnique v{dst}" s!"cannot ensureUnique Kind.region v{src}")
        else if !vm.kind.canFreeze then
          .error (Γ.err s!"ensureUnique v{dst}" s!"cannot COW-clone non-duplicable Kind.unique false v{src}")
        else if vm.isImm then
          checkModeCode sigs retKind
            (Γ.insertVar dst { isImm := true, isUniq := vm.isUniq, isDun := vm.isDun, depth := Γ.depth }) k
        else
          match Γ.take src with
          | .error e => .error e
          | .ok (Γ', _) =>
            checkModeCode sigs retKind
              (Γ'.insertVar dst { mode := .owned, kind := .unique true, tokens := 1, isUniq := true }) k
  | .jp _j ps captured _rec body k =>
    let capOk := captured.all fun c =>
      match Γ.get? c with
      | some vm => vm.avail
      | none => false
    if !capOk then .error (Γ.err "jp" "join captures unavailable variable")
    else
      let bodyCtx := ps.foldl (init := Γ) fun acc p =>
        acc.insertVar p { mode := .owned, kind := .shared, depth := Γ.depth, tokens := 1 }
      match checkModeCode sigs retKind bodyCtx body with
      | .error e => .error e
      | .ok () => checkModeCode sigs retKind Γ k
  | .jmp _j args =>
    if args.all (fun a => match a with | .var y => (Γ.get? y).any VarMode.avail | _ => true)
    then .ok ()
    else .error (Γ.err "jmp" "jump passes unavailable argument")
  | .case x alts dflt =>
    match Γ.get? x with
    | none => .error (Γ.err s!"case v{x}" "unbound scrutinee")
    | some vm =>
      if !vm.avail then .error (Γ.err s!"case v{x}" "dead scrutinee")
      else
        match checkModeAlts sigs retKind Γ alts with
        | .error e => .error e
        | .ok () => checkModeOpt sigs retKind Γ dflt
  | .ret a => Γ.checkReturn retKind a
  | .tcall g args =>
    let gsig := (sigs.get? g).getD { params := args.map (fun _ => {}) }
    if retKind.isUnique && !gsig.result.isUnique then
      .error (Γ.err s!"tcall f{g}" "callee does not guarantee Kind.unique return")
    else
      match Γ.checkCallArgs s!"f{g}" true 0 gsig.params args with
      | .error e => .error e
      | .ok Γ' =>
        if Γ'.total == 0 then .ok ()
        else .error (Γ.err s!"tcall f{g}" s!"{Γ'.total} leaked owned token(s) on tail call")
  | .trap => .ok ()

def checkModeAlts (sigs : ModeSigMap) (retKind : Kind) (Γ : ModeCtx) :
    List Alt → Except ContractError Unit
  | [] => .ok ()
  | .mk _ body :: rest =>
    match checkModeCode sigs retKind Γ body with
    | .error e => .error e
    | .ok () => checkModeAlts sigs retKind Γ rest

def checkModeOpt (sigs : ModeSigMap) (retKind : Kind) (Γ : ModeCtx) :
    Option Code → Except ContractError Unit
  | none => .ok ()
  | some c => checkModeCode sigs retKind Γ c
end

/-- Check a single function's mode signature and body, returning `Except ContractError Unit`. -/
def checkModeFun (sigs : ModeSigMap) (isExport : Bool) (funLabel : String)
    (fd : Fir.Fun) (sig : FunModeSig) (body : Code) : Except ContractError Unit :=
  if !sig.valid isExport fd.params.length then
    .error { funLabel, binder := "signature", binderIdx := none,
             reason := "invalid FunModeSig for arity/export/region constraints" }
  else
    checkModeCode sigs sig.result (ModeCtx.entry funLabel (fd.params.map (·.1)) sig) body

/-- Check every numbered function in `F` against its `ModeSigMap` and `Own.Plain.Code` bodies. -/
def checkModeProgram (F : Fir.Program) (bodies : Src.NatMap Code) (sigs : ModeSigMap) :
    Except ContractError Unit :=
  let rec go : List FunId → Except ContractError Unit
    | [] => .ok ()
    | f :: rest =>
      match F.fun? f, bodies.get? f with
      | some fd, some body =>
        let sig := (sigs.get? f).getD (funModeSigOfFir fd)
        match checkModeFun sigs (F.exports.contains f) s!"f{f}" fd sig body with
        | .error e => .error e
        | .ok () => go rest
      | _, _ =>
        .error { funLabel := s!"f{f}", binder := "function", binderIdx := none,
                 reason := "missing function or body" }
  go (List.range F.size)

/-! ## Structural non-escape and zero-duplication predicates (specifications for proofs) -/

/-- Whether a variable in `Γ` is strictly local (`Mode.borrowed false` or `Kind.region`). -/
def VarMode.isNonEscaping (vm : VarMode) : Bool :=
  !vm.isImm && (!vm.mode.canEscape || vm.kind.isRegion)

/-- Whether a variable in `Γ` is prohibited from `inc` (`borrowed false`, `region`, or `unique`). -/
def VarMode.noInc (vm : VarMode) : Bool :=
  !vm.isImm && (!vm.mode.canEscape || vm.kind.isRegion || vm.kind.isUnique)

end IxCC.Own.ModeLower
