import Aiur.Optimized.Basic

namespace Aiur.Optimized

/-- Resolve forward selector definitions once, keeping every activation affine. -/
def resolveAliasValues [Field F] [DecidableEq F] (chip : ScopedChip F) : Except String (Array (Polynomial F)) := do
  let mut resolved : Array (Polynomial F) := (List.range chip.roles.size).toArray.map Polynomial.var
  for id in (List.range chip.roles.size).reverse do
    if let some expr := chip.aliases[id]?.getD none then
      unless expr.vars.all (fun v => id < v && v < chip.roles.size) do
        throw "selector definitions must refer to later witnesses"
      let value := (expr.subst fun v => resolved[v]?.getD (.var v)).simplify
      if value.degree > 1 then throw "non-affine selector definition"
      resolved := resolved.set! id value
  return resolved

def ScopedChip.substitute [Field F] [DecidableEq F]
    (replacement : Witness → Polynomial F) (chip : ScopedChip F) : ScopedChip F :=
  let replace := fun (expr : Polynomial F) => (expr.subst replacement).simplify
  { chip with
    scopes := chip.scopes.map fun scope => { scope with activation := replace scope.activation }
    equations := chip.equations.map fun eq => { eq with polynomial := replace eq.polynomial }
    calls := chip.calls.map fun call => { call with args := call.args.map (WireValue.map replace) }
    cells := chip.cells.map fun cell =>
      { cell with address := replace cell.address, value := cell.value.map replace }
  }

def resolveAliases [Field F] [DecidableEq F] (chip : ScopedChip F) : Except String (ScopedChip F) := do
  let resolved ← resolveAliasValues chip
  return chip.substitute fun v => resolved[v]?.getD (.var v)

namespace Degree

/-- Field-independent structural ordering on `Polynomial F` for canonicalizing
commutative `.add` and `.mul` nodes without requiring `Ord F`. -/
def commCmp : Polynomial F → Polynomial F → Ordering
  | .const _, .const _ => .eq
  | .const _, _ => .lt
  | _, .const _ => .gt
  | .var a, .var b => compare a b
  | .var _, _ => .lt
  | _, .var _ => .gt
  | .add a₁ b₁, .add a₂ b₂ =>
      match commCmp a₁ a₂ with
      | .eq => commCmp b₁ b₂
      | o => o
  | .add _ _, _ => .lt
  | _, .add _ _ => .gt
  | .sub a₁ b₁, .sub a₂ b₂ =>
      match commCmp a₁ a₂ with
      | .eq => commCmp b₁ b₂
      | o => o
  | .sub _ _, _ => .lt
  | _, .sub _ _ => .gt
  | .mul a₁ b₁, .mul a₂ b₂ =>
      match commCmp a₁ a₂ with
      | .eq => commCmp b₁ b₂
      | o => o

/-- Bottom-up structural commutative normalization for `.add` and `.mul`. -/
def commNorm : Polynomial F → Polynomial F
  | .const c => .const c
  | .var id => .var id
  | .add a b =>
      let a' := commNorm a
      let b' := commNorm b
      if commCmp a' b' == .gt then .add b' a' else .add a' b'
  | .sub a b => .sub (commNorm a) (commNorm b)
  | .mul a b =>
      let a' := commNorm a
      let b' := commNorm b
      if commCmp a' b' == .gt then .mul b' a' else .mul a' b'

/-- Degree-reduction canonical form: simplify then commutatively normalize. -/
def degNF [Field F] [DecidableEq F] (expr : Polynomial F) : Polynomial F :=
  commNorm expr.simplify

private def exprKey : Polynomial F → Nat
  | .const _ => 0
  | .var id => id + 1
  | .add a b | .sub a b | .mul a b =>
      let left := exprKey a
      if left == 0 then exprKey b else left

/-- Precompute reusable ancestor scopes for each scope (starting with the scope
itself, then choice-path ancestors and root `0` whose path is a prefix). -/
private def computeAncestors (chip : ScopedChip F) : Array (List ScopeId) :=
  chip.scopes.mapIdx fun cur scope =>
    let pathAncs := scope.path.filterMap fun tag =>
      (chip.choices[tag.1]?).bind fun choice => choice.children[tag.2]?
    let cands := (cur :: pathAncs ++ [0]).eraseDups
    cands.filter fun owner =>
      owner == cur ||
        match chip.scopes[owner]? with
        | some ownerScope => ownerScope.path.isPrefixOf scope.path
        | none => false

structure State (F : Type) where
  chip : ScopedChip F
  cache : List (ScopeId × Polynomial F × Witness) := []
  cacheIndex : Std.HashMap (ScopeId × Nat) (List (Polynomial F × Witness)) := {}
  ancestors : Array (List ScopeId) := #[]

abbrev Build (F : Type) := StateT (State F) (Except String)

def emit [Field F] [DecidableEq F] (scope : ScopeId) (expr : Polynomial F) : Build F Unit := do
  let expr := expr.simplify
  if expr == .const 0 then return
  modify fun state => { state with chip.equations := state.chip.equations.push ⟨scope, expr⟩ }

/-- Reuse definitions of commutatively-equivalent expressions from the current
scope or any available ancestor scope whose path is a prefix of `scope`'s path. -/
def materialize [Field F] [DecidableEq F] (scope : ScopeId) (expr : Polynomial F) : Build F (Polynomial F) := do
  let state ← get
  let canon := degNF expr
  let eKey := exprKey canon
  let scopesToCheck := state.ancestors.getD scope [scope]
  for candScope in scopesToCheck do
    if let some (_, id) := (state.cacheIndex.getD (candScope, eKey) []).find? (fun (value, _) => value == canon) then
      return .var id
  let id := state.chip.roles.size
  let key := (scope, eKey)
  set { state with
    chip.roles := state.chip.roles.push (.auxiliary scope)
    chip.aliases := state.chip.aliases.push none
    cache := (scope, canon, id) :: state.cache
    cacheIndex := state.cacheIndex.insert key ((canon, id) :: state.cacheIndex.getD key []) }
  emit scope (.sub (.var id) canon)
  return .var id

/-- With budget one, name a quadratic product. With a larger budget, name
oversized operands. Added definitions fit the enclosing scope's degree budget. -/
def reduce [Field F] [DecidableEq F] (scope : ScopeId) (budget : Nat) :
    Polynomial F → Build F (Polynomial F)
  | .const value => pure (.const value)
  | .var id => pure (.var id)
  | .add left right => do
      return Polynomial.simplify (.add (← reduce scope budget left) (← reduce scope budget right))
  | .sub left right => do
      return Polynomial.simplify (.sub (← reduce scope budget left) (← reduce scope budget right))
  | .mul left right => do
      let mut left ← reduce scope budget left
      let mut right ← reduce scope budget right
      let product := Polynomial.simplify (.mul left right)
      if product.degree ≤ budget then return product
      if budget == 1 then return ← materialize scope product
      if left.degree ≥ right.degree then
        left ← materialize scope left
        if left.degree + right.degree > budget then right ← materialize scope right
      else
        right ← materialize scope right
        if left.degree + right.degree > budget then left ← materialize scope left
      return .mul left right

def boundState [Field F] [DecidableEq F] (config : Config) (chip : ScopedChip F) : Except String (State F) := do
  if config.maxDegree < 3 then throw "the optimized compiler requires a degree cap of at least three"
  for scope in chip.scopes do
    if scope.activation.degree > 1 then throw "non-affine activation"
  let build : Build F Unit := do
    for eq in chip.equations do
      let some scope := chip.scopes[eq.scope]? | throw "invalid equation scope"
      let expr ← reduce eq.scope (config.maxDegree - scope.activation.degree) eq.polynomial
      emit eq.scope expr
    let calls ← chip.calls.mapM fun call => do
      let args ← call.args.mapM fun arg => do
        return { arg with words := ← arg.words.mapM (reduce call.scope 1) }
      return { call with args }
    let cells ← chip.cells.mapM fun cell => do
      let address ← reduce cell.scope 1 cell.address
      let words ← cell.value.words.mapM (reduce cell.scope 1)
      return { cell with address, value := { cell.value with words } }
    modify fun state => { state with chip.calls := calls, chip.cells := cells }
  let (_, state) ← build.run {
    chip := { chip with equations := #[] }
    ancestors := computeAncestors chip }
  return state

def bound [Field F] [DecidableEq F] (config : Config) (chip : ScopedChip F) : Except String (ScopedChip F) :=
  (boundState config chip).map (·.chip)

end Degree

def ScopedChip.owns (chip : ScopedChip F) (scope : ScopeId) (expr : Polynomial F) : Bool :=
  expr.vars.all fun id =>
    match chip.roles[id]?, chip.scopes[scope]? with
    | some (.auxiliary owner), some current =>
        match chip.scopes[owner]? with
        | some declared => declared.path.isPrefixOf current.path
        | none => false
    | some _, some _ => true
    | _, _ => false

/-- Catch accidental escapes from branch storage before allocating shared columns. -/
def ScopedChip.wellScoped (chip : ScopedChip F) : Bool :=
  chip.scopes.all (fun scope => scope.activation.vars.all fun id => chip.roles[id]? == some .selector) &&
  chip.equations.all (fun eq => chip.owns eq.scope eq.polynomial) &&
  chip.calls.all (fun call =>
    (call.args.flatMap WireValue.words).all (chip.owns call.scope) &&
    call.result.words.all (fun id => chip.owns call.scope (.var id))) &&
  chip.cells.all (fun cell => chip.owns cell.scope cell.address &&
    cell.value.words.all (chip.owns cell.scope))

def ScopedChip.canShare (chip : ScopedChip F) (left right : Witness) : Bool :=
  match chip.roles[left]?, chip.roles[right]? with
  | some (.auxiliary a), some (.auxiliary b) =>
      match chip.scopes[a]?, chip.scopes[b]? with
      | some a, some b => a.path.exclusive b.path
      | _, _ => false
  | _, _ => false

private def findShareableCol (cols : Array (Nat × List Path)) (ownerPath : Path)
    (idx : Nat) : Option Nat :=
  if h : idx < cols.size then
    if cols[idx].2.all (ownerPath.exclusive ·) then some idx
    else findShareableCol cols ownerPath (idx + 1)
  else none
termination_by cols.size - idx

private def findShareableColAll (cols : Array (Nat × List Path)) (newPaths : List Path)
    (idx : Nat) : Option Nat :=
  if h : idx < cols.size then
    if newPaths.all (fun p => cols[idx].2.all (p.exclusive ·)) then some idx
    else findShareableColAll cols newPaths (idx + 1)
  else none
termination_by cols.size - idx

private structure ChannelSlot where
  channel : String := ""
  resultType : Ty := .field
  argShapes : List (Ty × Nat) := []
  callPaths : List Path := []
  callIndices : List Nat := []
  resultWords : Array (List Witness) := #[]
  count : Nat := 0
  deriving Inhabited

private structure CellSlot where
  valueType : Ty := .field
  width : Nat := 0
  cellPaths : List Path := []
  cellIndices : List Nat := []
  count : Nat := 0
  deriving Inhabited

def allocateColumns (config : Config) (chip : ScopedChip F) : ColumnLayout := Id.run do
  let mut layout : ColumnLayout := ⟨Array.replicate chip.roles.size none, #[]⟩
  -- Removing an equation can leave its private witnesses in the logical ID
  -- space. Do not let those dead witnesses consume or interfere with columns.
  -- The allocation certificate below the search still checks every live use.
  let used := chip.inputs.flatMap WireValue.words ++ chip.output.words ++
    chip.scopes.toList.flatMap (fun scope => scope.activation.vars) ++
    chip.equations.toList.flatMap (fun eq => eq.polynomial.vars) ++
    chip.calls.toList.flatMap (fun call =>
      call.args.flatMap (fun value => value.words.flatMap Polynomial.vars) ++ call.result.words) ++
    chip.cells.toList.flatMap (fun cell => cell.address.vars ++ cell.value.words.flatMap Polynomial.vars)
  let live := used.foldl (fun set id => set.insert id) (∅ : Std.HashSet Witness)
  -- Interfaces and actual selector witnesses never enter the sharing pool.
  for id in List.range chip.roles.size do
    if (chip.aliases[id]?.getD none).isNone then
      match chip.roles[id]? with
      | some (.auxiliary _) => pure ()
      | some _ =>
          layout := {
            columnOf := layout.columnOf.set! id (some layout.occupants.size)
            occupants := layout.occupants.push [id] }
      | none => pure ()
  -- Track only shareable (non-root) auxiliary columns as `(colIdx, paths)` and a
  -- monotone scan cursor per owner scope: columns only grow more restrictive, so
  -- an incompatible column can never become compatible with the same owner later.
  let mut shareableCols : Array (Nat × List Path) := #[]
  let mut colToShareIdx : Std.HashMap Nat Nat := {}
  let auxOwnerPath? (id : Witness) : Option Path :=
    if !live.contains id then none
    else match chip.roles[id]? with
      | some (.auxiliary owner) =>
          match chip.scopes[owner]? with
          | some sc => if sc.path.isEmpty then none else some sc.path
          | none => none
      | _ => none
  -- Helper: opportunistically pack a list of mutually-exclusive shareable auxiliary
  -- witnesses into a single shared physical column without adding W1 bloat when an
  -- already-assigned witness's column can absorb compatible unassigned peers.
  let alignAuxGroup (candIds : List Witness)
      (layout : ColumnLayout) (shareableCols : Array (Nat × List Path))
      (colToShareIdx : Std.HashMap Nat Nat) :
      ColumnLayout × Array (Nat × List Path) × Std.HashMap Nat Nat := Id.run do
    let mut seen : Std.HashSet Witness := {}
    let mut assignedCols : List (Nat × Nat) := []
    let mut unassignedRev : List (Witness × Path) := []
    for id in candIds do
      if seen.contains id then continue
      seen := seen.insert id
      match auxOwnerPath? id with
      | none => continue
      | some p =>
          match layout.columnOf[id]?.getD none with
          | some c =>
              if let some sIdx := colToShareIdx[c]? then
                assignedCols := (c, sIdx) :: assignedCols
          | none =>
              unassignedRev := (id, p) :: unassignedRev
    let unassigned := unassignedRev.reverse
    if unassigned.isEmpty then
      return (layout, shareableCols, colToShareIdx)
    let mut lay := layout
    let mut shCols := shareableCols
    let mut c2s := colToShareIdx
    match assignedCols.reverse with
    | (_, sIdx) :: _ =>
        let (colIdx, existingPaths) := shCols[sIdx]!
        let mut toAdd : List (Witness × Path) := []
        for (id, p) in unassigned do
          if existingPaths.all (p.exclusive ·) && toAdd.all (fun (_, q) => p.exclusive q) then
            toAdd := (id, p) :: toAdd
        if !toAdd.isEmpty then
          let addPaths := toAdd.map Prod.snd
          for (id, _) in toAdd do
            lay := {
              columnOf := lay.columnOf.set! id (some colIdx)
              occupants := lay.occupants.modify colIdx (id :: ·) }
          shCols := shCols.set! sIdx (colIdx, addPaths ++ existingPaths)
    | [] =>
        let mut chosenRev : List (Witness × Path) := []
        for (id, p) in unassigned do
          if chosenRev.all (fun (_, q) => p.exclusive q) then
            chosenRev := (id, p) :: chosenRev
        let chosen := chosenRev.reverse
        if chosen.length ≥ 2 then
          let paths := chosen.map Prod.snd
          match findShareableColAll shCols paths 0 with
          | some sIdx =>
              let (colIdx, existingPaths) := shCols[sIdx]!
              for (id, _) in chosen do
                lay := {
                  columnOf := lay.columnOf.set! id (some colIdx)
                  occupants := lay.occupants.modify colIdx (id :: ·) }
              shCols := shCols.set! sIdx (colIdx, paths ++ existingPaths)
          | none =>
              let colIdx := lay.occupants.size
              let newIdx := shCols.size
              lay := { lay with occupants := lay.occupants.push [] }
              for (id, _) in chosen do
                lay := {
                  columnOf := lay.columnOf.set! id (some colIdx)
                  occupants := lay.occupants.modify colIdx (id :: ·) }
              shCols := shCols.push (colIdx, paths)
              c2s := c2s.insert colIdx newIdx
    return (lay, shCols, c2s)
  -- Channel-aware call-result + call-arg pre-allocation (`U4b`): align mutually-exclusive
  -- calls on the same channel so `LookupMerging.CallSlot.Compatible` (`left.result
  -- = right.result`) fires without column-shift misses, and keep merged `call.args`,
  -- same-width ROM `cell.address`/`cell.value`, and `BranchOutputs` leaf vars at
  -- degree 1 while reusing `shareableCols` with zero W1 bloat.
  if config.shareAuxiliaries && config.mergeLookups && !chip.choices.isEmpty then
    if chip.calls.size ≥ 2 then
      let mut slots : Array ChannelSlot := #[]
      for callIdx in List.range chip.calls.size do
        if let some call := chip.calls[callIdx]? then
          let cPath : Path := ((chip.scopes[call.scope]?).map Scope.path).getD []
          let argShapes := call.args.map fun w => (w.type, w.words.length)
          let resWords := call.result.words.toArray
          let mut joined : Option Nat := none
          if !cPath.isEmpty && resWords.size > 0 then
            for sIdx in List.range slots.size do
              let sl := slots[sIdx]!
              if sl.channel == call.channel && sl.resultType == call.result.type &&
                  sl.argShapes == argShapes && sl.resultWords.size == resWords.size &&
                  sl.callPaths.all (cPath.exclusive ·) then
                -- Check every word position can share a column with all existing witnesses in `sl`.
                let mut wordsOk := true
                for w in List.range resWords.size do
                  let id := resWords[w]!
                  let existing := sl.resultWords[w]!
                  if !existing.contains id then
                    match auxOwnerPath? id with
                    | none =>
                        wordsOk := false
                        break
                    | some pNew =>
                        for prevId in existing do
                          match auxOwnerPath? prevId with
                          | none =>
                              wordsOk := false
                              break
                          | some pPrev =>
                              if !pNew.exclusive pPrev then
                                wordsOk := false
                                break
                        if !wordsOk then break
                if wordsOk then
                  joined := some sIdx
                  break
          match joined with
          | some sIdx =>
              let sl := slots[sIdx]!
              let mut nextRW := sl.resultWords
              for w in List.range resWords.size do
                let id := resWords[w]!
                let existing := nextRW[w]!
                if !existing.contains id then
                  nextRW := nextRW.set! w (id :: existing)
              slots := slots.set! sIdx { sl with
                callPaths := cPath :: sl.callPaths
                callIndices := callIdx :: sl.callIndices
                resultWords := nextRW
                count := sl.count + 1 }
          | none =>
              slots := slots.push {
                channel := call.channel
                resultType := call.result.type
                argShapes
                callPaths := [cPath]
                callIndices := [callIdx]
                resultWords := resWords.map fun id => [id]
                count := 1 }
      -- Prioritize `>= 3`-way merges, then wider call results.
      let multiSlots := (slots.toList.filter fun sl => sl.count ≥ 2 && sl.resultWords.size > 0).mergeSort
        fun a b =>
          if a.count != b.count then a.count > b.count
          else a.resultWords.size ≥ b.resultWords.size
      let mut okSlots : List ChannelSlot := []
      for sl in multiSlots do
        -- Validate atomically across all word positions of this slot before mutating `layout`.
        let mut slotOk := true
        let mut seenIds : Std.HashSet Witness := {}
        let mut wordPlans : Array (Option Nat × List Witness × List Path) :=
          Array.emptyWithCapacity sl.resultWords.size
        for w in List.range sl.resultWords.size do
          let ws := sl.resultWords[w]!
          let mut fixedCol : Option Nat := none
          let mut unassigned : List Witness := []
          let mut unassignedPaths : List Path := []
          for id in ws do
            if seenIds.contains id then
              slotOk := false
              break
            seenIds := seenIds.insert id
            match layout.columnOf[id]?.getD none with
            | some c =>
                match fixedCol with
                | none => fixedCol := some c
                | some c0 =>
                    if c != c0 then
                      slotOk := false
                      break
            | none =>
                match auxOwnerPath? id with
                | some p =>
                    unassigned := id :: unassigned
                    unassignedPaths := p :: unassignedPaths
                | none =>
                    slotOk := false
                    break
          if !slotOk then break
          if !unassigned.isEmpty then
            if let some c := fixedCol then
              match colToShareIdx[c]? with
              | some sIdx =>
                  let existingPaths := shareableCols[sIdx]!.2
                  if !unassignedPaths.all (fun p => existingPaths.all (p.exclusive ·)) then
                    slotOk := false
                    break
              | none =>
                  slotOk := false
                  break
          wordPlans := wordPlans.push (fixedCol, unassigned, unassignedPaths)
        if slotOk then
          okSlots := sl :: okSlots
          for (fixedCol, unassigned, unassignedPaths) in wordPlans do
            if unassigned.isEmpty then continue
            match fixedCol with
            | some c =>
                if let some sIdx := colToShareIdx[c]? then
                  let (colIdx, paths) := shareableCols[sIdx]!
                  for id in unassigned do
                    layout := {
                      columnOf := layout.columnOf.set! id (some colIdx)
                      occupants := layout.occupants.modify colIdx (id :: ·) }
                  shareableCols := shareableCols.set! sIdx (colIdx, unassignedPaths ++ paths)
            | none =>
                match findShareableColAll shareableCols unassignedPaths 0 with
                | some sIdx =>
                    let (colIdx, paths) := shareableCols[sIdx]!
                    for id in unassigned do
                      layout := {
                        columnOf := layout.columnOf.set! id (some colIdx)
                        occupants := layout.occupants.modify colIdx (id :: ·) }
                    shareableCols := shareableCols.set! sIdx (colIdx, unassignedPaths ++ paths)
                | none =>
                    let colIdx := layout.occupants.size
                    let newIdx := shareableCols.size
                    layout := { layout with occupants := layout.occupants.push [] }
                    for id in unassigned do
                      layout := {
                        columnOf := layout.columnOf.set! id (some colIdx)
                        occupants := layout.occupants.modify colIdx (id :: ·) }
                    shareableCols := shareableCols.push (colIdx, unassignedPaths)
                    colToShareIdx := colToShareIdx.insert colIdx newIdx
      -- Align `call.args` variable words across each merged call slot so `LookupPayloads.joinWord`
      -- hits `l.base = r.base` (degree 1 instead of degree 2).
      for sl in okSlots.reverse do
        let flatArgsPerCall : Array (Array (Polynomial F)) :=
          sl.callIndices.reverse.toArray.filterMap fun ci =>
            (chip.calls[ci]?).map fun call => (call.args.flatMap WireValue.words).toArray
        let nArgWords := if flatArgsPerCall.size > 0 then flatArgsPerCall[0]!.size else 0
        for w in List.range nArgWords do
          let mut wIds : List Witness := []
          for fa in flatArgsPerCall do
            if let some (Polynomial.var id) := fa[w]? then
              wIds := id :: wIds
          if wIds.length ≥ 2 then
            (layout, shareableCols, colToShareIdx) :=
              alignAuxGroup wIds.reverse layout shareableCols colToShareIdx
    -- Align mutually-exclusive same-width ROM `cell.address` and `cell.value` variable words.
    if chip.cells.size ≥ 2 then
      let mut cellSlots : Array CellSlot := #[]
      for cellIdx in List.range chip.cells.size do
        if let some cell := chip.cells[cellIdx]? then
          let cPath : Path := ((chip.scopes[cell.scope]?).map Scope.path).getD []
          let w := cell.value.words.length
          let mut joined : Option Nat := none
          if !cPath.isEmpty then
            for sIdx in List.range cellSlots.size do
              let sl := cellSlots[sIdx]!
              if sl.valueType == cell.value.type && sl.width == w &&
                  sl.cellPaths.all (cPath.exclusive ·) then
                joined := some sIdx
                break
          match joined with
          | some sIdx =>
              let sl := cellSlots[sIdx]!
              cellSlots := cellSlots.set! sIdx { sl with
                cellPaths := cPath :: sl.cellPaths
                cellIndices := cellIdx :: sl.cellIndices
                count := sl.count + 1 }
          | none =>
              cellSlots := cellSlots.push {
                valueType := cell.value.type
                width := w
                cellPaths := [cPath]
                cellIndices := [cellIdx]
                count := 1 }
      let multiCells := (cellSlots.toList.filter fun sl => sl.count ≥ 2).mergeSort
        fun a b =>
          if a.count != b.count then a.count > b.count
          else a.width ≥ b.width
      for sl in multiCells do
        let cIdxs := sl.cellIndices.reverse
        let mut addrIds : List Witness := []
        for ci in cIdxs do
          if let some cell := chip.cells[ci]? then
            if let Polynomial.var id := cell.address then
              addrIds := id :: addrIds
        if addrIds.length ≥ 2 then
          (layout, shareableCols, colToShareIdx) :=
            alignAuxGroup addrIds.reverse layout shareableCols colToShareIdx
        for w in List.range sl.width do
          let mut valIds : List Witness := []
          for ci in cIdxs do
            if let some cell := chip.cells[ci]? then
              if let some (Polynomial.var id) := cell.value.words[w]? then
                valIds := id :: valIds
          if valIds.length ≥ 2 then
            (layout, shareableCols, colToShareIdx) :=
              alignAuxGroup valIds.reverse layout shareableCols colToShareIdx
    -- Align `BranchOutputs` leaf-arm variable definitions for each output word so
    -- `sum_i guard_i * col` cancels algebraically to degree-1 `col` in `Polynomial.simplify`.
    if !chip.output.words.isEmpty then
      let outSet : Std.HashSet Witness := Std.HashSet.ofList chip.output.words
      let mut armVars : Std.HashMap Witness (List Witness) := {}
      for eq in chip.equations do
        match eq.polynomial with
        | .sub (.var a) (.var b) =>
            if a != b then
              if outSet.contains a then
                armVars := armVars.insert a (b :: armVars.getD a [])
              if outSet.contains b then
                armVars := armVars.insert b (a :: armVars.getD b [])
        | _ => pure ()
      for outId in chip.output.words do
        let vs := (armVars.getD outId []).reverse
        if vs.length ≥ 2 then
          (layout, shareableCols, colToShareIdx) :=
            alignAuxGroup vs layout shareableCols colToShareIdx
  let mut nextScan : Std.HashMap ScopeId Nat := {}
  for id in List.range chip.roles.size do
    if (layout.columnOf[id]?.getD none).isSome then continue
    if let some (.auxiliary owner) := chip.roles[id]? then
      if !live.contains id then continue
      if !config.shareAuxiliaries then
        layout := {
          columnOf := layout.columnOf.set! id (some layout.occupants.size)
          occupants := layout.occupants.push [id] }
      else
        match chip.scopes[owner]? with
        | some ownerScope =>
            let ownerPath := ownerScope.path
            if ownerPath.isEmpty then
              layout := {
                columnOf := layout.columnOf.set! id (some layout.occupants.size)
                occupants := layout.occupants.push [id] }
            else
              let start := nextScan.getD owner 0
              match findShareableCol shareableCols ownerPath start with
              | some idx =>
                  match shareableCols[idx]? with
                  | some (colIdx, paths) =>
                      layout := {
                        columnOf := layout.columnOf.set! id (some colIdx)
                        occupants := layout.occupants.modify colIdx (id :: ·) }
                      shareableCols := shareableCols.set! idx (colIdx, ownerPath :: paths)
                      nextScan := nextScan.insert owner (idx + 1)
                  | none =>
                      let colIdx := layout.occupants.size
                      layout := {
                        columnOf := layout.columnOf.set! id (some colIdx)
                        occupants := layout.occupants.push [id] }
              | none =>
                  let colIdx := layout.occupants.size
                  let newIdx := shareableCols.size
                  layout := {
                    columnOf := layout.columnOf.set! id (some colIdx)
                    occupants := layout.occupants.push [id] }
                  shareableCols := shareableCols.push (colIdx, [ownerPath])
                  nextScan := nextScan.insert owner (newIdx + 1)
        | none =>
            layout := {
              columnOf := layout.columnOf.set! id (some layout.occupants.size)
              occupants := layout.occupants.push [id] }
  return layout

def ColumnLayout.column (layout : ColumnLayout) (id : Witness) : Circuit.Var :=
  (layout.columnOf[id]?.getD none).getD layout.occupants.size

def ColumnLayout.expression [Field F] [DecidableEq F] (layout : ColumnLayout) (value : Polynomial F) : Polynomial F :=
  (value.subst (Polynomial.var ∘ layout.column)).simplify

def ScopedChip.activation [Zero F] (chip : ScopedChip F) (scope : ScopeId) : Polynomial F :=
  ((chip.scopes[scope]?).map Scope.activation).getD (.const 0)

def emitChip [Field F] [DecidableEq F] (chip : ScopedChip F) (layout : ColumnLayout) : Circuit.Chip F := Id.run do
  let column := layout.column
  let expr := layout.expression
  let enable := fun scope => expr (chip.activation scope)
  let constraints := chip.equations.toList.filterMap fun eq =>
    let polynomial := Polynomial.simplify (.mul (enable eq.scope) (expr eq.polynomial))
    if polynomial == .const 0 then none else some polynomial
  return {
    name := chip.name
    inputs := chip.inputs.map (WireValue.map column)
    output := chip.output.map (Polynomial.var ∘ column)
    numVars := layout.occupants.size
    constraints
    sends := chip.calls.toList.map fun call =>
      ⟨call.channel, call.args.map (WireValue.map expr), call.result.map column, enable call.scope⟩
    memory := chip.cells.toList.map fun cell =>
      ⟨expr cell.address, cell.value.map expr, enable cell.scope⟩
  }

end Aiur.Optimized
