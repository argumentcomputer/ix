import IxCC.Xv.Select.Par

/-!
# The selection driver

`Select.run` maps each Lir function to an Xv function with the same
parameters, labels, block parameters, edges and cold flags, so the two run
in lock-step: they charge the clock at the same calls, tail calls and
edges.

Each block is scanned backwards (after Cranelift's `machinst/lower.rs`):
first the terminator, then the statements from last to first. A rule may
consume an earlier statement of the block whose only use it is (address
arithmetic, or a load with no store or call in between); the scan then
skips it. Scanning backwards means a consumer is always selected before
the statements it could fold. Use counts are over the whole function, so a
consumed register has no other reader.

The driver is in kernel-evaluable style (`Select.Basic`): the analyses are
persistent `Nat`-keyed maps built by folds over lists, and blocks and
statements are visited as lists by structural recursion. -/

namespace IxCC.Xv.Select

open IxCC.Lir (VReg Label FunId)

def countUses (counts : NatMap Nat) (xs : List VReg) : NatMap Nat :=
  xs.foldl (fun m x => m.insert x (m.getD x 0 + 1)) counts

/-- Uses of each register in a function: statements, terminators and edge
arguments. -/
def useCounts (f : Lir.Func) : NatMap Nat :=
  f.blocks.toList.foldl (init := {}) fun m b =>
    countUses m (b.body.toList.flatMap Lir.Stmt.uses ++ b.term.uses ++ b.term.edgeUses)

/-- The statement of a block assigning each register, with its right-hand
side. -/
def defSites (body : List Lir.Stmt) : NatMap (Nat × Lir.Rhs) :=
  body.zipIdx.foldl (init := {}) fun m (s, i) =>
    match s with
    | .assign x r => m.insert x (i, r)
    | _ => m

/-- Positions of a block's stores and calls, ascending. -/
def effectSites (body : List Lir.Stmt) : List Nat :=
  body.zipIdx.filterMap fun (s, i) =>
    match s with
    | .store .. | .call .. => some i
    | _ => none

/-- The largest register a function names. -/
def maxVReg (f : Lir.Func) : VReg :=
  let blockMax (b : Lir.Block) : VReg :=
    (b.params ++ b.body.toList.flatMap (fun s => s.uses ++ s.defs) ++ b.term.uses ++ b.term.defs ++
      b.term.edgeUses).foldl max 0
  f.blocks.toList.foldl (fun m b => max m (blockMax b)) (f.params.foldl max 0)

/-- Select statements from last to first, prepending each one's
instructions to `out` and skipping consumed statements. -/
def selectStmts (ctx : Ctx) : List (Lir.Stmt × Nat) → List (Inst VReg) →
    StateT St (Except Error) (List (Inst VReg))
  | [], out => pure out
  | (s, i) :: rest, out => do
      if (← get).consumed.contains i then selectStmts ctx rest out
      else
        let insts ← (selectStmt i s).run { ctx with site := some i }
        selectStmts ctx rest (insts ++ out)

/-- The registers the consumed statements of a block define. -/
def consumedDefs (body : List Lir.Stmt) (consumed : List Nat) : List VReg :=
  consumed.flatMap fun j => ((body[j]?).map Lir.Stmt.defs).getD []

/-- Select a block: the Xv block, and the registers its folded (consumed)
statements define, which no Xv instruction may read (`Block.avoids`). -/
def selectBlock (fn : FunId) (uses : NatMap Nat) (label : Label) (b : Lir.Block) :
    StateT St (Except Error) (Block VReg × List VReg) := do
  modify fun s => { s with consumed := [] }
  let body := b.body.toList
  let ctx : Ctx := { fn, label, size := body.length, uses, defs := defSites body, effects := effectSites body,
                     body }
  let (pre, term) ← (selectTerm b.term).run ctx
  let out ← selectStmts ctx body.zipIdx.reverse pre
  return ({ params := b.params, body := out.toArray, term, cold := b.cold },
    consumedDefs body (← get).consumed)

def selectBlocks (fn : FunId) (uses : NatMap Nat) : List (Lir.Block × Label) →
    StateT St (Except Error) (List (Block VReg × List VReg))
  | [] => pure []
  | (b, l) :: rest => do
      let b ← selectBlock fn uses l b
      return b :: (← selectBlocks fn uses rest)

/-- Whether a selected block reads none of the registers in `dead`: its
instructions, terminator and edge arguments. -/
def _root_.IxCC.Xv.Block.avoids (dead : List VReg) (b : Block VReg) : Bool :=
  b.body.toList.all (fun i => i.uses.all fun x => !dead.contains x) &&
    (b.term.uses ++ b.term.edgeUses).all fun x => !dead.contains x

/-- Select a function. A folded statement's register has one use, which its
consumer's instruction replaces, so no instruction reads it; the function is
declined (`fold`) if one would (never on SSA input, where the fold's use is
that register's only one). -/
def selectFunc (stats : Bool) (fn : FunId) (f : Lir.Func) :
    StateT (Std.TreeMap String Nat compare) (Except Error) (Func VReg) := do
  let (sel, st) ← (selectBlocks fn (useCounts f) f.blocks.toList.zipIdx).run
    { next := maxVReg f + 1, fired := ← get, stats }
  let dead := sel.flatMap (·.2)
  let blocks := sel.map (·.1)
  if let some (_, l) := blocks.zipIdx.find? (fun (b, _) => !b.avoids dead) then
    throw { fn, block := l, stmt := none, form := "fold", reason := "an instruction reads a folded register" }
  set st.fired
  return { name := f.name, params := f.params, results := f.results, blocks := blocks.toArray, conv := f.conv }

def selectFuncs (stats : Bool) : List (Lir.Func × FunId) →
    StateT (Std.TreeMap String Nat compare) (Except Error) (List (Func VReg))
  | [] => pure []
  | (f, fn) :: rest => do
      let f ← selectFunc stats fn f
      return f :: (← selectFuncs stats rest)

/-- Select a Lir program: the Xv program (with 16-byte SSE2 vectorization) and
how often each rule fired. -/
def run (p : Lir.Program) : Except Error (VProgram × Std.TreeMap String Nat compare) := do
  let (funcs, fired) ← (selectFuncs true p.funcs.toList.zipIdx).run {}
  return (Vec16.optProgram { funcs := funcs.toArray, main := p.main }, fired)

/-- Select a Lir program without the firing statistics: the recheck path's
entry (`Recheck.run`), whose kernel evaluation keeps no
`String`-keyed map. The statistics are write-only, so it selects what
`run` selects (`check-xv-select` and the pipeline suites compare). -/
def select (p : Lir.Program) : Except Error VProgram := do
  let (funcs, _) ← (selectFuncs false p.funcs.toList.zipIdx).run {}
  return Vec16.optProgram { funcs := funcs.toArray, main := p.main }

/-! ## Target ISA

`select` is the selection every certified route replays when no target is
named. It is neither `.base` nor `.modern`: its rules emit BMI2 `mulx` for every
widening multiply and portable rows otherwise. A named target rewrites the
selected program instruction by instruction, so the rewritten program
simulates the selected one with the identity clock
(`Select.Proof.retarget_sim`):

- `.base`: `mulx` becomes `mul r/m64` (`demoteMulxInst`), so every row the
  rules emit is portable `x86_64-base`;
- `.modern` / `.avx512`: variable 32/64-bit shifts and constant rotates become
  BMI2 `shlx`/`shrx`/`sarx`/`rorx` (`upgradeBmi2Inst`), then adjacent
  independent carry chains fuse into ADX `adcx`/`adox` chains
  (`CarryChain.optAdxBody`).

The rewrites map over lists, not `Array.map`, so the recheck path stays
kernel-evaluable. -/

/-- The instruction rewrite of a target. -/
def retargetInst : IsaTarget → Inst VReg → Inst VReg
  | .base => demoteMulxInst
  | .modern | .avx512 => upgradeBmi2Inst

def retargetBlock (t : IsaTarget) (b : Block VReg) : Block VReg :=
  { b with body := (b.body.toList.map (retargetInst t)).toArray }

/-- ADX dual-carry fusion of every block of a function (`CarryChain.optAdxFunc`). -/
def adxFunc (f : Func VReg) : Func VReg :=
  if !CarryChain.hasChainCandidate f then f
  else { f with blocks := (f.blocks.toList.map fun b =>
    { b with body := (CarryChain.optAdxBody b.body.toList).toArray }).toArray }

def retargetFunc : IsaTarget → Func VReg → Func VReg
  | .base, f =>
      Schedule.optFunc { f with blocks := (f.blocks.toList.map (retargetBlock .base)).toArray }
  | .modern, f =>
      Schedule.optFunc (adxFunc { f with blocks := (f.blocks.toList.map (retargetBlock .modern)).toArray })
  | .avx512, f =>
      Schedule.optFunc (adxFunc { f with blocks := (f.blocks.toList.map (retargetBlock .avx512)).toArray })

/-- Rewrite a selected program for target `t`. -/
def retarget (t : IsaTarget) (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map (retargetFunc t)).toArray }

/-- Selection for an optional target: `select` itself when none is named.
For a named target `t`, threads `t` into `Vec16.optProgramPreSchedWith` (enabling SSSE3
`pshufb` byte-aligned 4×32-bit lane rotates on `.modern`/`.avx512`), applies `retarget t`
(`mul` demotion on `.base`, BMI2/ADX upgrades on `.modern`/`.avx512`), and runs
`Schedule.optProgram` last so DAG scheduling sees the final BMI2/ADX instructions and chains. -/
def selectFor : Option IsaTarget → Lir.Program → Except Error VProgram
  | none, p => select p
  | some t, p => do
      let (funcs, _) ← (selectFuncs false p.funcs.toList.zipIdx).run {}
      return Schedule.optProgram
        (retarget t (Vec16.optProgramPreSchedWith t { funcs := funcs.toArray, main := p.main }))

/-- `run` for an optional target, with `run`'s firing statistics. -/
def runFor : Option IsaTarget → Lir.Program → Except Error (VProgram × Std.TreeMap String Nat compare)
  | none, p => run p
  | some t, p => do
      let (funcs, fired) ← (selectFuncs true p.funcs.toList.zipIdx).run {}
      return (Schedule.optProgram
        (retarget t (Vec16.optProgramPreSchedWith t { funcs := funcs.toArray, main := p.main })), fired)

/-! ## Deterministic LPT-Weighted Parallel Selection (`selectForPar`, `runForPar`) -/

/-- Per-function post-selection pipeline matching `selectFor` / `runFor`:
`Vec16.optFunc` when `isa = none`, or `Schedule.optFunc ∘ retargetFunc t ∘ Vec16.optFuncPreSchedWith t`
when `isa = some t`. -/
def postSelectFunc : Option IsaTarget → Func VReg → Func VReg
  | none, f => Vec16.optFunc f
  | some t, f => Schedule.optFunc (retargetFunc t (Vec16.optFuncPreSchedWith t f))

private def selectOneNoStats (isa : Option IsaTarget) (p : Lir.Program) (fi : Nat) :
    Except Error (Func VReg) :=
  match p.funcs[fi]? with
  | none => .ok default
  | some f =>
      match (selectFunc false fi f).run {} with
      | .error e => .error e
      | .ok (xf, _) => .ok (postSelectFunc isa xf)

private def selectOneStats (isa : Option IsaTarget) (p : Lir.Program) (fi : Nat) :
    Except Error (Func VReg × Std.TreeMap String Nat compare) :=
  match p.funcs[fi]? with
  | none => .ok (default, {})
  | some f =>
      match (selectFunc true fi f).run {} with
      | .error e => .error e
      | .ok (xf, fired) => .ok (postSelectFunc isa xf, fired)

private def collectFuncsAux : List (Except Error (Func VReg)) → List (Func VReg) →
    Except Error (List (Func VReg))
  | [], acc => .ok acc.reverse
  | .error e :: _, _ => .error e
  | .ok f :: rest, acc => collectFuncsAux rest (f :: acc)

private def collectFuncsWithStatsAux :
    List (Except Error (Func VReg × Std.TreeMap String Nat compare)) →
    List (Func VReg) → Std.TreeMap String Nat compare →
    Except Error (List (Func VReg) × Std.TreeMap String Nat compare)
  | [], acc, fired => .ok (acc.reverse, fired)
  | .error e :: _, _, _ => .error e
  | .ok (f, df) :: rest, acc, fired =>
      collectFuncsWithStatsAux rest (f :: acc) (mergeFired fired df)

/-- Deterministic `workers`-way LPT-weighted parallel instruction selection
(without firing statistics, matching `selectFor`). Runs selection, `Vec16`,
ISA retargeting, and DAG scheduling fused per function across `workers` tasks,
prioritizing the largest functions first. -/
def selectForPar (workers : Nat) (isa : Option IsaTarget) (p : Lir.Program) :
    Except Error VProgram :=
  let results := parMapRangeWeighted workers (lirFuncWeight p) p.funcs.size (selectOneNoStats isa p)
  match collectFuncsAux results.toList [] with
  | .error e => .error e
  | .ok funcs => .ok { funcs := funcs.toArray, main := p.main }

/-- Deterministic `workers`-way LPT-weighted parallel `select`. -/
def selectPar (workers : Nat) (p : Lir.Program) : Except Error VProgram :=
  selectForPar workers none p

/-- Deterministic `workers`-way LPT-weighted parallel instruction selection with
rule-firing statistics (matching `runFor`). Runs selection, `Vec16`, ISA
retargeting, and DAG scheduling fused per function across `workers` tasks and
aggregates firing counts deterministically in function index order. -/
def runForPar (workers : Nat) (isa : Option IsaTarget) (p : Lir.Program) :
    Except Error (VProgram × Std.TreeMap String Nat compare) :=
  let results := parMapRangeWeighted workers (lirFuncWeight p) p.funcs.size (selectOneStats isa p)
  match collectFuncsWithStatsAux results.toList [] {} with
  | .error e => .error e
  | .ok (funcs, fired) => .ok ({ funcs := funcs.toArray, main := p.main }, fired)

/-- Deterministic `workers`-way LPT-weighted parallel `run`. -/
def runPar (workers : Nat) (p : Lir.Program) :
    Except Error (VProgram × Std.TreeMap String Nat compare) :=
  runForPar workers none p

/-! ### Kernel-Proved Deterministic Equivalence (`selectForPar_eq_selectFor`, `runForPar_eq_runFor`) -/

private theorem selectStmts_step_eq (c : Ctx) (s : Lir.Stmt) (i : Nat)
    (rest : List (Lir.Stmt × Nat)) (out : List (Inst VReg)) (st : St) :
    selectStmts c ((s, i) :: rest) out st =
      if st.consumed.contains i then selectStmts c rest out st
      else match selectStmt i s { c with site := some i } st with
        | .error e => .error e
        | .ok (insts, st1) => selectStmts c rest (insts ++ out) st1 := by
  conv => lhs; unfold selectStmts
  dsimp only [get, MonadState.get, MonadStateOf.get, StateT.get, getThe,
    bind, StateT.bind, Except.bind, pure, Except.pure, ReaderT.run]
  by_cases h : st.consumed.contains i
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    cases hs : selectStmt i s { c with site := some i } st with
    | error e => simp only [StateT.bind, hs, bind, Except.bind]
    | ok p => simp only [StateT.bind, hs, bind, Except.bind]

private theorem selectStmts_statsOk (c : Ctx) :
    ∀ (ss : List (Lir.Stmt × Nat)) (out : List (Inst VReg)) (st₁ st₂ : St),
      st₁.next = st₂.next → st₁.consumed = st₂.consumed →
      match selectStmts c ss out st₁, selectStmts c ss out st₂ with
      | .error e₁, .error e₂ => e₁ = e₂
      | .ok (a₁, s₁), .ok (a₂, s₂) =>
          a₁ = a₂ ∧ s₁.next = s₂.next ∧ s₁.consumed = s₂.consumed ∧
          s₁.stats = st₁.stats ∧ s₂.stats = st₂.stats ∧
          (st₁.stats = false → s₁.fired = st₁.fired) ∧
          (st₂.stats = false → s₂.fired = st₂.fired) ∧
          (∀ init, st₁.stats = true → st₂.stats = true →
            FiredAdd init st₂.fired st₁.fired → FiredAdd init s₂.fired s₁.fired)
      | _, _ => False
  | [], out, st₁, st₂, hn, hcon =>
      ⟨rfl, hn, hcon, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ h => h⟩
  | (s, i) :: rest, out, st₁, st₂, hn, hcon => by
      rw [selectStmts_step_eq, selectStmts_step_eq, hcon]
      by_cases hci : st₂.consumed.contains i
      · simp only [hci, ↓reduceIte]
        exact selectStmts_statsOk c rest out st₁ st₂ hn hcon
      · simp only [hci, Bool.false_eq_true, ↓reduceIte]
        have hst := selStatsOk_selectStmt i s { c with site := some i } st₁ st₂ hn hcon
        cases h1 : selectStmt i s { c with site := some i } st₁ <;>
          cases h2 : selectStmt i s { c with site := some i } st₂ <;>
          rw [h1, h2] at hst
        · exact hst
        · exact False.elim hst
        · exact False.elim hst
        · rename_i p₁ p₂
          obtain ⟨is₁, s₁⟩ := p₁
          obtain ⟨is₂, s₂⟩ := p₂
          obtain ⟨his, hn1, hc1, hs1, hs2, hf1, hf2, hadd1⟩ := hst
          subst his
          dsimp only
          have ih := selectStmts_statsOk c rest (is₁ ++ out) s₁ s₂ hn1 hc1
          cases hr1 : selectStmts c rest (is₁ ++ out) s₁ <;>
            cases hr2 : selectStmts c rest (is₁ ++ out) s₂ <;>
            rw [hr1, hr2] at ih
          · exact ih
          · exact False.elim ih
          · exact False.elim ih
          · rename_i q₁ q₂
            obtain ⟨b₁, t₁⟩ := q₁
            obtain ⟨b₂, t₂⟩ := q₂
            obtain ⟨hb, hnt, hct, hst1, hst2, hrf1, hrf2, hadd2⟩ := ih
            exact ⟨hb, hnt, hct, hst1.trans hs1, hst2.trans hs2,
              fun h => (hrf1 (hs1.trans h)).trans (hf1 h),
              fun h => (hrf2 (hs2.trans h)).trans (hf2 h),
              fun init h1t h2t hfa => hadd2 init (hs1.trans h1t) (hs2.trans h2t) (hadd1 init h1t h2t hfa)⟩

private theorem selectBlock_eval (fn : FunId) (uses : NatMap Nat) (label : Label) (b : Lir.Block)
    (st : St) :
    selectBlock fn uses label b st =
      let st0 := { st with consumed := [] }
      let body := b.body.toList
      let ctx : Ctx := { fn, label, size := body.length, uses, defs := defSites body,
                         effects := effectSites body, body }
      match selectTerm b.term ctx st0 with
      | .error e => .error e
      | .ok ((pre, term), st1) =>
          match selectStmts ctx body.zipIdx.reverse pre st1 with
          | .error e => .error e
          | .ok (out, st2) =>
              .ok (({ params := b.params, body := out.toArray, term, cold := b.cold },
                    consumedDefs body st2.consumed), st2) := by
  unfold selectBlock
  dsimp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind, StateT.bind,
    Except.bind, pure, StateT.pure, Except.pure, ReaderT.run, get, MonadState.get,
    MonadStateOf.get, StateT.get, getThe]
  cases h1 : selectTerm b.term
      { fn, label, size := b.body.toList.length, uses, defs := defSites b.body.toList,
        effects := effectSites b.body.toList, body := b.body.toList }
      { st with consumed := [] } with
  | error e => rfl
  | ok p =>
      obtain ⟨⟨pre, term⟩, st1⟩ := p
      dsimp only
      cases h2 : selectStmts
          { fn, label, size := b.body.toList.length, uses, defs := defSites b.body.toList,
            effects := effectSites b.body.toList, body := b.body.toList }
          b.body.toList.zipIdx.reverse pre st1 with
      | error e => rfl
      | ok q =>
          obtain ⟨out, st2⟩ := q
          rfl

private theorem selectBlock_statsOk (fn : FunId) (uses : NatMap Nat) (label : Label) (b : Lir.Block)
    (st₁ st₂ : St) (hn : st₁.next = st₂.next) :
    match selectBlock fn uses label b st₁, selectBlock fn uses label b st₂ with
    | .error e₁, .error e₂ => e₁ = e₂
    | .ok (a₁, s₁), .ok (a₂, s₂) =>
        a₁ = a₂ ∧ s₁.next = s₂.next ∧ s₁.consumed = s₂.consumed ∧
        s₁.stats = st₁.stats ∧ s₂.stats = st₂.stats ∧
        (st₁.stats = false → s₁.fired = st₁.fired) ∧
        (st₂.stats = false → s₂.fired = st₂.fired) ∧
        (∀ init, st₁.stats = true → st₂.stats = true →
          FiredAdd init st₂.fired st₁.fired → FiredAdd init s₂.fired s₁.fired)
    | _, _ => False := by
  rw [selectBlock_eval, selectBlock_eval]
  dsimp only
  let body := b.body.toList
  let ctx : Ctx := { fn, label, size := body.length, uses, defs := defSites body,
                     effects := effectSites body, body }
  have ht := selStatsOk_selectTerm b.term ctx { st₁ with consumed := [] } { st₂ with consumed := [] } hn rfl
  cases h1 : selectTerm b.term ctx { st₁ with consumed := [] } <;>
    cases h2 : selectTerm b.term ctx { st₂ with consumed := [] } <;>
    rw [h1, h2] at ht
  · exact ht
  · exact False.elim ht
  · exact False.elim ht
  · rename_i p₁ p₂
    obtain ⟨⟨pre₁, term₁⟩, s₁⟩ := p₁
    obtain ⟨⟨pre₂, term₂⟩, s₂⟩ := p₂
    obtain ⟨hpt, hn1, hc1, hs1, hs2, hf1, hf2, hadd1⟩ := ht
    cases hpt
    dsimp only
    have hss := selectStmts_statsOk ctx body.zipIdx.reverse pre₁ s₁ s₂ hn1 hc1
    cases h3 : selectStmts ctx body.zipIdx.reverse pre₁ s₁ <;>
      cases h4 : selectStmts ctx body.zipIdx.reverse pre₁ s₂ <;>
      rw [h3, h4] at hss
    · exact hss
    · exact False.elim hss
    · exact False.elim hss
    · rename_i q₁ q₂
      obtain ⟨out₁, t₁⟩ := q₁
      obtain ⟨out₂, t₂⟩ := q₂
      obtain ⟨hout, hnt, hct, hst1, hst2, hsf1, hsf2, hadd2⟩ := hss
      subst hout
      refine ⟨by simp [hct], hnt, hct, hst1.trans hs1, hst2.trans hs2,
        fun h => (hsf1 (hs1.trans h)).trans (hf1 h),
        fun h => (hsf2 (hs2.trans h)).trans (hf2 h),
        fun init h1t h2t hfa => hadd2 init (hs1.trans h1t) (hs2.trans h2t) (hadd1 init h1t h2t hfa)⟩

private theorem selectBlocks_step_eq (fn : FunId) (uses : NatMap Nat) (b : Lir.Block) (l : Label)
    (rest : List (Lir.Block × Label)) (st : St) :
    selectBlocks fn uses ((b, l) :: rest) st =
      match selectBlock fn uses l b st with
      | .error e => .error e
      | .ok (xb, st1) =>
          match selectBlocks fn uses rest st1 with
          | .error e => .error e
          | .ok (xbs, st2) => .ok (xb :: xbs, st2) := by
  conv => lhs; unfold selectBlocks
  dsimp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  cases h1 : selectBlock fn uses l b st with
  | error e => rfl
  | ok p =>
      obtain ⟨xb, st1⟩ := p
      dsimp only
      cases h2 : selectBlocks fn uses rest st1 with
      | error e => rfl
      | ok q =>
          obtain ⟨xbs, st2⟩ := q
          rfl

private theorem selectBlocks_statsOk (fn : FunId) (uses : NatMap Nat) :
    ∀ (bs : List (Lir.Block × Label)) (st₁ st₂ : St),
      st₁.next = st₂.next →
      match selectBlocks fn uses bs st₁, selectBlocks fn uses bs st₂ with
      | .error e₁, .error e₂ => e₁ = e₂
      | .ok (a₁, s₁), .ok (a₂, s₂) =>
          a₁ = a₂ ∧ s₁.next = s₂.next ∧
          s₁.stats = st₁.stats ∧ s₂.stats = st₂.stats ∧
          (st₁.stats = false → s₁.fired = st₁.fired) ∧
          (st₂.stats = false → s₂.fired = st₂.fired) ∧
          (∀ init, st₁.stats = true → st₂.stats = true →
            FiredAdd init st₂.fired st₁.fired → FiredAdd init s₂.fired s₁.fired)
      | _, _ => False
  | [], st₁, st₂, hn =>
      ⟨rfl, hn, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ h => h⟩
  | (b, l) :: rest, st₁, st₂, hn => by
      rw [selectBlocks_step_eq, selectBlocks_step_eq]
      have hb := selectBlock_statsOk fn uses l b st₁ st₂ hn
      cases h1 : selectBlock fn uses l b st₁ <;>
        cases h2 : selectBlock fn uses l b st₂ <;>
        rw [h1, h2] at hb
      · exact hb
      · exact False.elim hb
      · exact False.elim hb
      · rename_i p₁ p₂
        obtain ⟨xb₁, s₁⟩ := p₁
        obtain ⟨xb₂, s₂⟩ := p₂
        obtain ⟨hxb, hn1, _, hs1, hs2, hf1, hf2, hadd1⟩ := hb
        subst hxb
        dsimp only
        have ih := selectBlocks_statsOk fn uses rest s₁ s₂ hn1
        cases h3 : selectBlocks fn uses rest s₁ <;>
          cases h4 : selectBlocks fn uses rest s₂ <;>
          rw [h3, h4] at ih
        · exact ih
        · exact False.elim ih
        · exact False.elim ih
        · rename_i q₁ q₂
          obtain ⟨xbs₁, t₁⟩ := q₁
          obtain ⟨xbs₂, t₂⟩ := q₂
          obtain ⟨hxbs, hnt, hst1, hst2, hrf1, hrf2, hadd2⟩ := ih
          subst hxbs
          exact ⟨rfl, hnt, hst1.trans hs1, hst2.trans hs2,
            fun h => (hrf1 (hs1.trans h)).trans (hf1 h),
            fun h => (hrf2 (hs2.trans h)).trans (hf2 h),
            fun init h1t h2t hfa => hadd2 init (hs1.trans h1t) (hs2.trans h2t) (hadd1 init h1t h2t hfa)⟩

private theorem selectFunc_eval (stats : Bool) (fn : FunId) (f : Lir.Func)
    (fired : Std.TreeMap String Nat compare) :
    (selectFunc stats fn f).run fired =
      match selectBlocks fn (useCounts f) f.blocks.toList.zipIdx
          { next := maxVReg f + 1, fired, stats } with
      | .error e => .error e
      | .ok (sel, st) =>
          let dead := sel.flatMap (·.2)
          let blocks := sel.map (·.1)
          match blocks.zipIdx.find? (fun (b, _) => !b.avoids dead) with
          | some (_, l) =>
              .error { fn, block := l, stmt := none, form := "fold",
                       reason := "an instruction reads a folded register" }
          | none =>
              .ok ({ name := f.name, params := f.params, results := f.results,
                     blocks := blocks.toArray, conv := f.conv }, st.fired) := by
  unfold selectFunc
  dsimp only [StateT.run, get, MonadState.get, MonadStateOf.get, StateT.get, getThe,
    set, MonadStateOf.set, StateT.set, liftM, monadLift, MonadLift.monadLift, StateT.lift,
    bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, throw, MonadExceptOf.throw,
    throwThe, Function.comp]
  cases h : selectBlocks fn (useCounts f) f.blocks.toList.zipIdx
      { next := maxVReg f + 1, fired, stats } with
  | error e => rfl
  | ok p =>
      dsimp only
      cases (p.1.map (·.1)).zipIdx.find? (fun (b, _) => !b.avoids (p.1.flatMap (·.2))) <;> rfl

private theorem selectFunc_statsOk (stats₁ stats₂ : Bool) (fn : FunId) (f : Lir.Func)
    (fired₁ fired₂ : Std.TreeMap String Nat compare) :
    match (selectFunc stats₁ fn f).run fired₁, (selectFunc stats₂ fn f).run fired₂ with
    | .error e₁, .error e₂ => e₁ = e₂
    | .ok (xf₁, f₁), .ok (xf₂, f₂) =>
        xf₁ = xf₂ ∧
        (stats₁ = false → f₁ = fired₁) ∧
        (stats₂ = false → f₂ = fired₂) ∧
        (∀ init, stats₁ = true → stats₂ = true →
          FiredAdd init fired₂ fired₁ → FiredAdd init f₂ f₁)
    | _, _ => False := by
  rw [selectFunc_eval, selectFunc_eval]
  have hb := selectBlocks_statsOk fn (useCounts f) f.blocks.toList.zipIdx
    { next := maxVReg f + 1, fired := fired₁, stats := stats₁ }
    { next := maxVReg f + 1, fired := fired₂, stats := stats₂ } rfl
  cases h1 : selectBlocks fn (useCounts f) f.blocks.toList.zipIdx
      { next := maxVReg f + 1, fired := fired₁, stats := stats₁ } <;>
    cases h2 : selectBlocks fn (useCounts f) f.blocks.toList.zipIdx
      { next := maxVReg f + 1, fired := fired₂, stats := stats₂ } <;>
    rw [h1, h2] at hb
  · exact hb
  · exact False.elim hb
  · exact False.elim hb
  · rename_i p₁ p₂
    obtain ⟨sel₁, s₁⟩ := p₁
    obtain ⟨sel₂, s₂⟩ := p₂
    obtain ⟨hsel, _, _, _, hf1, hf2, hadd⟩ := hb
    subst hsel
    dsimp only
    cases (sel₁.map (·.1)).zipIdx.find? (fun (b, _) => !b.avoids (sel₁.flatMap (·.2))) with
    | some q => rfl
    | none => exact ⟨rfl, hf1, hf2, hadd⟩

private theorem selectFuncs_step_eq (stats : Bool) (f : Lir.Func) (fn : FunId)
    (rest : List (Lir.Func × FunId)) (fired : Std.TreeMap String Nat compare) :
    (selectFuncs stats ((f, fn) :: rest)).run fired =
      match (selectFunc stats fn f).run fired with
      | .error e => .error e
      | .ok (xf, fired1) =>
          match (selectFuncs stats rest).run fired1 with
          | .error e => .error e
          | .ok (xfs, fired2) => .ok (xf :: xfs, fired2) := by
  conv => lhs; unfold selectFuncs
  dsimp only [StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  cases hf : selectFunc stats fn f fired with
  | error e => rfl
  | ok p =>
      obtain ⟨xf, fired1⟩ := p
      dsimp only
      cases hr : selectFuncs stats rest fired1 with
      | error e => rfl
      | ok q =>
          obtain ⟨xfs, fired2⟩ := q
          rfl

private theorem selectFuncs_stats_fst_eq :
    ∀ (L : List (Lir.Func × FunId)) (fired₁ fired₂ : Std.TreeMap String Nat compare),
      ((selectFuncs true L).run fired₁).map Prod.fst =
        ((selectFuncs false L).run fired₂).map Prod.fst
  | [], _, _ => rfl
  | (f, fn) :: rest, fired₁, fired₂ => by
      rw [selectFuncs_step_eq, selectFuncs_step_eq]
      have hf := selectFunc_statsOk true false fn f fired₁ fired₂
      cases h1 : (selectFunc true fn f).run fired₁ <;>
        cases h2 : (selectFunc false fn f).run fired₂ <;>
        rw [h1, h2] at hf
      · simp [hf]
      · exact False.elim hf
      · exact False.elim hf
      · rename_i p₁ p₂
        obtain ⟨xf₁, f₁⟩ := p₁
        obtain ⟨xf₂, f₂⟩ := p₂
        obtain ⟨hxf, _, _, _⟩ := hf
        subst hxf
        dsimp only
        have ih := selectFuncs_stats_fst_eq rest f₁ f₂
        cases hr1 : (selectFuncs true rest).run f₁ <;>
          cases hr2 : (selectFuncs false rest).run f₂ <;>
          rw [hr1, hr2] at ih <;> simp [Except.map] at ih ⊢
        · exact ih
        · exact ih

private theorem postSelect_list_eq (isa : Option IsaTarget) (fs : List (Func VReg)) (main : FunId) :
    { funcs := (fs.map (postSelectFunc isa)).toArray, main := main } =
      match isa with
      | none => Vec16.optProgram { funcs := fs.toArray, main }
      | some t => Schedule.optProgram (retarget t (Vec16.optProgramPreSchedWith t { funcs := fs.toArray, main })) := by
  cases isa with
  | none =>
      simp [Vec16.optProgram, postSelectFunc]
  | some t =>
      simp [Schedule.optProgram, retarget, Vec16.optProgramPreSchedWith, postSelectFunc, List.map_map,
        Function.comp_def]

/-- `runFor` computes the exact same `VProgram` (or error) as `selectFor`. -/
theorem runFor_fst_eq_selectFor (isa : Option IsaTarget) (p : Lir.Program) :
    (runFor isa p).map Prod.fst = selectFor isa p := by
  have hsf := selectFuncs_stats_fst_eq p.funcs.toList.zipIdx {} {}
  cases isa with
  | none =>
      unfold runFor run selectFor select
      dsimp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      cases h1 : (selectFuncs true p.funcs.toList.zipIdx).run {} <;>
        cases h2 : (selectFuncs false p.funcs.toList.zipIdx).run {} <;>
        rw [h1, h2] at hsf <;> simp [Except.map] at hsf ⊢
      · exact hsf
      · rw [hsf]
  | some t =>
      unfold runFor selectFor
      dsimp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      cases h1 : (selectFuncs true p.funcs.toList.zipIdx).run {} <;>
        cases h2 : (selectFuncs false p.funcs.toList.zipIdx).run {} <;>
        rw [h1, h2] at hsf <;> simp [Except.map] at hsf ⊢
      · exact hsf
      · rw [hsf]

private theorem collectFuncsAux_eq (isa : Option IsaTarget) (p : Lir.Program) :
    ∀ (k : Nat) (_hk : k ≤ p.funcs.size) (acc : List (Func VReg)),
      collectFuncsAux ((List.range' k (p.funcs.size - k)).map (selectOneNoStats isa p)) acc =
        match (selectFuncs false (p.funcs.toList.zipIdx.drop k)).run {} with
        | .error e => .error e
        | .ok (xfs, _) => .ok (acc.reverse ++ xfs.map (postSelectFunc isa)) := by
  intro k hk
  induction hrem : p.funcs.size - k generalizing k with
  | zero =>
      intro acc
      have heq : k = p.funcs.size := by omega
      subst heq
      rw [List.drop_eq_nil_of_le (by simp)]
      simp [collectFuncsAux, selectFuncs, StateT.run, pure, StateT.pure, Except.pure]
  | succ rem ih =>
      intro acc
      have hlt : k < p.funcs.size := by omega
      have hdrop : p.funcs.toList.zipIdx.drop k =
          (p.funcs[k], k) :: p.funcs.toList.zipIdx.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp [List.getElem_zipIdx]
      rw [List.range'_succ, List.map_cons, hdrop, selectFuncs_step_eq]
      have hone : selectOneNoStats isa p k =
          match (selectFunc false k p.funcs[k]).run {} with
          | .error e => .error e
          | .ok (xf, _) => .ok (postSelectFunc isa xf) := by
        unfold selectOneNoStats
        rw [Array.getElem?_eq_getElem hlt]
      rw [hone]
      have hok := selectFunc_statsOk false false k p.funcs[k] {} {}
      cases h1 : (selectFunc false k p.funcs[k]).run {} with
      | error e =>
          simp [collectFuncsAux]
      | ok res =>
          obtain ⟨xf, f1⟩ := res
          rw [h1] at hok
          obtain ⟨_, hf1, _, _⟩ := hok
          have hf1' : f1 = {} := hf1 rfl
          subst hf1'
          simp only [collectFuncsAux]
          rw [ih (k + 1) (by omega) (by omega) (postSelectFunc isa xf :: acc)]
          cases h2 : (selectFuncs false (p.funcs.toList.zipIdx.drop (k + 1))).run {} with
          | error e => rfl
          | ok res2 =>
              obtain ⟨xfs, _⟩ := res2
              simp [List.reverse_cons, List.append_assoc]

/-- **Kernel-proved propositional equality (`selectForPar_eq_selectFor`)**: for every
worker count `workers`, target ISA `isa`, and LIR program `p`, LPT-weighted parallel
`selectForPar` produces the exact same `Except Error VProgram` as sequential `selectFor`. -/
theorem selectForPar_eq_selectFor (workers : Nat) (isa : Option IsaTarget) (p : Lir.Program) :
    selectForPar workers isa p = selectFor isa p := by
  unfold selectForPar
  rw [parMapRangeWeighted_eq]
  dsimp only
  rw [Array.toList_map, List.toList_toArray, List.range_eq_range']
  have hc := collectFuncsAux_eq isa p 0 (Nat.zero_le _) []
  simp only [Nat.sub_zero, List.drop_zero, List.reverse_nil, List.nil_append] at hc
  rw [hc]
  cases isa with
  | none =>
      unfold selectFor select
      dsimp only [bind, Except.bind, pure, Except.pure]
      cases h : (selectFuncs false p.funcs.toList.zipIdx).run {} with
      | error e => rfl
      | ok r =>
          obtain ⟨xfs, _⟩ := r
          exact congrArg Except.ok (postSelect_list_eq none xfs p.main)
  | some t =>
      unfold selectFor
      dsimp only [bind, Except.bind, pure, Except.pure]
      cases h : (selectFuncs false p.funcs.toList.zipIdx).run {} with
      | error e => rfl
      | ok r =>
          obtain ⟨xfs, _⟩ := r
          exact congrArg Except.ok (postSelect_list_eq (some t) xfs p.main)

/-- Worker-count independence of `runForPar`: `runForPar w₁ isa p = runForPar w₂ isa p`
literally for every `w₁ w₂ : Nat`. -/
theorem runForPar_workers_indep (w₁ w₂ : Nat) (isa : Option IsaTarget) (p : Lir.Program) :
    runForPar w₁ isa p = runForPar w₂ isa p := by
  unfold runForPar
  rw [parMapRangeWeighted_eq, parMapRangeWeighted_eq]

private theorem collectFuncsWithStatsAux_eq (isa : Option IsaTarget) (p : Lir.Program) :
    ∀ (k : Nat) (_hk : k ≤ p.funcs.size) (acc : List (Func VReg))
      (firedPar firedSeq : Std.TreeMap String Nat compare),
      (∀ s : String, firedPar[s]? = firedSeq[s]?) →
      match collectFuncsWithStatsAux
              ((List.range' k (p.funcs.size - k)).map (selectOneStats isa p)) acc firedPar,
            (selectFuncs true (p.funcs.toList.zipIdx.drop k)).run firedSeq with
      | .error e₁, .error e₂ => e₁ = e₂
      | .ok (fs₁, m₁), .ok (fs₂, m₂) =>
          fs₁ = acc.reverse ++ fs₂.map (postSelectFunc isa) ∧ ∀ s : String, m₁[s]? = m₂[s]?
      | _, _ => False := by
  intro k hk
  induction hrem : p.funcs.size - k generalizing k with
  | zero =>
      intro acc firedPar firedSeq hEq
      have heq : k = p.funcs.size := by omega
      subst heq
      rw [List.drop_eq_nil_of_le (by simp)]
      exact ⟨by simp, hEq⟩
  | succ rem ih =>
      intro acc firedPar firedSeq hEq
      have hlt : k < p.funcs.size := by omega
      have hdrop : p.funcs.toList.zipIdx.drop k =
          (p.funcs[k], k) :: p.funcs.toList.zipIdx.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp [List.getElem_zipIdx]
      rw [List.range'_succ, List.map_cons, hdrop, selectFuncs_step_eq]
      have hone : selectOneStats isa p k =
          match (selectFunc true k p.funcs[k]).run {} with
          | .error e => .error e
          | .ok (xf, df) => .ok (postSelectFunc isa xf, df) := by
        unfold selectOneStats
        rw [Array.getElem?_eq_getElem hlt]
      rw [hone]
      have hok := selectFunc_statsOk true true k p.funcs[k] firedSeq {}
      cases hseq : (selectFunc true k p.funcs[k]).run firedSeq <;>
        cases hpar : (selectFunc true k p.funcs[k]).run {} <;>
        rw [hseq, hpar] at hok
      · exact hok.symm
      · exact False.elim hok
      · exact False.elim hok
      · rename_i rseq rpar
        obtain ⟨xfSeq, fSeq1⟩ := rseq
        obtain ⟨xfPar, df⟩ := rpar
        obtain ⟨hxf, _, _, hadd⟩ := hok
        subst hxf
        have hfaSeq : FiredAdd firedSeq df fSeq1 :=
          hadd firedSeq rfl rfl (firedAdd_empty_right firedSeq)
        have hfaPar : FiredAdd firedSeq df (mergeFired firedPar df) :=
          firedAdd_congr_init hEq (firedAdd_mergeFired firedPar df)
        have hEq1 : ∀ s, (mergeFired firedPar df)[s]? = fSeq1[s]? :=
          firedAdd_ext hfaPar hfaSeq
        simp only [collectFuncsWithStatsAux]
        have hrec := ih (k + 1) (by omega) (by omega)
          (postSelectFunc isa xfSeq :: acc) (mergeFired firedPar df) fSeq1 hEq1
        cases hc1 : collectFuncsWithStatsAux
            ((List.range' (k + 1) rem).map (selectOneStats isa p))
            (postSelectFunc isa xfSeq :: acc) (mergeFired firedPar df) <;>
          cases hc2 : (selectFuncs true (p.funcs.toList.zipIdx.drop (k + 1))).run fSeq1 <;>
          rw [hc1, hc2] at hrec
        · exact hrec
        · exact False.elim hrec
        · exact False.elim hrec
        · rename_i q1 q2
          obtain ⟨fs1, m1⟩ := q1
          obtain ⟨fs2, m2⟩ := q2
          obtain ⟨hfs, hm⟩ := hrec
          exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hfs, hm⟩

/-- **Kernel-proved bit-exact equivalence (`runForPar_eq_runFor`)**: for every worker
count `workers`, target ISA `isa`, and LIR program `p`, `runForPar` returns the
exact same `VProgram` (or exact same `Error`) and identical per-rule firing
counts (`f₁.toList = f₂.toList` and `∀ k, f₁[k]? = f₂[k]?`) as sequential `runFor`. -/
theorem runForPar_eq_runFor (workers : Nat) (isa : Option IsaTarget) (p : Lir.Program) :
    match runForPar workers isa p, runFor isa p with
    | .error e₁, .error e₂ => e₁ = e₂
    | .ok (q₁, f₁), .ok (q₂, f₂) =>
        q₁ = q₂ ∧ f₁.toList = f₂.toList ∧ ∀ k : String, f₁[k]? = f₂[k]?
    | _, _ => False := by
  unfold runForPar
  rw [parMapRangeWeighted_eq]
  dsimp only
  rw [Array.toList_map, List.toList_toArray, List.range_eq_range']
  have hc := collectFuncsWithStatsAux_eq isa p 0 (Nat.zero_le _) [] {} {} (fun _ => rfl)
  simp only [Nat.sub_zero, List.drop_zero, List.reverse_nil, List.nil_append] at hc
  cases isa with
  | none =>
      unfold runFor run
      dsimp only [bind, Except.bind, pure, Except.pure]
      cases h1 : collectFuncsWithStatsAux ((List.range' 0 p.funcs.size).map (selectOneStats none p)) [] {} with
      | error e1 =>
          cases h2 : (selectFuncs true p.funcs.toList.zipIdx).run {} with
          | error e2 => rw [h1, h2] at hc; exact hc
          | ok r2 => rw [h1, h2] at hc; exact False.elim hc
      | ok r1 =>
          cases h2 : (selectFuncs true p.funcs.toList.zipIdx).run {} with
          | error e2 => rw [h1, h2] at hc; exact False.elim hc
          | ok r2 =>
              rw [h1, h2] at hc
              obtain ⟨fs1, m1⟩ := r1
              obtain ⟨fs2, m2⟩ := r2
              obtain ⟨hfs, hm⟩ := hc
              subst hfs
              exact ⟨postSelect_list_eq none fs2 p.main, treeMap_toList_eq_of_getElem?_eq hm, hm⟩
  | some t =>
      unfold runFor
      dsimp only [bind, Except.bind, pure, Except.pure]
      cases h1 : collectFuncsWithStatsAux ((List.range' 0 p.funcs.size).map (selectOneStats (some t) p)) [] {} with
      | error e1 =>
          cases h2 : (selectFuncs true p.funcs.toList.zipIdx).run {} with
          | error e2 => rw [h1, h2] at hc; exact hc
          | ok r2 => rw [h1, h2] at hc; exact False.elim hc
      | ok r1 =>
          cases h2 : (selectFuncs true p.funcs.toList.zipIdx).run {} with
          | error e2 => rw [h1, h2] at hc; exact False.elim hc
          | ok r2 =>
              rw [h1, h2] at hc
              obtain ⟨fs1, m1⟩ := r1
              obtain ⟨fs2, m2⟩ := r2
              obtain ⟨hfs, hm⟩ := hc
              subst hfs
              exact ⟨postSelect_list_eq (some t) fs2 p.main, treeMap_toList_eq_of_getElem?_eq hm, hm⟩

/-- **Kernel-proved propositional equality on `VProgram` (`runForPar_fst_eq_runFor`)**:
`(runForPar workers isa p).map Prod.fst = (runFor isa p).map Prod.fst`. -/
theorem runForPar_fst_eq_runFor (workers : Nat) (isa : Option IsaTarget) (p : Lir.Program) :
    (runForPar workers isa p).map Prod.fst = (runFor isa p).map Prod.fst := by
  have h := runForPar_eq_runFor workers isa p
  cases h1 : runForPar workers isa p <;> cases h2 : runFor isa p <;> rw [h1, h2] at h
  · simp [Except.map, h]
  · exact False.elim h
  · exact False.elim h
  · simp [Except.map, h.1]

/-- `(runForPar workers isa p).map Prod.fst = selectFor isa p`. -/
theorem runForPar_fst_eq_selectFor (workers : Nat) (isa : Option IsaTarget) (p : Lir.Program) :
    (runForPar workers isa p).map Prod.fst = selectFor isa p :=
  (runForPar_fst_eq_runFor workers isa p).trans (runFor_fst_eq_selectFor isa p)

/-- The rule names `run` reports, in table order. -/
def ruleNames : List String :=
  ["br", "cmp.rr", "cmp.imm8", "cmp.imm32", "cmp.swap", "cmp.testSelf",
   "cmp.mem.rr", "cmp.mem.imm8", "cmp.mem.imm32", "test.rr", "test.imm", "test.mem",
   "brOvf.add.rr", "brOvf.add.imm8", "brOvf.add.imm32", "brOvf.add.mem",
   "brOvf.sub.rr", "brOvf.sub.imm8", "brOvf.sub.imm32", "brOvf.sub.mem",
   "brOvf.mul.rr", "brOvf.mul.mem",
   "imm.xorZero", "imm.mov32", "imm.movSext32", "imm.movabs", "move",
   "alu.rr", "alu.imm8", "alu.imm32", "alu.swap", "alu.load", "alu.narrow", "tie.swap",
   "lea.add", "lea.addr", "amode.fold", "load.sink",
   "imul.rr", "imul.imm8", "imul.imm32", "imul.load",
   "shift.zero", "shift.imm", "shift.cl", "shl.lea",
   "rotate.zero", "rotate.imm", "rotate.cl", "div.quot", "div.rem", "div.load",
   "bsr64", "limb.mulWide", "limb.mulWide.load", "limb.divWide", "limb.divWide.load",
   "limb.addCarry", "limb.subBorrow",
   "select.cmov", "select.load", "test.setcc",
   "load.mov64", "load.mov32", "load.movzx", "load.sext", "store.reg", "store.imm",
   "call", "jmp", "ret", "tail", "exit"]

end IxCC.Xv.Select
