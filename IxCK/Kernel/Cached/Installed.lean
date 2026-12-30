module

public import IxCK.Kernel.Cached.ParsedC
public import IxCK.Kernel.CheckerSplit
public import IxCK.Kernel.Units

@[expose] public section

/-!
# The declaration fold: install first, check afterwards

`checkDecls mode ev ds` is the verified implementation: the pure fold the
main theorem and the main corollary are stated about
(`IxCK/Kernel/MainTheorem.lean`), and the algorithm the binary's driver
(`Main.lean`) runs — the driver's loops are this fold's two phases with
a heartbeat between the steps, and the driver returns its environment
together with the proof that `checkDecls` returns it
(`fullyChecked_checkDecls`).  The fold separates INSTALLING a
declaration from CHECKING it:

* **Phase A** folds `annotDeclStep` over the parsed records: a
  `defn`/`opaque` record is annotated and INSTALLED without its
  inference — the syntactic guards and the annotation of its type and
  value run, the constant is pushed — and a `thm` record is installed
  BY STATEMENT: its header alone is annotated and the constant pushed
  with the record's own (raw) value, which nothing ever reads (a
  theorem is opaque to reduction), so phase A never enters a theorem's
  body; either way a `PendingCheck` records the datum the check needs
  (`ValueGroup`, `IxCK/Kernel/CheckerSplit.lean` — the annotated
  value of a definition or opaque, the raw value of a theorem) together
  with the environment counter the declaration was installed at
  (`fe.visibleBelow`).  Every other kind — axioms,
  inductive and basis blocks, and the pinned `Nat`-operation and
  `reduce*` branches, whose checks are not separable from their
  installs — takes the ordinary step `checkDeclStepC`.  Every step
  starts from the empty memo state (`resetC`), so a step
  reads nothing from the state it is given (`annotDeclStep_state_irrel`).
  An accepting phase A over `ds` IS an `InstalledEnv mode ds`: the index, the
  records, and the chain of accepting steps (`InstallRun`) that produced
  them.
* **Phase B** checks each record against the PREFIX VIEW
  `fe.restrictTo vis` (`FEnv.restrictTo`: an `O(1)` field update whose
  `find?` is the lookup in the environment truncated to the first
  `vis` constants, `mkFEnv_find?_visibleBelow`), each from a FRESH memo
  state — a theorem's value is annotated here, at the view, before it
  is inferred: `GroupChecked e i` says record `i`'s check succeeded.  It reads
  the installed environment, record `i`, and nothing else — a
  proposition workers can establish independently of one another.
* `FullyChecked mode ds` is the subtype of installed environments every
  record of which is checked: the driver's intermediate, assembled by
  `FullyChecked.assemble` from what its two loops carry.  **A fully
  checked environment is exactly an accept of the fold**:
  `fullyChecked_checkDecls` says `checkDecls` returns its environment,
  `checkDecls_fullyChecked` that every accept yields one.

**THE PIN LIST IS A PARAMETER**.  Every function of this
fold — `checkDecls`, `annotDeclStep`, `annotStepC` and, below them,
`checkDeclStepC`/`checkDeclC` and the `Expr`-level `checkDecl` — takes
the role table's evidence (`Evidences`) its install gate checks,
uniformly as its SECOND argument, right after `mode`; so do the types
stated over the steps (`InstallRun`, `InstalledEnv`, `GroupChecked`,
`FullyChecked` — implicitly wherever the installed environment already
determines it).  Each entry passes the evidence of the table it admitted;
the main theorem and the main corollary (`IxCK/Kernel/MainTheorem.lean`)
are stated for EVERY evidence, because nothing the model tier consumes
reads which evidence enabled an operation.

Nothing here is `IO`: the driver's loops in `Main.lean` run these
steps and carry their accepting runs as the proofs the subtypes ask
for.  A rejection carries the FOLD POSITION of the declaration it
names (`annotDeclStep` tags its error with the position, a phase-B
failure with `PendingCheck.pos`), so the driver reports the
declaration by indexing the record array it already holds, with no
second pass.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

variable (mode : CheckMode)

/-! ## Phase A: install -/

/-- A phase-A record awaiting its phase-B check: the datum that crosses
the install/check seam, the fold position of the declaration (its
error tag) and the environment counter at the install — `fe.visibleBelow`
before the push, i.e. the number of constants installed before it. -/
structure PendingCheck (md : Mode) where
  vg : ValueGroup md
  pos : Nat
  vis : Nat

/-- `checkConstantValC` minus its inference: the syntactic guards and
the annotation of the type — `installConstantVal`'s cached twin. -/
@[specialize mode md] def annotConstantValC (fe : FEnv md) (cv : ConstantVal md) :
    (CheckCM md) (ConstantVal md × Expr md) := do
  if (fe.find? cv.name).isSome then
    throw (.invalid msg!"duplicate declaration {cv.name}")
  if reservedBasisNames.contains cv.name then
    throw (.invalid msg!"reserved basis name {cv.name}")
  if cv.name.isProjFnShape then
    throw (.invalid msg!"reserved projection name {cv.name}")
  unless LevelParam.nodup cv.levelParams do
    throw (.invalid msg!"duplicate universe parameters in {cv.name}")
  unless Expr.looseBVarsBounded 0 cv.type do
    throw (.invalid msg!"loose bound variable in type of {cv.name}")
  if Expr.hasFvar cv.type then
    throw (.invalid msg!"unexpected free variable in type of {cv.name}")
  let jty ← (coreKnotI mode fe checkFuel).annotate 0 cv.type
  unless Expr.allLevelParamsDefinedC cv.levelParams cv.type &&
      Expr.allLevelParamsDefinedC cv.levelParams jty do
    throw (.invalid msg!"undeclared universe parameter in type of {cv.name}")
  unless constsResolveFC fe jty do
    throw (unresolvedConstsError msg!"type of {cv.name}" jty)
  pure (⟨cv.name, cv.levelParams, jty⟩, jty)

/-- The value half of `checkDefnValC`/`checkThmValC`/`checkOpaqueValC`
minus its inference: the guards and the annotation — `installValue`'s
cached twin. Checks `allLevelParamsDefinedC` on the raw value before
annotating and clears `s.annotC` immediately after `annotate` so `jv`
drops `annotC`'s references (`m_rc = 1` restoration + RSS reduction)
before subsequent guards, `infer`, and `defeq`. -/
@[specialize mode md] def annotValC (fe : FEnv md) (cvA : ConstantVal md) (value : Expr md) :
    (CheckCM md) (Expr md) := do
  unless Expr.looseBVarsBounded 0 value do
    throw (.invalid msg!"loose bound variable in value of {cvA.name}")
  if value.hasFvar then
    throw (.invalid msg!"unexpected free variable in value of {cvA.name}")
  unless Expr.allLevelParamsDefinedC cvA.levelParams value do
    throw (.invalid msg!"undeclared universe parameter in value of {cvA.name}")
  let jv ← (coreKnotI mode fe checkFuel).annotate 0 value
  modify fun s => { s with annotC := {} }
  unless Expr.allLevelParamsDefinedC cvA.levelParams jv do
    throw (.invalid msg!"undeclared universe parameter in value of {cvA.name}")
  unless constsResolveFC fe jv do
    throw (unresolvedConstsError msg!"value of {cvA.name}" jv)
  pure jv

/-- Phase A's install of a separable value declaration: from the empty
memo state (`resetC`), the header's and the value's
install halves; returns the header with its annotated type, that type,
and the annotated value. -/
@[specialize mode md] def annotValueC (fe : FEnv md) (cv : ConstantVal md) (value : Expr md) :
    (CheckCM md) (ConstantVal md × Expr md × Expr md) := do
  resetC
  let (cvA, jty) ← annotConstantValC mode fe cv
  let jv ← annotValC mode fe cvA value
  pure (cvA, jty, jv)

/-- Phase A's step body: annotate-and-install for the three value
kinds, the ordinary step `checkDeclStepC` for everything else.  `i` is
the fold position the record is tagged with.  (The continuations read
the install's result by projection, so that the statements about this
function match it syntactically.) -/
@[specialize mode md] def annotStepC (ev : Evidences md) (i : Nat) (fe : FEnv md)
    (pend : Array (PendingCheck md)) :
    (Declaration md) → (CheckCM md) (FEnv md × Array (PendingCheck md))
  | .defnDecl cv value hint =>
    if natOpNames.contains cv.name || natDivModNames.contains cv.name then do
      pure (← checkDeclStepC mode ev fe (.defnDecl cv value hint), pend)
    else do
      let r ← annotValueC mode fe cv value
      -- RC linearity: the counter is read BEFORE the push, so that
      -- `fe` reaches `push` unshared (read after it, the push copies
      -- the whole index at every install)
      let vis := fe.visibleBelow
      pure (fe.push (.defnInfo r.1 r.2.2 hint),
        pend.push ⟨⟨.defn, r.1, r.2.2⟩, i, vis⟩)
  | .thmDecl cv value => do
    -- a theorem installs BY STATEMENT: the header's install half
    -- only; the value is recorded raw and never touched here (phase B
    -- annotates it, `checkPending`), so phase A never enters a
    -- theorem's body
    resetC
    let r ← annotConstantValC mode fe cv
    let vis := fe.visibleBelow
    pure (fe.push (.thmInfo r.1 value),
      pend.push ⟨⟨.thm, r.1, value⟩, i, vis⟩)
  | .opaqueDecl cv value =>
    if cv.name.isCompilerTrustOpaque then do
      pure (← checkDeclStepC mode ev fe (.opaqueDecl cv value), pend)
    else do
      let r ← annotValueC mode fe cv value
      let vis := fe.visibleBelow
      pure (fe.push (.axiomInfo r.1),
        pend.push ⟨⟨.opaque, r.1, r.2.2⟩, i, vis⟩)
  | pd => do
    pure (← checkDeclStepC mode ev fe pd, pend)

/-- Phase A's step with the position carried and the error tagged: the
accumulator is `(i, fe, pend)`, and a failing step reports the
`CheckError` together with `i`, the fold position of the declaration
that failed.

First it validates the anchors no use site validates (`Bool.rec`, `And`,
`And.intro`, `And.rec`; `installAnchors`): a declaration
that declares one whose type is not its specification's
(`Declaration.anchorMismatch?`) declines here, before anything is
installed. -/
@[specialize mode md] def annotDeclStep (ev : Evidences md)
    (p : Nat × FEnv md × Array (PendingCheck md)) (pd : Declaration md) :
    StateT (CState md) (Except (CheckError md × Nat)) (Nat × FEnv md × Array (PendingCheck md)) :=
  fun s =>
    match pd.anchorMismatch? with
    | some k => .error (.notImplemented msg!"role specification mismatch ({k})", p.1)
    | none =>
      match annotStepC mode ev p.1 p.2.1 p.2.2 pd s with
      | .ok ((fe', pend'), s') => .ok ((p.1 + 1, fe', pend'), s')
      | .error e => .error (e, p.1)

/-- **Phase A's accepting run**: a chain of accepting `annotDeclStep`s
over the records, from an accumulator and memo state to the final
ones.  A loop builds it step by step, whatever else it does between
the steps. -/
inductive InstallRun (ev : Evidences md) :
    List (Declaration md) → (Nat × FEnv md × Array (PendingCheck md)) → CState md →
    (Nat × FEnv md × Array (PendingCheck md)) → CState md → Prop where
  | nil (p : Nat × FEnv md × Array (PendingCheck md)) (s : CState md) :
      InstallRun ev [] p s p s
  | cons {pd : Declaration md} {ds : List (Declaration md)} {p p₁ p' : Nat × FEnv md × Array (PendingCheck md)}
      {s s₁ s' : CState md} (h : annotDeclStep mode ev p pd s = .ok (p₁, s₁))
      (rest : InstallRun ev ds p₁ s₁ p' s') :
      InstallRun ev (pd :: ds) p s p' s'

/-- The tagged step's accept is the body's accept at the next position. -/
theorem annotDeclStep_ok {mode : CheckMode} {ev : Evidences md}
    {p : Nat × FEnv md × Array (PendingCheck md)}
    {pd : Declaration md} {s : CState md} {q : Nat × FEnv md × Array (PendingCheck md)} {s' : CState md}
    (h : annotDeclStep mode ev p pd s = .ok (q, s')) :
    ∃ fe' pend', q = (p.1 + 1, fe', pend') ∧
      annotStepC mode ev p.1 p.2.1 p.2.2 pd s = .ok ((fe', pend'), s') := by
  unfold annotDeclStep at h
  split at h
  · exact nomatch h
  cases hs : annotStepC mode ev p.1 p.2.1 p.2.2 pd s with
  | error e => rw [hs] at h; exact nomatch h
  | ok r =>
    obtain ⟨⟨fe', pend'⟩, s₁⟩ := r
    rw [hs] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fe', pend', rfl, rfl⟩

/-- **Phase A's step body reads nothing from the memo caches**:
every branch of `annotStepC` starts with `resetC` — in
`annotValueC`, in the theorem branch and in `checkDeclStepC` — so the
step from any state is the step from `s.reset` (which keeps `s.core`). -/
theorem annotStepC_state_irrel (ev : Evidences md) (i : Nat) (fe : FEnv md)
    (pend : Array (PendingCheck md)) (pd : Declaration md) (s : CState md) :
    annotStepC mode ev i fe pend pd s = annotStepC mode ev i fe pend pd s.reset := by
  unfold annotStepC
  cases pd <;> dsimp only
  all_goals first
    | rfl
    | (split <;> rfl)

/-- **A step of the fold reads nothing from the memo caches**: the
state-independence of a step that the locality lemmas start from. -/
theorem annotDeclStep_state_irrel (ev : Evidences md)
    (p : Nat × FEnv md × Array (PendingCheck md)) (pd : Declaration md) (s : CState md) :
    annotDeclStep mode ev p pd s = annotDeclStep mode ev p pd s.reset := by
  unfold annotDeclStep
  rw [annotStepC_state_irrel]

/-- A run extends at its end by one accepting step: what a loop that
carries the run of the records it has consumed uses at each step. -/
theorem InstallRun.snoc {ev : Evidences md} {ds : List (Declaration md)}
    {p p' : Nat × FEnv md × Array (PendingCheck md)}
    {s s' : CState md} (h : InstallRun mode ev ds p s p' s') {pd : Declaration md}
    {p₁ : Nat × FEnv md × Array (PendingCheck md)} {s₁ : CState md}
    (hstep : annotDeclStep mode ev p' pd s' = .ok (p₁, s₁)) :
    InstallRun mode ev (ds ++ [pd]) p s p₁ s₁ := by
  induction h with
  | nil p s => exact .cons hstep (.nil _ _)
  | cons h₀ _ ih => exact .cons h₀ (ih hstep)

/-- **An environment properly installed from `ds`**: the index and the
records phase A produced, with the accepting run that produced them
from the empty environment and the fresh memo state. -/
structure InstalledEnv (ev : Evidences md) (ds : List (Declaration md))
    (core : CoreConfig := {}) where
  fe : FEnv md
  pend : Array (PendingCheck md)
  run : ∃ (n : Nat) (s : CState md),
    InstallRun mode ev ds (0, mkFEnv Env.empty, #[]) { core } (n, fe, pend) s

/-- The environment of an installed environment. -/
def InstalledEnv.env {ev : Evidences md} {ds : List (Declaration md)} {core : CoreConfig}
    (e : InstalledEnv mode ev ds core) : Env md := e.fe.env

/-! ## Phase B: check -/

/-- Phase B's check of one record against the prefix view, from a
flushed memo state: `checkValueGroup`'s inference and conversion calls
(`IxCK/Kernel/CheckerSplit.lean`) — those of `checkConstantValC` and
`check{Defn,Thm,Opaque}ValC`, in their order, with their messages — on
the cached core at the view. -/
@[specialize mode md] def checkPending (fe : FEnv md) (pc : PendingCheck md) : (CheckCM md) Unit := do
  flushC
  let fe := fe.restrictTo pc.vis
  let jsty ← (coreKnotI mode fe checkFuel).infer 0 pc.vg.cvA.type
  let u ← opSIxC mode fe 0 jsty
  let jv ← if pc.vg.kind = .thm then do
      unless Level.isZero u do
        throw (.invalid (Msg.withTerms msg!"type of theorem {pc.vg.cvA.name} is not a proposition"
          [("type", pc.vg.cvA.type)]))
      -- a theorem's value arrives raw: its guards and annotation run
      -- here, at the view (`annotValC` — `installValue`'s twin)
      annotValC mode fe pc.vg.cvA pc.vg.jv
    else pure pc.vg.jv
  let jvt ← (coreKnotI mode fe checkFuel).infer 0 jv
  unless ← (coreKnotI mode fe checkFuel).defeq 0 jvt pc.vg.cvA.type do
    throw (.invalid (Msg.withTerms msg!"type mismatch in {pc.vg.kind.word} {pc.vg.cvA.name}"
      [("has type", jvt), ("but is expected to have type", pc.vg.cvA.type)]))

/-- **In a properly installed environment, record `i` has been
checked**: its check against the prefix view, from a fresh memo state
at `core`, succeeded.  (A declaration without a record was checked in
full at its install, inside `InstallRun`.) -/
def GroupChecked {ev : Evidences md} {ds : List (Declaration md)} {core : CoreConfig}
    (e : InstalledEnv mode ev ds core) (i : Nat) : Prop :=
  match e.pend[i]? with
  | some pc => ∃ s', checkPending mode e.fe pc { core } = .ok ((), s')
  | none => True

/-- **A fully checked environment from `ds`**: properly installed, every
record checked. -/
def FullyChecked (ev : Evidences md) (ds : List (Declaration md))
    (core : CoreConfig := {}) : Type :=
  { e : InstalledEnv mode ev ds core // ∀ i, GroupChecked mode e i }

/-- Properly installed plus every record checked is fully checked. -/
def FullyChecked.assemble {ev : Evidences md} {ds : List (Declaration md)} {core : CoreConfig}
    (e : InstalledEnv mode ev ds core)
    (h : ∀ i, GroupChecked mode e i) : FullyChecked mode ev ds core := ⟨e, h⟩

/-- The environment of a fully checked environment. -/
def FullyChecked.env {ev : Evidences md} {ds : List (Declaration md)} {core : CoreConfig}
    (fc : FullyChecked mode ev ds core) : Env md := fc.1.fe.env

/-! ## The records' checks, in the type

The driver's check loop carries the checks it has established —
`GroupChecked` of every record below `k`, extended one record at a
time — and these are its three lemmas: a record's check as its
`GroupChecked` fact, the accumulator's extension, and the closing
argument. -/

/-- Record `k`'s check, as its `GroupChecked` fact. -/
theorem groupChecked_of_run {ev : Evidences md} {ds : List (Declaration md)} {core : CoreConfig}
    (e : InstalledEnv mode ev ds core) {k : Nat}
    (hk : k < e.pend.size) {s' : CState md}
    (h : checkPending mode e.fe e.pend[k] { core } = .ok ((), s')) :
    GroupChecked mode e k := by
  unfold GroupChecked
  rw [Array.getElem?_eq_getElem hk]
  exact ⟨s', h⟩

/-- Beyond the records, nothing is pending. -/
theorem groupChecked_of_ge {ev : Evidences md} {ds : List (Declaration md)} {core : CoreConfig}
    (e : InstalledEnv mode ev ds core) {k : Nat}
    (hk : e.pend.size ≤ k) : GroupChecked mode e k := by
  unfold GroupChecked
  rw [Array.getElem?_eq_none hk]
  trivial

/-- The accumulator, one record further. -/
theorem groupChecked_extend {ev : Evidences md} {ds : List (Declaration md)} {core : CoreConfig}
    {e : InstalledEnv mode ev ds core} {k : Nat}
    (acc : ∀ j, j < k → GroupChecked mode e j) (hk : GroupChecked mode e k) :
    ∀ j, j < k + 1 → GroupChecked mode e j := by
  intro j hj
  by_cases hjk : j < k
  · exact acc j hjk
  · have : j = k := by omega
    subst this
    exact hk

/-- The closing argument: every record below the size, and nothing
beyond it. -/
theorem groupChecked_all {ev : Evidences md} {ds : List (Declaration md)} {core : CoreConfig}
    {e : InstalledEnv mode ev ds core}
    (acc : ∀ j, j < e.pend.size → GroupChecked mode e j) : ∀ i, GroupChecked mode e i := by
  intro i
  by_cases hi : i < e.pend.size
  · exact acc i hi
  · exact groupChecked_of_ge mode e (Nat.le_of_not_lt hi)

/-! ## One record's check, as evidence

The driver's check phase — the in-thread loop or a pool of workers —
runs `checkRecord` on every record.  Its result is the record's own
evidence: on an accept the `GroupChecked` fact of that record, on a
failure the error tagged with the record's fold position, the tag
`checkPendingList` gives.  A worker hands back exactly this (a `Nat`
and an erased proof, or the error), so the thread that computed a
check is irrelevant to what it proves, and the results of any number
of workers, in whatever order they finished, are assembled into
`∀ i, GroupChecked mode e i` by `collectChecks` — a walk over the
results in record order, which is also what makes the verdict of a
pool the verdict of the walk `checkPendingList`: the first failing
record in fold order.  Nothing here is `IO`. -/

/-- Record `k`'s check: its `GroupChecked` fact, or the error tagged with
its fold position. -/
def checkRecord {ev : Evidences md} {ds : List (Declaration md)} {core : CoreConfig}
    (e : InstalledEnv mode ev ds core) (k : Nat)
    (hk : k < e.pend.size) : Except (CheckError md × Nat) (PLift (GroupChecked mode e k)) :=
  match h : checkPending mode e.fe e.pend[k] { core } with
  | .ok ((), _) => .ok ⟨groupChecked_of_run mode e hk h⟩
  | .error err => .error (err, e.pend[k].pos)

/-- A checked record: its index with its `GroupChecked` fact — a `Nat`
at run time. -/
abbrev CheckedRecord {ev : Evidences md} {ds : List (Declaration md)} {core : CoreConfig}
    (e : InstalledEnv mode ev ds core) : Type :=
  { k : Nat // GroupChecked mode e k }

/-- A worker's result for one record: the checked record, or the error
tagged with the record's fold position. -/
abbrev RecordResult {ev : Evidences md} {ds : List (Declaration md)} {core : CoreConfig}
    (e : InstalledEnv mode ev ds core) : Type :=
  Except (CheckError md × Nat) (CheckedRecord mode e)

/-- Record `k`'s check as a worker's result. -/
def checkRecordResult {ev : Evidences md} {ds : List (Declaration md)} {core : CoreConfig}
    (e : InstalledEnv mode ev ds core) (k : Nat)
    (hk : k < e.pend.size) : RecordResult mode e :=
  match checkRecord mode e k hk with
  | .ok ⟨h⟩ => .ok ⟨k, h⟩
  | .error err => .error err

/-- **The results, assembled in record order.**  Slot `j` of the table
must hold record `j`'s result; the walk carries the facts of the
records below `j` and stops at the first failure — the walk's verdict
is therefore `checkPendingList`'s whatever order the results were
produced in.  A slot that is empty or holds another record's result is
an internal error (a pool that did not do its job), never a verdict on
the input. -/
def collectChecks {ev : Evidences md} {ds : List (Declaration md)} {core : CoreConfig}
    (e : InstalledEnv mode ev ds core)
    (tab : Array (Option (RecordResult mode e))) :
    (j : Nat) → (∀ i, i < j → GroupChecked mode e i) →
      Except (CheckError md × Nat) (PLift (∀ i, GroupChecked mode e i))
  | j, acc =>
    if hj : j < e.pend.size then
      match tab[j]? with
      | some (some (.ok ⟨k, hk⟩)) =>
        if h : k = j then
          collectChecks e tab (j + 1) (groupChecked_extend mode acc (h ▸ hk))
        else .error (.internal msg!"check phase: slot {j} holds record {k}", e.pend[j].pos)
      | some (some (.error err)) => .error err
      | _ => .error (.internal msg!"check phase: record {j} was never checked", e.pend[j].pos)
    else
      .ok ⟨groupChecked_all mode
        (fun i hi => acc i (Nat.lt_of_lt_of_le hi (Nat.le_of_not_lt hj)))⟩
  termination_by j => e.pend.size - j

/-! ## The fold, and the fully checked environment it is

`checkDecls` is phase A as a `foldlM` over the records and phase B as a
walk over the records, run in chunks on tasks (`checkPendingTasks`, equal
to the walk by `checkPendingTasks_eq`).  An accepting `InstallRun` is an accepting
`foldlM` and conversely; every record checked is the walk's accept and
conversely; so a `FullyChecked mode ds` and an accept of `checkDecls`
are the same evidence in two dressings.  The lemmas are self-contained
(they use nothing but the definitions above — the `Std.HashMap`
exception in CLAUDE.md), so they live beside the fold: a `Verify`
module holding them would enter every capstone's proof closure. -/

/-- Phase B as a pure walk: every record checked from a fresh memo
state at `core`, a failure tagged with the record's fold position. -/
@[specialize mode md] def checkPendingList (fe : FEnv md) : List (PendingCheck md) → (core : CoreConfig := {}) →
    Except (CheckError md × Nat) Unit
  | [], _ => .ok ()
  | pc :: rest, core =>
    match checkPending mode fe pc { core } with
    | .ok _ => checkPendingList fe rest core
    | .error e => .error (e, pc.pos)

/-! ## Phase B on tasks (parallel validation)

Phase B's records are independent of one another: each is checked against
the installed index's prefix view from a fresh memo state (`GroupChecked`).
`checkDecls` runs them in chunks of `phaseBChunk` records, each chunk's walk
`checkPendingList` on a task of its own (`Task.spawn`, the runtime's thread
pool), and reads the chunks' verdicts back in record order
(`awaitInOrder`), stopping at the first failure.  That is the walk's
verdict over all the records, whatever order the tasks finish in
(`checkPendingTasks_eq`).

As a Lean function `Task.spawn fn` is the resolved task `⟨fn ()⟩` and
`Task.get` its field (`Init/Core.lean`), so every statement about the
fold reads the sequential walk; only execution is concurrent.  The
runtime sizes the pool (`LEAN_NUM_THREADS`, else the hardware's thread
count), so the thread count is a parameter outside the function and
cannot change a verdict.  The two entry points are `Init` externs
(`lean_task_spawn`, `lean_task_get_own`), inherited like the rest of
Lean's runtime (`IxCK/Kernel/Audit/Roots.lean`). -/

/-- Records per phase-B task. -/
def phaseBChunk : Nat := 64

/-- `l` cut into consecutive pieces of `c + 1` elements (the last one
shorter), in order (`chunksOf_flatten`). -/
def chunksOf {α : Type} (c : Nat) : List α → List (List α)
  | [] => []
  | a :: l => (a :: l.take c) :: chunksOf c (l.drop c)
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

theorem chunksOf_flatten {α : Type} (c : Nat) : ∀ (l : List α), (chunksOf c l).flatten = l
  | [] => by simp [chunksOf]
  | a :: l => by
    rw [chunksOf, List.flatten_cons, chunksOf_flatten c (l.drop c), List.cons_append,
      List.take_append_drop]
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- The verdicts of `tasks`, read in order: the first failure, else
success. -/
def awaitInOrder {ε : Type} : List (Task (Except ε Unit)) → Except ε Unit
  | [] => .ok ()
  | t :: ts =>
    match t.get with
    | .ok () => awaitInOrder ts
    | .error e => .error e

/-- Records per phase-B task under a bound of `w + 1` tasks: enough that `n`
records make at most `w + 1` chunks, and never fewer than `phaseBChunk`. -/
def phaseBChunkFor (w n : Nat) : Nat := max phaseBChunk ((n + w) / (w + 1))

/-- The chunk length of phase B's tasks under `workers` (`Admission.Limits.workers`):
`phaseBChunk` with no bound (one task per 64 records), `phaseBChunkFor` under a bound. -/
def phaseBChunkLen (workers : Option Nat) (n : Nat) : Nat :=
  match workers with
  | some (w + 1) => phaseBChunkFor w n
  | _ => phaseBChunk

/-- **Phase B on tasks**: the records in chunks, each chunk's walk on a
task of its own, the verdicts read back in record order. `workers` bounds the
tasks: `none`, one per 64 records; `some 0`, none (the walk runs on the calling
thread); `some w`, at most `w`. The bound is a setting, not a function of the
input, so a host can fit the threads it may cause into its address space. -/
@[specialize mode md] def checkPendingTasks (fe : FEnv md) (pend : Array (PendingCheck md))
    (workers : Option Nat := none) (core : CoreConfig := {}) :
    Except (CheckError md × Nat) Unit :=
  match workers with
  | some 0 => checkPendingList mode fe pend.toList core
  | _ =>
    awaitInOrder ((chunksOf (phaseBChunkLen workers pend.size - 1) pend.toList).map fun l =>
      Task.spawn fun _ => checkPendingList mode fe l core)

/-- A spawned task's value is the function's (`Task.spawn` is `⟨fn ()⟩`). -/
theorem task_get_spawn {α : Type} (fn : Unit → α) (prio : Task.Priority) :
    (Task.spawn fn prio).get = fn () := rfl

/-- The walk over `l₁ ++ l₂` is the walk over `l₁`, then, on success, the
walk over `l₂`. -/
theorem checkPendingList_append (fe : FEnv md) (core : CoreConfig) :
    ∀ (l₁ l₂ : List (PendingCheck md)),
      checkPendingList mode fe (l₁ ++ l₂) core =
        match checkPendingList mode fe l₁ core with
        | .ok () => checkPendingList mode fe l₂ core
        | .error e => .error e
  | [], _ => rfl
  | pc :: rest, l₂ => by
    rw [List.cons_append, checkPendingList, checkPendingList]
    cases checkPending mode fe pc { core } with
    | ok _ => exact checkPendingList_append fe core rest l₂
    | error e => rfl

/-- Reading back the chunks' walks in order is the walk over their
concatenation. -/
theorem awaitInOrder_walks (fe : FEnv md) (core : CoreConfig) :
    ∀ (ls : List (List (PendingCheck md))),
    awaitInOrder (ls.map fun l => Task.spawn fun _ => checkPendingList mode fe l core) =
      checkPendingList mode fe ls.flatten core
  | [] => rfl
  | l :: ls => by
    rw [List.map_cons, List.flatten_cons, checkPendingList_append, awaitInOrder,
      task_get_spawn]
    cases checkPendingList mode fe l core with
    | ok u => cases u; exact awaitInOrder_walks fe core ls
    | error e => rfl

/-- **Phase B on tasks is the walk**: the same verdict, the same first
failure. -/
theorem checkPendingTasks_eq (fe : FEnv md) (pend : Array (PendingCheck md))
    (workers : Option Nat) (core : CoreConfig) :
    checkPendingTasks mode fe pend workers core = checkPendingList mode fe pend.toList core := by
  unfold checkPendingTasks
  split
  · rfl
  · rw [awaitInOrder_walks, chunksOf_flatten]

/-- **The fold's settings**, set by an entry from its limits
(`Admission.Limits.fold`): `workers` bounds the tasks phase B runs on
(`checkPendingTasks`, which changes no verdict: `checkDecls_cfg`), and
`core` carries the per-declaration core bounds (`CoreConfig.levelBudget`,
and future configurable core bounds). -/
structure FoldConfig where
  workers : Option Nat := none
  core : CoreConfig := {}
  deriving Repr, Inhabited

/-- **The declaration fold**: install every record (phase A), check
every recorded declaration (phase B, on tasks), return the environment.

The records are the ARRAY the frontend produces and the driver holds
(`Frontend.preparePrelude`) — phase A is `Array.foldlM` over it, phase
B the records phase A recorded, cut into chunks, each chunk walked on a
task of its own (`checkPendingTasks`; the list of records is the one
list of that length the run builds).  The PROOFS
below read the same fold as `ds.toList.foldlM` (`Array.foldlM_toList`),
which is where `InstallRun` and every lemma above it live; the
`× Nat` of the error is the failure's POSITION — here the record's
position in the fold, in the frontend's half of the same error type
the input's LINE number (`IxCK/Kernel/Frontend/Export.lean`). -/
@[specialize mode md] def checkDecls (mode : CheckMode) (ev : Evidences md)
    (ds : Array (Declaration md)) (cfg : FoldConfig := {}) :
    Except (CheckError md × Nat) (Env md) := do
  let (p, _) ← (ds.foldlM (annotDeclStep mode ev) (0, mkFEnv Env.empty, #[])) { core := cfg.core }
  checkPendingTasks mode p.2.1 p.2.2 cfg.workers cfg.core
  checkUnits ds
  pure p.2.1.env

/-- **The fold's worker count changes no verdict**: the same result under
any `workers` setting for the same `core` configuration (phase B's task
bound changes only how the walk runs, `checkPendingTasks_eq`). -/
theorem checkDecls_cfg (ev : Evidences md) (ds : Array (Declaration md)) (cfg : FoldConfig) :
    checkDecls mode ev ds cfg = checkDecls mode ev ds { core := cfg.core } := by
  unfold checkDecls
  simp only [checkPendingTasks_eq]

/-- An accepting run is an accepting `foldlM`. -/
theorem InstallRun.foldlM {ev : Evidences md} {ds : List (Declaration md)}
    {p p' : Nat × FEnv md × Array (PendingCheck md)}
    {s s' : CState md} (h : InstallRun mode ev ds p s p' s') :
    (ds.foldlM (annotDeclStep mode ev) p) s = .ok (p', s') := by
  induction h with
  | nil p s => rfl
  | cons hstep _ ih =>
    rw [List.foldlM_cons]
    simp only [Bind.bind, StateT.bind, hstep, Except.bind]
    exact ih

/-- An accepting `foldlM` is an accepting run. -/
theorem InstallRun.of_foldlM {ev : Evidences md} :
    ∀ (ds : List (Declaration md)) (p : Nat × FEnv md × Array (PendingCheck md)) (s : CState md)
      {p' : Nat × FEnv md × Array (PendingCheck md)} {s' : CState md},
      (ds.foldlM (annotDeclStep mode ev) p) s = .ok (p', s') →
      InstallRun mode ev ds p s p' s'
  | [], p, s, p', s', h => by
    simp only [List.foldlM_nil, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil p s
  | pd :: ds, p, s, p', s', h => by
    rw [List.foldlM_cons] at h
    simp only [Bind.bind, StateT.bind] at h
    cases hstep : annotDeclStep mode ev p pd s with
    | error e => simp only [hstep, Except.bind] at h; exact nomatch h
    | ok r =>
      obtain ⟨p₁, s₁⟩ := r
      simp only [hstep, Except.bind] at h
      exact .cons hstep (InstallRun.of_foldlM ds p₁ s₁ h)

/-- Every record checked is the walk's accept. -/
theorem checkPendingList_ok (fe : FEnv md) (core : CoreConfig := {}) :
    ∀ (l : List (PendingCheck md)),
      (∀ pc ∈ l, ∃ s', checkPending mode fe pc { core } = .ok ((), s')) →
      checkPendingList mode fe l core = .ok ()
  | [], _ => rfl
  | pc :: rest, h => by
    obtain ⟨s', hpc⟩ := h pc List.mem_cons_self
    unfold checkPendingList
    rw [hpc]
    exact checkPendingList_ok fe core rest fun pc' hpc' => h pc' (List.mem_cons_of_mem _ hpc')

/-- The walk's accept checks every record. -/
theorem checkPendingList_records (fe : FEnv md) (core : CoreConfig := {}) :
    ∀ (l : List (PendingCheck md)), checkPendingList mode fe l core = .ok () →
      ∀ pc ∈ l, ∃ s', checkPending mode fe pc { core } = .ok ((), s')
  | [], _, _, hpc => (List.not_mem_nil hpc).elim
  | pc :: rest, h, pc', hpc' => by
    unfold checkPendingList at h
    cases hchk : checkPending mode fe pc { core } with
    | error e => rw [hchk] at h; exact nomatch h
    | ok r =>
      obtain ⟨⟨⟩, s'⟩ := r
      rw [hchk] at h
      rcases List.mem_cons.mp hpc' with rfl | hpc'
      · exact ⟨s', hchk⟩
      · exact checkPendingList_records fe core rest h pc' hpc'

/-- Every record of a fully checked environment was checked from a
fresh memo state at `core`. -/
theorem FullyChecked.records {ev : Evidences md} {ds : List (Declaration md)} {core : CoreConfig}
    (fc : FullyChecked mode ev ds core) :
    ∀ pc ∈ fc.1.pend.toList, ∃ s'', checkPending mode fc.1.fe pc { core } = .ok ((), s'') := by
  intro pc hpc
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hpc
  have h := fc.2 k
  unfold GroupChecked at h
  rw [Array.getElem?_toList] at hk
  rw [hk] at h
  exact h

/-- **The fold returns a fully checked environment's environment**: what
the driver's loops assembled, `checkDecls` computes — the proof the
driver returns beside its environment. -/
theorem fullyChecked_checkDecls {ev : Evidences md} {ds : Array (Declaration md)}
    {core : CoreConfig} (fc : FullyChecked mode ev ds.toList core)
    (hu : checkUnits ds = .ok ()) (workers : Option Nat := none) :
    checkDecls mode ev ds { workers, core } = .ok fc.env := by
  obtain ⟨n, s, r⟩ := fc.1.run
  unfold checkDecls
  rw [← Array.foldlM_toList, r.foldlM]
  show (checkPendingTasks mode fc.1.fe fc.1.pend workers core >>= fun _ =>
    checkUnits ds >>= fun _ => pure fc.1.fe.env) = _
  rw [checkPendingTasks_eq, checkPendingList_ok mode fc.1.fe core fc.1.pend.toList fc.records]
  show (checkUnits ds >>= fun _ => pure fc.1.fe.env) = _
  rw [hu]
  rfl

/-- **Every accept of the fold is a fully checked environment.** -/
theorem checkDecls_fullyChecked {ev : Evidences md} {ds : Array (Declaration md)}
    {cfg : FoldConfig} {env : Env md} (h : checkDecls mode ev ds cfg = .ok env) :
    ∃ fc : FullyChecked mode ev ds.toList cfg.core, fc.env = env := by
  unfold checkDecls at h
  rw [← Array.foldlM_toList] at h
  cases hrun : (ds.toList.foldlM (annotDeclStep mode ev) (0, mkFEnv Env.empty, #[]))
      { core := cfg.core } with
  | error e => rw [hrun] at h; exact nomatch h
  | ok r =>
    obtain ⟨⟨n, fe, pend⟩, s⟩ := r
    rw [hrun] at h
    change (checkPendingTasks mode fe pend cfg.workers cfg.core >>= fun _ =>
      checkUnits ds >>= fun _ => pure fe.env) = _ at h
    rw [checkPendingTasks_eq] at h
    cases hchk : checkPendingList mode fe pend.toList cfg.core with
    | error e => rw [hchk] at h; exact nomatch h
    | ok u =>
      rw [hchk] at h
      change (checkUnits ds >>= fun _ => pure fe.env) = _ at h
      have hu : checkUnits ds = .ok () := by
        cases hu : checkUnits ds with
        | error e => rw [hu] at h; exact nomatch h
        | ok v => rfl
      rw [hu] at h
      obtain rfl : fe.env = env := Except.ok.inj h
      let e : InstalledEnv mode ev ds.toList cfg.core :=
        ⟨fe, pend, n, s, InstallRun.of_foldlM mode ds.toList _ _ hrun⟩
      refine ⟨⟨e, fun i => ?_⟩, rfl⟩
      unfold GroupChecked
      cases hi : pend[i]? with
      | none => trivial
      | some pc =>
        exact checkPendingList_records mode fe cfg.core pend.toList hchk pc
          (List.mem_iff_getElem?.mpr ⟨i, by rw [Array.getElem?_toList]; exact hi⟩)

/-- **An accept of the fold passed the units check** (`checkUnits`). -/
theorem checkDecls_units {ev : Evidences md} {ds : Array (Declaration md)}
    {cfg : FoldConfig} {env : Env md}
    (h : checkDecls mode ev ds cfg = .ok env) : checkUnits ds = .ok () := by
  unfold checkDecls at h
  cases hrun : (ds.foldlM (annotDeclStep mode ev) (0, mkFEnv Env.empty, #[]))
      { core := cfg.core } with
  | error e => rw [hrun] at h; exact nomatch h
  | ok r =>
    obtain ⟨⟨n, fe, pend⟩, s⟩ := r
    rw [hrun] at h
    change (checkPendingTasks mode fe pend cfg.workers cfg.core >>= fun _ =>
      checkUnits ds >>= fun _ => pure fe.env) = _ at h
    cases hchk : checkPendingTasks mode fe pend cfg.workers cfg.core with
    | error e => rw [hchk] at h; exact nomatch h
    | ok u =>
      rw [hchk] at h
      change (checkUnits ds >>= fun _ => pure fe.env) = _ at h
      cases hu : checkUnits ds with
      | error e => rw [hu] at h; exact nomatch h
      | ok v => rfl

/-! ## Load-balanced bounded-window Phase B & Thunk-cached `checkPending` (`@[csimp]`)

Placed after all logical definitions so auxiliary helpers never perturb the
pinned closure manifests. -/

/-- `annotValC` taking a pre-built knot `k` (shared across `checkPendingFast`). -/
@[inline, specialize md k] def annotValCWith (k : CoreFnsI md) (fe : FEnv md)
    (cvA : ConstantVal md) (value : Expr md) : (CheckCM md) (Expr md) := do
  unless Expr.looseBVarsBounded 0 value do
    throw (.invalid msg!"loose bound variable in value of {cvA.name}")
  if value.hasFvar then
    throw (.invalid msg!"unexpected free variable in value of {cvA.name}")
  unless Expr.allLevelParamsDefinedC cvA.levelParams value do
    throw (.invalid msg!"undeclared universe parameter in value of {cvA.name}")
  let jv ← k.annotate 0 value
  modify fun s => { s with annotC := {} }
  unless Expr.allLevelParamsDefinedC cvA.levelParams jv do
    throw (.invalid msg!"undeclared universe parameter in value of {cvA.name}")
  unless constsResolveFC fe jv do
    throw (unresolvedConstsError msg!"value of {cvA.name}" jv)
  pure jv

/-- Phase B `checkPending` sharing a single `coreKnotI` (`@[csimp]` → direct-call
`coreKnotIFast`) instance across type inference, sort check, theorem value
annotation, value inference, and defeq conversion. -/
@[specialize mode md] def checkPendingFast (fe : FEnv md) (pc : PendingCheck md) :
    (CheckCM md) Unit := do
  flushC
  let fe := fe.restrictTo pc.vis
  let k := coreKnotI mode fe checkFuel
  let jsty ← k.infer 0 pc.vg.cvA.type
  let u ← ensureSortI k 0 jsty
  let jv ← if pc.vg.kind = .thm then do
      unless Level.isZero u do
        throw (.invalid (Msg.withTerms msg!"type of theorem {pc.vg.cvA.name} is not a proposition"
          [("type", pc.vg.cvA.type)]))
      annotValCWith k fe pc.vg.cvA pc.vg.jv
    else pure pc.vg.jv
  let jvt ← k.infer 0 jv
  unless ← k.defeq 0 jvt pc.vg.cvA.type do
    throw (.invalid (Msg.withTerms msg!"type mismatch in {pc.vg.kind.word} {pc.vg.cvA.name}"
      [("has type", jvt), ("but is expected to have type", pc.vg.cvA.type)]))

@[csimp] theorem checkPending_eq_fast : @checkPending = @checkPendingFast := by
  funext mode md fe pc
  unfold checkPending checkPendingFast opSIxC annotValC annotValCWith
  rfl

@[specialize mode md] def checkPendingListFast (fe : FEnv md) :
    List (PendingCheck md) → (core : CoreConfig := {}) →
    Except (CheckError md × Nat) Unit
  | [], _ => .ok ()
  | pc :: rest, core =>
    match checkPendingFast mode fe pc { core } with
    | .ok _ => checkPendingListFast fe rest core
    | .error e => .error (e, pc.pos)

private theorem checkPendingListFast_eq (fe : FEnv md) (l : List (PendingCheck md))
    (core : CoreConfig) :
    checkPendingListFast mode fe l core = checkPendingList mode fe l core := by
  induction l with
  | nil => rfl
  | cons pc rest ih =>
    unfold checkPendingListFast checkPendingList
    have h : checkPendingFast mode fe pc = checkPending mode fe pc := by
      exact congrFun (congrFun (congrFun (congrFun checkPending_eq_fast.symm mode) md) fe) pc
    rw [h]
    cases checkPending mode fe pc { core } with
    | error e => rfl
    | ok _ => exact ih

def awaitWindow {α ε : Type} (spawn : List α → Task (Except ε Unit)) :
    List (Task (Except ε Unit)) → List (List α) → Except ε Unit
  | [], [] => .ok ()
  | [], c :: cs => awaitWindow spawn [spawn c] cs
  | t :: ts, cs =>
    match t.get with
    | .error e => .error e
    | .ok () =>
      match cs with
      | [] => awaitWindow spawn ts []
      | c :: rest => awaitWindow spawn (ts ++ [spawn c]) rest
termination_by ts cs => ts.length + 2 * cs.length

private theorem awaitWindow_eq {α ε : Type} (spawn : List α → Task (Except ε Unit))
    (ts : List (Task (Except ε Unit))) (cs : List (List α)) :
    awaitWindow spawn ts cs = awaitInOrder (ts ++ cs.map spawn) := by
  match ts, cs with
  | [], [] => simp [awaitWindow, awaitInOrder]
  | [], c :: cs =>
    simp only [awaitWindow, List.nil_append, List.map_cons]
    exact (awaitWindow_eq spawn [spawn c] cs).trans (by simp)
  | t :: ts, [] =>
    simp only [awaitWindow, List.map_nil, List.append_nil, awaitInOrder]
    cases ht : t.get with
    | error e => rfl
    | ok u => exact (awaitWindow_eq spawn ts []).trans (by simp)
  | t :: ts, c :: rest =>
    simp only [awaitWindow, List.cons_append, List.map_cons, awaitInOrder]
    cases ht : t.get with
    | error e => rfl
    | ok u => exact (awaitWindow_eq spawn (ts ++ [spawn c]) rest).trans (by simp [List.append_assoc])
termination_by ts.length + 2 * cs.length

@[noinline] def checkPendingListAnon (fe : FEnv .anon) (l : List (PendingCheck .anon))
    (core : CoreConfig) : Except (CheckError .anon × Nat) Unit :=
  checkPendingListFast .verified (md := .anon) fe l core

@[noinline] def checkPendingListMeta (fe : FEnv .meta) (l : List (PendingCheck .meta))
    (core : CoreConfig) : Except (CheckError .meta × Nat) Unit :=
  checkPendingListFast .verified (md := .meta) fe l core

@[noinline] def checkPendingListSource (fe : FEnv .source) (l : List (PendingCheck .source))
    (core : CoreConfig) : Except (CheckError .source × Nat) Unit :=
  checkPendingListFast .verified (md := .source) fe l core

@[inline] def checkPendingListMode (mode : CheckMode) {md : Mode}
    (fe : FEnv md) (l : List (PendingCheck md)) (core : CoreConfig) :
    Except (CheckError md × Nat) Unit :=
  match mode with
  | .verified =>
    match md, fe, l with
    | .anon, fe, l => checkPendingListAnon fe l core
    | .meta, fe, l => checkPendingListMeta fe l core
    | .source, fe, l => checkPendingListSource fe l core
  | .trusted => checkPendingListFast .trusted fe l core

private theorem checkPendingListMode_eq (mode : CheckMode) {md : Mode}
    (fe : FEnv md) (l : List (PendingCheck md)) (core : CoreConfig) :
    checkPendingListMode mode fe l core = checkPendingList mode fe l core := by
  cases mode
  · cases md <;> exact checkPendingListFast_eq .verified fe l core
  · exact checkPendingListFast_eq .trusted fe l core

@[noinline, specialize mode md] def checkPendingTasksFast (fe : FEnv md)
    (pend : Array (PendingCheck md)) (workers : Option Nat := none) (core : CoreConfig := {}) :
    Except (CheckError md × Nat) Unit :=
  match workers with
  | some 0 | some 1 => checkPendingListMode mode fe pend.toList core
  | none =>
    let chunks := chunksOf (phaseBChunk - 1) pend.toList
    awaitInOrder (chunks.map fun l => Task.spawn fun _ => checkPendingListMode mode fe l core)
  | some w =>
    let chunks := chunksOf (phaseBChunk - 1) pend.toList
    let spawn := fun l => Task.spawn fun _ => checkPendingListMode mode fe l core
    awaitWindow spawn ((chunks.take w).map spawn) (chunks.drop w)

@[csimp] theorem checkPendingTasks_eq_fast : @checkPendingTasks = @checkPendingTasksFast := by
  funext mode md fe pend workers core
  rw [checkPendingTasks_eq]
  cases workers with
  | none =>
    simp only [checkPendingTasksFast, checkPendingListMode_eq, awaitInOrder_walks, chunksOf_flatten]
  | some w =>
    cases w with
    | zero => exact (checkPendingListMode_eq mode fe pend.toList core).symm
    | succ w' =>
      cases w' with
      | zero => exact (checkPendingListMode_eq mode fe pend.toList core).symm
      | succ w'' =>
        simp only [checkPendingTasksFast]
        rw [awaitWindow_eq, ← List.map_append, List.take_append_drop]
        simp only [checkPendingListMode_eq, awaitInOrder_walks, chunksOf_flatten]

end Ix.Kernel.Cached
