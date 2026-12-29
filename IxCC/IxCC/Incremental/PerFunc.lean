import IxCC.Incremental.Store
import IxCC.Anf.Convert
import IxCC.Anf.WellFormed
import IxCC.Lir.Opt.Driver
import IxCC.Lir.Opt.Producer
import IxCC.Xv.Select.Driver
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Validate.Check
import IxCC.Xv.WellFormed
import IxCC.Xv.Stacking.Run
import IxCC.Xv.ExternLower

/-!
# Per-Function & Per-Constant Incremental Compilation Passes (`IxCC.Incremental.PerFunc`)

Hardened untrusted producer-side incremental compilation stages backed by the
HMAC-authenticated, content-addressed `B2M16` cache (`IxCC.Incremental.Store`):

1. **Stage-1 Front-End / ANF Delta Cache (`anfConvertCached`):**
   Caches `Anf.Convert.global A gl` per constant keyed by `(Ixon constant B2M16 address,
   equation/table theorem B2M16 address, callee arities, canonical Lam.Global)`.
   Every cache hit is validated against the expected `(key, ps, result)` interface,
   codec bounds (`gdefFits`), and full ANF well-scopedness (`Anf.Exp.ws`).
2. **Stage-2 Per-Function `Lir.Opt` Cache (`runLirOptCached`):**
   Bit-for-bit equivalent to `Lir.Opt.runPar workers p deny`, caching per-function
   `runLocal`, `slowExitPass`, `mergeJumpPass`, `tailLoopPass`, `runLoopVersion`, and
   `runStripMine` keyed by input `Lir.Func`, compilation flags (including `denyHash` and
   `PassParams`), and callee ABI/call-summary dependencies.
   Every `.lirLocal`, `.lirLoopVersion`, and `.lirStripMine` cache hit carries its
   compressed `PlanCode` and is validated by the kernel-proved relational checker
   `Lir.Opt.checkFuncWithPlan` + `Lir.Opt.checkFuncWf` before acceptance; every
   `.lirSlowExit`, `.lirTailLoop`, and `.lirMergeJump` hit is validated by
   `funcIfaceEqB` + `checkFuncWf` + `(oddDispatchIdxs G).isNone`.
3. **Stage-3 Per-Function Back-End Cache (`runBackendPerFuncCached`):**
   Bit-for-bit equivalent to `Xv.Select.runFor` + `Xv.ExternLower.run` + `Xv.Alloc.runProducer` +
   `Xv.Stacking.produce`. Every cache hit is validated before acceptance via:
   - `checkXvFuncWf` (matching LIR interface + full `Xv.Func` shape, row, flag, protected-ctx,
     callee-arity, extern-arity, reachability, and SSA dominance checks),
   - kernel-proved `Xv.Validate.func` (register allocation soundness),
   - `Xv.Alloc.apply`, and
   - kernel-proved `Xv.Stacking.FrameLayout.check` + canonical `FrameLayout.produce` match.
   Any validation failure falls back transparently to `.corrupt` recomputation and self-heals
   the cache entry (never aborting the build on a poisoned cache entry).

All parallel stages cap worker threads at `maxWorkers := 256`, use deterministic LPT bucket
partitioning (`Lir.Opt.balanceBuckets`) over `IO.asTask`, and await every spawned task before
propagating any `IO.Error` (no detached threads).
-/

set_option autoImplicit false

namespace IxCC.Incremental.PerFunc

open IxCC.Lir (FunId Label VReg)
open IxCC.Incremental.Codec
open IxCC.Incremental.AnfCodec
open IxCC.Incremental.Key
open IxCC.Incremental.Store

/-- Hard upper bound on dedicated OS worker threads spawned by incremental parallel stages,
preventing `EAGAIN`/OOM when a caller passes an arbitrarily large `--workers` value. -/
def maxWorkers : Nat := 256

/-! ## Deterministic Parallel LPT IO Helpers -/

/-- Run `f workerTag i` for `i ∈ [0..n)` across up to `min (min workers maxWorkers) n`
LPT-balanced `IO.asTask` pools, returning results in exact `0..n-1` order plus
deterministically summed `StageStats`. Always awaits every spawned task before rethrowing
any `IO.Error`. -/
def parMapIdxIO {α : Type} [Inhabited α] (workers : Nat) (weight : Nat → Nat) (n : Nat)
    (f : Nat → Nat → IO (α × StageStats)) : IO (Array α × StageStats) := do
  if n == 0 then
    return (#[], {})
  let effWorkers := min workers maxWorkers
  if effWorkers ≤ 1 || n ≤ 1 then
    let mut out := Array.mkEmpty n
    let mut st : StageStats := {}
    for i in [0:n] do
      let (v, s) ← f 0 i
      out := out.push v
      st := st.add s
    return (out, st)
  else
    let w := min effWorkers n
    let buckets := Lir.Opt.balanceBuckets w n weight
    let mut tasks : Array (Task (Except IO.Error (Array (Nat × α × StageStats)))) :=
      Array.mkEmpty buckets.size
    for h : bIdx in [:buckets.size] do
      let idxs := buckets[bIdx]
      let t ← IO.asTask (prio := .dedicated) do
        let mut res := Array.mkEmpty idxs.size
        for i in idxs do
          let (v, s) ← f bIdx i
          res := res.push (i, v, s)
        return res
      tasks := tasks.push t
    let mut vals : Array α := Array.replicate n default
    let mut statsArr : Array StageStats := Array.replicate n {}
    let mut firstErr : Option IO.Error := none
    for t in tasks do
      match t.get with
      | .ok chunk =>
          if firstErr.isNone then
            for (i, v, s) in chunk do
              vals := vals.set! i v
              statsArr := statsArr.set! i s
      | .error e =>
          if firstErr.isNone then
            firstErr := some e
    if let some e := firstErr then
      throw e
    let st := statsArr.foldl (init := ({} : StageStats)) StageStats.add
    return (vals, st)

/-- Error-propagating (`Except ε α`) deterministic parallel LPT map over `0..n-1`.
Caps worker threads at `maxWorkers`, awaits every spawned task before propagating any
`IO.Error`, and reports the lowest-index `Except` error deterministically. -/
def parMapIdxIOE {ε α : Type} [Inhabited α] (workers : Nat) (weight : Nat → Nat) (n : Nat)
    (f : Nat → Nat → IO (Except ε (α × StageStats))) : IO (Except ε (Array α × StageStats)) := do
  if n == 0 then
    return .ok (#[], {})
  let effWorkers := min workers maxWorkers
  if effWorkers ≤ 1 || n ≤ 1 then
    let mut out := Array.mkEmpty n
    let mut st : StageStats := {}
    for i in [0:n] do
      match ← f 0 i with
      | .error e => return .error e
      | .ok (v, s) =>
          out := out.push v
          st := st.add s
    return .ok (out, st)
  else
    let w := min effWorkers n
    let buckets := Lir.Opt.balanceBuckets w n weight
    let mut tasks : Array (Task (Except IO.Error (Array (Nat × Except ε (α × StageStats))))) :=
      Array.mkEmpty buckets.size
    for h : bIdx in [:buckets.size] do
      let idxs := buckets[bIdx]
      let t ← IO.asTask (prio := .dedicated) do
        let mut res := Array.mkEmpty idxs.size
        for i in idxs do
          let r ← f bIdx i
          res := res.push (i, r)
        return res
      tasks := tasks.push t
    let mut results : Array (Option (Except ε (α × StageStats))) := Array.replicate n none
    let mut firstErr : Option IO.Error := none
    for t in tasks do
      match t.get with
      | .ok chunk =>
          if firstErr.isNone then
            for (i, r) in chunk do
              results := results.set! i (some r)
      | .error e =>
          if firstErr.isNone then
            firstErr := some e
    if let some e := firstErr then
      throw e
    let mut vals := Array.mkEmpty n
    let mut st : StageStats := {}
    for i in [0:n] do
      match results[i]? with
      | some (some (.ok (v, s))) =>
          vals := vals.push v
          st := st.add s
      | some (some (.error e)) =>
          return .error e
      | _ =>
          match ← f 0 i with
          | .error e => return .error e
          | .ok (v, s) =>
              vals := vals.push v
              st := st.add s
    return .ok (vals, st)

/-! ## Per-Hit Validation Helpers (`P1-1`) -/

private def outcomeCounts {α : Type} : ReadOutcome α → Nat × Nat
  | .corrupt => (1, 0)
  | .ioError _ => (0, 1)
  | _ => (0, 0)

/-- Build an `Anf.Sig` directly from a `Lam.Program` and its precomputed arity map `A`. -/
private def lamAnfSig (P : Lam.Program) (A : Anf.Convert.Arities) : Anf.Sig :=
  { size := P.size
    arity? := fun g => A.get? g
    ctorArity? := fun c => (P.ctors.find? (·.key == c)).map (·.arity) }

/-- Validate a decoded `.anfConst` cache hit before accepting it: checks exact interface match
with `gl`, codec round-trip bounds (`gdefFits`), and full ANF well-scopedness (`Anf.Exp.ws`). -/
def validAnfHit (sig : Anf.Sig) (gl : Lam.Global) (gd : Anf.GDef) : Bool :=
  let expectedPs := (Anf.Convert.telescope gl.body).1.map (·.2)
  gd.key == gl.key &&
    gd.ps == expectedPs &&
    gd.result == gl.result &&
    gdefFits gd &&
    gd.body.ws sig gd.ps.length []

/-- Build a cacheable `LirPlannedArtifact` carrying the compressed `PlanCode` witness for
`F → G` (verifying `pc.expand` reconstructs `pl` and fits within bounded LEB128 limits). -/
private def mkLirPlannedArtifact (F G : Lir.Func) (pl? : Option Lir.Opt.FuncPlan) :
    Option LirPlannedArtifact :=
  if G == F then
    if lirFuncFits G then some { func := G, plan? := none } else none
  else
    match pl? with
    | none => none
    | some pl =>
        let bound := Lir.Opt.planListBound F G
        let enc := Lir.Opt.encodePlan F pl
        let pc? : Option Lir.Opt.PlanCode :=
          if enc.expand bound == some pl then some enc
          else
            let lit := Lir.Opt.PlanCode.literal pl
            if lit.expand bound == some pl then some lit else none
        match pc? with
        | none => none
        | some pc =>
            let art : LirPlannedArtifact := { func := G, plan? := some pc }
            if lirPlannedFits art then some art else none

/-- Validate a decoded `.lirLocal` / `.lirLoopVersion` / `.lirStripMine` cache hit using
`Lir.Opt.funcIfaceEqB`, `Lir.Opt.checkFuncWf`, and the **kernel-proved** relational simulation
checker `Lir.Opt.checkFuncWithPlan` against the expanded `PlanCode`. -/
def validLirPlannedHit (p : Lir.Program) (fi : FunId) (F : Lir.Func)
    (art : LirPlannedArtifact) : Bool :=
  if art.func == F then
    true
  else
    match art.plan? with
    | none => false
    | some pc =>
        if !Lir.Opt.funcIfaceEqB F art.func then false
        else
          match pc.expand (Lir.Opt.planListBound F art.func) with
          | none => false
          | some pl =>
              let cand : Lir.Program := { p with funcs := p.funcs.set! fi art.func }
              Lir.Opt.checkFuncWf cand fi && Lir.Opt.checkFuncWithPlan F art.func pl

/-- Validate a decoded `.lirSlowExit` / `.lirTailLoop` / `.lirMergeJump` cache hit before
splicing into `p`: checks interface match, full LIR shape & SSA dominance (`checkFuncWf`),
and purity invariant (`(oddDispatchIdxs G).isNone`). -/
def validLirFuncHit (p : Lir.Program) (fi : FunId) (F G : Lir.Func) : Bool :=
  if G == F then
    true
  else
    let cand : Lir.Program := { p with funcs := p.funcs.set! fi G }
    Lir.Opt.funcIfaceEqB F G &&
      Lir.Opt.checkFuncWf cand fi &&
      (Lir.Opt.oddDispatchIdxs G).isNone

/-- Per-function `Xv.Func VReg` well-formedness & interface check mirroring `Xv.Func.checkShape`
and `Xv.Func.checkSsa` against the caller's `Lir.Program` callee interfaces and `externs`. -/
def checkXvFuncWf (lir : Lir.Program) (externs : Array X86.ExternBlob)
    (fi : FunId) (f : Lir.Func) (xf : Xv.Func VReg) : Bool := Id.run do
  if xf.name != f.name || xf.params != f.params ||
      xf.results != f.results || xf.conv != f.conv then
    return false
  let n := xf.blocks.size
  if n == 0 then return false
  if !xf.blocks[0]!.params.isEmpty then return false
  let preds := xf.skeleton.predCounts
  for h : b in [:n] do
    let block := xf.blocks[b]
    let edges := block.term.edges
    for e in edges do
      match xf.blocks[e.target]? with
      | none => return false
      | some target =>
          if e.target == 0 then return false
          if e.args.length != target.params.length then return false
          if edges.length ≥ 2 && preds[e.target]! ≥ 2 then return false
    for h : i in [:block.body.size] do
      let inst := block.body[i]
      if !inst.check.toBool then return false
      if let .call g args rets := inst then
        match lir.funcs[g]? with
        | none => return false
        | some callee =>
            if args.length != callee.params.length || rets.length != callee.results then
              return false
      if let .externCall id args rets := inst then
        match externs[id]? with
        | none => return false
        | some blob =>
            if !blob.wellFormed || args.length != blob.arity || rets.length != blob.results then
              return false
    if !block.term.check.toBool then return false
    match block.term with
    | .ret vs =>
        if vs.length != xf.results then return false
    | .tail g args =>
        match lir.funcs[g]? with
        | none => return false
        | some callee =>
            if args.length != callee.params.length || callee.results != xf.results then
              return false
    | _ => pure ()
  return (xf.checkSsa fi).toBool

/-- Validate an `Alloc.Output` + `FrameLayout` pair against `xf` using the **kernel-proved**
register allocation validator (`Xv.Validate.func`), `Xv.Alloc.apply`, and the **kernel-proved**
frame layout validator (`Xv.Stacking.FrameLayout.check`) + canonical `produce` check.
Returns `some xl` iff every check passes; `none` rejects the cache hit cleanly. -/
def validateAllocAndFrame (env : Xv.Xl.Env) (externs : Array X86.ExternBlob)
    (fi : FunId) (xf : Xv.Func VReg) (alloc : Xv.Alloc.Output)
    (frame : Xv.Stacking.FrameLayout) : Option (Xv.Func Xv.Loc) :=
  match Xv.Validate.func env fi xf alloc externs with
  | .error _ => none
  | .ok () =>
      match Xv.Alloc.apply xf alloc with
      | .error _ => none
      | .ok xl =>
          let facts := xl.facts
          if Xv.Stacking.FrameLayout.check facts frame &&
              frame == Xv.Stacking.FrameLayout.produce facts then
            some xl
          else
            none

/-! ## Stage-1 Front-End / ANF Per-Constant Delta Cache -/

/-- Cached per-constant ANF lowering (`Lam.Program → Anf.Program`), 100% bit-identical to
`Anf.convert P`. Each global `(g, gl)` is keyed by `Key.anfConstKey` binding its `Ixon`
constant `B2M16` address, equation/table binding `B2M16` address, referenced callee arities,
and canonical `Lam.Global`. Every cache hit is validated with `validAnfHit` (`Anf.Exp.ws` +
interface match + `gdefFits`); invalid/corrupt hits transparently recompute and self-heal. -/
def anfConvertCached (store? : Option CacheConfig) (flags : CompileFlags) (workers : Nat)
    (src : Src.Program) (P : Lam.Program) : IO (Except String (Anf.Program × StageStats)) := do
  let t0 ← IO.monoMsNow
  unless Lam.modesOk P do
    return .error "convert: the Lam program is not ModesOk"
  unless P.roots.all (Anf.Convert.rootStrict P) do
    return .error "convert-root-name: a root has by-name parameters"
  unless (List.range P.size).all (fun g => (P.global? g).isSome) do
    return .error "convert-dense: a global id below the size has no global"
  let preparedStore? ← match store? with
    | none => pure none
    | some cfg => some <$> prepareCache cfg
  let A := Anf.Convert.arities P
  let sig := lamAnfSig P A
  let glArr := P.globalList.toArray
  let weight := fun i =>
    match glArr[i]? with
    | some (_, gl) => gl.body.nodes + 1
    | none => 1
  match ← parMapIdxIOE workers weight glArr.size fun wTag i => do
    let (g, gl) := glArr[i]!
    match preparedStore? with
    | none =>
        match (Anf.Convert.global A gl).mapError (s!"global {g}: " ++ ·) with
        | .error e => return .error e
        | .ok gd => return .ok ((g, gd), { misses := 1 })
    | some cfg =>
        let key := anfConstKey flags src A gl
        let outcome ← readEntry cfg .anfConst key decodeAnfGDef
        match outcome with
        | .hit gd =>
            if validAnfHit sig gl gd then
              return .ok ((g, gd), { hits := 1 })
            else
              match (Anf.Convert.global A gl).mapError (s!"global {g}: " ++ ·) with
              | .error e => return .error e
              | .ok gdFresh =>
                  let wrote ← if validAnfHit sig gl gdFresh then
                      writeEntry cfg .anfConst key (encodeAnfGDef gdFresh) wTag
                    else pure false
                  return .ok ((g, gdFresh),
                    { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
        | other =>
            let (corr, ioErr) := outcomeCounts other
            match (Anf.Convert.global A gl).mapError (s!"global {g}: " ++ ·) with
            | .error e => return .error e
            | .ok gd =>
                let wrote ← if validAnfHit sig gl gd then
                    writeEntry cfg .anfConst key (encodeAnfGDef gd) wTag
                  else pure false
                return .ok ((g, gd),
                  { misses := 1, corrupt := corr, ioErrors := ioErr,
                    writes := if wrote then 1 else 0 })
  with
  | .error e => return .error e
  | .ok (gsArr, st) =>
      let dt := (← IO.monoMsNow) - t0
      let prog : Anf.Program :=
        { globals := Src.NatMap.ofList gsArr.toList, size := P.size, roots := P.roots,
          ctors := P.ctors, known := P.known }
      return .ok (prog, { st with wallMs := dt })

/-! ## Stage-2 Per-Function `Lir.Opt` Cache -/

/-- Cached per-function `Lir.Opt.runLocal`, 100% bit-identical to `Lir.Opt.runLocalPar`.
Every cache hit is validated by `Lir.Opt.checkFuncWithPlan` + `Lir.Opt.checkFuncWf`. -/
def runLocalCached (store? : Option CacheConfig) (flags : CompileFlags) (workers : Nat)
    (p : Lir.Program) : IO (Lir.Program × StageStats) := do
  let t0 ← IO.monoMsNow
  match store? with
  | none =>
      let q := Lir.Opt.runLocalPar workers p
      return (q, { wallMs := (← IO.monoMsNow) - t0 })
  | some cfg =>
      let cfg ← prepareCache cfg
      let (funcs, st) ← parMapIdxIO workers (Lir.Opt.funcWeight p) p.funcs.size fun wTag fi => do
        let F := p.funcs[fi]!
        if Lir.Opt.isTrivialStub F || F.blocks.size > Lir.Opt.maxLocalOptBlocks then
          return (F, {})
        let key := lirLocalKey flags p F
        let outcome ← readEntry cfg .lirLocal key decodeLirPlanned
        match outcome with
        | .hit art =>
            if validLirPlannedHit p fi F art then
              return (art.func, { hits := 1 })
            else
              let (G, pl?) := Lir.Opt.localOptPair p fi
              let wrote ← match mkLirPlannedArtifact F G pl? with
                | some freshArt => writeEntry cfg .lirLocal key (encodeLirPlanned freshArt) wTag
                | none => pure false
              return (G, { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
        | other =>
            let (corr, ioErr) := outcomeCounts other
            let (G, pl?) := Lir.Opt.localOptPair p fi
            let wrote ← match mkLirPlannedArtifact F G pl? with
              | some freshArt => writeEntry cfg .lirLocal key (encodeLirPlanned freshArt) wTag
              | none => pure false
            return (G, { misses := 1, corrupt := corr, ioErrors := ioErr,
                         writes := if wrote then 1 else 0 })
      return ({ p with funcs }, { st with wallMs := (← IO.monoMsNow) - t0 })

/-- Compute `mergeJumpAtWithSums` at `fi` while reporting whether every intermediate function
remained free of `oddDispatchIdxs` (guaranteeing `refreshSums` was a pure no-op and the result
depends solely on `(F, calleeIfacesOf p F, calleeSumsOf sums F)`). -/
private def mergeJumpAtTrackPure (p : Lir.Program) (sums : Array (Option Lir.Opt.CallSummary))
    (fi : FunId) : Lir.Program × Array (Option Lir.Opt.CallSummary) × Bool :=
  match p.funcs[fi]? with
  | none => (p, sums, false)
  | some F =>
      let q0 := Lir.Opt.mergeJumpFuncLoop Lir.Opt.mergeJumpFuel p fi
      if q0 == p then (p, sums, (Lir.Opt.oddDispatchIdxs F).isNone)
      else
        let q1 := if Lir.Opt.checkFuncWf q0 fi then q0 else Lir.Opt.splitCriticalEdgesAt q0 fi
        let q1F := q1.funcs[fi]?.getD F
        let pure1 := (Lir.Opt.oddDispatchIdxs F).isNone && (Lir.Opt.oddDispatchIdxs q1F).isNone
        let sums1 := Lir.Opt.refreshSums p q1 sums fi
        let q2 := Lir.Opt.runLocalAtWithSums q1 fi sums1
        let q3 := Lir.Opt.mergeJumpOnlyAt q2 fi
        if Lir.Opt.checkFuncWf q3 fi then
          let q3F := q3.funcs[fi]?.getD F
          let pureFinal := pure1 && (Lir.Opt.oddDispatchIdxs q3F).isNone
          (q3, Lir.Opt.refreshSums p q3 sums fi, pureFinal)
        else (p, sums, pure1)

/-- Compute `slowExitStepWithSums` at `fi` while tracking whether every intermediate function
remained free of `oddDispatchIdxs`. -/
private def slowExitStepTrackPure (p : Lir.Program) (sums : Array (Option Lir.Opt.CallSummary))
    (fi : FunId) : Lir.Program × Array (Option Lir.Opt.CallSummary) × Bool :=
  match p.funcs[fi]? with
  | none => (p, sums, false)
  | some F =>
      match Lir.Opt.slowExitAt p fi with
      | none => (p, sums, (Lir.Opt.oddDispatchIdxs F).isNone)
      | some q =>
          let qF := q.funcs[fi]?.getD F
          let pure1 := (Lir.Opt.oddDispatchIdxs F).isNone && (Lir.Opt.oddDispatchIdxs qF).isNone
          let sums1 := Lir.Opt.refreshSums p q sums fi
          let q1 := Lir.Opt.runLocalAtWithSums q fi sums1
          if q1 == q then (p, sums, pure1)
          else
            let q1F := q1.funcs[fi]?.getD F
            let pure2 := pure1 && (Lir.Opt.oddDispatchIdxs q1F).isNone
            let sums2 := Lir.Opt.refreshSums q q1 sums1 fi
            let (r, sums3, pure3) := mergeJumpAtTrackPure q1 sums2 fi
            if Lir.Opt.hotCostAt r fi < Lir.Opt.hotCostAt p fi then
              (r, sums3, pure2 && pure3)
            else
              (p, sums, pure2 && pure3)

/-- Compute `tailLoopAtWithSums` at `fi` while tracking whether every intermediate function
remained free of `oddDispatchIdxs`. -/
private def tailLoopAtTrackPure (p : Lir.Program) (sums : Array (Option Lir.Opt.CallSummary))
    (fi : FunId) : Lir.Program × Array (Option Lir.Opt.CallSummary) × Bool :=
  match p.funcs[fi]? with
  | none => (p, sums, false)
  | some F =>
      if Lir.Opt.isTrivialStub F || 2 * F.blocks.size > Lir.Opt.maxLocalOptBlocks then
        (p, sums, false)
      else match Lir.Opt.tailLoopFunc F fi with
      | none => (p, sums, false)
      | some G =>
          let cand : Lir.Program := { p with funcs := p.funcs.set! fi G }
          if Lir.Opt.checkFuncWf cand fi &&
              Lir.Opt.checkFuncWithPlan F G (Lir.Opt.inferFuncPlan F G) #[] (some fi) then
            let pure1 := (Lir.Opt.oddDispatchIdxs F).isNone && (Lir.Opt.oddDispatchIdxs G).isNone
            let sums1 := Lir.Opt.refreshSums p cand sums fi
            let q1 := Lir.Opt.runLocalAtWithSums cand fi sums1
            let q1F := q1.funcs[fi]?.getD F
            let pure2 := pure1 && (Lir.Opt.oddDispatchIdxs q1F).isNone
            let sums2 := Lir.Opt.refreshSums cand q1 sums1 fi
            let (r, sums3, pure3) := mergeJumpAtTrackPure q1 sums2 fi
            (r, sums3, pure2 && pure3)
          else (p, sums, (Lir.Opt.oddDispatchIdxs F).isNone)

/-- Cached speculative parallel `slowExitPassWithSums`, 100% bit-identical to
`Lir.Opt.slowExitPassParWithSums` / `Lir.Opt.slowExitPassWithSums`. Every cache hit is
validated with `validLirFuncHit` before splicing into `curP`. -/
def slowExitPassCached (cfg : CacheConfig) (flags : CompileFlags) (workers : Nat)
    (fis : List FunId) (p : Lir.Program) (sums : Array (Option Lir.Opt.CallSummary)) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × StageStats) := do
  let candFis : Array FunId := (fis.filter fun fi =>
    match p.funcs[fi]? with
    | some F =>
        !Lir.Opt.isTrivialStub F && F.blocks.size ≤ Lir.Opt.maxLocalOptBlocks &&
          (Lir.Opt.slowExitFunc F).isSome
    | none => false).toArray
  if candFis.isEmpty then
    return (p, sums, {})
  let effWorkers := min workers maxWorkers
  if effWorkers ≤ 1 || candFis.size ≤ 1 then
    let mut curP := p
    let mut curSums := sums
    let mut st : StageStats := {}
    for fi in fis do
      match curP.funcs[fi]? with
      | none => pure ()
      | some F =>
          if Lir.Opt.isTrivialStub F || F.blocks.size > Lir.Opt.maxLocalOptBlocks ||
              (Lir.Opt.slowExitFunc F).isNone then
            pure ()
          else if (Lir.Opt.oddDispatchIdxs F).isSome then
            let (p', s') := Lir.Opt.slowExitStepWithSums curP curSums fi
            curP := p'
            curSums := s'
          else
            let key := lirSlowExitKey flags curP F curSums
            let outcome ← readEntry cfg .lirSlowExit key decodeLirFunc
            match outcome with
            | .hit G =>
                if validLirFuncHit curP fi F G then
                  let p' : Lir.Program := if G == F then curP else { curP with funcs := curP.funcs.set! fi G }
                  curSums := Lir.Opt.refreshSums curP p' curSums fi
                  curP := p'
                  st := st.add { hits := 1 }
                else
                  let (p', s', isPure) := slowExitStepTrackPure curP curSums fi
                  let wrote ← match p'.funcs[fi]? with
                    | some G' =>
                        if isPure && lirFuncFits G' && validLirFuncHit curP fi F G' then
                          writeEntry cfg .lirSlowExit key (encodeLirFunc G') 0
                        else pure false
                    | none => pure false
                  curP := p'
                  curSums := s'
                  st := st.add { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 }
            | other =>
                let (corr, ioErr) := outcomeCounts other
                let (p', s', isPure) := slowExitStepTrackPure curP curSums fi
                let wrote ← match p'.funcs[fi]? with
                  | some G =>
                      if isPure && lirFuncFits G && validLirFuncHit curP fi F G then
                        writeEntry cfg .lirSlowExit key (encodeLirFunc G) 0
                      else pure false
                  | none => pure false
                curP := p'
                curSums := s'
                st := st.add { misses := 1, corrupt := corr, ioErrors := ioErr,
                               writes := if wrote then 1 else 0 }
    return (curP, curSums, st)
  else
    let (computed, stPre) ← parMapIdxIO effWorkers
        (fun k => Lir.Opt.funcWeight p (candFis[k]?.getD 0)) candFis.size fun wTag k => do
      let fi := candFis[k]!
      match p.funcs[fi]? with
      | none => return ((fi, (none : Option Lir.Func)), ({} : StageStats))
      | some F =>
          if (Lir.Opt.oddDispatchIdxs F).isSome then
            let (q, _) := Lir.Opt.slowExitStepWithSums p sums fi
            return ((fi, q.funcs[fi]?), {})
          else
            let key := lirSlowExitKey flags p F sums
            let outcome ← readEntry cfg .lirSlowExit key decodeLirFunc
            match outcome with
            | .hit G =>
                if validLirFuncHit p fi F G then
                  return ((fi, some G), { hits := 1 })
                else
                  let (q, _, isPure) := slowExitStepTrackPure p sums fi
                  let g? := q.funcs[fi]?
                  let wrote ← match g? with
                    | some G' =>
                        if isPure && lirFuncFits G' && validLirFuncHit p fi F G' then
                          writeEntry cfg .lirSlowExit key (encodeLirFunc G') wTag
                        else pure false
                    | none => pure false
                  return ((fi, g?), { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
            | other =>
                let (corr, ioErr) := outcomeCounts other
                let (q, _, isPure) := slowExitStepTrackPure p sums fi
                let g? := q.funcs[fi]?
                let wrote ← match g? with
                  | some G =>
                      if isPure && lirFuncFits G && validLirFuncHit p fi F G then
                        writeEntry cfg .lirSlowExit key (encodeLirFunc G) wTag
                      else pure false
                  | none => pure false
                return ((fi, g?), { misses := 1, corrupt := corr, ioErrors := ioErr,
                                    writes := if wrote then 1 else 0 })
    let spec : Array (Option Lir.Func) :=
      computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, g?) =>
        match g? with
        | some G => acc.set! fi (some G)
        | none => acc
    let mut curP := p
    let mut curSums := sums
    let mut sumsClean := true
    let mut ifaceClean := true
    let mut st := stPre
    for fi in fis do
      match curP.funcs[fi]? with
      | none => pure ()
      | some F =>
          if Lir.Opt.isTrivialStub F || F.blocks.size > Lir.Opt.maxLocalOptBlocks ||
              (Lir.Opt.slowExitFunc F).isNone then
            pure ()
          else if sumsClean && ifaceClean && fi < p.funcs.size && curP.funcs[fi]? == p.funcs[fi]? then
            match spec[fi]? with
            | some (some G) =>
                let p' : Lir.Program := if G == F then curP else { curP with funcs := curP.funcs.set! fi G }
                let ifOk := Lir.Opt.funcIfaceEqB F G
                let sumOk := (G == F) ||
                  ((Lir.Opt.oddDispatchIdxs F).isNone && (Lir.Opt.oddDispatchIdxs G).isNone)
                curSums := if sumOk then curSums else Lir.Opt.localSums p'
                curP := p'
                sumsClean := sumOk
                ifaceClean := ifOk
            | _ =>
                let (p', s') := Lir.Opt.slowExitStepWithSums curP curSums fi
                curP := p'
                curSums := s'
                sumsClean := false
                ifaceClean := false
          else
            if (Lir.Opt.oddDispatchIdxs F).isSome then
              let (p', s') := Lir.Opt.slowExitStepWithSums curP curSums fi
              curP := p'
              curSums := s'
            else
              let key := lirSlowExitKey flags curP F curSums
              let outcome ← readEntry cfg .lirSlowExit key decodeLirFunc
              match outcome with
              | .hit G =>
                  if validLirFuncHit curP fi F G then
                    let p' : Lir.Program := if G == F then curP else { curP with funcs := curP.funcs.set! fi G }
                    curSums := Lir.Opt.refreshSums curP p' curSums fi
                    curP := p'
                    st := st.add { hits := 1 }
                  else
                    let (p', s', isPure) := slowExitStepTrackPure curP curSums fi
                    let wrote ← match p'.funcs[fi]? with
                      | some G' =>
                          if isPure && lirFuncFits G' && validLirFuncHit curP fi F G' then
                            writeEntry cfg .lirSlowExit key (encodeLirFunc G') 0
                          else pure false
                      | none => pure false
                    curP := p'
                    curSums := s'
                    st := st.add { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 }
              | other =>
                  let (corr, ioErr) := outcomeCounts other
                  let (p', s', isPure) := slowExitStepTrackPure curP curSums fi
                  let wrote ← match p'.funcs[fi]? with
                    | some G =>
                        if isPure && lirFuncFits G && validLirFuncHit curP fi F G then
                          writeEntry cfg .lirSlowExit key (encodeLirFunc G) 0
                        else pure false
                    | none => pure false
                  curP := p'
                  curSums := s'
                  st := st.add { misses := 1, corrupt := corr, ioErrors := ioErr,
                                 writes := if wrote then 1 else 0 }
            sumsClean := false
            ifaceClean := false
    return (curP, curSums, st)

/-- Cached speculative parallel `tailLoopPassWithSums`, 100% bit-identical to
`Lir.Opt.tailLoopPassParWithSums` / `Lir.Opt.tailLoopPassWithSums`. Every cache hit is
validated with `validLirFuncHit` before splicing into `curP`. -/
def tailLoopPassCached (cfg : CacheConfig) (flags : CompileFlags) (workers : Nat)
    (fis : List FunId) (p : Lir.Program) (sums : Array (Option Lir.Opt.CallSummary)) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × StageStats) := do
  let candFis : Array FunId := (fis.filter fun fi =>
    match p.funcs[fi]? with
    | some F =>
        !Lir.Opt.isTrivialStub F && 2 * F.blocks.size ≤ Lir.Opt.maxLocalOptBlocks &&
          (Lir.Opt.tailLoopFunc F fi).isSome
    | none => false).toArray
  if candFis.isEmpty then
    return (p, sums, {})
  let effWorkers := min workers maxWorkers
  if effWorkers ≤ 1 || candFis.size ≤ 1 then
    let mut curP := p
    let mut curSums := sums
    let mut st : StageStats := {}
    for fi in fis do
      match curP.funcs[fi]? with
      | none => pure ()
      | some F =>
          if Lir.Opt.isTrivialStub F || 2 * F.blocks.size > Lir.Opt.maxLocalOptBlocks ||
              (Lir.Opt.tailLoopFunc F fi).isNone then
            pure ()
          else if (Lir.Opt.oddDispatchIdxs F).isSome then
            let (p', s') := Lir.Opt.tailLoopAtWithSums curP curSums fi
            curP := p'
            curSums := s'
          else
            let key := lirTailLoopKey flags curP fi F curSums
            let outcome ← readEntry cfg .lirTailLoop key decodeLirFunc
            match outcome with
            | .hit G =>
                if validLirFuncHit curP fi F G then
                  let p' : Lir.Program := if G == F then curP else { curP with funcs := curP.funcs.set! fi G }
                  curSums := Lir.Opt.refreshSums curP p' curSums fi
                  curP := p'
                  st := st.add { hits := 1 }
                else
                  let (p', s', isPure) := tailLoopAtTrackPure curP curSums fi
                  let wrote ← match p'.funcs[fi]? with
                    | some G' =>
                        if isPure && lirFuncFits G' && validLirFuncHit curP fi F G' then
                          writeEntry cfg .lirTailLoop key (encodeLirFunc G') 0
                        else pure false
                    | none => pure false
                  curP := p'
                  curSums := s'
                  st := st.add { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 }
            | other =>
                let (corr, ioErr) := outcomeCounts other
                let (p', s', isPure) := tailLoopAtTrackPure curP curSums fi
                let wrote ← match p'.funcs[fi]? with
                  | some G =>
                      if isPure && lirFuncFits G && validLirFuncHit curP fi F G then
                        writeEntry cfg .lirTailLoop key (encodeLirFunc G) 0
                      else pure false
                  | none => pure false
                curP := p'
                curSums := s'
                st := st.add { misses := 1, corrupt := corr, ioErrors := ioErr,
                               writes := if wrote then 1 else 0 }
    return (curP, curSums, st)
  else
    let (computed, stPre) ← parMapIdxIO effWorkers
        (fun k => Lir.Opt.funcWeight p (candFis[k]?.getD 0)) candFis.size fun wTag k => do
      let fi := candFis[k]!
      match p.funcs[fi]? with
      | none => return ((fi, (none : Option Lir.Func)), ({} : StageStats))
      | some F =>
          if (Lir.Opt.oddDispatchIdxs F).isSome then
            let (q, _) := Lir.Opt.tailLoopAtWithSums p sums fi
            return ((fi, q.funcs[fi]?), {})
          else
            let key := lirTailLoopKey flags p fi F sums
            let outcome ← readEntry cfg .lirTailLoop key decodeLirFunc
            match outcome with
            | .hit G =>
                if validLirFuncHit p fi F G then
                  return ((fi, some G), { hits := 1 })
                else
                  let (q, _, isPure) := tailLoopAtTrackPure p sums fi
                  let g? := q.funcs[fi]?
                  let wrote ← match g? with
                    | some G' =>
                        if isPure && lirFuncFits G' && validLirFuncHit p fi F G' then
                          writeEntry cfg .lirTailLoop key (encodeLirFunc G') wTag
                        else pure false
                    | none => pure false
                  return ((fi, g?), { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
            | other =>
                let (corr, ioErr) := outcomeCounts other
                let (q, _, isPure) := tailLoopAtTrackPure p sums fi
                let g? := q.funcs[fi]?
                let wrote ← match g? with
                  | some G =>
                      if isPure && lirFuncFits G && validLirFuncHit p fi F G then
                        writeEntry cfg .lirTailLoop key (encodeLirFunc G) wTag
                      else pure false
                  | none => pure false
                return ((fi, g?), { misses := 1, corrupt := corr, ioErrors := ioErr,
                                    writes := if wrote then 1 else 0 })
    let spec : Array (Option Lir.Func) :=
      computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, g?) =>
        match g? with
        | some G => acc.set! fi (some G)
        | none => acc
    let mut curP := p
    let mut curSums := sums
    let mut sumsClean := true
    let mut ifaceClean := true
    let mut st := stPre
    for fi in fis do
      match curP.funcs[fi]? with
      | none => pure ()
      | some F =>
          if Lir.Opt.isTrivialStub F || 2 * F.blocks.size > Lir.Opt.maxLocalOptBlocks ||
              (Lir.Opt.tailLoopFunc F fi).isNone then
            pure ()
          else if sumsClean && ifaceClean && fi < p.funcs.size && curP.funcs[fi]? == p.funcs[fi]? then
            match spec[fi]? with
            | some (some G) =>
                let p' : Lir.Program := if G == F then curP else { curP with funcs := curP.funcs.set! fi G }
                let ifOk := Lir.Opt.funcIfaceEqB F G
                let sumOk := (G == F) ||
                  ((Lir.Opt.oddDispatchIdxs F).isNone && (Lir.Opt.oddDispatchIdxs G).isNone)
                curSums := if sumOk then curSums else Lir.Opt.localSums p'
                curP := p'
                sumsClean := sumOk
                ifaceClean := ifOk
            | _ =>
                let (p', s') := Lir.Opt.tailLoopAtWithSums curP curSums fi
                curP := p'
                curSums := s'
                sumsClean := false
                ifaceClean := false
          else
            if (Lir.Opt.oddDispatchIdxs F).isSome then
              let (p', s') := Lir.Opt.tailLoopAtWithSums curP curSums fi
              curP := p'
              curSums := s'
            else
              let key := lirTailLoopKey flags curP fi F curSums
              let outcome ← readEntry cfg .lirTailLoop key decodeLirFunc
              match outcome with
              | .hit G =>
                  if validLirFuncHit curP fi F G then
                    let p' : Lir.Program := if G == F then curP else { curP with funcs := curP.funcs.set! fi G }
                    curSums := Lir.Opt.refreshSums curP p' curSums fi
                    curP := p'
                    st := st.add { hits := 1 }
                  else
                    let (p', s', isPure) := tailLoopAtTrackPure curP curSums fi
                    let wrote ← match p'.funcs[fi]? with
                      | some G' =>
                          if isPure && lirFuncFits G' && validLirFuncHit curP fi F G' then
                            writeEntry cfg .lirTailLoop key (encodeLirFunc G') 0
                          else pure false
                      | none => pure false
                    curP := p'
                    curSums := s'
                    st := st.add { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 }
              | other =>
                  let (corr, ioErr) := outcomeCounts other
                  let (p', s', isPure) := tailLoopAtTrackPure curP curSums fi
                  let wrote ← match p'.funcs[fi]? with
                    | some G =>
                        if isPure && lirFuncFits G && validLirFuncHit curP fi F G then
                          writeEntry cfg .lirTailLoop key (encodeLirFunc G) 0
                        else pure false
                    | none => pure false
                  curP := p'
                  curSums := s'
                  st := st.add { misses := 1, corrupt := corr, ioErrors := ioErr,
                                 writes := if wrote then 1 else 0 }
            sumsClean := false
            ifaceClean := false
    return (curP, curSums, st)

/-- Cached speculative parallel `mergeJumpPassLoopParWithSums`, 100% bit-identical to
`Lir.Opt.mergeJumpPassLoopParWithSums`. Every cache hit is validated with `validLirFuncHit`. -/
def mergeJumpPassCached (cfg : CacheConfig) (flags : CompileFlags)
    (workers fuel : Nat) (doneFns : Src.NatSet) (p : Lir.Program)
    (sums : Array (Option Lir.Opt.CallSummary)) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × StageStats) := do
  let order := Lir.Opt.hotFuncOrder p.funcs
  if fuel == 0 || p.funcs.size == 0 then
    return (p, sums, {})
  let fis : Array FunId := ((order.filter fun fi =>
    !doneFns.contains fi &&
      match p.funcs[fi]? with
      | some F => F.blocks.size ≤ 6000 && (Lir.Opt.findMergeJumpSiteDriver F).isSome
      | none => false).take fuel).toArray
  if fis.isEmpty then
    return (p, sums, {})
  let (computed, stPre) ← parMapIdxIO workers
      (fun k => Lir.Opt.funcWeight p (fis[k]?.getD 0)) fis.size fun wTag k => do
    let fi := fis[k]!
    match p.funcs[fi]? with
    | none => return ((fi, (none : Option Lir.Func)), ({} : StageStats))
    | some F =>
        if (Lir.Opt.oddDispatchIdxs F).isSome then
          let (q, _) := Lir.Opt.mergeJumpAtWithSums p sums fi
          return ((fi, q.funcs[fi]?), {})
        else
          let key := lirMergeJumpKey flags p F sums
          let outcome ← readEntry cfg .lirMergeJump key decodeLirFunc
          match outcome with
          | .hit G =>
              if validLirFuncHit p fi F G then
                return ((fi, some G), { hits := 1 })
              else
                let (q, _, isPure) := mergeJumpAtTrackPure p sums fi
                let g? := q.funcs[fi]?
                let wrote ← match g? with
                  | some G' =>
                      if isPure && lirFuncFits G' && validLirFuncHit p fi F G' then
                        writeEntry cfg .lirMergeJump key (encodeLirFunc G') wTag
                      else pure false
                  | none => pure false
                return ((fi, g?), { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
          | other =>
              let (corr, ioErr) := outcomeCounts other
              let (q, _, isPure) := mergeJumpAtTrackPure p sums fi
              let g? := q.funcs[fi]?
              let wrote ← match g? with
                | some G =>
                    if isPure && lirFuncFits G && validLirFuncHit p fi F G then
                      writeEntry cfg .lirMergeJump key (encodeLirFunc G) wTag
                    else pure false
                | none => pure false
              return ((fi, g?), { misses := 1, corrupt := corr, ioErrors := ioErr,
                                  writes := if wrote then 1 else 0 })
  let spec : Array (Option Lir.Func) :=
    computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, g?) =>
      match g? with
      | some G => acc.set! fi (some G)
      | none => acc
  -- Replay in exact `order` order matching `mergeJumpOrderReplay`
  let mut remFuel := fuel
  let mut done := doneFns
  let mut q := p
  let mut curSums := sums
  let mut sumsClean := true
  let mut ifaceClean := true
  let mut st := stPre
  for fi in order do
    if remFuel == 0 then break
    if done.contains fi then continue
    match q.funcs[fi]? with
    | none => continue
    | some F =>
        if F.blocks.size ≤ 6000 && (Lir.Opt.findMergeJumpSiteDriver F).isSome then
          remFuel := remFuel - 1
          done := done.insert fi
          if sumsClean && ifaceClean && fi < p.funcs.size && q.funcs[fi]? == p.funcs[fi]? then
            match spec[fi]? with
            | some (some G) =>
                let q' : Lir.Program := { q with funcs := q.funcs.set! fi G }
                let ifOk := Lir.Opt.funcIfaceEqB F G
                let sumOk := (G == F) ||
                  ((Lir.Opt.oddDispatchIdxs F).isNone && (Lir.Opt.oddDispatchIdxs G).isNone)
                curSums := if sumOk then curSums else Lir.Opt.localSums q'
                q := q'
                sumsClean := sumOk
                ifaceClean := ifOk
            | _ =>
                let (q', s') := Lir.Opt.mergeJumpAtWithSums q curSums fi
                q := q'
                curSums := s'
                sumsClean := false
                ifaceClean := false
          else
            -- Fallback if an earlier step invalidated `sumsClean` or `ifaceClean`
            if (Lir.Opt.oddDispatchIdxs F).isSome then
              let (q', s') := Lir.Opt.mergeJumpAtWithSums q curSums fi
              q := q'
              curSums := s'
            else
              let key := lirMergeJumpKey flags q F curSums
              let outcome ← readEntry cfg .lirMergeJump key decodeLirFunc
              match outcome with
              | .hit G =>
                  if validLirFuncHit q fi F G then
                    let q' : Lir.Program := { q with funcs := q.funcs.set! fi G }
                    curSums := Lir.Opt.refreshSums q q' curSums fi
                    q := q'
                    st := st.add { hits := 1 }
                  else
                    let (q', s', isPure) := mergeJumpAtTrackPure q curSums fi
                    let wrote ← match q'.funcs[fi]? with
                      | some G' =>
                          if isPure && lirFuncFits G' && validLirFuncHit q fi F G' then
                            writeEntry cfg .lirMergeJump key (encodeLirFunc G') 0
                          else pure false
                      | none => pure false
                    q := q'
                    curSums := s'
                    st := st.add { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 }
              | other =>
                  let (corr, ioErr) := outcomeCounts other
                  let (q', s', isPure) := mergeJumpAtTrackPure q curSums fi
                  let wrote ← match q'.funcs[fi]? with
                    | some G =>
                        if isPure && lirFuncFits G && validLirFuncHit q fi F G then
                          writeEntry cfg .lirMergeJump key (encodeLirFunc G) 0
                        else pure false
                    | none => pure false
                  q := q'
                  curSums := s'
                  st := st.add { misses := 1, corrupt := corr, ioErrors := ioErr,
                                 writes := if wrote then 1 else 0 }
            sumsClean := false
            ifaceClean := false
  return (q, curSums, st)

/-- Cached per-function `Lir.Opt.runLoopVersion`, 100% bit-identical to `runLoopVersionPar`.
Every cache hit is validated by `Lir.Opt.checkFuncWithPlan` + `Lir.Opt.checkFuncWf`. -/
def runLoopVersionCached (cfg : CacheConfig) (flags : CompileFlags) (workers : Nat)
    (p : Lir.Program) : IO (Lir.Program × StageStats) := do
  let (funcs, st) ← parMapIdxIO workers (Lir.Opt.funcWeight p) p.funcs.size fun wTag fi => do
    let F := p.funcs[fi]!
    if Lir.Opt.TagUnswitch.trivialStub F || F.blocks.size > Lir.Opt.maxLocalOptBlocks ||
        (Lir.Opt.TagUnswitch.loopHeaders F).isEmpty then
      return (F, {})
    let key := lirLoopVersionKey flags p F
    let outcome ← readEntry cfg .lirLoopVersion key decodeLirPlanned
    match outcome with
    | .hit art =>
        if validLirPlannedHit p fi F art then
          return (art.func, { hits := 1 })
        else
          let (G, pl?) := Lir.Opt.loopVersionPair p fi
          let wrote ← match mkLirPlannedArtifact F G pl? with
            | some freshArt => writeEntry cfg .lirLoopVersion key (encodeLirPlanned freshArt) wTag
            | none => pure false
          return (G, { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
    | other =>
        let (corr, ioErr) := outcomeCounts other
        let (G, pl?) := Lir.Opt.loopVersionPair p fi
        let wrote ← match mkLirPlannedArtifact F G pl? with
          | some freshArt => writeEntry cfg .lirLoopVersion key (encodeLirPlanned freshArt) wTag
          | none => pure false
        return (G, { misses := 1, corrupt := corr, ioErrors := ioErr,
                     writes := if wrote then 1 else 0 })
  return ({ p with funcs }, st)

/-- Cached per-function `Lir.Opt.runStripMine`, 100% bit-identical to `runStripMinePar`.
Every cache hit is validated by `Lir.Opt.checkFuncWithPlan` + `Lir.Opt.checkFuncWf`. -/
def runStripMineCached (cfg : CacheConfig) (flags : CompileFlags) (workers : Nat)
    (p : Lir.Program) : IO (Lir.Program × StageStats) := do
  let (funcs, st) ← parMapIdxIO workers (Lir.Opt.funcWeight p) p.funcs.size fun wTag fi => do
    let F := p.funcs[fi]!
    if Lir.Opt.TagUnswitch.trivialStub F || F.blocks.size > Lir.Opt.maxLocalOptBlocks ||
        (Lir.Opt.TagUnswitch.loopHeaders F).isEmpty then
      return (F, {})
    let key := lirStripMineKey flags p F
    let outcome ← readEntry cfg .lirStripMine key decodeLirPlanned
    match outcome with
    | .hit art =>
        if validLirPlannedHit p fi F art then
          return (art.func, { hits := 1 })
        else
          let (G, pl?) := Lir.Opt.stripMinePair p fi
          let wrote ← match mkLirPlannedArtifact F G pl? with
            | some freshArt => writeEntry cfg .lirStripMine key (encodeLirPlanned freshArt) wTag
            | none => pure false
          return (G, { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
    | other =>
        let (corr, ioErr) := outcomeCounts other
        let (G, pl?) := Lir.Opt.stripMinePair p fi
        let wrote ← match mkLirPlannedArtifact F G pl? with
          | some freshArt => writeEntry cfg .lirStripMine key (encodeLirPlanned freshArt) wTag
          | none => pure false
        return (G, { misses := 1, corrupt := corr, ioErrors := ioErr,
                     writes := if wrote then 1 else 0 })
  return ({ p with funcs }, st)

/-- Full incremental per-function `Lir.Opt` pipeline (`runLirOptCached`), 100% bit-identical to
`Lir.Opt.runPar workers p deny` (and therefore `Lir.Opt.run p deny`). When `store? = none`,
delegates directly to `Lir.Opt.runPar` with zero serialization overhead; when `store? = some cfg`,
prepares the per-cache-dir HMAC key once, binds `denyHash := copyDenyHash deny`, and combines
validated per-function caching with every parallel `Lir.Opt` pass across `min workers maxWorkers`. -/
def runLirOptCached (store? : Option CacheConfig) (flags : CompileFlags) (workers : Nat)
    (p : Lir.Program) (deny : Lir.Opt.CopyDeny := .leaf) : IO (Lir.Program × StageStats) := do
  let t0 ← IO.monoMsNow
  let effWorkers := min workers maxWorkers
  match store? with
  | none =>
      let q := Lir.Opt.runPar effWorkers p deny
      return (q, { wallMs := (← IO.monoMsNow) - t0 })
  | some cfg =>
      let cfg ← prepareCache cfg
      let effFlags : CompileFlags := { flags with denyHash := copyDenyHash deny }
      let (p1, st1) ← runLocalCached (some cfg) effFlags effWorkers p
      let sums1 := Lir.Opt.localSums p1
      let (p1s, sums1s, st1s) ← slowExitPassCached cfg effFlags effWorkers (List.range p.funcs.size) p1 sums1
      let (p1m, sums1m, st1m) ← mergeJumpPassCached cfg effFlags effWorkers Lir.Opt.mergeJumpPassFuel
        .leaf p1s sums1s
      let (p1v, sums1v) := Lir.Opt.versionOddFuncLoopParWithSums effWorkers Lir.Opt.versionOddFuncFuel
        .leaf p1m sums1m
      let (p2, sums2) := Lir.Opt.inlineTailOrderLoopWithSums deny Lir.Opt.tailInlineFuel
        .leaf (Lir.Opt.hotFuncOrder p1v.funcs) p1v sums1v
      let (p3, sums3) := Lir.Opt.inlineHelpersOrderLoopWithSums deny Lir.Opt.helperInlineFuel
        .leaf (Lir.Opt.hotFuncOrder p2.funcs) p2 sums2
      let (p3t, sums3t, st3t) ← tailLoopPassCached cfg effFlags effWorkers (List.range p.funcs.size) p3 sums3
      let (p4, sums4) := Lir.Opt.versionOddLoopParWithSums effWorkers Lir.Opt.versionOddFuel
        .leaf p3t sums3t
      let (p5, sums5) := Lir.Opt.ifConvLoopParWithSums effWorkers Lir.Opt.ifConvFuel
        .leaf p4 sums4
      let (p6, sums6) := Lir.Opt.inlineSelfLoopParWithSums effWorkers Lir.Opt.selfInlineFuel
        .leaf .leaf p5 sums5
      let (p7, sums7) := Lir.Opt.unrollLoopParWithSums effWorkers Lir.Opt.unrollFuel
        .leaf p6 sums6
      let (p8, _) := Lir.Opt.sinkLoadPassLoopParWithSums effWorkers Lir.Opt.sinkLoadPassFuel
        .leaf p7 sums7
      let (p9v, stLv) ← runLoopVersionCached cfg effFlags effWorkers p8
      let (p9, _, st9m) ← mergeJumpPassCached cfg effFlags effWorkers Lir.Opt.mergeJumpPassFuel
        (Lir.Opt.sameFuncs p8 p9v) p9v (Lir.Opt.localSums p9v)
      let unchanged := Lir.Opt.sameFuncs p8 p9
      let q0 := Lir.Opt.runStripMine4Par effWorkers p9
      let (q1, _) := Lir.Opt.unrollLoopParWithSums effWorkers Lir.Opt.postUnrollFuel
        (Lir.Opt.unionNatSets unchanged (Lir.Opt.diffFuncs p9 q0))
        q0 (Lir.Opt.localSums q0)
      let (q2, stSm) ← runStripMineCached cfg effFlags effWorkers q1
      let (q3, _, stQm) ← mergeJumpPassCached cfg effFlags effWorkers Lir.Opt.mergeJumpPassFuel
        (Lir.Opt.sameFuncs p9 q2) q2 (Lir.Opt.localSums q2)
      let agg := st1.add (st1s.add (st1m.add (st3t.add (stLv.add (st9m.add (stSm.add stQm))))))
      return (q3, { agg with wallMs := (← IO.monoMsNow) - t0 })

/-! ## Stage-3 Per-Function Back-End Cache (`Select` + `Alloc` + `Stacking`) -/

/-- Per-function instruction selection + Vec16 + target retargeting + DAG scheduling,
100% bit-identical to `Xv.Select.selectFor isa?` / `Xv.Select.runFor isa?`. -/
def selectFuncFor (isa? : Option Xv.Select.IsaTarget) (fi : FunId) (f : Lir.Func) :
    Except Xv.Select.Error (Xv.Func Lir.VReg) := do
  let (f0, _) ← (Xv.Select.selectFunc false fi f).run {}
  match isa? with
  | none => pure (Xv.Select.Vec16.optFunc f0)
  | some t =>
      pure (Xv.Select.Schedule.optFunc
        (Xv.Select.retargetFunc t (Xv.Select.Vec16.optFuncPreSchedWith t f0)))

/-- Scheduling weight for a `Lir.Func` in the back-end LPT pool. -/
def lirFuncWeight (f : Lir.Func) : Nat :=
  let stmts := f.blocks.foldl (init := 0) fun acc b => acc + b.body.size + 1
  stmts * stmts + stmts + 1

/-- Scheduling weight for an `Xv.Func` in the register-allocation LPT pool. -/
def xvFuncWeight (f : Xv.Func Lir.VReg) : Nat :=
  let insts := f.blocks.foldl (init := 0) fun acc b => acc + b.body.size + 1
  insts * insts + insts + 1

/-- Optional external FFI lowering context (`Xv.ExternLower.run`). -/
structure ExternLowerCtx where
  externTable : X86.ExternTable
  src : Src.Program
  fir : Fir.Program
  gcMap : Array (Option Lir.FunId)
  addrNames : Std.HashMap Ixon.Address (List String)

/-- Output of the cached per-function back-end stage: the allocated `Xv.LProgram`,
per-function allocation certificates (`allocOuts`), per-function frame layouts (`frames`),
and per-stage cache statistics. -/
structure BackendPerFuncResult where
  lprogram : Xv.LProgram
  allocOuts : List Xv.Alloc.Output
  frames : List Xv.Stacking.FrameLayout
  selectStats : StageStats := {}
  allocStackStats : StageStats := {}
  combinedStats : StageStats := {}

/-- Unified back-end per-function error (selection or allocation/application). -/
inductive BackendFuncError where
  | select (e : Xv.Select.Error)
  | alloc (msg : String)
  deriving Repr

/-- Per-function cached back-end (`Select` + optional `ExternLower` + `Alloc` + `Stacking`),
100% bit-identical to `Xv.Select.runFor` → `Xv.ExternLower.run` → `Xv.Alloc.runProducer` →
`Xv.Stacking.produce`.

- When `externCtx?` is `none` or its `externTable.isEmpty`, runs the **single-lookup combined
  fast path** (`.backendFunc`: `Lir.Func → (Xv.Func VReg, Alloc.Output, FrameLayout)`),
  validating every cache hit via `checkXvFuncWf`, `Xv.Validate.func`, `Xv.Alloc.apply`, and
  `Xv.Stacking.FrameLayout.check` + canonical `produce` match (falling back cleanly to
  `.corrupt` recomputation and self-healing if any check fails).
- When `!externTable.isEmpty`, runs the **split extern-aware path**:
  1. Validated `.xvSelect` (`Lir.Func → Xv.Func VReg`),
  2. `Xv.ExternLower.run`,
  3. Validated `.xvAllocStack` (`Xv.Func VReg + calleeClobbers + externDeps → (Alloc.Output, FrameLayout)`). -/
def runBackendPerFuncCached (store? : Option CacheConfig) (flags : CompileFlags) (workers : Nat)
    (isa? : Option Xv.Select.IsaTarget) (env : Xv.Xl.Env) (compactLir : Lir.Program)
    (externCtx? : Option ExternLowerCtx := none) :
    IO (Except BackendFuncError BackendPerFuncResult) := do
  let effWorkers := min workers maxWorkers
  let hasExterns := match externCtx? with
    | some ctx => !ctx.externTable.isEmpty
    | none => false
  -- Fast uncached path: delegate directly to kernel-proved parallel Select + Alloc + Stacking
  -- with zero B2M16 key-hashing or serialization overhead.
  match store? with
  | none =>
      let t0 ← IO.monoMsNow
      match Xv.Select.selectForPar effWorkers isa? compactLir with
      | .error e => return .error (.select e)
      | .ok xv0 =>
          let xv := match externCtx? with
            | some ctx =>
                if ctx.externTable.isEmpty then xv0
                else Xv.ExternLower.run isa? ctx.externTable ctx.src ctx.fir ctx.gcMap ctx.addrNames xv0
            | none => xv0
          match Xv.Alloc.runProducerPar effWorkers env xv with
          | .error msg => return .error (.alloc msg)
          | .ok allocated =>
              let frames := Xv.Stacking.producePar effWorkers allocated.program
              let dt := (← IO.monoMsNow) - t0
              return .ok {
                lprogram := allocated.program
                allocOuts := allocated.outs
                frames
                combinedStats := { misses := compactLir.funcs.size, wallMs := dt }
              }
  | some cfg =>
      let cfg ← prepareCache cfg
      let effFlags : CompileFlags :=
        { flags with isa := isa?, allowRbp := env.allowRbp, externsEnabled := hasExterns }
      if !hasExterns then
        let t0 ← IO.monoMsNow
        let weight := fun fi => lirFuncWeight (compactLir.funcs[fi]?.getD default)
        let recomputeCombined (wTag fi : Nat) (f : Lir.Func) (key : CacheKey)
            (corr ioErr : Nat) :
            IO (Except BackendFuncError ((Xv.Func Xv.Loc × Xv.Alloc.Output × Xv.Stacking.FrameLayout) × StageStats)) := do
          match selectFuncFor isa? fi f with
          | .error e => return .error (.select e)
          | .ok xvFunc =>
              match Xv.Alloc.allocFunc env fi xvFunc {} #[] with
              | .error msg => return .error (.alloc msg)
              | .ok (alloc, _) =>
                  match Xv.Alloc.apply xvFunc alloc with
                  | .error msg => return .error (.alloc msg)
                  | .ok xl =>
                      let frame := Xv.Stacking.FrameLayout.produce xl.facts
                      let art : BackendFuncArtifact := { xvFunc, alloc, frame }
                      let wrote ← if backendFuncFits art then
                          writeEntry cfg .backendFunc key (encodeBackendFunc art) wTag
                        else pure false
                      return .ok ((xl, alloc, frame),
                        { misses := 1, corrupt := corr, ioErrors := ioErr,
                          writes := if wrote then 1 else 0 })
        let res ← parMapIdxIOE (ε := BackendFuncError) effWorkers weight compactLir.funcs.size
          fun wTag fi => do
            let f := compactLir.funcs[fi]!
            let key := backendFuncKey effFlags env f
            let outcome ← readEntry cfg .backendFunc key decodeBackendFunc
            match outcome with
            | .hit art =>
                if checkXvFuncWf compactLir #[] fi f art.xvFunc then
                  match validateAllocAndFrame env #[] fi art.xvFunc art.alloc art.frame with
                  | some xl =>
                      return .ok ((xl, art.alloc, art.frame), { hits := 1 })
                  | none =>
                      recomputeCombined wTag fi f key 1 0
                else
                  recomputeCombined wTag fi f key 1 0
            | other =>
                let (corr, ioErr) := outcomeCounts other
                recomputeCombined wTag fi f key corr ioErr
        let dt := (← IO.monoMsNow) - t0
        match res with
        | .error e => return .error e
        | .ok (triples, st) =>
            let xlFuncs := triples.map (·.1)
            let allocOuts := (triples.map (·.2.1)).toList
            let frames := (triples.map (·.2.2)).toList
            let lprogram : Xv.LProgram := { funcs := xlFuncs, main := compactLir.main, externs := #[] }
            return .ok {
              lprogram, allocOuts, frames,
              combinedStats := { st with wallMs := dt }
            }
      else
        -- Split path with external FFI blobs: `.xvSelect` → `ExternLower.run` → `.xvAllocStack`
        let tSel0 ← IO.monoMsNow
        let selWeight := fun fi => lirFuncWeight (compactLir.funcs[fi]?.getD default)
        let selRes ← parMapIdxIOE (ε := BackendFuncError) effWorkers selWeight compactLir.funcs.size
          fun wTag fi => do
            let f := compactLir.funcs[fi]!
            let key := xvSelectKey effFlags f
            getOrComputeE (some cfg) .xvSelect key encodeXvFunc decodeXvFunc
              (fun _ => (selectFuncFor isa? fi f).mapError .select) wTag
              (validate := fun xf => checkXvFuncWf compactLir #[] fi f xf)
              (canWrite := xvFuncFits)
        let dtSel := (← IO.monoMsNow) - tSel0
        match selRes with
        | .error e => return .error e
        | .ok (xvFuncs, selSt) =>
            let xv0 : Xv.VProgram := { funcs := xvFuncs, main := compactLir.main, externs := #[] }
            let xv := match externCtx? with
              | some ctx =>
                  Xv.ExternLower.run isa? ctx.externTable ctx.src ctx.fir ctx.gcMap ctx.addrNames xv0
              | none => xv0
            let tAlloc0 ← IO.monoMsNow
            let allocWeight := fun fi => xvFuncWeight (xv.funcs[fi]?.getD default)
            let recomputeAllocStack (wTag fi : Nat) (xf : Xv.Func VReg) (key : CacheKey)
                (corr ioErr : Nat) :
                IO (Except BackendFuncError ((Xv.Func Xv.Loc × Xv.Alloc.Output × Xv.Stacking.FrameLayout) × StageStats)) := do
              match Xv.Alloc.allocFunc env fi xf {} xv.externs with
              | .error msg => return .error (.alloc msg)
              | .ok (alloc, _) =>
                  match Xv.Alloc.apply xf alloc with
                  | .error msg => return .error (.alloc msg)
                  | .ok xl =>
                      let frame := Xv.Stacking.FrameLayout.produce xl.facts
                      let art : AllocStackArtifact := { alloc, frame }
                      let wrote ← if allocStackFits art then
                          writeEntry cfg .xvAllocStack key (encodeAllocStack art) wTag
                        else pure false
                      return .ok ((xl, alloc, frame),
                        { misses := 1, corrupt := corr, ioErrors := ioErr,
                          writes := if wrote then 1 else 0 })
            let allocRes ← parMapIdxIOE (ε := BackendFuncError) effWorkers allocWeight xv.funcs.size
              fun wTag fi => do
                let xf := xv.funcs[fi]!
                let key := xvAllocStackKey effFlags env xv.externs xf
                let outcome ← readEntry cfg .xvAllocStack key decodeAllocStack
                match outcome with
                | .hit art =>
                    match validateAllocAndFrame env xv.externs fi xf art.alloc art.frame with
                    | some xl =>
                        return .ok ((xl, art.alloc, art.frame), { hits := 1 })
                    | none =>
                        recomputeAllocStack wTag fi xf key 1 0
                | other =>
                    let (corr, ioErr) := outcomeCounts other
                    recomputeAllocStack wTag fi xf key corr ioErr
            let dtAlloc := (← IO.monoMsNow) - tAlloc0
            match allocRes with
            | .error e => return .error e
            | .ok (triples, allocSt) =>
                let xlFuncs := triples.map (·.1)
                let allocOuts := (triples.map (·.2.1)).toList
                let frames := (triples.map (·.2.2)).toList
                let lprogram : Xv.LProgram :=
                  { funcs := xlFuncs, main := xv.main, externs := xv.externs }
                return .ok {
                  lprogram, allocOuts, frames,
                  selectStats := { selSt with wallMs := dtSel },
                  allocStackStats := { allocSt with wallMs := dtAlloc }
                }

end IxCC.Incremental.PerFunc
