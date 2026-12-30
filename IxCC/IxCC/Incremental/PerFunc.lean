import IxCC.Incremental.Store
import IxCC.Par.Buckets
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
partitioning (`IxCC.Par.balanceBuckets`) over `IO.asTask`, and await every spawned task before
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
    let buckets := IxCC.Par.balanceBuckets w n weight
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
    let buckets := IxCC.Par.balanceBuckets w n weight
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
and purity invariant (`overCap || (oddDispatchIdxs G).isNone`). -/
def validLirFuncHit (p : Lir.Program) (fi : FunId) (F G : Lir.Func)
    (overCap : Bool := false) : Bool :=
  if G == F then
    true
  else
    let cand : Lir.Program := { p with funcs := p.funcs.set! fi G }
    Lir.Opt.funcIfaceEqB F G &&
      Lir.Opt.checkFuncWf cand fi &&
      (overCap || (Lir.Opt.oddDispatchIdxs G).isNone)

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

/-- Alpha-normalized cache encoder/decoder helpers (invariant under global `FunId` shifts
and diagnostic `Func.name` renumbering). Fail closed (`none`) if a cached or produced function
references any `FunId`/slot outside `amap`. -/
private def encodeAlphaLirFunc (amap : AlphaFunMap) (G : Lir.Func) : Option ByteArray := do
  let gNorm ← amap.normLirFunc? G
  if lirFuncFits gNorm then some (encodeLirFunc gNorm) else none

private def decodeAlphaLirFunc (origName : String) (amap : AlphaFunMap) (bs : ByteArray) :
    Option Lir.Func := do
  let gNorm ← decodeLirFunc bs
  amap.denormLirFunc? origName gNorm

private def encodeAlphaLirPlanned (amap : AlphaFunMap) (art : LirPlannedArtifact) :
    Option ByteArray := do
  let fNorm ← amap.normLirFunc? art.func
  let normArt : LirPlannedArtifact := { art with func := fNorm }
  if lirPlannedFits normArt then some (encodeLirPlanned normArt) else none

private def decodeAlphaLirPlanned (origName : String) (amap : AlphaFunMap) (bs : ByteArray) :
    Option LirPlannedArtifact := do
  let art ← decodeLirPlanned bs
  let f ← amap.denormLirFunc? origName art.func
  pure { art with func := f }

private def encodeAlphaOptLirFunc (amap : AlphaFunMap) : Option Lir.Func → Option ByteArray
  | none => some (encodeOptLirFunc none)
  | some G => do
      let gNorm ← amap.normLirFunc? G
      if lirFuncFits gNorm then some (encodeOptLirFunc (some gNorm)) else none

private def decodeAlphaOptLirFunc (origName : String) (amap : AlphaFunMap) (bs : ByteArray) :
    Option (Option Lir.Func) := do
  let optG ← decodeOptLirFunc bs
  match optG with
  | none => pure none
  | some gNorm => do
      let g ← amap.denormLirFunc? origName gNorm
      pure (some g)

private def encodeAlphaBoolLirFunc (amap : AlphaFunMap) (ch : Bool) (G : Lir.Func) :
    Option ByteArray := do
  let gNorm ← amap.normLirFunc? G
  if lirFuncFits gNorm then some (encodeBoolLirFunc (ch, gNorm)) else none

private def decodeAlphaBoolLirFunc (origName : String) (amap : AlphaFunMap) (bs : ByteArray) :
    Option (Bool × Lir.Func) := do
  let (ch, gNorm) ← decodeBoolLirFunc bs
  let g ← amap.denormLirFunc? origName gNorm
  pure (ch, g)

private def encodeAlphaBackendFunc (amap : AlphaFunMap) (art : BackendFuncArtifact) :
    Option ByteArray := do
  let xvNorm ← amap.normXvFunc? art.xvFunc
  let normArt : BackendFuncArtifact := { art with xvFunc := xvNorm }
  if backendFuncFits normArt then some (encodeBackendFunc normArt) else none

private def decodeAlphaBackendFunc (origName : String) (amap : AlphaFunMap) (bs : ByteArray) :
    Option BackendFuncArtifact := do
  let art ← decodeBackendFunc bs
  let xv ← amap.denormXvFunc? origName art.xvFunc
  pure { art with xvFunc := xv }

private def encodeAlphaXvFunc (amap : AlphaFunMap) (xf : Xv.Func VReg) : Option ByteArray := do
  let xvNorm ← amap.normXvFunc? xf
  if xvFuncFits xvNorm then some (encodeXvFunc xvNorm) else none

private def decodeAlphaXvFunc (origName : String) (amap : AlphaFunMap) (bs : ByteArray) :
    Option (Xv.Func VReg) := do
  let xvNorm ← decodeXvFunc bs
  amap.denormXvFunc? origName xvNorm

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
        let amap := AlphaFunMap.ofLirFunc none F
        let key := lirLocalKey flags p F
        let outcome ← readEntry cfg .lirLocal key (decodeAlphaLirPlanned F.name amap)
        match outcome with
        | .hit art =>
            if validLirPlannedHit p fi F art then
              return (art.func, { hits := 1 })
            else
              let (G, pl?) := Lir.Opt.localOptPair p fi
              let wrote ← match (mkLirPlannedArtifact F G pl?).bind (encodeAlphaLirPlanned amap) with
                | some bs => writeEntry cfg .lirLocal key bs wTag
                | none => pure false
              return (G, { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
        | other =>
            let (corr, ioErr) := outcomeCounts other
            let (G, pl?) := Lir.Opt.localOptPair p fi
            let wrote ← match (mkLirPlannedArtifact F G pl?).bind (encodeAlphaLirPlanned amap) with
              | some bs => writeEntry cfg .lirLocal key bs wTag
              | none => pure false
            return (G, { misses := 1, corrupt := corr, ioErrors := ioErr,
                         writes := if wrote then 1 else 0 })
      return ({ p with funcs }, { st with wallMs := (← IO.monoMsNow) - t0 })

/-- True when `SumTrack` proves `SumsOverCap` (so `localSums` is guaranteed `#[]` across
every single-function update to `p`, avoiding `O(F)` `refreshSums` scans and enabling full
parallel speculation + caching even on `oddDispatchIdxs` functions). -/
@[inline] private def sumTrackOverCap (t : Lir.Opt.SumTrack)
    (sums : Array (Option Lir.Opt.CallSummary)) : Bool :=
  t.initOver && sums.isEmpty && (decide (66 ≤ t.oddCnt) || decide (2 ≤ t.bigOddCnt))

/-- Compute `mergeJumpAtWithSums` at `fi` while reporting whether every intermediate function
preserved `sums` (`overCap = true` or every intermediate function remained free of
`oddDispatchIdxs`, guaranteeing the result depends solely on
`(F, calleeIfacesOf p F, calleeSumsOf sums F, overCap)`). -/
private def mergeJumpAtTrackPure (p : Lir.Program) (sums : Array (Option Lir.Opt.CallSummary))
    (fi : FunId) (overCap : Bool := false) : Lir.Program × Array (Option Lir.Opt.CallSummary) × Bool :=
  match p.funcs[fi]? with
  | none => (p, sums, false)
  | some F =>
      let q0 := Lir.Opt.mergeJumpFuncLoop Lir.Opt.mergeJumpFuel p fi
      if q0 == p then (p, sums, overCap || (Lir.Opt.oddDispatchIdxs F).isNone)
      else
        let q1 := if Lir.Opt.checkFuncWf q0 fi then q0 else Lir.Opt.splitCriticalEdgesAt q0 fi
        let q1F := q1.funcs[fi]?.getD F
        let pure1 := overCap || ((Lir.Opt.oddDispatchIdxs F).isNone && (Lir.Opt.oddDispatchIdxs q1F).isNone)
        let sums1 := if overCap then sums else Lir.Opt.refreshSums p q1 sums fi
        let q2 := Lir.Opt.runLocalAtWithSums q1 fi sums1
        let q3 := Lir.Opt.mergeJumpOnlyAt q2 fi
        if Lir.Opt.checkFuncWf q3 fi then
          let q3F := q3.funcs[fi]?.getD F
          let pureFinal := overCap || (pure1 && (Lir.Opt.oddDispatchIdxs q3F).isNone)
          let sumsFinal := if overCap then sums else Lir.Opt.refreshSums p q3 sums fi
          (q3, sumsFinal, pureFinal)
        else (p, sums, pure1)

/-- Compute `slowExitStepWithSums` at `fi` while tracking summary purity (`overCap` or
`oddDispatchIdxs`-free). -/
private def slowExitStepTrackPure (p : Lir.Program) (sums : Array (Option Lir.Opt.CallSummary))
    (fi : FunId) (overCap : Bool := false) : Lir.Program × Array (Option Lir.Opt.CallSummary) × Bool :=
  match p.funcs[fi]? with
  | none => (p, sums, false)
  | some F =>
      match Lir.Opt.slowExitAt p fi with
      | none => (p, sums, overCap || (Lir.Opt.oddDispatchIdxs F).isNone)
      | some q =>
          let qF := q.funcs[fi]?.getD F
          let pure1 := overCap || ((Lir.Opt.oddDispatchIdxs F).isNone && (Lir.Opt.oddDispatchIdxs qF).isNone)
          let sums1 := if overCap then sums else Lir.Opt.refreshSums p q sums fi
          let q1 := Lir.Opt.runLocalAtWithSums q fi sums1
          if q1 == q then (p, sums, pure1)
          else
            let q1F := q1.funcs[fi]?.getD F
            let pure2 := overCap || (pure1 && (Lir.Opt.oddDispatchIdxs q1F).isNone)
            let sums2 := if overCap then sums else Lir.Opt.refreshSums q q1 sums1 fi
            let (r, sums3, pure3) := mergeJumpAtTrackPure q1 sums2 fi overCap
            if Lir.Opt.hotCostAt r fi < Lir.Opt.hotCostAt p fi then
              (r, sums3, overCap || (pure2 && pure3))
            else
              (p, sums, overCap || (pure2 && pure3))

/-- Compute `tailLoopAtWithSums` at `fi` while tracking summary purity (`overCap` or
`oddDispatchIdxs`-free). -/
private def tailLoopAtTrackPure (p : Lir.Program) (sums : Array (Option Lir.Opt.CallSummary))
    (fi : FunId) (overCap : Bool := false) : Lir.Program × Array (Option Lir.Opt.CallSummary) × Bool :=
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
            let pure1 := overCap || ((Lir.Opt.oddDispatchIdxs F).isNone && (Lir.Opt.oddDispatchIdxs G).isNone)
            let sums1 := if overCap then sums else Lir.Opt.refreshSums p cand sums fi
            let q1 := Lir.Opt.runLocalAtWithSums cand fi sums1
            let q1F := q1.funcs[fi]?.getD F
            let pure2 := overCap || (pure1 && (Lir.Opt.oddDispatchIdxs q1F).isNone)
            let sums2 := if overCap then sums else Lir.Opt.refreshSums cand q1 sums1 fi
            let (r, sums3, pure3) := mergeJumpAtTrackPure q1 sums2 fi overCap
            (r, sums3, overCap || (pure2 && pure3))
          else (p, sums, overCap || (Lir.Opt.oddDispatchIdxs F).isNone)

/-- Cached speculative parallel `slowExitPassWithSums`, 100% bit-identical to
`Lir.Opt.slowExitPassParWithSums` / `Lir.Opt.slowExitPassWithSums`. Uses `Lir.Opt.SumTrack`
so large closures (`SumsOverCap`) stay 100% parallel and 100% cached across every function
(including `oddDispatchIdxs` functions) with zero serial fallback. Every cache hit is
validated with `validLirFuncHit` before splicing into `curP`. -/
def slowExitPassCached (cfg : CacheConfig) (flags : CompileFlags) (workers : Nat)
    (fis : List FunId) (p : Lir.Program) (sums : Array (Option Lir.Opt.CallSummary)) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × StageStats) := do
  let effWorkers := min workers maxWorkers
  let isCandArr : Array Bool :=
    Lir.Opt.parMapRangeWeighted effWorkers (Lir.Opt.funcWeight p) p.funcs.size fun fi =>
      match p.funcs[fi]? with
      | some F =>
          !Lir.Opt.isTrivialStub F && F.blocks.size ≤ Lir.Opt.maxLocalOptBlocks &&
            (Lir.Opt.slowExitFunc F).isSome
      | none => false
  let candFis : Array FunId := (fis.filter fun fi => isCandArr[fi]?.getD false).toArray
  if candFis.isEmpty then
    return (p, sums, {})
  let stInit := Lir.Opt.SumTrack.init p
  let initOver := sumTrackOverCap stInit sums
  if effWorkers ≤ 1 || candFis.size ≤ 1 then
    let mut curP := p
    let mut curSums := sums
    let mut stTrack := stInit
    let mut st : StageStats := {}
    for fi in fis do
      match curP.funcs[fi]? with
      | none => pure ()
      | some F =>
          if Lir.Opt.isTrivialStub F || F.blocks.size > Lir.Opt.maxLocalOptBlocks ||
              (Lir.Opt.slowExitFunc F).isNone then
            pure ()
          else
            let curOver := sumTrackOverCap stTrack curSums
            if !curOver && (Lir.Opt.oddDispatchIdxs F).isSome then
              let (p', s') := Lir.Opt.slowExitStepWithSums curP curSums fi
              if let some G := p'.funcs[fi]? then stTrack := stTrack.step F G
              curP := p'
              curSums := s'
            else
              let amap := AlphaFunMap.ofLirFunc none F
              let key := lirSlowExitKey flags curP F curSums curOver
              let outcome ← readEntry cfg .lirSlowExit key (decodeAlphaLirFunc F.name amap)
              match outcome with
              | .hit G =>
                  if validLirFuncHit curP fi F G curOver then
                    let p' : Lir.Program := if G == F then curP else { curP with funcs := curP.funcs.set! fi G }
                    stTrack := stTrack.step F G
                    curSums := if stTrack.isClean then curSums else Lir.Opt.refreshSums curP p' curSums fi
                    curP := p'
                    st := st.add { hits := 1 }
                  else
                    let (p', s', isPure) := slowExitStepTrackPure curP curSums fi curOver
                    let wrote ← match p'.funcs[fi]? with
                      | some G' =>
                          stTrack := stTrack.step F G'
                          if isPure && validLirFuncHit curP fi F G' curOver then
                            match encodeAlphaLirFunc amap G' with
                            | some bs => writeEntry cfg .lirSlowExit key bs 0
                            | none => pure false
                          else pure false
                      | none => pure false
                    curP := p'
                    curSums := s'
                    st := st.add { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 }
              | other =>
                  let (corr, ioErr) := outcomeCounts other
                  let (p', s', isPure) := slowExitStepTrackPure curP curSums fi curOver
                  let wrote ← match p'.funcs[fi]? with
                    | some G =>
                        stTrack := stTrack.step F G
                        if isPure && validLirFuncHit curP fi F G curOver then
                          match encodeAlphaLirFunc amap G with
                          | some bs => writeEntry cfg .lirSlowExit key bs 0
                          | none => pure false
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
          if !initOver && (Lir.Opt.oddDispatchIdxs F).isSome then
            let (q, _) := Lir.Opt.slowExitStepWithSums p sums fi
            return ((fi, q.funcs[fi]?), {})
          else
            let amap := AlphaFunMap.ofLirFunc none F
            let key := lirSlowExitKey flags p F sums initOver
            let outcome ← readEntry cfg .lirSlowExit key (decodeAlphaLirFunc F.name amap)
            match outcome with
            | .hit G =>
                if validLirFuncHit p fi F G initOver then
                  return ((fi, some G), { hits := 1 })
                else
                  let (q, _, isPure) := slowExitStepTrackPure p sums fi initOver
                  let g? := q.funcs[fi]?
                  let wrote ← match g? with
                    | some G' =>
                        if isPure && validLirFuncHit p fi F G' initOver then
                          match encodeAlphaLirFunc amap G' with
                          | some bs => writeEntry cfg .lirSlowExit key bs wTag
                          | none => pure false
                        else pure false
                    | none => pure false
                  return ((fi, g?), { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
            | other =>
                let (corr, ioErr) := outcomeCounts other
                let (q, _, isPure) := slowExitStepTrackPure p sums fi initOver
                let g? := q.funcs[fi]?
                let wrote ← match g? with
                  | some G =>
                      if isPure && validLirFuncHit p fi F G initOver then
                        match encodeAlphaLirFunc amap G with
                        | some bs => writeEntry cfg .lirSlowExit key bs wTag
                        | none => pure false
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
    let mut stTrack := stInit
    let mut ifaceClean := true
    let mut st := stPre
    for fi in fis do
      match curP.funcs[fi]? with
      | none => pure ()
      | some F =>
          if stTrack.isClean && ifaceClean && fi < p.funcs.size && curP.funcs[fi]? == p.funcs[fi]? then
            if !(isCandArr[fi]?.getD false) then
              pure ()
            else
              match spec[fi]? with
              | some (some G) =>
                  let p' : Lir.Program := if G == F then curP else { curP with funcs := curP.funcs.set! fi G }
                  let ifOk := G == F || Lir.Opt.funcIfaceEqB F G
                  stTrack := stTrack.step F G
                  curSums := if stTrack.isClean then curSums else Lir.Opt.localSums p'
                  curP := p'
                  ifaceClean := ifOk
              | _ =>
                  let (p', s') := Lir.Opt.slowExitStepWithSums curP curSums fi
                  curP := p'
                  curSums := s'
                  stTrack := Lir.Opt.SumTrack.dirty
                  ifaceClean := false
          else if Lir.Opt.isTrivialStub F || F.blocks.size > Lir.Opt.maxLocalOptBlocks ||
              (Lir.Opt.slowExitFunc F).isNone then
            pure ()
          else
            if (Lir.Opt.oddDispatchIdxs F).isSome then
              let (p', s') := Lir.Opt.slowExitStepWithSums curP curSums fi
              curP := p'
              curSums := s'
            else
              let amap := AlphaFunMap.ofLirFunc none F
              let key := lirSlowExitKey flags curP F curSums false
              let outcome ← readEntry cfg .lirSlowExit key (decodeAlphaLirFunc F.name amap)
              match outcome with
              | .hit G =>
                  if validLirFuncHit curP fi F G false then
                    let p' : Lir.Program := if G == F then curP else { curP with funcs := curP.funcs.set! fi G }
                    curSums := Lir.Opt.refreshSums curP p' curSums fi
                    curP := p'
                    st := st.add { hits := 1 }
                  else
                    let (p', s', isPure) := slowExitStepTrackPure curP curSums fi false
                    let wrote ← match p'.funcs[fi]? with
                      | some G' =>
                          if isPure && validLirFuncHit curP fi F G' false then
                            match encodeAlphaLirFunc amap G' with
                            | some bs => writeEntry cfg .lirSlowExit key bs 0
                            | none => pure false
                          else pure false
                      | none => pure false
                    curP := p'
                    curSums := s'
                    st := st.add { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 }
              | other =>
                  let (corr, ioErr) := outcomeCounts other
                  let (p', s', isPure) := slowExitStepTrackPure curP curSums fi false
                  let wrote ← match p'.funcs[fi]? with
                    | some G =>
                        if isPure && validLirFuncHit curP fi F G false then
                          match encodeAlphaLirFunc amap G with
                          | some bs => writeEntry cfg .lirSlowExit key bs 0
                          | none => pure false
                        else pure false
                    | none => pure false
                  curP := p'
                  curSums := s'
                  st := st.add { misses := 1, corrupt := corr, ioErrors := ioErr,
                                 writes := if wrote then 1 else 0 }
            stTrack := Lir.Opt.SumTrack.dirty
            ifaceClean := false
    return (curP, curSums, st)

/-- Cached speculative parallel `tailLoopPassWithSums`, 100% bit-identical to
`Lir.Opt.tailLoopPassParWithSums` / `Lir.Opt.tailLoopPassWithSums`. Uses `Lir.Opt.SumTrack`
for zero serial fallback on large closures. Every cache hit is validated with `validLirFuncHit`
before splicing into `curP`. -/
def tailLoopPassCached (cfg : CacheConfig) (flags : CompileFlags) (workers : Nat)
    (fis : List FunId) (p : Lir.Program) (sums : Array (Option Lir.Opt.CallSummary)) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × StageStats) := do
  let effWorkers := min workers maxWorkers
  let isCandArr : Array Bool :=
    Lir.Opt.parMapRangeWeighted effWorkers (Lir.Opt.funcWeight p) p.funcs.size fun fi =>
      match p.funcs[fi]? with
      | some F =>
          !Lir.Opt.isTrivialStub F && 2 * F.blocks.size ≤ Lir.Opt.maxLocalOptBlocks &&
            (Lir.Opt.tailLoopFunc F fi).isSome
      | none => false
  let candFis : Array FunId := (fis.filter fun fi => isCandArr[fi]?.getD false).toArray
  if candFis.isEmpty then
    return (p, sums, {})
  let stInit := Lir.Opt.SumTrack.init p
  let initOver := sumTrackOverCap stInit sums
  if effWorkers ≤ 1 || candFis.size ≤ 1 then
    let mut curP := p
    let mut curSums := sums
    let mut stTrack := stInit
    let mut st : StageStats := {}
    for fi in fis do
      match curP.funcs[fi]? with
      | none => pure ()
      | some F =>
          if Lir.Opt.isTrivialStub F || 2 * F.blocks.size > Lir.Opt.maxLocalOptBlocks ||
              (Lir.Opt.tailLoopFunc F fi).isNone then
            pure ()
          else
            let curOver := sumTrackOverCap stTrack curSums
            if !curOver && (Lir.Opt.oddDispatchIdxs F).isSome then
              let (p', s') := Lir.Opt.tailLoopAtWithSums curP curSums fi
              if let some G := p'.funcs[fi]? then stTrack := stTrack.step F G
              curP := p'
              curSums := s'
            else
              let amap := AlphaFunMap.ofLirFunc (some fi) F
              let key := lirTailLoopKey flags curP fi F curSums curOver
              let outcome ← readEntry cfg .lirTailLoop key (decodeAlphaLirFunc F.name amap)
              match outcome with
              | .hit G =>
                  if validLirFuncHit curP fi F G curOver then
                    let p' : Lir.Program := if G == F then curP else { curP with funcs := curP.funcs.set! fi G }
                    stTrack := stTrack.step F G
                    curSums := if stTrack.isClean then curSums else Lir.Opt.refreshSums curP p' curSums fi
                    curP := p'
                    st := st.add { hits := 1 }
                  else
                    let (p', s', isPure) := tailLoopAtTrackPure curP curSums fi curOver
                    let wrote ← match p'.funcs[fi]? with
                      | some G' =>
                          stTrack := stTrack.step F G'
                          if isPure && validLirFuncHit curP fi F G' curOver then
                            match encodeAlphaLirFunc amap G' with
                            | some bs => writeEntry cfg .lirTailLoop key bs 0
                            | none => pure false
                          else pure false
                      | none => pure false
                    curP := p'
                    curSums := s'
                    st := st.add { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 }
              | other =>
                  let (corr, ioErr) := outcomeCounts other
                  let (p', s', isPure) := tailLoopAtTrackPure curP curSums fi curOver
                  let wrote ← match p'.funcs[fi]? with
                    | some G =>
                        stTrack := stTrack.step F G
                        if isPure && validLirFuncHit curP fi F G curOver then
                          match encodeAlphaLirFunc amap G with
                          | some bs => writeEntry cfg .lirTailLoop key bs 0
                          | none => pure false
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
          if !initOver && (Lir.Opt.oddDispatchIdxs F).isSome then
            let (q, _) := Lir.Opt.tailLoopAtWithSums p sums fi
            return ((fi, q.funcs[fi]?), {})
          else
            let amap := AlphaFunMap.ofLirFunc (some fi) F
            let key := lirTailLoopKey flags p fi F sums initOver
            let outcome ← readEntry cfg .lirTailLoop key (decodeAlphaLirFunc F.name amap)
            match outcome with
            | .hit G =>
                if validLirFuncHit p fi F G initOver then
                  return ((fi, some G), { hits := 1 })
                else
                  let (q, _, isPure) := tailLoopAtTrackPure p sums fi initOver
                  let g? := q.funcs[fi]?
                  let wrote ← match g? with
                    | some G' =>
                        if isPure && validLirFuncHit p fi F G' initOver then
                          match encodeAlphaLirFunc amap G' with
                          | some bs => writeEntry cfg .lirTailLoop key bs wTag
                          | none => pure false
                        else pure false
                    | none => pure false
                  return ((fi, g?), { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
            | other =>
                let (corr, ioErr) := outcomeCounts other
                let (q, _, isPure) := tailLoopAtTrackPure p sums fi initOver
                let g? := q.funcs[fi]?
                let wrote ← match g? with
                  | some G =>
                      if isPure && validLirFuncHit p fi F G initOver then
                        match encodeAlphaLirFunc amap G with
                        | some bs => writeEntry cfg .lirTailLoop key bs wTag
                        | none => pure false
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
    let mut stTrack := stInit
    let mut ifaceClean := true
    let mut st := stPre
    for fi in fis do
      match curP.funcs[fi]? with
      | none => pure ()
      | some F =>
          if stTrack.isClean && ifaceClean && fi < p.funcs.size && curP.funcs[fi]? == p.funcs[fi]? then
            if !(isCandArr[fi]?.getD false) then
              pure ()
            else
              match spec[fi]? with
              | some (some G) =>
                  let p' : Lir.Program := if G == F then curP else { curP with funcs := curP.funcs.set! fi G }
                  let ifOk := G == F || Lir.Opt.funcIfaceEqB F G
                  stTrack := stTrack.step F G
                  curSums := if stTrack.isClean then curSums else Lir.Opt.localSums p'
                  curP := p'
                  ifaceClean := ifOk
              | _ =>
                  let (p', s') := Lir.Opt.tailLoopAtWithSums curP curSums fi
                  curP := p'
                  curSums := s'
                  stTrack := Lir.Opt.SumTrack.dirty
                  ifaceClean := false
          else if Lir.Opt.isTrivialStub F || 2 * F.blocks.size > Lir.Opt.maxLocalOptBlocks ||
              (Lir.Opt.tailLoopFunc F fi).isNone then
            pure ()
          else
            if (Lir.Opt.oddDispatchIdxs F).isSome then
              let (p', s') := Lir.Opt.tailLoopAtWithSums curP curSums fi
              curP := p'
              curSums := s'
            else
              let amap := AlphaFunMap.ofLirFunc (some fi) F
              let key := lirTailLoopKey flags curP fi F curSums false
              let outcome ← readEntry cfg .lirTailLoop key (decodeAlphaLirFunc F.name amap)
              match outcome with
              | .hit G =>
                  if validLirFuncHit curP fi F G false then
                    let p' : Lir.Program := if G == F then curP else { curP with funcs := curP.funcs.set! fi G }
                    curSums := Lir.Opt.refreshSums curP p' curSums fi
                    curP := p'
                    st := st.add { hits := 1 }
                  else
                    let (p', s', isPure) := tailLoopAtTrackPure curP curSums fi false
                    let wrote ← match p'.funcs[fi]? with
                      | some G' =>
                          if isPure && validLirFuncHit curP fi F G' false then
                            match encodeAlphaLirFunc amap G' with
                            | some bs => writeEntry cfg .lirTailLoop key bs 0
                            | none => pure false
                          else pure false
                      | none => pure false
                    curP := p'
                    curSums := s'
                    st := st.add { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 }
              | other =>
                  let (corr, ioErr) := outcomeCounts other
                  let (p', s', isPure) := tailLoopAtTrackPure curP curSums fi false
                  let wrote ← match p'.funcs[fi]? with
                    | some G =>
                        if isPure && validLirFuncHit curP fi F G false then
                          match encodeAlphaLirFunc amap G with
                          | some bs => writeEntry cfg .lirTailLoop key bs 0
                          | none => pure false
                        else pure false
                    | none => pure false
                  curP := p'
                  curSums := s'
                  st := st.add { misses := 1, corrupt := corr, ioErrors := ioErr,
                                 writes := if wrote then 1 else 0 }
            stTrack := Lir.Opt.SumTrack.dirty
            ifaceClean := false
    return (curP, curSums, st)

/-- Cached speculative parallel `mergeJumpPassLoopParWithSums`, 100% bit-identical to
`Lir.Opt.mergeJumpPassLoopParWithSums`. Uses `Lir.Opt.SumTrack` for zero serial fallback
on large closures. Every cache hit is validated with `validLirFuncHit`. -/
def mergeJumpPassCached (cfg : CacheConfig) (flags : CompileFlags)
    (workers fuel : Nat) (doneFns : Src.NatSet) (p : Lir.Program)
    (sums : Array (Option Lir.Opt.CallSummary)) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × StageStats) := do
  let order := Lir.Opt.hotFuncOrder p.funcs
  if fuel == 0 || p.funcs.size == 0 then
    return (p, sums, {})
  let effWorkers := min workers maxWorkers
  let isCandArr : Array Bool :=
    Lir.Opt.parMapRangeWeighted effWorkers (Lir.Opt.funcWeight p) p.funcs.size fun fi =>
      !doneFns.contains fi &&
        match p.funcs[fi]? with
        | some F => F.blocks.size ≤ 6000 && (Lir.Opt.findMergeJumpSiteDriver F).isSome
        | none => false
  let fis : Array FunId := ((order.filter fun fi => isCandArr[fi]?.getD false).take fuel).toArray
  if fis.isEmpty then
    return (p, sums, {})
  let stInit := Lir.Opt.SumTrack.init p
  let initOver := sumTrackOverCap stInit sums
  let (computed, stPre) ← parMapIdxIO effWorkers
      (fun k => Lir.Opt.funcWeight p (fis[k]?.getD 0)) fis.size fun wTag k => do
    let fi := fis[k]!
    match p.funcs[fi]? with
    | none => return ((fi, (none : Option Lir.Func)), ({} : StageStats))
    | some F =>
        if !initOver && (Lir.Opt.oddDispatchIdxs F).isSome then
          let (q, _) := Lir.Opt.mergeJumpAtWithSums p sums fi
          return ((fi, q.funcs[fi]?), {})
        else
          let amap := AlphaFunMap.ofLirFunc none F
          let key := lirMergeJumpKey flags p F sums initOver
          let outcome ← readEntry cfg .lirMergeJump key (decodeAlphaLirFunc F.name amap)
          match outcome with
          | .hit G =>
              if validLirFuncHit p fi F G initOver then
                return ((fi, some G), { hits := 1 })
              else
                let (q, _, isPure) := mergeJumpAtTrackPure p sums fi initOver
                let g? := q.funcs[fi]?
                let wrote ← match g? with
                  | some G' =>
                      if isPure && validLirFuncHit p fi F G' initOver then
                        match encodeAlphaLirFunc amap G' with
                        | some bs => writeEntry cfg .lirMergeJump key bs wTag
                        | none => pure false
                      else pure false
                  | none => pure false
                return ((fi, g?), { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
          | other =>
              let (corr, ioErr) := outcomeCounts other
              let (q, _, isPure) := mergeJumpAtTrackPure p sums fi initOver
              let g? := q.funcs[fi]?
              let wrote ← match g? with
                | some G =>
                    if isPure && validLirFuncHit p fi F G initOver then
                      match encodeAlphaLirFunc amap G with
                      | some bs => writeEntry cfg .lirMergeJump key bs wTag
                      | none => pure false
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
  let mut stTrack := stInit
  let mut ifaceClean := true
  let mut st := stPre
  for fi in order do
    if remFuel == 0 then break
    if done.contains fi then continue
    match q.funcs[fi]? with
    | none => continue
    | some F =>
        if stTrack.isClean && ifaceClean && fi < p.funcs.size && q.funcs[fi]? == p.funcs[fi]? then
          if !(isCandArr[fi]?.getD false) then continue
          remFuel := remFuel - 1
          done := done.insert fi
          match spec[fi]? with
          | some (some G) =>
              let q' : Lir.Program := if G == F then q else { q with funcs := q.funcs.set! fi G }
              let ifOk := G == F || Lir.Opt.funcIfaceEqB F G
              stTrack := stTrack.step F G
              curSums := if stTrack.isClean then curSums else Lir.Opt.localSums q'
              q := q'
              ifaceClean := ifOk
          | _ =>
              let (q', s') := Lir.Opt.mergeJumpAtWithSums q curSums fi
              q := q'
              curSums := s'
              stTrack := Lir.Opt.SumTrack.dirty
              ifaceClean := false
        else if F.blocks.size ≤ 6000 && (Lir.Opt.findMergeJumpSiteDriver F).isSome then
          remFuel := remFuel - 1
          done := done.insert fi
          -- Fallback if an earlier step invalidated `stTrack` or `ifaceClean`
          if (Lir.Opt.oddDispatchIdxs F).isSome then
            let (q', s') := Lir.Opt.mergeJumpAtWithSums q curSums fi
            q := q'
            curSums := s'
          else
            let amap := AlphaFunMap.ofLirFunc none F
            let key := lirMergeJumpKey flags q F curSums false
            let outcome ← readEntry cfg .lirMergeJump key (decodeAlphaLirFunc F.name amap)
            match outcome with
            | .hit G =>
                if validLirFuncHit q fi F G false then
                  let q' : Lir.Program := if G == F then q else { q with funcs := q.funcs.set! fi G }
                  curSums := Lir.Opt.refreshSums q q' curSums fi
                  q := q'
                  st := st.add { hits := 1 }
                else
                  let (q', s', isPure) := mergeJumpAtTrackPure q curSums fi false
                  let wrote ← match q'.funcs[fi]? with
                    | some G' =>
                        if isPure && validLirFuncHit q fi F G' false then
                          match encodeAlphaLirFunc amap G' with
                          | some bs => writeEntry cfg .lirMergeJump key bs 0
                          | none => pure false
                        else pure false
                    | none => pure false
                  q := q'
                  curSums := s'
                  st := st.add { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 }
            | other =>
                let (corr, ioErr) := outcomeCounts other
                let (q', s', isPure) := mergeJumpAtTrackPure q curSums fi false
                let wrote ← match q'.funcs[fi]? with
                  | some G =>
                      if isPure && validLirFuncHit q fi F G false then
                        match encodeAlphaLirFunc amap G with
                        | some bs => writeEntry cfg .lirMergeJump key bs 0
                        | none => pure false
                      else pure false
                  | none => pure false
                q := q'
                curSums := s'
                st := st.add { misses := 1, corrupt := corr, ioErrors := ioErr,
                               writes := if wrote then 1 else 0 }
          stTrack := Lir.Opt.SumTrack.dirty
          ifaceClean := false
  return (q, curSums, st)

/-- Compute `cleanupAtWithSums` (`runLocalAt` + `mergeJumpAt`) at `fi` while tracking summary
purity (`overCap` or `oddDispatchIdxs`-free). -/
private def cleanupTrackPure (p q0 : Lir.Program) (sums : Array (Option Lir.Opt.CallSummary))
    (fi : FunId) (overCap : Bool := false) :
    Lir.Program × Array (Option Lir.Opt.CallSummary) × Bool :=
  match p.funcs[fi]?, q0.funcs[fi]? with
  | some F, some G0 =>
      let pure0 := overCap || ((Lir.Opt.oddDispatchIdxs F).isNone && (Lir.Opt.oddDispatchIdxs G0).isNone)
      let sums0 := if overCap then sums else Lir.Opt.refreshSums p q0 sums fi
      let q1 := Lir.Opt.runLocalAtWithSums q0 fi sums0
      let G1 := q1.funcs[fi]?.getD G0
      let pure1 := overCap || (pure0 && (Lir.Opt.oddDispatchIdxs G1).isNone)
      let sums1 := if overCap then sums else Lir.Opt.refreshSums q0 q1 sums0 fi
      let (q2, sums2, pure2) := mergeJumpAtTrackPure q1 sums1 fi overCap
      (q2, sums2, overCap || (pure1 && pure2))
  | _, _ => (q0, sums, false)

/-- Generic cached 2-phase parallel `parOrderPassWithSums` driver for intra-function fuel-bounded
passes (`versionOddLoop`, `unrollLoop`, `sinkLoadPassLoop`), 100% bit-identical to
`Lir.Opt.parOrderPassWithSums`. Every cache hit is validated with `validLirFuncHit`. -/
private def orderPassCached {α : Type} [Inhabited α] (cfg : CacheConfig) (kind : ArtifactKind)
    (flags : CompileFlags) (workers fuel : Nat) (doneFns : Src.NatSet)
    (p : Lir.Program) (sums : Array (Option Lir.Opt.CallSummary))
    (findSite : Lir.Func → Option α)
    (mkKey : CompileFlags → Lir.Program → Lir.Func → Array (Option Lir.Opt.CallSummary) → Bool → CacheKey)
    (stepPure : Lir.Program → Array (Option Lir.Opt.CallSummary) → FunId → α → Bool →
      Lir.Program × Array (Option Lir.Opt.CallSummary) × Bool)
    (stepRaw : Lir.Program → Array (Option Lir.Opt.CallSummary) → FunId → α →
      Lir.Program × Array (Option Lir.Opt.CallSummary)) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × StageStats) := do
  let order := Lir.Opt.hotFuncOrder p.funcs
  if fuel == 0 || p.funcs.size == 0 then
    return (p, sums, {})
  let effWorkers := min workers maxWorkers
  let siteArr : Array (Option α) :=
    Lir.Opt.parMapRangeWeighted effWorkers (Lir.Opt.funcWeight p) p.funcs.size fun fi =>
      if doneFns.contains fi then none
      else match p.funcs[fi]? with
      | some F => findSite F
      | none => none
  let fis : Array (FunId × α) :=
    ((order.filterMap fun fi =>
      if doneFns.contains fi then none
      else match siteArr[fi]? with
      | some (some s) => some (fi, s)
      | _ => none).take fuel).toArray
  if fis.isEmpty then
    return (p, sums, {})
  let stInit := Lir.Opt.SumTrack.init p
  let initOver := sumTrackOverCap stInit sums
  let (computed, stPre) ← parMapIdxIO effWorkers
      (fun k => match fis[k]? with | some (fi, _) => Lir.Opt.funcWeight p fi | none => 0)
      fis.size fun wTag k => do
    let (fi, site) := fis[k]!
    match p.funcs[fi]? with
    | none => return ((fi, (none : Option Lir.Func)), ({} : StageStats))
    | some F =>
        if !initOver && (Lir.Opt.oddDispatchIdxs F).isSome then
          let (q, _) := stepRaw p sums fi site
          return ((fi, q.funcs[fi]?), {})
        else
          let amap := AlphaFunMap.ofLirFunc none F
          let key := mkKey flags p F sums initOver
          let outcome ← readEntry cfg kind key (decodeAlphaLirFunc F.name amap)
          match outcome with
          | .hit G =>
              if validLirFuncHit p fi F G initOver then
                return ((fi, some G), { hits := 1 })
              else
                let (q, _, isPure) := stepPure p sums fi site initOver
                let g? := q.funcs[fi]?
                let wrote ← match g? with
                  | some G' =>
                      if isPure && validLirFuncHit p fi F G' initOver then
                        match encodeAlphaLirFunc amap G' with
                        | some bs => writeEntry cfg kind key bs wTag
                        | none => pure false
                      else pure false
                  | none => pure false
                return ((fi, g?), { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
          | other =>
              let (corr, ioErr) := outcomeCounts other
              let (q, _, isPure) := stepPure p sums fi site initOver
              let g? := q.funcs[fi]?
              let wrote ← match g? with
                | some G =>
                    if isPure && validLirFuncHit p fi F G initOver then
                      match encodeAlphaLirFunc amap G with
                      | some bs => writeEntry cfg kind key bs wTag
                      | none => pure false
                    else pure false
                | none => pure false
              return ((fi, g?), { misses := 1, corrupt := corr, ioErrors := ioErr,
                                  writes := if wrote then 1 else 0 })
  let spec : Array (Option Lir.Func) :=
    computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, g?) =>
      match g? with
      | some G => acc.set! fi (some G)
      | none => acc
  let mut remFuel := fuel
  let mut done := doneFns
  let mut q := p
  let mut curSums := sums
  let mut stTrack := stInit
  let mut ifaceClean := true
  let mut st := stPre
  for fi in order do
    if remFuel == 0 then break
    if done.contains fi then continue
    match q.funcs[fi]? with
    | none => continue
    | some F =>
        if stTrack.isClean && ifaceClean && fi < p.funcs.size && q.funcs[fi]? == p.funcs[fi]? then
          match siteArr[fi]? with
          | some (some site) =>
              remFuel := remFuel - 1
              done := done.insert fi
              match spec[fi]? with
              | some (some G) =>
                  let q' : Lir.Program := if G == F then q else { q with funcs := q.funcs.set! fi G }
                  let ifOk := G == F || Lir.Opt.funcIfaceEqB F G
                  stTrack := stTrack.step F G
                  curSums := if stTrack.isClean then curSums else Lir.Opt.localSums q'
                  q := q'
                  ifaceClean := ifOk
              | _ =>
                  let (q', s') := stepRaw q curSums fi site
                  q := q'
                  curSums := s'
                  stTrack := Lir.Opt.SumTrack.dirty
                  ifaceClean := false
          | _ => continue
        else match findSite F with
        | none => continue
        | some site =>
            remFuel := remFuel - 1
            done := done.insert fi
            if (Lir.Opt.oddDispatchIdxs F).isSome then
              let (q', s') := stepRaw q curSums fi site
              q := q'
              curSums := s'
            else
              let amap := AlphaFunMap.ofLirFunc none F
              let key := mkKey flags q F curSums false
              let outcome ← readEntry cfg kind key (decodeAlphaLirFunc F.name amap)
              match outcome with
              | .hit G =>
                  if validLirFuncHit q fi F G false then
                    let q' : Lir.Program := if G == F then q else { q with funcs := q.funcs.set! fi G }
                    curSums := Lir.Opt.refreshSums q q' curSums fi
                    q := q'
                    st := st.add { hits := 1 }
                  else
                    let (q', s', isPure) := stepPure q curSums fi site false
                    let wrote ← match q'.funcs[fi]? with
                      | some G' =>
                          if isPure && validLirFuncHit q fi F G' false then
                            match encodeAlphaLirFunc amap G' with
                            | some bs => writeEntry cfg kind key bs 0
                            | none => pure false
                          else pure false
                      | none => pure false
                    q := q'
                    curSums := s'
                    st := st.add { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 }
              | other =>
                  let (corr, ioErr) := outcomeCounts other
                  let (q', s', isPure) := stepPure q curSums fi site false
                  let wrote ← match q'.funcs[fi]? with
                    | some G =>
                        if isPure && validLirFuncHit q fi F G false then
                          match encodeAlphaLirFunc amap G with
                          | some bs => writeEntry cfg kind key bs 0
                          | none => pure false
                        else pure false
                    | none => pure false
                  q := q'
                  curSums := s'
                  st := st.add { misses := 1, corrupt := corr, ioErrors := ioErr,
                                 writes := if wrote then 1 else 0 }
            stTrack := Lir.Opt.SumTrack.dirty
            ifaceClean := false
  return (q, curSums, st)

/-- Cached `versionOddLoop` (`.lirVerOdd`), 100% bit-identical to `versionOddLoopParWithSums`. -/
def versionOddPassCached (cfg : CacheConfig) (flags : CompileFlags)
    (workers fuel : Nat) (doneFns : Src.NatSet) (p : Lir.Program)
    (sums : Array (Option Lir.Opt.CallSummary)) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × StageStats) :=
  let stepPure (q : Lir.Program) (s : Array (Option Lir.Opt.CallSummary)) (fi : FunId)
      (site : Label × List Nat × List VReg) (overCap : Bool) :=
    let (p1, ch) := Lir.Opt.acceptFuncStep q fi (Lir.Opt.versionOddLoopSite q fi site.1 site.2.1 site.2.2)
    if ch then cleanupTrackPure q p1 s fi overCap
    else (q, s, overCap || (q.funcs[fi]?.bind Lir.Opt.oddDispatchIdxs).isNone)
  let stepRaw (q : Lir.Program) (s : Array (Option Lir.Opt.CallSummary)) (fi : FunId)
      (site : Label × List Nat × List VReg) :=
    let (p1, ch) := Lir.Opt.acceptFuncStep q fi (Lir.Opt.versionOddLoopSite q fi site.1 site.2.1 site.2.2)
    if ch then
      let (q2, s2, _) := cleanupTrackPure q p1 s fi false
      (q2, s2)
    else (q, s)
  orderPassCached cfg .lirVerOdd flags workers fuel doneFns p sums
    Lir.Opt.findVersionOddLoopSite (fun fl q f s oc => lirVerOddKey fl q f s oc) stepPure stepRaw

/-- Cached `unrollLoop` (`.lirUnroll`), 100% bit-identical to `unrollLoopParWithSums`. -/
def unrollPassCached (cfg : CacheConfig) (flags : CompileFlags)
    (workers fuel : Nat) (doneFns : Src.NatSet) (p : Lir.Program)
    (sums : Array (Option Lir.Opt.CallSummary)) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × StageStats) :=
  let stepPure (q : Lir.Program) (s : Array (Option Lir.Opt.CallSummary)) (fi : FunId)
      (site : Label × Nat) (overCap : Bool) :=
    if 1 ≤ site.2 && site.2 ≤ 4 then
      let (p1, ch) := Lir.Opt.acceptFuncStep q fi (Lir.Opt.unrollLoopSite q fi site.1 site.2)
      if ch then cleanupTrackPure q p1 s fi overCap
      else (q, s, overCap || (q.funcs[fi]?.bind Lir.Opt.oddDispatchIdxs).isNone)
    else (q, s, overCap || (q.funcs[fi]?.bind Lir.Opt.oddDispatchIdxs).isNone)
  let stepRaw (q : Lir.Program) (s : Array (Option Lir.Opt.CallSummary)) (fi : FunId)
      (site : Label × Nat) :=
    if 1 ≤ site.2 && site.2 ≤ 4 then
      let (p1, ch) := Lir.Opt.acceptFuncStep q fi (Lir.Opt.unrollLoopSite q fi site.1 site.2)
      if ch then
        let (q2, s2, _) := cleanupTrackPure q p1 s fi false
        (q2, s2)
      else (q, s)
    else (q, s)
  orderPassCached cfg .lirUnroll flags workers fuel doneFns p sums
    Lir.Opt.findUnrollLoopSite (fun fl q f s oc => lirUnrollKey fl q f s oc) stepPure stepRaw

/-- Cached `sinkLoadPassLoop` (`.lirSinkLoad`), 100% bit-identical to `sinkLoadPassLoopParWithSums`. -/
def sinkLoadPassCached (cfg : CacheConfig) (flags : CompileFlags)
    (workers fuel : Nat) (doneFns : Src.NatSet) (p : Lir.Program)
    (sums : Array (Option Lir.Opt.CallSummary)) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × StageStats) :=
  let findSite (F : Lir.Func) : Option Unit :=
    if F.blocks.size ≤ 3000 && (Lir.Opt.findSinkLoadSite F).isSome then some () else none
  let stepPure (q : Lir.Program) (s : Array (Option Lir.Opt.CallSummary)) (fi : FunId)
      (_ : Unit) (overCap : Bool) :=
    let q0 := Lir.Opt.sinkLoadFuncLoop Lir.Opt.sinkLoadFuel q fi
    if q0 == q then (q, s, overCap || (q.funcs[fi]?.bind Lir.Opt.oddDispatchIdxs).isNone)
    else
      let F := q.funcs[fi]?.getD default
      let G0 := q0.funcs[fi]?.getD F
      let pure0 := overCap || ((Lir.Opt.oddDispatchIdxs F).isNone && (Lir.Opt.oddDispatchIdxs G0).isNone)
      let s0 := if overCap then s else Lir.Opt.refreshSums q q0 s fi
      let q1 := Lir.Opt.runLocalAtWithSums q0 fi s0
      let q2 := Lir.Opt.mergeJumpOnlyAt q1 fi
      if Lir.Opt.checkFuncWf q2 fi then
        let G2 := q2.funcs[fi]?.getD G0
        let pureFinal := overCap || (pure0 && (Lir.Opt.oddDispatchIdxs G2).isNone)
        let sFinal := if overCap then s else Lir.Opt.refreshSums q q2 s fi
        (q2, sFinal, pureFinal)
      else (q, s, pure0)
  let stepRaw (q : Lir.Program) (s : Array (Option Lir.Opt.CallSummary)) (fi : FunId) (_ : Unit) :=
    let (q', s', _) := stepPure q s fi () false
    (q', s')
  orderPassCached cfg .lirSinkLoad flags workers fuel doneFns p sums
    findSite (fun fl q f s oc => lirSinkLoadKey fl q f s oc) stepPure stepRaw

/-- Cached `versionOddFuncLoop` (`.lirVerOddFn`), 100% bit-identical to
`versionOddFuncLoopParWithSums`. Caches `Option Lir.Func` (`none` = did not simplify;
`some G` = simplified & transformed) keyed by `(F, oddParams, ifaces, sums, overCap)` so warm
builds skip BOTH `versionOddFuncSimplifies` and `versionOddFuncStep`. -/
def versionOddFuncPassCached (cfg : CacheConfig) (flags : CompileFlags)
    (workers fuel : Nat) (doneFns : Src.NatSet) (p : Lir.Program)
    (sums : Array (Option Lir.Opt.CallSummary)) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × StageStats) := do
  let order := Lir.Opt.hotFuncOrder p.funcs
  if fuel == 0 || p.funcs.size == 0 then
    return (p, sums, {})
  let effWorkers := min workers maxWorkers
  let evenMap0 := Lir.Opt.evenImmArgsMapPar effWorkers (Lir.Opt.funcWeight p) p.funcs
  let rawSiteArr : Array (Option (List VReg)) :=
    Lir.Opt.parMapRangeWeighted effWorkers (Lir.Opt.funcWeight p) p.funcs.size fun fi =>
      if doneFns.contains fi then none
      else match p.funcs[fi]? with
      | none => none
      | some F => Lir.Opt.findVersionOddFuncSiteWithMap evenMap0 fi F
  let candFis : Array (FunId × List VReg) :=
    (order.filterMap fun fi =>
      if doneFns.contains fi then none
      else match rawSiteArr[fi]? with
      | some (some ps) => some (fi, ps)
      | _ => none).toArray
  if candFis.isEmpty then
    return (p, sums, {})
  let stInit := Lir.Opt.SumTrack.init p
  let initOver := sumTrackOverCap stInit sums
  let computeOne (q : Lir.Program) (s : Array (Option Lir.Opt.CallSummary))
      (fi : FunId) (ps : List VReg) (overCap : Bool) :
      Option Lir.Func × Array (Option Lir.Opt.CallSummary) × Bool :=
    if !Lir.Opt.versionOddFuncSimplifies q.funcs fi ps then
      (none, s, true)
    else
      let (p1, ch) := Lir.Opt.acceptFuncStep q fi (Lir.Opt.versionOddFuncSite q fi ps)
      if ch then
        let (q2, s2, isPure) := cleanupTrackPure q p1 s fi overCap
        (q2.funcs[fi]?, s2, isPure)
      else
        (q.funcs[fi]?, s, overCap || (q.funcs[fi]?.bind Lir.Opt.oddDispatchIdxs).isNone)
  -- Phase 1+2 fused in parallel: resolve every candidate's `Option Lir.Func` via `.lirVerOddFn`.
  let (computed, stPre) ← parMapIdxIO effWorkers
      (fun k => match candFis[k]? with | some (fi, _) => Lir.Opt.funcWeight p fi | none => 0)
      candFis.size fun wTag k => do
    let (fi, ps) := candFis[k]!
    match p.funcs[fi]? with
    | none => return ((fi, (none : Option (Option Lir.Func))), ({} : StageStats))
    | some F =>
        if !initOver && (Lir.Opt.oddDispatchIdxs F).isSome then
          let (res?, _, _) := computeOne p sums fi ps false
          return ((fi, some res?), {})
        else
          let amap := AlphaFunMap.ofLirFunc none F
          let key := lirVerOddFnKey flags p F ps sums initOver
          let outcome ← readEntry cfg .lirVerOddFn key (decodeAlphaOptLirFunc F.name amap)
          match outcome with
          | .hit optG =>
              let ok := match optG with
                | none => true
                | some G => validLirFuncHit p fi F G initOver
              if ok then
                return ((fi, some optG), { hits := 1 })
              else
                let (res?, _, isPure) := computeOne p sums fi ps initOver
                let validRes := match res? with
                  | none => true
                  | some G => validLirFuncHit p fi F G initOver
                let wrote ← if isPure && validRes then
                    match encodeAlphaOptLirFunc amap res? with
                    | some bs => writeEntry cfg .lirVerOddFn key bs wTag
                    | none => pure false
                  else pure false
                return ((fi, some res?), { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
          | other =>
              let (corr, ioErr) := outcomeCounts other
              let (res?, _, isPure) := computeOne p sums fi ps initOver
              let validRes := match res? with
                | none => true
                | some G => validLirFuncHit p fi F G initOver
              let wrote ← if isPure && validRes then
                  match encodeAlphaOptLirFunc amap res? with
                  | some bs => writeEntry cfg .lirVerOddFn key bs wTag
                  | none => pure false
                else pure false
              return ((fi, some res?), { misses := 1, corrupt := corr, ioErrors := ioErr,
                                         writes := if wrote then 1 else 0 })
  let spec : Array (Option (Option Lir.Func)) :=
    computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, o?) =>
      match o? with
      | some optG => acc.set! fi (some optG)
      | none => acc
  let mut remFuel := fuel
  let mut done := doneFns
  let mut q := p
  let mut curSums := sums
  let mut evenMap := evenMap0
  let mut stTrack := stInit
  let mut ifaceClean := true
  let mut evenClean := true
  let mut st := stPre
  for fi in order do
    if remFuel == 0 then break
    if done.contains fi then continue
    match q.funcs[fi]? with
    | none => continue
    | some F =>
        let sameAsP := fi < p.funcs.size && q.funcs[fi]? == p.funcs[fi]?
        if evenClean && ifaceClean && stTrack.isClean && sameAsP then
          match rawSiteArr[fi]? with
          | some none => continue
          | some (some ps) =>
              match spec[fi]? with
              | some (some none) => continue
              | some (some (some G)) =>
                  remFuel := remFuel - 1
                  done := done.insert fi
                  let q' : Lir.Program := if G == F then q else { q with funcs := q.funcs.set! fi G }
                  let ifOk := G == F || Lir.Opt.funcIfaceEqB F G
                  let evOk := G == F || Lir.Opt.funcEvenImmCallsSameSet F G
                  stTrack := stTrack.step F G
                  curSums := if stTrack.isClean then curSums else Lir.Opt.localSums q'
                  evenMap := if evOk then evenMap else Lir.Opt.evenImmArgsMap q'.funcs
                  q := q'
                  ifaceClean := ifOk
                  evenClean := evOk
              | _ =>
                  let (res?, s', _) := computeOne q curSums fi ps false
                  match res? with
                  | none => continue
                  | some G =>
                      remFuel := remFuel - 1
                      done := done.insert fi
                      let q' : Lir.Program := if G == F then q else { q with funcs := q.funcs.set! fi G }
                      let evOk := G == F || Lir.Opt.funcEvenImmCallsSameSet F G
                      evenMap := if evOk then evenMap else Lir.Opt.evenImmArgsMap q'.funcs
                      q := q'
                      curSums := s'
                      stTrack := Lir.Opt.SumTrack.dirty
                      ifaceClean := false
                      evenClean := false
          | none => continue
        else
          match Lir.Opt.findVersionOddFuncSiteWithMap evenMap fi F with
          | none => continue
          | some ps =>
              let curOver := sumTrackOverCap stTrack curSums
              let (optG, s', hitSt) ←
                if !curOver && (Lir.Opt.oddDispatchIdxs F).isSome then
                  let (res?, s', _) := computeOne q curSums fi ps false
                  pure (res?, s', ({} : StageStats))
                else
                  let amap := AlphaFunMap.ofLirFunc none F
                  let key := lirVerOddFnKey flags q F ps curSums curOver
                  let outcome ← readEntry cfg .lirVerOddFn key (decodeAlphaOptLirFunc F.name amap)
                  match outcome with
                  | .hit og =>
                      let ok := match og with | none => true | some G => validLirFuncHit q fi F G curOver
                      if ok then
                        let s' := match og with
                          | none => curSums
                          | some G =>
                              if curOver || G == F then curSums
                              else Lir.Opt.refreshSums q { q with funcs := q.funcs.set! fi G } curSums fi
                        pure (og, s', { hits := 1 })
                      else
                        let (res?, s', isPure) := computeOne q curSums fi ps curOver
                        let validRes := match res? with | none => true | some G => validLirFuncHit q fi F G curOver
                        let wrote ← if isPure && validRes then
                            match encodeAlphaOptLirFunc amap res? with
                            | some bs => writeEntry cfg .lirVerOddFn key bs 0
                            | none => pure false
                          else pure false
                        pure (res?, s', { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
                  | other =>
                      let (corr, ioErr) := outcomeCounts other
                      let (res?, s', isPure) := computeOne q curSums fi ps curOver
                      let validRes := match res? with | none => true | some G => validLirFuncHit q fi F G curOver
                      let wrote ← if isPure && validRes then
                          match encodeAlphaOptLirFunc amap res? with
                          | some bs => writeEntry cfg .lirVerOddFn key bs 0
                          | none => pure false
                        else pure false
                      pure (res?, s', { misses := 1, corrupt := corr, ioErrors := ioErr,
                                        writes := if wrote then 1 else 0 })
              st := st.add hitSt
              match optG with
              | none => continue
              | some G =>
                  remFuel := remFuel - 1
                  done := done.insert fi
                  let q' : Lir.Program := if G == F then q else { q with funcs := q.funcs.set! fi G }
                  let evOk := G == F || Lir.Opt.funcEvenImmCallsSameSet F G
                  evenMap := if evOk then evenMap else Lir.Opt.evenImmArgsMap q'.funcs
                  q := q'
                  curSums := s'
                  stTrack := Lir.Opt.SumTrack.dirty
                  ifaceClean := false
                  evenClean := false
  return (q, curSums, st)

/-- Per-function speculative drain entry used by `drainOrderPassCached` and
`inlineHelpersPassCached`. -/
private structure CachedDrainEntry where
  func : Lir.Func
  used : Nat
  finalCnt : Nat
  terminated : Bool
  rejected : Bool
  initCnt : Nat
  readCallees : Src.NatSet := .leaf
  deriving Inhabited

/-- Execute a single cached step `(ch, G)` for a drain-order pass (`ifConv` / `inlineSelf`). -/
private def runCachedDrainStep {α : Type} (cfg : CacheConfig) (kind : ArtifactKind)
    (useSelf : Bool) (flags : CompileFlags) (wTag : Nat) (q : Lir.Program)
    (sums : Array (Option Lir.Opt.CallSummary)) (fi : FunId) (F : Lir.Func)
    (site : α) (overCap : Bool)
    (mkKey : CompileFlags → Lir.Program → FunId → Lir.Func → α →
      Array (Option Lir.Opt.CallSummary) → Bool → CacheKey)
    (stepPure : Lir.Program → Array (Option Lir.Opt.CallSummary) → FunId → α → Bool →
      Lir.Program × Array (Option Lir.Opt.CallSummary) × Bool × Bool) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × Bool × StageStats) := do
  if !overCap && (Lir.Opt.oddDispatchIdxs F).isSome then
    let (q', s', ch, _) := stepPure q sums fi site false
    return (q', s', ch, {})
  let amap := AlphaFunMap.ofLirFunc (if useSelf then some fi else none) F
  let key := mkKey flags q fi F site sums overCap
  let outcome ← readEntry cfg kind key (decodeAlphaBoolLirFunc F.name amap)
  match outcome with
  | .hit (ch, G) =>
      if validLirFuncHit q fi F G overCap then
        let q' : Lir.Program := if !ch || G == F then q else { q with funcs := q.funcs.set! fi G }
        let s' := if overCap || !ch || G == F then sums else Lir.Opt.refreshSums q q' sums fi
        return (q', s', ch, { hits := 1 })
      else
        let (q', s', ch', isPure) := stepPure q sums fi site overCap
        let G' := q'.funcs[fi]?.getD F
        let wrote ← if isPure && validLirFuncHit q fi F G' overCap then
            match encodeAlphaBoolLirFunc amap ch' G' with
            | some bs => writeEntry cfg kind key bs wTag
            | none => pure false
          else pure false
        return (q', s', ch', { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
  | other =>
      let (corr, ioErr) := outcomeCounts other
      let (q', s', ch', isPure) := stepPure q sums fi site overCap
      let G' := q'.funcs[fi]?.getD F
      let wrote ← if isPure && validLirFuncHit q fi F G' overCap then
          match encodeAlphaBoolLirFunc amap ch' G' with
          | some bs => writeEntry cfg kind key bs wTag
          | none => pure false
        else pure false
      return (q', s', ch', { misses := 1, corrupt := corr, ioErrors := ioErr,
                             writes := if wrote then 1 else 0 })

/-- Drain one function `fi` for up to `maxSteps` using per-step disk cache lookups. -/
private def drainOneFuncCached {α : Type} (cfg : CacheConfig) (kind : ArtifactKind)
    (useSelf : Bool) (flags : CompileFlags) (wTag : Nat) (fi : FunId) (maxSteps initCnt : Nat)
    (p0 : Lir.Program) (sums0 : Array (Option Lir.Opt.CallSummary)) (overCap0 : Bool)
    (findSite : Lir.Func → FunId → Nat → Option α)
    (mkKey : CompileFlags → Lir.Program → FunId → Lir.Func → α →
      Array (Option Lir.Opt.CallSummary) → Bool → CacheKey)
    (stepPure : Lir.Program → Array (Option Lir.Opt.CallSummary) → FunId → α → Bool →
      Lir.Program × Array (Option Lir.Opt.CallSummary) × Bool × Bool) :
    IO (CachedDrainEntry × Array (Option Lir.Opt.CallSummary) × StageStats) := do
  let mut q := p0
  let mut sums := sums0
  let mut stTrack := Lir.Opt.SumTrack.init p0
  let mut cnt := initCnt
  let mut used := 0
  let mut terminated := false
  let mut rejected := false
  let mut st : StageStats := {}
  for _ in [0:maxSteps] do
    match q.funcs[fi]? with
    | none =>
        terminated := true
        break
    | some F =>
        match findSite F fi cnt with
        | none =>
            terminated := true
            break
        | some site =>
            let curOver := overCap0 && sumTrackOverCap stTrack sums
            let (q', s', ch, st1) ←
              runCachedDrainStep cfg kind useSelf flags wTag q sums fi F site curOver mkKey stepPure
            st := st.add st1
            used := used + 1
            if ch then
              if let some G := q'.funcs[fi]? then stTrack := stTrack.step F G
              q := q'
              sums := s'
              cnt := cnt + 1
            else
              rejected := true
              terminated := true
              break
  let finalFunc := q.funcs[fi]?.getD (p0.funcs[fi]?.getD default)
  return ({ func := finalFunc, used, finalCnt := cnt, terminated, rejected, initCnt }, sums, st)

/-- Cached wave-batched parallel `parDrainOrderPassWithSums` driver (backs `ifConv` and
`inlineSelf`), 100% bit-identical to `Lir.Opt.parDrainOrderPassWithSums`. Caches every
individual transform step so warm and 1-function-edit builds get 100% hit rates regardless of
fuel shifts. -/
private def drainOrderPassCached {α : Type} (cfg : CacheConfig) (kind : ArtifactKind)
    (useSelf : Bool) (flags : CompileFlags) (workers fuel : Nat) (counts0 : Src.NatMap Nat)
    (skipFns0 : Src.NatSet) (p : Lir.Program) (sums : Array (Option Lir.Opt.CallSummary))
    (findSite : Lir.Func → FunId → Nat → Option α)
    (mkKey : CompileFlags → Lir.Program → FunId → Lir.Func → α →
      Array (Option Lir.Opt.CallSummary) → Bool → CacheKey)
    (stepPure : Lir.Program → Array (Option Lir.Opt.CallSummary) → FunId → α → Bool →
      Lir.Program × Array (Option Lir.Opt.CallSummary) × Bool × Bool) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × StageStats) := do
  let order := Lir.Opt.hotFuncOrder p.funcs
  if fuel == 0 || p.funcs.size == 0 then
    return (p, sums, {})
  let effWorkers := min workers maxWorkers
  let siteArr : Array (Option (Nat × Option α)) :=
    Lir.Opt.parMapRangeWeighted effWorkers (Lir.Opt.funcWeight p) p.funcs.size fun fi =>
      if skipFns0.contains fi then none
      else match p.funcs[fi]? with
      | some F =>
          let c0 := counts0.getD fi 0
          some (c0, findSite F fi c0)
      | none => none
  let mut remFuel := fuel
  let mut counts := counts0
  let mut skipFns := skipFns0
  let mut curOrder := order
  let mut q := p
  let mut curSums := sums
  let mut stTrack := Lir.Opt.SumTrack.init p
  let mut ifaceClean := true
  let mut st : StageStats := {}
  for _ in [0:(fuel + 1)] do
    if remFuel == 0 || curOrder.isEmpty then break
    -- Skip leading functions that are already skipped or provably have no site
    let mut trimmed : List FunId := curOrder
    while !trimmed.isEmpty do
      let fi := trimmed.head!
      let rest := trimmed.tail!
      if skipFns.contains fi then
        trimmed := rest
      else match q.funcs[fi]? with
      | none => trimmed := rest
      | some F =>
          let curCnt := counts.getD fi 0
          let sameAsP := fi < p.funcs.size && q.funcs[fi]? == p.funcs[fi]?
          let isNone :=
            if sameAsP then
              match siteArr[fi]? with
              | some (some (c0, none)) => c0 == curCnt
              | some (some (_, some _)) => false
              | _ => (findSite F fi curCnt).isNone
            else (findSite F fi curCnt).isNone
          if isNone then trimmed := rest else break
    curOrder := trimmed
    if curOrder.isEmpty then break
    -- If speculative preconditions hold and we have ≥ 2 candidates, drain a parallel wave of ≤ workers functions!
    let waveFis : Array (FunId × Nat) :=
      if effWorkers ≤ 1 || !stTrack.isClean || !ifaceClean then #[]
      else
        (curOrder.filterMap fun fi =>
          if skipFns.contains fi then none
          else match siteArr[fi]? with
          | some (some (c0, some _)) =>
              if c0 == counts.getD fi 0 && fi < p.funcs.size && q.funcs[fi]? == p.funcs[fi]? then
                some (fi, c0)
              else none
          | _ => none).take (min remFuel effWorkers) |>.toArray
    if waveFis.size ≥ 2 then
      let initOver := sumTrackOverCap stTrack curSums
      let (computed, stWave) ← parMapIdxIO effWorkers
          (fun k => match waveFis[k]? with | some (fi, _) => Lir.Opt.funcWeight p fi | none => 0)
          waveFis.size fun wTag k => do
        let (fi, c0) := waveFis[k]!
        let (entry, _, st1) ←
          drainOneFuncCached cfg kind useSelf flags wTag fi remFuel c0 p curSums initOver findSite mkKey stepPure
        return ((fi, entry), st1)
      st := st.add stWave
      let spec : Array (Option CachedDrainEntry) :=
        computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, e) =>
          acc.set! fi (some e)
      -- Replay curOrder until wave exhausted or speculation invalidated
      let mut remOrd := curOrder
      let mut progressed := false
      while remFuel > 0 && !remOrd.isEmpty do
        let fi := remOrd.head!
        let rest := remOrd.tail!
        if skipFns.contains fi then
          remOrd := rest
          continue
        match q.funcs[fi]? with
        | none =>
            remOrd := rest
            continue
        | some F =>
            let curCnt := counts.getD fi 0
            let sameAsP := fi < p.funcs.size && q.funcs[fi]? == p.funcs[fi]?
            let cachedNone :=
              if sameAsP then
                match siteArr[fi]? with
                | some (some (c0, none)) => c0 == curCnt
                | _ => false
              else false
            if cachedNone then
              remOrd := rest
              continue
            if stTrack.isClean && ifaceClean && sameAsP then
              match spec[fi]? with
              | some (some e) =>
                  if e.initCnt == curCnt && e.used ≤ remFuel && (e.terminated || e.used == remFuel) then
                    let G := e.func
                    let q' : Lir.Program := if G == F then q else { q with funcs := q.funcs.set! fi G }
                    let ifOk := G == F || Lir.Opt.funcIfaceEqB F G
                    stTrack := stTrack.step F G
                    curSums := if stTrack.isClean then curSums else Lir.Opt.localSums q'
                    q := q'
                    ifaceClean := ifOk
                    if e.finalCnt != curCnt then counts := counts.insert fi e.finalCnt
                    if e.rejected then skipFns := skipFns.insert fi
                    remFuel := remFuel - e.used
                    remOrd := rest
                    progressed := true
                    continue
                  else
                    break
              | _ => break
            else
              break
      curOrder := remOrd
      if !progressed && remFuel > 0 && !curOrder.isEmpty then
        -- Drain head function directly via cache so every iteration makes strict progress
        let fi := curOrder.head!
        let curCnt := counts.getD fi 0
        let curOver := sumTrackOverCap stTrack curSums
        let (e, s', st1) ←
          drainOneFuncCached cfg kind useSelf flags 0 fi remFuel curCnt q curSums curOver findSite mkKey stepPure
        st := st.add st1
        if let some F := q.funcs[fi]? then
          let G := e.func
          if G != F then q := { q with funcs := q.funcs.set! fi G }
          ifaceClean := ifaceClean && (G == F || Lir.Opt.funcIfaceEqB F G)
          stTrack := stTrack.step F G
        curSums := s'
        if e.finalCnt != curCnt then counts := counts.insert fi e.finalCnt
        if e.rejected then skipFns := skipFns.insert fi
        remFuel := remFuel - e.used
        curOrder := curOrder.tail!
    else
      -- Single candidate or non-speculative: drain head function directly via cache
      let fi := curOrder.head!
      let curCnt := counts.getD fi 0
      let curOver := sumTrackOverCap stTrack curSums
      let (e, s', st1) ←
        drainOneFuncCached cfg kind useSelf flags 0 fi remFuel curCnt q curSums curOver findSite mkKey stepPure
      st := st.add st1
      if let some F := q.funcs[fi]? then
        let G := e.func
        if G != F then q := { q with funcs := q.funcs.set! fi G }
        ifaceClean := ifaceClean && (G == F || Lir.Opt.funcIfaceEqB F G)
        stTrack := stTrack.step F G
      curSums := s'
      if e.finalCnt != curCnt then counts := counts.insert fi e.finalCnt
      if e.rejected then skipFns := skipFns.insert fi
      remFuel := remFuel - e.used
      curOrder := curOrder.tail!
  return (q, curSums, st)

/-- Cached `ifConvLoop` (`.lirIfConv`), 100% bit-identical to `ifConvLoopParWithSums`. -/
def ifConvPassCached (cfg : CacheConfig) (flags : CompileFlags)
    (workers fuel : Nat) (skipFns : Src.NatSet) (p : Lir.Program)
    (sums : Array (Option Lir.Opt.CallSummary)) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × StageStats) :=
  let findSite (F : Lir.Func) (_ : FunId) (_ : Nat) := Lir.Opt.findIfConvDiamondSite F
  let mkKey (fl : CompileFlags) (q : Lir.Program) (_ : FunId) (F : Lir.Func) (b : Label)
      (s : Array (Option Lir.Opt.CallSummary)) (oc : Bool) :=
    lirIfConvKey fl q F b s oc
  let stepPure (q : Lir.Program) (s : Array (Option Lir.Opt.CallSummary)) (fi : FunId)
      (b : Label) (overCap : Bool) :=
    match Lir.Opt.ifConvDiamondSite q fi b with
    | none => (q, s, false, overCap || (q.funcs[fi]?.bind Lir.Opt.oddDispatchIdxs).isNone)
    | some q0 =>
        let q1 := Lir.Opt.runPruneAt (Lir.Opt.ifConvFuncLoop Lir.Opt.ifConvFuel q0 fi) fi
        let q1m := Lir.Opt.mergeJumpOnlyAt q1 fi
        let F := q.funcs[fi]?.getD default
        let G1m := q1m.funcs[fi]?.getD F
        let pure1 := overCap || ((Lir.Opt.oddDispatchIdxs F).isNone && (Lir.Opt.oddDispatchIdxs G1m).isNone)
        let s1 := if overCap then s else Lir.Opt.refreshSums q q1m s fi
        let q2a := Lir.Opt.runLocalAtWithSums q1m fi s1
        let q2 := Lir.Opt.runCompactAt (Lir.Opt.mergeJumpOnlyAt q2a fi) fi
        if Lir.Opt.checkFuncWf q2 fi then
          let G2 := q2.funcs[fi]?.getD G1m
          let pureFinal := overCap || (pure1 && (Lir.Opt.oddDispatchIdxs G2).isNone)
          let sFinal := if overCap then s else Lir.Opt.refreshSums q q2 s fi
          (q2, sFinal, true, pureFinal)
        else (q, s, false, pure1)
  drainOrderPassCached cfg .lirIfConv false flags workers fuel .leaf skipFns p sums findSite mkKey stepPure

/-- Cached `inlineSelfLoop` (`.lirInlSelf`), 100% bit-identical to `inlineSelfLoopParWithSums`. -/
def inlineSelfPassCached (cfg : CacheConfig) (flags : CompileFlags)
    (workers fuel : Nat) (counts : Src.NatMap Nat) (skipFns : Src.NatSet) (p : Lir.Program)
    (sums : Array (Option Lir.Opt.CallSummary)) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × StageStats) :=
  let findSite (F : Lir.Func) (fi : FunId) (cnt : Nat) :=
    Lir.Opt.findSelfCallSiteIn F fi Lir.Opt.selfInlineMaxBlocks cnt
  let mkKey (fl : CompileFlags) (q : Lir.Program) (fi : FunId) (F : Lir.Func) (site : Nat × Nat)
      (s : Array (Option Lir.Opt.CallSummary)) (oc : Bool) :=
    lirInlSelfKey fl q fi F site.1 site.2 s oc
  let stepPure (q : Lir.Program) (s : Array (Option Lir.Opt.CallSummary)) (fi : FunId)
      (site : Nat × Nat) (overCap : Bool) :=
    let (p1, ch) := Lir.Opt.acceptFuncStep q fi (Lir.Opt.inlineCallSite q fi site.1 site.2)
    if ch then
      let (p2, s2, pure2) := cleanupTrackPure q p1 s fi overCap
      let (p3, s3, pure3) := slowExitStepTrackPure p2 s2 fi overCap
      (p3, s3, true, overCap || (pure2 && pure3))
    else (q, s, false, overCap || (q.funcs[fi]?.bind Lir.Opt.oddDispatchIdxs).isNone)
  drainOrderPassCached cfg .lirInlSelf true flags workers fuel counts skipFns p sums findSite mkKey stepPure

/-- Helper-call step `(fi, blk, pos)` backed by `.lirInlHelp` cache. -/
private def runCachedInlHelpStep (cfg : CacheConfig) (flags : CompileFlags) (wTag : Nat)
    (q : Lir.Program) (sums : Array (Option Lir.Opt.CallSummary))
    (fi : FunId) (F : Lir.Func) (blk pos : Nat) (overCap : Bool) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × Bool × StageStats) := do
  let stepPure (oc : Bool) : Lir.Program × Array (Option Lir.Opt.CallSummary) × Bool × Bool :=
    let (p1, ch) := Lir.Opt.acceptFuncStep q fi (Lir.Opt.inlineCallSite q fi blk pos)
    if ch then
      let (p2, s2, pure2) := cleanupTrackPure q p1 sums fi oc
      (p2, s2, true, pure2)
    else (q, sums, false, oc || (Lir.Opt.oddDispatchIdxs F).isNone)
  let callee? : Option Lir.Func :=
    match F.blocks[blk]? with
    | some b =>
        match b.body[pos]? with
        | some (.call _ gi _) => q.funcs[gi]?
        | _ => none
    | none => none
  match callee? with
  | none =>
      let (q', s', ch, _) := stepPure overCap
      return (q', s', ch, {})
  | some callee =>
      if !overCap && (Lir.Opt.oddDispatchIdxs F).isSome then
        let (q', s', ch, _) := stepPure false
        return (q', s', ch, {})
      let amap := AlphaFunMap.ofLirPair F callee
      let key := lirInlHelpKey flags q F blk pos callee sums overCap
      let outcome ← readEntry cfg .lirInlHelp key (decodeAlphaBoolLirFunc F.name amap)
      match outcome with
      | .hit (ch, G) =>
          if validLirFuncHit q fi F G overCap then
            let q' : Lir.Program := if !ch || G == F then q else { q with funcs := q.funcs.set! fi G }
            let s' := if overCap || !ch || G == F then sums else Lir.Opt.refreshSums q q' sums fi
            return (q', s', ch, { hits := 1 })
          else
            let (q', s', ch', isPure) := stepPure overCap
            let G' := q'.funcs[fi]?.getD F
            let wrote ← if isPure && validLirFuncHit q fi F G' overCap then
                match encodeAlphaBoolLirFunc amap ch' G' with
                | some bs => writeEntry cfg .lirInlHelp key bs wTag
                | none => pure false
              else pure false
            return (q', s', ch', { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
      | other =>
          let (corr, ioErr) := outcomeCounts other
          let (q', s', ch', isPure) := stepPure overCap
          let G' := q'.funcs[fi]?.getD F
          let wrote ← if isPure && validLirFuncHit q fi F G' overCap then
              match encodeAlphaBoolLirFunc amap ch' G' with
              | some bs => writeEntry cfg .lirInlHelp key bs wTag
              | none => pure false
            else pure false
          return (q', s', ch', { misses := 1, corrupt := corr, ioErrors := ioErr,
                                 writes := if wrote then 1 else 0 })

/-- Drain all helper-call inline sites of `fi` for up to `maxSteps`, recording every callee `FunId`
present in `fi` at any step so wave replay can prove exact non-interference. -/
private def drainOneInlHelpCached (cfg : CacheConfig) (flags : CompileFlags)
    (deny : Lir.Opt.CopyDeny) (wTag : Nat) (fi : FunId) (maxSteps : Nat)
    (p0 : Lir.Program) (sums0 : Array (Option Lir.Opt.CallSummary)) (overCap0 : Bool) :
    IO (CachedDrainEntry × Array (Option Lir.Opt.CallSummary) × StageStats) := do
  let mut q := p0
  let mut sums := sums0
  let mut stTrack := Lir.Opt.SumTrack.init p0
  let mut readCallees : Src.NatSet := .leaf
  let mut used := 0
  let mut terminated := false
  let mut rejected := false
  let mut st : StageStats := {}
  for _ in [0:maxSteps] do
    match q.funcs[fi]? with
    | none =>
        terminated := true
        break
    | some F =>
        for g in lirFuncCallees F do
          if g != fi then readCallees := readCallees.insert g
        match Lir.Opt.findHelperCallSite q fi deny with
        | none =>
            terminated := true
            break
        | some (blk, pos) =>
            let curOver := overCap0 && sumTrackOverCap stTrack sums
            let (q', s', ch, st1) ←
              runCachedInlHelpStep cfg flags wTag q sums fi F blk pos curOver
            st := st.add st1
            used := used + 1
            if ch then
              if let some G := q'.funcs[fi]? then stTrack := stTrack.step F G
              q := q'
              sums := s'
            else
              rejected := true
              terminated := true
              break
  if !terminated then
    if let some F := q.funcs[fi]? then
      for g in lirFuncCallees F do
        if g != fi then readCallees := readCallees.insert g
  let finalFunc := q.funcs[fi]?.getD (p0.funcs[fi]?.getD default)
  return ({ func := finalFunc, used, finalCnt := 0, terminated, rejected, initCnt := 0, readCallees },
          sums, st)

/-- Cached dependency-tracked speculative-parallel `inlineHelpersOrderLoopWithSums` (`.lirInlHelp`),
100% bit-identical to `Lir.Opt.inlineHelpersOrderLoopWithSums`. Runs parallel waves of up to
`min remFuel workers` callers whose inlined callees do not overlap with modified functions in the
wave, falling back cleanly whenever a caller reads a callee modified earlier in the wave. -/
def inlineHelpersPassCached (cfg : CacheConfig) (flags : CompileFlags)
    (deny : Lir.Opt.CopyDeny) (workers fuel : Nat) (skipFns0 : Src.NatSet)
    (p : Lir.Program) (sums : Array (Option Lir.Opt.CallSummary)) :
    IO (Lir.Program × Array (Option Lir.Opt.CallSummary) × StageStats) := do
  let order0 := Lir.Opt.hotFuncOrder p.funcs
  if fuel == 0 || p.funcs.size == 0 then
    return (p, sums, {})
  let effWorkers := min workers maxWorkers
  let mut remFuel := fuel
  let mut skipFns := skipFns0
  let mut curOrder := order0
  let mut q := p
  let mut curSums := sums
  let mut st : StageStats := {}
  for _ in [0:(fuel + 1)] do
    if remFuel == 0 || curOrder.isEmpty then break
    let ordArr := curOrder.toArray
    -- Parallel Phase 1 scan over remaining order
    let hasSiteArr : Array Bool :=
      Lir.Opt.parMapRangeWeighted effWorkers
        (fun idx => Lir.Opt.funcWeight q (ordArr[idx]?.getD 0)) ordArr.size fun idx =>
          let fi := ordArr[idx]!
          !skipFns.contains fi && (Lir.Opt.findHelperCallSite q fi deny).isSome
    -- Advance past leading non-candidates
    let mut firstCand : Nat := ordArr.size
    for idx in [0:ordArr.size] do
      if hasSiteArr[idx]?.getD false then
        firstCand := idx
        break
    if firstCand ≥ ordArr.size then break
    -- Collect up to `min remFuel effWorkers` candidates for this speculative wave
    let waveCap := min remFuel effWorkers
    let mut waveFis : Array FunId := Array.mkEmpty waveCap
    for idx in [firstCand:ordArr.size] do
      if waveFis.size ≥ waveCap then break
      if hasSiteArr[idx]?.getD false then
        waveFis := waveFis.push (ordArr[idx]!)
    let stWaveInit := Lir.Opt.SumTrack.init q
    let initOver := sumTrackOverCap stWaveInit curSums
    if effWorkers ≤ 1 || waveFis.size ≤ 1 then
      let fi := waveFis[0]!
      let (e, s', st1) ←
        drainOneInlHelpCached cfg flags deny 0 fi remFuel q curSums initOver
      st := st.add st1
      if let some F := q.funcs[fi]? then
        if e.func != F then q := { q with funcs := q.funcs.set! fi e.func }
      curSums := s'
      if e.rejected then skipFns := skipFns.insert fi
      remFuel := remFuel - e.used
      curOrder := (ordArr.extract (firstCand + 1) ordArr.size).toList
    else
      let qSnap := q
      let sumsSnap := curSums
      let (computed, stWave) ← parMapIdxIO effWorkers
          (fun k => Lir.Opt.funcWeight qSnap (waveFis[k]?.getD 0))
          waveFis.size fun wTag k => do
        let fi := waveFis[k]!
        let (entry, _, st1) ←
          drainOneInlHelpCached cfg flags deny wTag fi remFuel qSnap sumsSnap initOver
        return ((fi, entry), st1)
      st := st.add stWave
      let spec : Array (Option CachedDrainEntry) :=
        computed.foldl (init := Array.replicate qSnap.funcs.size none) fun acc (fi, e) =>
          acc.set! fi (some e)
      -- Exact order replay with non-interference tracking (`modified` vs `readCallees`)
      let mut modified : Src.NatSet := .leaf
      let mut stTrack := stWaveInit
      let mut ifaceClean := true
      let mut nextIdx := firstCand
      let mut progressed := false
      for idx in [firstCand:ordArr.size] do
        if remFuel == 0 then break
        let fi := ordArr[idx]!
        if skipFns.contains fi then
          nextIdx := idx + 1
          continue
        if !(hasSiteArr[idx]?.getD false) then
          -- Safe to skip iff no callee of `fi` was modified earlier in this wave
          let calleeModified := match q.funcs[fi]? with
            | some F => (lirFuncCallees F).any fun g => g != fi && modified.contains g
            | none => false
          if calleeModified then break
          nextIdx := idx + 1
          continue
        match spec[fi]? with
        | some (some e) =>
            let readConflict := e.readCallees.toList.any fun (g, _) => g != fi && modified.contains g
            let fuelOk := e.used ≤ remFuel && (e.terminated || e.used == remFuel)
            if stTrack.isClean && ifaceClean && !modified.contains fi && !readConflict && fuelOk then
              match q.funcs[fi]? with
              | some F =>
                  let G := e.func
                  if G != F then
                    q := { q with funcs := q.funcs.set! fi G }
                    modified := modified.insert fi
                  ifaceClean := G == F || Lir.Opt.funcIfaceEqB F G
                  stTrack := stTrack.step F G
                  curSums := if stTrack.isClean then curSums else Lir.Opt.localSums q
                  if e.rejected then skipFns := skipFns.insert fi
                  remFuel := remFuel - e.used
                  nextIdx := idx + 1
                  progressed := true
              | none =>
                  nextIdx := idx + 1
            else
              break
        | _ => break
      if !progressed && remFuel > 0 && nextIdx < ordArr.size then
        let fi := ordArr[nextIdx]!
        let curOver := sumTrackOverCap stTrack curSums
        let (e, s', st1) ←
          drainOneInlHelpCached cfg flags deny 0 fi remFuel q curSums curOver
        st := st.add st1
        if let some F := q.funcs[fi]? then
          if e.func != F then q := { q with funcs := q.funcs.set! fi e.func }
        curSums := s'
        if e.rejected then skipFns := skipFns.insert fi
        remFuel := remFuel - e.used
        nextIdx := nextIdx + 1
      curOrder := (ordArr.extract nextIdx ordArr.size).toList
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
    let amap := AlphaFunMap.ofLirFunc none F
    let key := lirLoopVersionKey flags p F
    let outcome ← readEntry cfg .lirLoopVersion key (decodeAlphaLirPlanned F.name amap)
    match outcome with
    | .hit art =>
        if validLirPlannedHit p fi F art then
          return (art.func, { hits := 1 })
        else
          let (G, pl?) := Lir.Opt.loopVersionPair p fi
          let wrote ← match (mkLirPlannedArtifact F G pl?).bind (encodeAlphaLirPlanned amap) with
            | some bs => writeEntry cfg .lirLoopVersion key bs wTag
            | none => pure false
          return (G, { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
    | other =>
        let (corr, ioErr) := outcomeCounts other
        let (G, pl?) := Lir.Opt.loopVersionPair p fi
        let wrote ← match (mkLirPlannedArtifact F G pl?).bind (encodeAlphaLirPlanned amap) with
          | some bs => writeEntry cfg .lirLoopVersion key bs wTag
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
    let amap := AlphaFunMap.ofLirFunc none F
    let key := lirStripMineKey flags p F
    let outcome ← readEntry cfg .lirStripMine key (decodeAlphaLirPlanned F.name amap)
    match outcome with
    | .hit art =>
        if validLirPlannedHit p fi F art then
          return (art.func, { hits := 1 })
        else
          let (G, pl?) := Lir.Opt.stripMinePair p fi
          let wrote ← match (mkLirPlannedArtifact F G pl?).bind (encodeAlphaLirPlanned amap) with
            | some bs => writeEntry cfg .lirStripMine key bs wTag
            | none => pure false
          return (G, { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
    | other =>
        let (corr, ioErr) := outcomeCounts other
        let (G, pl?) := Lir.Opt.stripMinePair p fi
        let wrote ← match (mkLirPlannedArtifact F G pl?).bind (encodeAlphaLirPlanned amap) with
          | some bs => writeEntry cfg .lirStripMine key bs wTag
          | none => pure false
        return (G, { misses := 1, corrupt := corr, ioErrors := ioErr,
                     writes := if wrote then 1 else 0 })
  return ({ p with funcs }, st)

/-- Run `runLirOptCached` while also capturing per-subpass wall-time breakdown (`Array (String × Nat)`).
100% bit-identical to `Lir.Opt.runPar workers p deny`. -/
def runLirOptCachedTimed (store? : Option CacheConfig) (flags : CompileFlags) (workers : Nat)
    (p : Lir.Program) (deny : Lir.Opt.CopyDeny := .leaf) (traceStages : Bool := false) :
    IO (Lir.Program × StageStats × Array (String × Nat)) := do
  let t0 ← IO.monoMsNow
  let effWorkers := min workers maxWorkers
  let logStage (lbl : String) (ms : Nat) (extra : String := "") : IO Unit := do
    if traceStages then
      let sfx := if extra.isEmpty then "" else s!" ({extra})"
      IO.eprintln s!"[stage] {lbl}: {ms} ms{sfx}"
      (← IO.getStderr).flush
  let timeStep {α : Type} (lbl : String) (act : Unit → α) (acc : Array (String × Nat)) :
      IO (α × Array (String × Nat)) := do
    let s0 ← IO.monoMsNow
    let v ← IO.lazyPure act
    let dt := (← IO.monoMsNow) - s0
    logStage lbl dt
    return (v, acc.push (lbl, dt))
  match store? with
  | none =>
      let mut prof : Array (String × Nat) := #[]
      let (p1, prof1) ← timeStep "lir.local" (fun _ => Lir.Opt.runLocalPar effWorkers p) prof
      prof := prof1
      let (sums1, prof2) ← timeStep "lir.sums0" (fun _ => Lir.Opt.localSums p1) prof
      prof := prof2
      let ((p1s, sums1s), prof3) ← timeStep "lir.slowExit" (fun _ =>
        Lir.Opt.slowExitPassParWithSums effWorkers (List.range p.funcs.size) p1 sums1) prof
      prof := prof3
      let ((p1m, sums1m), prof4) ← timeStep "lir.mj1" (fun _ =>
        Lir.Opt.mergeJumpPassLoopParWithSums effWorkers Lir.Opt.mergeJumpPassFuel .leaf p1s sums1s) prof
      prof := prof4
      let ((p1v, sums1v), prof5) ← timeStep "lir.verOddFn" (fun _ =>
        Lir.Opt.versionOddFuncLoopParWithSums effWorkers Lir.Opt.versionOddFuncFuel .leaf p1m sums1m) prof
      prof := prof5
      let ((p2, sums2), prof6) ← timeStep "lir.inlTail" (fun _ =>
        Lir.Opt.inlineTailOrderLoopWithSums deny Lir.Opt.tailInlineFuel .leaf
          (Lir.Opt.hotFuncOrder p1v.funcs) p1v sums1v) prof
      prof := prof6
      let ((p3, sums3), prof7) ← timeStep "lir.inlHelp" (fun _ =>
        Lir.Opt.inlineHelpersOrderLoopWithSums deny Lir.Opt.helperInlineFuel .leaf
          (Lir.Opt.hotFuncOrder p2.funcs) p2 sums2) prof
      prof := prof7
      let ((p3t, sums3t), prof8) ← timeStep "lir.tailLoop" (fun _ =>
        Lir.Opt.tailLoopPassParWithSums effWorkers (List.range p.funcs.size) p3 sums3) prof
      prof := prof8
      let ((p4, sums4), prof9) ← timeStep "lir.verOdd" (fun _ =>
        Lir.Opt.versionOddLoopParWithSums effWorkers Lir.Opt.versionOddFuel .leaf p3t sums3t) prof
      prof := prof9
      let ((p5, sums5), prof10) ← timeStep "lir.ifConv" (fun _ =>
        Lir.Opt.ifConvLoopParWithSums effWorkers Lir.Opt.ifConvFuel .leaf p4 sums4) prof
      prof := prof10
      let ((p6, sums6), prof11) ← timeStep "lir.inlSelf" (fun _ =>
        Lir.Opt.inlineSelfLoopParWithSums effWorkers Lir.Opt.selfInlineFuel .leaf .leaf p5 sums5) prof
      prof := prof11
      let ((p7, sums7), prof12) ← timeStep "lir.unroll1" (fun _ =>
        Lir.Opt.unrollLoopParWithSums effWorkers Lir.Opt.unrollFuel .leaf p6 sums6) prof
      prof := prof12
      let ((p8, _), prof13) ← timeStep "lir.sinkLoad" (fun _ =>
        Lir.Opt.sinkLoadPassLoopParWithSums effWorkers Lir.Opt.sinkLoadPassFuel .leaf p7 sums7) prof
      prof := prof13
      let (p9v, prof14) ← timeStep "lir.loopVer" (fun _ =>
        Lir.Opt.runLoopVersionPar effWorkers p8) prof
      prof := prof14
      let ((p9, _), prof15) ← timeStep "lir.mj2" (fun _ =>
        Lir.Opt.mergeJumpPassLoopParWithSums effWorkers Lir.Opt.mergeJumpPassFuel
          (Lir.Opt.sameFuncs p8 p9v) p9v (Lir.Opt.localSums p9v)) prof
      prof := prof15
      let unchanged := Lir.Opt.sameFuncs p8 p9
      let (q0, prof16) ← timeStep "lir.sm4" (fun _ =>
        Lir.Opt.runStripMine4Par effWorkers p9) prof
      prof := prof16
      let ((q1, _), prof17) ← timeStep "lir.unroll2" (fun _ =>
        Lir.Opt.unrollLoopParWithSums effWorkers Lir.Opt.postUnrollFuel
          (Lir.Opt.unionNatSets unchanged (Lir.Opt.diffFuncs p9 q0))
          q0 (Lir.Opt.localSums q0)) prof
      prof := prof17
      let (q2, prof18) ← timeStep "lir.sm" (fun _ =>
        Lir.Opt.runStripMinePar effWorkers q1) prof
      prof := prof18
      let ((q3, _), prof19) ← timeStep "lir.mj3" (fun _ =>
        Lir.Opt.mergeJumpPassLoopParWithSums effWorkers Lir.Opt.mergeJumpPassFuel
          (Lir.Opt.sameFuncs p9 q2) q2 (Lir.Opt.localSums q2)) prof
      prof := prof19
      return (q3, { wallMs := (← IO.monoMsNow) - t0 }, prof)
  | some cfg =>
      let cfg ← prepareCache cfg
      let effFlags : CompileFlags := { flags with denyHash := copyDenyHash deny }
      let mut prof : Array (String × Nat) := #[]
      let t1 ← IO.monoMsNow
      let (p1, st1) ← runLocalCached (some cfg) effFlags effWorkers p
      let dt1 := (← IO.monoMsNow) - t1
      logStage "lir.local" dt1 s!"hits={st1.hits} misses={st1.misses}"
      prof := prof.push ("lir.local", dt1)
      let (sums1, prof1) ← timeStep "lir.sums0" (fun _ => Lir.Opt.localSums p1) prof
      prof := prof1
      let t1s ← IO.monoMsNow
      let (p1s, sums1s, st1s) ← slowExitPassCached cfg effFlags effWorkers (List.range p.funcs.size) p1 sums1
      let dt1s := (← IO.monoMsNow) - t1s
      logStage "lir.slowExit" dt1s s!"hits={st1s.hits} misses={st1s.misses}"
      prof := prof.push ("lir.slowExit", dt1s)
      let t1m ← IO.monoMsNow
      let (p1m, sums1m, st1m) ← mergeJumpPassCached cfg effFlags effWorkers Lir.Opt.mergeJumpPassFuel
        .leaf p1s sums1s
      let dt1m := (← IO.monoMsNow) - t1m
      logStage "lir.mj1" dt1m s!"hits={st1m.hits} misses={st1m.misses}"
      prof := prof.push ("lir.mj1", dt1m)
      let t1v ← IO.monoMsNow
      let (p1v, sums1v, st1v) ← versionOddFuncPassCached cfg effFlags effWorkers
        Lir.Opt.versionOddFuncFuel .leaf p1m sums1m
      let dt1v := (← IO.monoMsNow) - t1v
      logStage "lir.verOddFn" dt1v s!"hits={st1v.hits} misses={st1v.misses}"
      prof := prof.push ("lir.verOddFn", dt1v)
      let ((p2, sums2), prof3) ← timeStep "lir.inlTail" (fun _ =>
        Lir.Opt.inlineTailOrderLoopWithSums deny Lir.Opt.tailInlineFuel
          .leaf (Lir.Opt.hotFuncOrder p1v.funcs) p1v sums1v) prof
      prof := prof3
      let t3 ← IO.monoMsNow
      let (p3, sums3, st3) ← inlineHelpersPassCached cfg effFlags deny effWorkers
        Lir.Opt.helperInlineFuel .leaf p2 sums2
      let dt3 := (← IO.monoMsNow) - t3
      logStage "lir.inlHelp" dt3 s!"hits={st3.hits} misses={st3.misses}"
      prof := prof.push ("lir.inlHelp", dt3)
      let t3t ← IO.monoMsNow
      let (p3t, sums3t, st3t) ← tailLoopPassCached cfg effFlags effWorkers (List.range p.funcs.size) p3 sums3
      let dt3t := (← IO.monoMsNow) - t3t
      logStage "lir.tailLoop" dt3t s!"hits={st3t.hits} misses={st3t.misses}"
      prof := prof.push ("lir.tailLoop", dt3t)
      let t4 ← IO.monoMsNow
      let (p4, sums4, st4) ← versionOddPassCached cfg effFlags effWorkers
        Lir.Opt.versionOddFuel .leaf p3t sums3t
      let dt4 := (← IO.monoMsNow) - t4
      logStage "lir.verOdd" dt4 s!"hits={st4.hits} misses={st4.misses}"
      prof := prof.push ("lir.verOdd", dt4)
      let t5 ← IO.monoMsNow
      let (p5, sums5, st5) ← ifConvPassCached cfg effFlags effWorkers
        Lir.Opt.ifConvFuel .leaf p4 sums4
      let dt5 := (← IO.monoMsNow) - t5
      logStage "lir.ifConv" dt5 s!"hits={st5.hits} misses={st5.misses}"
      prof := prof.push ("lir.ifConv", dt5)
      let t6 ← IO.monoMsNow
      let (p6, sums6, st6) ← inlineSelfPassCached cfg effFlags effWorkers
        Lir.Opt.selfInlineFuel .leaf .leaf p5 sums5
      let dt6 := (← IO.monoMsNow) - t6
      logStage "lir.inlSelf" dt6 s!"hits={st6.hits} misses={st6.misses}"
      prof := prof.push ("lir.inlSelf", dt6)
      let t7 ← IO.monoMsNow
      let (p7, sums7, st7) ← unrollPassCached cfg effFlags effWorkers
        Lir.Opt.unrollFuel .leaf p6 sums6
      let dt7 := (← IO.monoMsNow) - t7
      logStage "lir.unroll1" dt7 s!"hits={st7.hits} misses={st7.misses}"
      prof := prof.push ("lir.unroll1", dt7)
      let t8 ← IO.monoMsNow
      let (p8, _, st8) ← sinkLoadPassCached cfg effFlags effWorkers
        Lir.Opt.sinkLoadPassFuel .leaf p7 sums7
      let dt8 := (← IO.monoMsNow) - t8
      logStage "lir.sinkLoad" dt8 s!"hits={st8.hits} misses={st8.misses}"
      prof := prof.push ("lir.sinkLoad", dt8)
      let tLv ← IO.monoMsNow
      let (p9v, stLv) ← runLoopVersionCached cfg effFlags effWorkers p8
      let dtLv := (← IO.monoMsNow) - tLv
      logStage "lir.loopVer" dtLv s!"hits={stLv.hits} misses={stLv.misses}"
      prof := prof.push ("lir.loopVer", dtLv)
      let t9m ← IO.monoMsNow
      let (p9, _, st9m) ← mergeJumpPassCached cfg effFlags effWorkers Lir.Opt.mergeJumpPassFuel
        (Lir.Opt.sameFuncs p8 p9v) p9v (Lir.Opt.localSums p9v)
      let dt9m := (← IO.monoMsNow) - t9m
      logStage "lir.mj2" dt9m s!"hits={st9m.hits} misses={st9m.misses}"
      prof := prof.push ("lir.mj2", dt9m)
      let unchanged := Lir.Opt.sameFuncs p8 p9
      let (q0, prof10) ← timeStep "lir.sm4" (fun _ => Lir.Opt.runStripMine4Par effWorkers p9) prof
      prof := prof10
      let tU2 ← IO.monoMsNow
      let (q1, _, stU2) ← unrollPassCached cfg effFlags effWorkers Lir.Opt.postUnrollFuel
        (Lir.Opt.unionNatSets unchanged (Lir.Opt.diffFuncs p9 q0)) q0 (Lir.Opt.localSums q0)
      let dtU2 := (← IO.monoMsNow) - tU2
      logStage "lir.unroll2" dtU2 s!"hits={stU2.hits} misses={stU2.misses}"
      prof := prof.push ("lir.unroll2", dtU2)
      let tSm ← IO.monoMsNow
      let (q2, stSm) ← runStripMineCached cfg effFlags effWorkers q1
      let dtSm := (← IO.monoMsNow) - tSm
      logStage "lir.sm" dtSm s!"hits={stSm.hits} misses={stSm.misses}"
      prof := prof.push ("lir.sm", dtSm)
      let tQm ← IO.monoMsNow
      let (q3, _, stQm) ← mergeJumpPassCached cfg effFlags effWorkers Lir.Opt.mergeJumpPassFuel
        (Lir.Opt.sameFuncs p9 q2) q2 (Lir.Opt.localSums q2)
      let dtQm := (← IO.monoMsNow) - tQm
      logStage "lir.mj3" dtQm s!"hits={stQm.hits} misses={stQm.misses}"
      prof := prof.push ("lir.mj3", dtQm)
      let agg := st1.add (st1s.add (st1m.add (st1v.add (st3.add (st3t.add (st4.add
        (st5.add (st6.add (st7.add (st8.add (stLv.add (st9m.add (stU2.add (stSm.add stQm))))))))))))))
      return (q3, { agg with wallMs := (← IO.monoMsNow) - t0 }, prof)

/-- Full incremental per-function `Lir.Opt` pipeline (`runLirOptCached`), 100% bit-identical to
`Lir.Opt.runPar workers p deny` (and therefore `Lir.Opt.run p deny`). -/
def runLirOptCached (store? : Option CacheConfig) (flags : CompileFlags) (workers : Nat)
    (p : Lir.Program) (deny : Lir.Opt.CopyDeny := .leaf) : IO (Lir.Program × StageStats) := do
  let (q, st, _) ← runLirOptCachedTimed store? flags workers p deny
  return (q, st)

/-! ## Stage-3 Per-Function Back-End Cache (`Select` + `Alloc` + `Stacking`) -/

/-- Per-function instruction selection + Vec16 + target retargeting + DAG scheduling,
100% bit-identical to `Xv.Select.selectFor isa?` / `Xv.Select.runFor isa?`
(delegates directly to `Xv.Select.selectFunc` and `Xv.Select.postSelectFunc`). -/
def selectFuncFor (isa? : Option Xv.Select.IsaTarget) (fi : FunId) (f : Lir.Func) :
    Except Xv.Select.Error (Xv.Func Lir.VReg) := do
  let (f0, _) ← (Xv.Select.selectFunc false fi f).run {}
  pure (Xv.Select.postSelectFunc isa? f0)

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
  stageBreakdown : Array (String × Nat) := #[]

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
      let tSel0 ← IO.monoMsNow
      let xv0Res ← IO.lazyPure fun _ => Xv.Select.selectForPar effWorkers isa? compactLir
      let dtSel := (← IO.monoMsNow) - tSel0
      match xv0Res with
      | .error e => return .error (.select e)
      | .ok xv0 =>
          let tExt0 ← IO.monoMsNow
          let xv ← IO.lazyPure fun _ => match externCtx? with
            | some ctx =>
                if ctx.externTable.isEmpty then xv0
                else Xv.ExternLower.run isa? ctx.externTable ctx.src ctx.fir ctx.gcMap ctx.addrNames xv0
            | none => xv0
          let dtExt := (← IO.monoMsNow) - tExt0
          let tAlloc0 ← IO.monoMsNow
          let allocRes ← IO.lazyPure fun _ => Xv.Alloc.runProducerPar effWorkers env xv
          let dtAlloc := (← IO.monoMsNow) - tAlloc0
          match allocRes with
          | .error msg => return .error (.alloc msg)
          | .ok allocated =>
              let tStk0 ← IO.monoMsNow
              let frames ← IO.lazyPure fun _ => Xv.Stacking.producePar effWorkers allocated.program
              let dtStk := (← IO.monoMsNow) - tStk0
              let dt := (← IO.monoMsNow) - t0
              return .ok {
                lprogram := allocated.program
                allocOuts := allocated.outs
                frames
                combinedStats := { misses := compactLir.funcs.size, wallMs := dt }
                stageBreakdown := #[("select", dtSel), ("externLower", dtExt), ("alloc", dtAlloc), ("stackProduce", dtStk)]
              }
  | some cfg =>
      let cfg ← prepareCache cfg
      let effFlags : CompileFlags :=
        { flags with isa := isa?, allowRbp := env.allowRbp, externsEnabled := hasExterns }
      if !hasExterns then
        let t0 ← IO.monoMsNow
        let weight := fun fi => lirFuncWeight (compactLir.funcs[fi]?.getD default)
        let recomputeCombined (wTag fi : Nat) (f : Lir.Func) (amap : AlphaFunMap) (key : CacheKey)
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
                      let wrote ← match encodeAlphaBackendFunc amap art with
                        | some bs => writeEntry cfg .backendFunc key bs wTag
                        | none => pure false
                      return .ok ((xl, alloc, frame),
                        { misses := 1, corrupt := corr, ioErrors := ioErr,
                          writes := if wrote then 1 else 0 })
        let res ← parMapIdxIOE (ε := BackendFuncError) effWorkers weight compactLir.funcs.size
          fun wTag fi => do
            let f := compactLir.funcs[fi]!
            let amap := AlphaFunMap.ofLirFunc none f
            let key := backendFuncKey effFlags env f
            let outcome ← readEntry cfg .backendFunc key (decodeAlphaBackendFunc f.name amap)
            match outcome with
            | .hit art =>
                if checkXvFuncWf compactLir #[] fi f art.xvFunc then
                  match validateAllocAndFrame env #[] fi art.xvFunc art.alloc art.frame with
                  | some xl =>
                      return .ok ((xl, art.alloc, art.frame), { hits := 1 })
                  | none =>
                      recomputeCombined wTag fi f amap key 1 0
                else
                  recomputeCombined wTag fi f amap key 1 0
            | other =>
                let (corr, ioErr) := outcomeCounts other
                recomputeCombined wTag fi f amap key corr ioErr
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
            let amap := AlphaFunMap.ofLirFunc none f
            let key := xvSelectKey effFlags f
            let outcome ← readEntry cfg .xvSelect key (decodeAlphaXvFunc f.name amap)
            match outcome with
            | .hit xf =>
                if checkXvFuncWf compactLir #[] fi f xf then
                  return .ok (xf, { hits := 1 })
                else
                  match (selectFuncFor isa? fi f).mapError .select with
                  | .error e => return .error e
                  | .ok xf' =>
                      let wrote ← match encodeAlphaXvFunc amap xf' with
                        | some bs => writeEntry cfg .xvSelect key bs wTag
                        | none => pure false
                      return .ok (xf', { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
            | other =>
                let (corr, ioErr) := outcomeCounts other
                match (selectFuncFor isa? fi f).mapError .select with
                | .error e => return .error e
                | .ok xf' =>
                    let wrote ← match encodeAlphaXvFunc amap xf' with
                      | some bs => writeEntry cfg .xvSelect key bs wTag
                      | none => pure false
                    return .ok (xf', { misses := 1, corrupt := corr, ioErrors := ioErr,
                                       writes := if wrote then 1 else 0 })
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
