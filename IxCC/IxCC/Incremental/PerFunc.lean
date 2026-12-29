import IxCC.Incremental.Store
import IxCC.Anf.Convert
import IxCC.Lir.Opt.Driver
import IxCC.Xv.Select.Driver
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Stacking.Run
import IxCC.Xv.ExternLower

/-!
# Per-Function & Per-Constant Incremental Compilation Passes (`IxCC.Incremental.PerFunc`)

Untrusted producer-side incremental compilation stages backed by the content-addressed
`B2M16` cache (`IxCC.Incremental.Store`):

1. **Stage-1 Front-End / ANF Delta Cache (`anfConvertCached`):**
   Caches `Anf.Convert.global A gl` per constant keyed by `(Ixon constant B2M16 address,
   equation/table theorem B2M16 address, callee arities, canonical Lam.Global)`.
2. **Stage-2 Per-Function `Lir.Opt` Cache (`runLirOptCached`):**
   Bit-for-bit equivalent to `Lir.Opt.runPar workers p deny`, caching per-function
   `runLocal`, `slowExitPass`, `mergeJumpPass`, `tailLoopPass`, `runLoopVersion`, and
   `runStripMine` keyed by input `Lir.Func`, compilation flags, and callee ABI/call-summary
   dependencies.
3. **Stage-3 Per-Function Back-End Cache (`runBackendPerFuncCached`):**
   Bit-for-bit equivalent to `Xv.Select.runFor` + `Xv.ExternLower.run` + `Xv.Alloc.runProducer` +
   `Xv.Stacking.produce`. When no external FFI blobs apply (`externTable.isEmpty`), a single
   combined `.backendFunc` entry maps `Lir.Func → (Xv.Func VReg, Alloc.Output, FrameLayout)`;
   when external FFI blobs apply, splits into `.xvSelect` → `Xv.ExternLower.run` → `.xvAllocStack`.

All parallel stages use deterministic LPT bucket partitioning (`Lir.Opt.balanceBuckets`) over
`IO.asTask` with zero shared mutable state across threads and deterministic result/stats gather.
-/

set_option autoImplicit false

namespace IxCC.Incremental.PerFunc

open IxCC.Lir (FunId Label)
open IxCC.Incremental.Codec
open IxCC.Incremental.AnfCodec
open IxCC.Incremental.Key
open IxCC.Incremental.Store

/-! ## Deterministic Parallel LPT IO Helpers -/

/-- Run `f workerTag i` for `i ∈ [0..n)` across up to `workers` LPT-balanced `IO.asTask` pools,
returning results in exact `0..n-1` order plus deterministically summed `StageStats`. -/
def parMapIdxIO {α : Type} [Inhabited α] (workers : Nat) (weight : Nat → Nat) (n : Nat)
    (f : Nat → Nat → IO (α × StageStats)) : IO (Array α × StageStats) := do
  if n == 0 then
    return (#[], {})
  if workers ≤ 1 || n ≤ 1 then
    let mut out := Array.mkEmpty n
    let mut st : StageStats := {}
    for i in [0:n] do
      let (v, s) ← f 0 i
      out := out.push v
      st := st.add s
    return (out, st)
  else
    let w := min workers n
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
    for t in tasks do
      match t.get with
      | .ok chunk =>
          for (i, v, s) in chunk do
            vals := vals.set! i v
            statsArr := statsArr.set! i s
      | .error e =>
          throw e
    let st := statsArr.foldl (init := ({} : StageStats)) StageStats.add
    return (vals, st)

/-- Error-propagating (`Except ε α`) deterministic parallel LPT map over `0..n-1`.
On any error, reports the lowest-index error deterministically. -/
def parMapIdxIOE {ε α : Type} [Inhabited α] (workers : Nat) (weight : Nat → Nat) (n : Nat)
    (f : Nat → Nat → IO (Except ε (α × StageStats))) : IO (Except ε (Array α × StageStats)) := do
  if n == 0 then
    return .ok (#[], {})
  if workers ≤ 1 || n ≤ 1 then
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
    let w := min workers n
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
    for t in tasks do
      match t.get with
      | .ok chunk =>
          for (i, r) in chunk do
            results := results.set! i (some r)
      | .error e =>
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

/-! ## Stage-1 Front-End / ANF Per-Constant Delta Cache -/

/-- Cached per-constant ANF lowering (`Lam.Program → Anf.Program`), 100% bit-identical to
`Anf.convert P`. Each global `(g, gl)` is keyed by `Key.anfConstKey` binding its `Ixon`
constant `B2M16` address, equation/table binding `B2M16` address, referenced callee arities,
and canonical `Lam.Global`. Entries exceeding the total decoder's depth bound (`gdefFits`)
compute cleanly without writing. -/
def anfConvertCached (store? : Option CacheConfig) (flags : CompileFlags) (workers : Nat)
    (src : Src.Program) (P : Lam.Program) : IO (Except String (Anf.Program × StageStats)) := do
  let t0 ← IO.monoMsNow
  unless Lam.modesOk P do
    return .error "convert: the Lam program is not ModesOk"
  unless P.roots.all (Anf.Convert.rootStrict P) do
    return .error "convert-root-name: a root has by-name parameters"
  unless (List.range P.size).all (fun g => (P.global? g).isSome) do
    return .error "convert-dense: a global id below the size has no global"
  let A := Anf.Convert.arities P
  let glArr := P.globalList.toArray
  let weight := fun i =>
    match glArr[i]? with
    | some (_, gl) => gl.body.nodes + 1
    | none => 1
  match ← parMapIdxIOE workers weight glArr.size fun wTag i => do
    let (g, gl) := glArr[i]!
    match store? with
    | none =>
        match (Anf.Convert.global A gl).mapError (s!"global {g}: " ++ ·) with
        | .error e => return .error e
        | .ok gd => return .ok ((g, gd), { misses := 1 })
    | some cfg =>
        let key := anfConstKey flags src A gl
        match ← readEntry cfg .anfConst key decodeAnfGDef with
        | .hit gd => return .ok ((g, gd), { hits := 1 })
        | .miss =>
            match (Anf.Convert.global A gl).mapError (s!"global {g}: " ++ ·) with
            | .error e => return .error e
            | .ok gd =>
                let wrote ← if gdefFits gd then
                    writeEntry cfg .anfConst key (encodeAnfGDef gd) wTag
                  else pure false
                return .ok ((g, gd), { misses := 1, writes := if wrote then 1 else 0 })
        | .corrupt =>
            match (Anf.Convert.global A gl).mapError (s!"global {g}: " ++ ·) with
            | .error e => return .error e
            | .ok gd =>
                let wrote ← if gdefFits gd then
                    writeEntry cfg .anfConst key (encodeAnfGDef gd) wTag
                  else pure false
                return .ok ((g, gd), { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
  with
  | .error e => return .error e
  | .ok (gsArr, st) =>
      let dt := (← IO.monoMsNow) - t0
      let prog : Anf.Program :=
        { globals := Src.NatMap.ofList gsArr.toList, size := P.size, roots := P.roots,
          ctors := P.ctors, known := P.known }
      return .ok (prog, { st with wallMs := dt })

/-! ## Stage-2 Per-Function `Lir.Opt` Cache -/

/-- Cached per-function `Lir.Opt.runLocal`, 100% bit-identical to `Lir.Opt.runLocalPar`. -/
def runLocalCached (store? : Option CacheConfig) (flags : CompileFlags) (workers : Nat)
    (p : Lir.Program) : IO (Lir.Program × StageStats) := do
  let t0 ← IO.monoMsNow
  match store? with
  | none =>
      let q := Lir.Opt.runLocalPar workers p
      return (q, { wallMs := (← IO.monoMsNow) - t0 })
  | some cfg =>
      let (funcs, st) ← parMapIdxIO workers (Lir.Opt.funcWeight p) p.funcs.size fun wTag fi => do
        let F := p.funcs[fi]!
        if Lir.Opt.isTrivialStub F || F.blocks.size > Lir.Opt.maxLocalOptBlocks then
          return (F, {})
        let key := lirLocalKey flags p F
        getOrCompute (some cfg) .lirLocal key encodeLirFunc decodeLirFunc
          (fun _ => (Lir.Opt.localOptPair p fi).1) wTag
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
`Lir.Opt.slowExitPassParWithSums` / `Lir.Opt.slowExitPassWithSums`. -/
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
  if workers ≤ 1 || candFis.size ≤ 1 then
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
            match ← readEntry cfg .lirSlowExit key decodeLirFunc with
            | .hit G =>
                let p' : Lir.Program := if G == F then curP else { curP with funcs := curP.funcs.set! fi G }
                curSums := Lir.Opt.refreshSums curP p' curSums fi
                curP := p'
                st := st.add { hits := 1 }
            | outcome =>
                let corr := match outcome with | .corrupt => 1 | _ => 0
                let (p', s', isPure) := slowExitStepTrackPure curP curSums fi
                let wrote ← match p'.funcs[fi]? with
                  | some G =>
                      if isPure then writeEntry cfg .lirSlowExit key (encodeLirFunc G) 0
                      else pure false
                  | none => pure false
                curP := p'
                curSums := s'
                st := st.add { misses := 1, corrupt := corr, writes := if wrote then 1 else 0 }
    return (curP, curSums, st)
  else
    let (computed, stPre) ← parMapIdxIO workers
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
            match ← readEntry cfg .lirSlowExit key decodeLirFunc with
            | .hit G => return ((fi, some G), { hits := 1 })
            | outcome =>
                let corr := match outcome with | .corrupt => 1 | _ => 0
                let (q, _, isPure) := slowExitStepTrackPure p sums fi
                let g? := q.funcs[fi]?
                let wrote ← match g? with
                  | some G =>
                      if isPure then writeEntry cfg .lirSlowExit key (encodeLirFunc G) wTag
                      else pure false
                  | none => pure false
                return ((fi, g?), { misses := 1, corrupt := corr, writes := if wrote then 1 else 0 })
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
              match ← readEntry cfg .lirSlowExit key decodeLirFunc with
              | .hit G =>
                  let p' : Lir.Program := if G == F then curP else { curP with funcs := curP.funcs.set! fi G }
                  curSums := Lir.Opt.refreshSums curP p' curSums fi
                  curP := p'
                  st := st.add { hits := 1 }
              | outcome =>
                  let corr := match outcome with | .corrupt => 1 | _ => 0
                  let (p', s', isPure) := slowExitStepTrackPure curP curSums fi
                  let wrote ← match p'.funcs[fi]? with
                    | some G =>
                        if isPure then writeEntry cfg .lirSlowExit key (encodeLirFunc G) 0
                        else pure false
                    | none => pure false
                  curP := p'
                  curSums := s'
                  st := st.add { misses := 1, corrupt := corr, writes := if wrote then 1 else 0 }
            sumsClean := false
            ifaceClean := false
    return (curP, curSums, st)

/-- Cached speculative parallel `tailLoopPassWithSums`, 100% bit-identical to
`Lir.Opt.tailLoopPassParWithSums` / `Lir.Opt.tailLoopPassWithSums`. -/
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
  if workers ≤ 1 || candFis.size ≤ 1 then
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
            match ← readEntry cfg .lirTailLoop key decodeLirFunc with
            | .hit G =>
                let p' : Lir.Program := if G == F then curP else { curP with funcs := curP.funcs.set! fi G }
                curSums := Lir.Opt.refreshSums curP p' curSums fi
                curP := p'
                st := st.add { hits := 1 }
            | outcome =>
                let corr := match outcome with | .corrupt => 1 | _ => 0
                let (p', s', isPure) := tailLoopAtTrackPure curP curSums fi
                let wrote ← match p'.funcs[fi]? with
                  | some G =>
                      if isPure then writeEntry cfg .lirTailLoop key (encodeLirFunc G) 0
                      else pure false
                  | none => pure false
                curP := p'
                curSums := s'
                st := st.add { misses := 1, corrupt := corr, writes := if wrote then 1 else 0 }
    return (curP, curSums, st)
  else
    let (computed, stPre) ← parMapIdxIO workers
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
            match ← readEntry cfg .lirTailLoop key decodeLirFunc with
            | .hit G => return ((fi, some G), { hits := 1 })
            | outcome =>
                let corr := match outcome with | .corrupt => 1 | _ => 0
                let (q, _, isPure) := tailLoopAtTrackPure p sums fi
                let g? := q.funcs[fi]?
                let wrote ← match g? with
                  | some G =>
                      if isPure then writeEntry cfg .lirTailLoop key (encodeLirFunc G) wTag
                      else pure false
                  | none => pure false
                return ((fi, g?), { misses := 1, corrupt := corr, writes := if wrote then 1 else 0 })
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
              match ← readEntry cfg .lirTailLoop key decodeLirFunc with
              | .hit G =>
                  let p' : Lir.Program := if G == F then curP else { curP with funcs := curP.funcs.set! fi G }
                  curSums := Lir.Opt.refreshSums curP p' curSums fi
                  curP := p'
                  st := st.add { hits := 1 }
              | outcome =>
                  let corr := match outcome with | .corrupt => 1 | _ => 0
                  let (p', s', isPure) := tailLoopAtTrackPure curP curSums fi
                  let wrote ← match p'.funcs[fi]? with
                    | some G =>
                        if isPure then writeEntry cfg .lirTailLoop key (encodeLirFunc G) 0
                        else pure false
                    | none => pure false
                  curP := p'
                  curSums := s'
                  st := st.add { misses := 1, corrupt := corr, writes := if wrote then 1 else 0 }
            sumsClean := false
            ifaceClean := false
    return (curP, curSums, st)

/-- Cached speculative parallel `mergeJumpPassLoopParWithSums`, 100% bit-identical to
`Lir.Opt.mergeJumpPassLoopParWithSums`. -/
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
          match ← readEntry cfg .lirMergeJump key decodeLirFunc with
          | .hit G => return ((fi, some G), { hits := 1 })
          | outcome =>
              let corr := match outcome with | .corrupt => 1 | _ => 0
              let (q, _, isPure) := mergeJumpAtTrackPure p sums fi
              let g? := q.funcs[fi]?
              let wrote ← match g? with
                | some G =>
                    if isPure then writeEntry cfg .lirMergeJump key (encodeLirFunc G) wTag
                    else pure false
                | none => pure false
              return ((fi, g?), { misses := 1, corrupt := corr, writes := if wrote then 1 else 0 })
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
              match ← readEntry cfg .lirMergeJump key decodeLirFunc with
              | .hit G =>
                  let q' : Lir.Program := { q with funcs := q.funcs.set! fi G }
                  curSums := Lir.Opt.refreshSums q q' curSums fi
                  q := q'
                  st := st.add { hits := 1 }
              | outcome =>
                  let corr := match outcome with | .corrupt => 1 | _ => 0
                  let (q', s', isPure) := mergeJumpAtTrackPure q curSums fi
                  let wrote ← match q'.funcs[fi]? with
                    | some G =>
                        if isPure then writeEntry cfg .lirMergeJump key (encodeLirFunc G) 0
                        else pure false
                    | none => pure false
                  q := q'
                  curSums := s'
                  st := st.add { misses := 1, corrupt := corr, writes := if wrote then 1 else 0 }
            sumsClean := false
            ifaceClean := false
  return (q, curSums, st)

/-- Cached per-function `Lir.Opt.runLoopVersion`, 100% bit-identical to `runLoopVersionPar`. -/
def runLoopVersionCached (cfg : CacheConfig) (flags : CompileFlags) (workers : Nat)
    (p : Lir.Program) : IO (Lir.Program × StageStats) := do
  let (funcs, st) ← parMapIdxIO workers (Lir.Opt.funcWeight p) p.funcs.size fun wTag fi => do
    let F := p.funcs[fi]!
    if Lir.Opt.TagUnswitch.trivialStub F || F.blocks.size > Lir.Opt.maxLocalOptBlocks ||
        (Lir.Opt.TagUnswitch.loopHeaders F).isEmpty then
      return (F, {})
    let key := lirLoopVersionKey flags p F
    getOrCompute (some cfg) .lirLoopVersion key encodeLirFunc decodeLirFunc
      (fun _ => (Lir.Opt.loopVersionPair p fi).1) wTag
  return ({ p with funcs }, st)

/-- Cached per-function `Lir.Opt.runStripMine`, 100% bit-identical to `runStripMinePar`. -/
def runStripMineCached (cfg : CacheConfig) (flags : CompileFlags) (workers : Nat)
    (p : Lir.Program) : IO (Lir.Program × StageStats) := do
  let (funcs, st) ← parMapIdxIO workers (Lir.Opt.funcWeight p) p.funcs.size fun wTag fi => do
    let F := p.funcs[fi]!
    if Lir.Opt.TagUnswitch.trivialStub F || F.blocks.size > Lir.Opt.maxLocalOptBlocks ||
        (Lir.Opt.TagUnswitch.loopHeaders F).isEmpty then
      return (F, {})
    let key := lirStripMineKey flags p F
    getOrCompute (some cfg) .lirStripMine key encodeLirFunc decodeLirFunc
      (fun _ => (Lir.Opt.stripMinePair p fi).1) wTag
  return ({ p with funcs }, st)

/-- Full incremental per-function `Lir.Opt` pipeline (`runLirOptCached`), 100% bit-identical to
`Lir.Opt.runPar workers p deny` (and therefore `Lir.Opt.run p deny`). When `store? = none`,
delegates directly to `Lir.Opt.runPar` with zero serialization overhead; when `store? = some cfg`,
combines content-addressed per-function caching with every Pillar-3 parallel `Lir.Opt` pass across
`workers`. -/
def runLirOptCached (store? : Option CacheConfig) (flags : CompileFlags) (workers : Nat)
    (p : Lir.Program) (deny : Lir.Opt.CopyDeny := .leaf) : IO (Lir.Program × StageStats) := do
  let t0 ← IO.monoMsNow
  match store? with
  | none =>
      let q := Lir.Opt.runPar workers p deny
      return (q, { wallMs := (← IO.monoMsNow) - t0 })
  | some cfg =>
      let (p1, st1) ← runLocalCached (some cfg) flags workers p
      let sums1 := Lir.Opt.localSums p1
      let (p1s, sums1s, st1s) ← slowExitPassCached cfg flags workers (List.range p.funcs.size) p1 sums1
      let (p1m, sums1m, st1m) ← mergeJumpPassCached cfg flags workers Lir.Opt.mergeJumpPassFuel
        .leaf p1s sums1s
      let (p1v, sums1v) := Lir.Opt.versionOddFuncLoopParWithSums workers Lir.Opt.versionOddFuncFuel
        .leaf p1m sums1m
      let (p2, sums2) := Lir.Opt.inlineTailOrderLoopWithSums deny Lir.Opt.tailInlineFuel
        .leaf (Lir.Opt.hotFuncOrder p1v.funcs) p1v sums1v
      let (p3, sums3) := Lir.Opt.inlineHelpersOrderLoopWithSums deny Lir.Opt.helperInlineFuel
        .leaf (Lir.Opt.hotFuncOrder p2.funcs) p2 sums2
      let (p3t, sums3t, st3t) ← tailLoopPassCached cfg flags workers (List.range p.funcs.size) p3 sums3
      let (p4, sums4) := Lir.Opt.versionOddLoopParWithSums workers Lir.Opt.versionOddFuel
        .leaf p3t sums3t
      let (p5, sums5) := Lir.Opt.ifConvLoopParWithSums workers Lir.Opt.ifConvFuel
        .leaf p4 sums4
      let (p6, sums6) := Lir.Opt.inlineSelfLoopParWithSums workers Lir.Opt.selfInlineFuel
        .leaf .leaf p5 sums5
      let (p7, sums7) := Lir.Opt.unrollLoopParWithSums workers Lir.Opt.unrollFuel
        .leaf p6 sums6
      let (p8, _) := Lir.Opt.sinkLoadPassLoopParWithSums workers Lir.Opt.sinkLoadPassFuel
        .leaf p7 sums7
      let (p9v, stLv) ← runLoopVersionCached cfg flags workers p8
      let (p9, _, st9m) ← mergeJumpPassCached cfg flags workers Lir.Opt.mergeJumpPassFuel
        (Lir.Opt.sameFuncs p8 p9v) p9v (Lir.Opt.localSums p9v)
      let unchanged := Lir.Opt.sameFuncs p8 p9
      let q0 := Lir.Opt.runStripMine4Par workers p9
      let (q1, _) := Lir.Opt.unrollLoopParWithSums workers Lir.Opt.postUnrollFuel
        (Lir.Opt.unionNatSets unchanged (Lir.Opt.diffFuncs p9 q0))
        q0 (Lir.Opt.localSums q0)
      let (q2, stSm) ← runStripMineCached cfg flags workers q1
      let (q3, _, stQm) ← mergeJumpPassCached cfg flags workers Lir.Opt.mergeJumpPassFuel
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
  replaying cached `(xv, alloc, frame)` and running linear `Xv.Alloc.apply xv alloc`.
- When `!externTable.isEmpty`, runs the **split extern-aware path**:
  1. Cached `.xvSelect` (`Lir.Func → Xv.Func VReg`),
  2. `Xv.ExternLower.run`,
  3. Cached `.xvAllocStack` (`Xv.Func VReg + calleeClobbers + externDeps → (Alloc.Output, FrameLayout)`). -/
def runBackendPerFuncCached (store? : Option CacheConfig) (flags : CompileFlags) (workers : Nat)
    (isa? : Option Xv.Select.IsaTarget) (env : Xv.Xl.Env) (compactLir : Lir.Program)
    (externCtx? : Option ExternLowerCtx := none) :
    IO (Except BackendFuncError BackendPerFuncResult) := do
  let hasExterns := match externCtx? with
    | some ctx => !ctx.externTable.isEmpty
    | none => false
  -- Fast uncached path: delegate directly to kernel-proved parallel Select + Alloc + Stacking
  -- with zero B2M16 key-hashing or serialization overhead.
  match store? with
  | none =>
      let t0 ← IO.monoMsNow
      match Xv.Select.selectForPar workers isa? compactLir with
      | .error e => return .error (.select e)
      | .ok xv0 =>
          let xv := match externCtx? with
            | some ctx =>
                if ctx.externTable.isEmpty then xv0
                else Xv.ExternLower.run isa? ctx.externTable ctx.src ctx.fir ctx.gcMap ctx.addrNames xv0
            | none => xv0
          match Xv.Alloc.runProducerPar workers env xv with
          | .error msg => return .error (.alloc msg)
          | .ok allocated =>
              let frames := Xv.Stacking.producePar workers allocated.program
              let dt := (← IO.monoMsNow) - t0
              return .ok {
                lprogram := allocated.program
                allocOuts := allocated.outs
                frames
                combinedStats := { misses := compactLir.funcs.size, wallMs := dt }
              }
  | some cfg =>
      let effFlags : CompileFlags :=
        { flags with isa := isa?, allowRbp := env.allowRbp, externsEnabled := hasExterns }
      if !hasExterns then
        let t0 ← IO.monoMsNow
        let weight := fun fi => lirFuncWeight (compactLir.funcs[fi]?.getD default)
        let res ← parMapIdxIOE (ε := BackendFuncError) workers weight compactLir.funcs.size
          fun wTag fi => do
            let f := compactLir.funcs[fi]!
            let key := backendFuncKey effFlags env f
            match ← readEntry cfg .backendFunc key decodeBackendFunc with
            | .hit art =>
                match Xv.Alloc.apply art.xvFunc art.alloc with
                | .error msg => return .error (.alloc msg)
                | .ok xl => return .ok ((xl, art.alloc, art.frame), { hits := 1 })
            | outcome =>
                let corr := match outcome with | .corrupt => 1 | _ => 0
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
                            let wrote ← writeEntry cfg .backendFunc key (encodeBackendFunc art) wTag
                            return .ok ((xl, alloc, frame),
                              { misses := 1, corrupt := corr, writes := if wrote then 1 else 0 })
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
        let selRes ← parMapIdxIOE (ε := BackendFuncError) workers selWeight compactLir.funcs.size
          fun wTag fi => do
            let f := compactLir.funcs[fi]!
            let key := xvSelectKey effFlags f
            getOrComputeE (some cfg) .xvSelect key encodeXvFunc decodeXvFunc
              (fun _ => (selectFuncFor isa? fi f).mapError .select) wTag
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
            let allocRes ← parMapIdxIOE (ε := BackendFuncError) workers allocWeight xv.funcs.size
              fun wTag fi => do
                let xf := xv.funcs[fi]!
                let key := xvAllocStackKey effFlags env xv.externs xf
                match ← readEntry cfg .xvAllocStack key decodeAllocStack with
                | .hit art =>
                    match Xv.Alloc.apply xf art.alloc with
                    | .error msg => return .error (.alloc msg)
                    | .ok xl => return .ok ((xl, art.alloc, art.frame), { hits := 1 })
                | outcome =>
                    let corr := match outcome with | .corrupt => 1 | _ => 0
                    match Xv.Alloc.allocFunc env fi xf {} xv.externs with
                    | .error msg => return .error (.alloc msg)
                    | .ok (alloc, _) =>
                        match Xv.Alloc.apply xf alloc with
                        | .error msg => return .error (.alloc msg)
                        | .ok xl =>
                            let frame := Xv.Stacking.FrameLayout.produce xl.facts
                            let art : AllocStackArtifact := { alloc, frame }
                            let wrote ← writeEntry cfg .xvAllocStack key (encodeAllocStack art) wTag
                            return .ok ((xl, alloc, frame),
                              { misses := 1, corrupt := corr, writes := if wrote then 1 else 0 })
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
