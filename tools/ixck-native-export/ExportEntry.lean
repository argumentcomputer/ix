import IxCK.Kernel.Native
import IxCC.BigNat.Proof.NatLibEqns
import IxCC.Nat.Rep

/-!
# `Native` 7-Root Closure Export Entrypoints (`tools/ixck-native-export/ExportEntry.lean`)

Compiled via `ix compile --no-build --consts ... --out native_7roots.ixe`
bundling the 7 placed ABI roots alongside the 16 canonical
`IxCC.BigNat.NatEntry.*_eqn` and 4 `IxCC.NatRep.*_eqn` theorems, then lowered
via `AutoHints` (zero `equations.json` sidecar):

* Multi-root replay-only staging Option-A `.o` for `tools/ixck-native`
  (`--nat-cells --replay-only` emits an uncertified staging object + `.cert`,
  unlike grounded Mode `0x03` executables emitted without `--replay-only`):
    `ixcc compile native_7roots.ixe \
       --root native_env_empty \
       --root native_env_add_batch \
       --root native_check_batch \
       --root native_self_test \
       --root native_worker_cache_empty \
       --root native_check_batch_cached \
       --root native_env_task_count \
       --nat-cells --replay-only --opt \
       --emit-cert ixck_native.cert -o ixck_native.o`
    `ixcc check-cert native_7roots.ixe \
       --root native_env_empty \
       --root native_env_add_batch \
       --root native_check_batch \
       --root native_self_test \
       --root native_worker_cache_empty \
       --root native_check_batch_cached \
       --root native_env_task_count \
       --nat-cells --opt --cert ixck_native.cert -o ixck_native.verified.o`
  Note: `check-cert --nat-cells` is replay-only (skips grounding, `checkSeedClosure`,
  `checkCanonicalRelevance`, and NatLib gates); pass `--stdin` for stdin-mode executables
  and use `ixcc verify-exe FILE --expect-target ADDR --expect-env ADDR` for grounded Mode `0x03`
  verification.
-/

set_option autoImplicit false

/-- Phase-A root 1: allocate an empty `PhaseAEnv` sized for `capHint` constants.
Placed symbol: `cx_native_env_empty.placed`. -/
def native_env_empty (capHint : Nat) : Ix.Kernel.PhaseAEnv :=
  Ix.Kernel.nativeEnvEmpty capHint

/-- Phase-A root 2: decode one `CFK1` `Array UInt32` chunk (`byteLen` valid bytes)
into `PhaseAEnv`, synchronously checking all non-parallel declarations and queueing
verified-hint parallel Phase-B tasks.
Placed symbol: `cx_native_env_add_batch.placed`. -/
def native_env_add_batch (env : Ix.Kernel.PhaseAEnv) (words : Array UInt32) (byteLen : Nat) :
    Ix.Kernel.PhaseAEnv :=
  Ix.Kernel.nativeEnvAddBatch env words byteLen

/-- Phase-B root 3: verify tasks `[lo, hi)` over `mprotect(PROT_READ)`-sealed `PhaseAEnv`
using one warm thread-local `CheckCache`. Returns `hi - lo` on 100% accept, or
`0x80000000 + failedIdx` on first rejection/error.
Placed symbol: `cx_native_check_batch.placed`. -/
def native_check_batch (env : Ix.Kernel.PhaseAEnv) (lo : Nat) (hi : Nat) (fuel : Nat) : Nat :=
  Ix.Kernel.nativeCheckBatch env lo hi fuel

/-- Root 4: standalone grounded `Nat → Nat` self-test (`0 → 1`, `1 → 0`, `2 → 1`).
Placed symbol: `cx_native_self_test.placed`. -/
def native_self_test (caseId : Nat) : Nat :=
  Ix.Kernel.nativeSelfTest caseId

/-- Phase-B root 5: allocate a persistent per-worker `WorkerCache` (`small = 0` for
full slices, non-zero for tiny `--verify-mprotect` batches).
Placed symbol: `cx_native_worker_cache_empty.placed`. -/
def native_worker_cache_empty (small : Nat) : Ix.Kernel.WorkerCache .anon :=
  Ix.Kernel.nativeWorkerCacheEmpty small

/-- Phase-B root 6: verify tasks `[lo, hi)` over `mprotect(PROT_READ)`-sealed `PhaseAEnv`,
threading the worker's persistent `WorkerCache` across slices without per-slice `rt_dec(cache)`.
Placed symbol: `cx_native_check_batch_cached.placed`. -/
def native_check_batch_cached (env : Ix.Kernel.PhaseAEnv)
    (cache : Ix.Kernel.WorkerCache .anon) (lo : Nat) (hi : Nat) (fuel : Nat) :
    Ix.Kernel.WorkerBatchRes :=
  Ix.Kernel.nativeCheckBatchCached env cache lo hi fuel

/-- Phase-A root 7: return the exact number of Phase-B tasks queued in `env`, or
`cfCheckErrBit` if `env.failed = true`.
Placed symbol: `cx_native_env_task_count.placed`. -/
def native_env_task_count (env : Ix.Kernel.PhaseAEnv) : Nat :=
  Ix.Kernel.nativeEnvTaskCount env

namespace Ix.Kernel

/-- Hand-written unfolding equation for `majorToCtorCached` so `AutoHints` does not fall back
to `Nat.brecOn` (Lean's auto `.eq_def` generator hits deep recursion on this large `match`). -/
theorem majorToCtorCached_eqn {md : Mode} (fuel : Nat) (ctx : FinalHEnv md) (depth : Nat)
    (rules : List (HRecRule md)) (major : HExpr md) (cache : CheckCache md) :
    majorToCtorCached fuel ctx depth rules major cache =
      match fuel with
      | 0 => .err
      | fuel + 1 =>
        match hRescuePlan ctx rules major with
        | .none => .ok major cache
        | .k rl cvj cnP T =>
          match inferIOCached fuel ctx depth major cache with
          | .err => .err
          | .ok tm c1 =>
            match whnfCached fuel ctx depth tm c1 with
            | .err => .err
            | .ok tmaj c2 =>
              let sp := hCollectAppSpineAcc tmaj []
              match hExprAsConst? sp.fn with
              | none => .ok major c2
              | some hd =>
                if keyEqArr hd.name T && Nat.beq cvj.levelParams.length hd.levels.length &&
                    Nat.ble cnP sp.args.length then
                  let kArgs := sp.args.take cnP
                  let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) kArgs
                  if !HExpr.looseBVarsBounded 0 fab then .ok major c2
                  else
                    let ⟨wsOk, c2w⟩ := hExprListWscopedC depth kArgs c2
                    if !wsOk then .ok major c2w
                    else
                      let ⟨subOk, c2s⟩ := hExprListFvarLeavesSubC major kArgs c2w
                      if !subOk then .ok major c2s
                      else
                        let (ctorTy, c2a) := constTyAtH cvj hd.levels c2s
                        match iotaCertsSpineCached fuel ctx depth false ctorTy [] kArgs c2a with
                        | .err => .err
                        | .ok false c3 => .ok major c3
                        | .ok true c3 =>
                          match inferIOCached fuel ctx depth fab c3 with
                          | .err => .err
                          | .ok tf c4 =>
                            match defeqCached fuel ctx depth true tmaj tf c4 with
                            | .err => .err
                            | .ok false c5 => .ok major c5
                            | .ok true c5 =>
                              match proofIrrelCached fuel ctx depth fab major c5 with
                              | .err => .err
                              | .ok true c6 => .ok fab c6
                              | .ok false c6 => .ok major c6
                else .ok major c2
        | .eta rl cvj T cvT caps =>
          match inferIOCached fuel ctx depth major cache with
          | .err => .err
          | .ok tm c1 =>
            match whnfCached fuel ctx depth tm c1 with
            | .err => .err
            | .ok tmaj c2 =>
              let sp := hCollectAppSpineAcc tmaj []
              match hExprAsConst? sp.fn with
              | none => .ok major c2
              | some hd =>
                if keyEqArr hd.name T && Nat.beq sp.args.length caps.etaParams &&
                    Nat.beq hd.levels.length cvT.levelParams.length &&
                    capsNeverZeroFO cvT.levelParams hd.levels caps &&
                    (hTowerSlotsAll ctx T caps.etaFields || hRecSlotsAll ctx T caps.etaFields) then
                  let fabArgs := hEtaFabArgsE ctx T hd.levels sp.args major caps.etaFields
                  let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) fabArgs
                  if !HExpr.looseBVarsBounded 0 fab then .ok major c2
                  else
                    let ⟨majOk, c2m⟩ :=
                      if Nat.beq caps.etaFields 0 then ⟨true, c2⟩ else hWscopedC depth major c2
                    if !majOk then .ok major c2m
                    else
                      let ⟨wsOk, c2w⟩ := hExprListWscopedC depth sp.args c2m
                      if !wsOk then .ok major c2w
                      else
                        let ⟨subOk, c2s⟩ := hExprListFvarLeavesSubC major sp.args c2w
                        if !subOk then .ok major c2s
                        else
                          let (ctorTy, c2a) := constTyAtH cvj hd.levels c2s
                          match iotaCertsSpineCached fuel ctx depth false ctorTy [] fabArgs c2a with
                          | .err => .err
                          | .ok false c3 => .ok major c3
                          | .ok true c3 =>
                            match structEtaCertWithCached fuel ctx depth fab major tmaj c3 with
                            | .err => .err
                            | .ok true c4 => .ok fab c4
                            | .ok false c4 =>
                              if Nat.beq caps.etaFields 0 then
                                match proofIrrelCached fuel ctx depth fab major c4 with
                                | .err => .err
                                | .ok true c5 => .ok fab c5
                                | .ok false c5 => .ok major c5
                              else .ok major c4
                else .ok major c2
        | .andR rl cvj cnP =>
          match inferIOCached fuel ctx depth major cache with
          | .err => .err
          | .ok tm c1 =>
            match whnfCached fuel ctx depth tm c1 with
            | .err => .err
            | .ok tmaj c2 =>
              let sp := hCollectAppSpineAcc tmaj []
              match hExprAsConst? sp.fn with
              | none => .ok major c2
              | some hd =>
                if keyEqArr hd.name andName && Nat.beq sp.args.length cnP &&
                    Nat.beq cvj.levelParams.length hd.levels.length &&
                    hAndRescueSlots ctx rl.ctor cnP hd.levels then
                  let fabArgs := sp.args ++ [HExpr.mkProj andName 0 major, HExpr.mkProj andName 1 major]
                  let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) fabArgs
                  if !HExpr.looseBVarsBounded 0 fab then .ok major c2
                  else
                    let ⟨majOk, c2m⟩ := hWscopedC depth major c2
                    if !majOk then .ok major c2m
                    else
                      let ⟨wsOk, c2w⟩ := hExprListWscopedC depth sp.args c2m
                      if !wsOk then .ok major c2w
                      else
                        let ⟨subOk, c2s⟩ := hExprListFvarLeavesSubC major sp.args c2w
                        if !subOk then .ok major c2s
                        else
                          let (ctorTy, c2a) := constTyAtH cvj hd.levels c2s
                          match iotaCertsSpineCached fuel ctx depth false ctorTy [] fabArgs c2a with
                          | .err => .err
                          | .ok false c3 => .ok major c3
                          | .ok true c3 =>
                            match inferIOCached fuel ctx depth fab c3 with
                            | .err => .err
                            | .ok tf c4 =>
                              match defeqCached fuel ctx depth true tmaj tf c4 with
                              | .err => .err
                              | .ok false c5 => .ok major c5
                              | .ok true c5 =>
                                match proofIrrelCached fuel ctx depth fab major c5 with
                                | .err => .err
                                | .ok true c6 => .ok fab c6
                                | .ok false c6 => .ok major c6
                else .ok major c2 := by
  cases fuel <;> rfl

/-- Hand-written unfolding equation for `defeqCoreCached` so `AutoHints` does not fall back
to `Nat.brecOn` (Lean's auto `.eq_def` generator hits deep recursion on this large `match`). -/
theorem defeqCoreCached_eqn {md : Mode} (fuel : Nat) (ctx : FinalHEnv md) (depth : Nat)
    (pi : Bool) (a' b' : HExpr md) (cache : CheckCache md) :
    defeqCoreCached fuel ctx depth pi a' b' cache =
      match fuel with
      | 0 => .err
      | fuel + 1 =>
        if hexprEqFO a' b' then .ok true cache
        else
          let k := HExpr.clampDepthPair depth a' b'
          if Nat.blt k depth then defeqCoreCached fuel ctx k pi a' b' cache
          else if pi && !hExprQuickPair a' b' &&
              proofFastIsYesFO (hProofFastPair ctx a' b') then
            .ok true cache
          else
            let propStep : CacheBoolRes md :=
              if pi && !hExprQuickPair a' b' then propIrrelCached fuel ctx depth a' b' cache
              else .ok false cache
            match propStep with
            | .err => .err
            | .ok true c1 => .ok true c1
            | .ok false c1 =>
              let redL : CacheOptRes md :=
                if hIsNatRedCandidate a' && Nat.beq (HExpr.fvarBound a') 0 then
                  reduceNatCached fuel ctx 0 a' c1
                else .ok none c1
              match redL with
              | .err => .err
              | .ok (some a₂) c2 =>
                if hExprIsLit a₂ then defeqCoreCached fuel ctx depth true a₂ b' c2
                else
                  match whnfCoreCached fuel ctx true depth a₂ c2 with
                  | .err => .err
                  | .ok a₂' c3 => defeqCoreCached fuel ctx depth true a₂' b' c3
              | .ok none c2 =>
                let redR : CacheOptRes md :=
                  if hIsNatRedCandidate b' && Nat.beq (HExpr.fvarBound b') 0 then
                    reduceNatCached fuel ctx 0 b' c2
                  else .ok none c2
                match redR with
                | .err => .err
                | .ok (some b₂) c3 =>
                  if hExprIsLit b₂ then defeqCoreCached fuel ctx depth true a' b₂ c3
                  else
                    match whnfCoreCached fuel ctx true depth b₂ c3 with
                    | .err => .err
                    | .ok b₂' c4 => defeqCoreCached fuel ctx depth true a' b₂' c4
                | .ok none c3 =>
                  let offStep : CacheBoolRes md :=
                    match hMatchNatOffsetPair a' b' with
                    | .none => .ok false c3
                    | .eq ba bb needsAdd =>
                      if ctx.hasNat && (!needsAdd || hNatAddTyOk ctx) then
                        defeqCached fuel ctx depth true ba bb c3
                      else .ok false c3
                    | .zeroL ba =>
                      if ctx.hasNat && hNatAddTyOk ctx then defeqCached fuel ctx depth true ba b' c3
                      else .ok false c3
                    | .zeroR bb =>
                      if ctx.hasNat && hNatAddTyOk ctx then defeqCached fuel ctx depth true a' bb c3
                      else .ok false c3
                  match offStep with
                  | .err => .err
                  | .ok true c4 => .ok true c4
                  | .ok false c4 =>
                    match hUnfoldInfo ctx a' with
                    | some infoA =>
                      match hUnfoldInfo ctx b' with
                      | some infoB =>
                        if reducibilityHintLtFO infoB.hint infoA.hint then
                          let (ua, c4a) := hApplyUnfoldInfo infoA a' c4
                          if hExprNeedsWhnfCore ua then
                            match whnfCoreCached fuel ctx true depth ua c4a with
                            | .err => .err
                            | .ok a₂' c5 => defeqCoreCached fuel ctx depth false a₂' b' c5
                          else defeqCoreCached fuel ctx depth false ua b' c4a
                        else if reducibilityHintLtFO infoA.hint infoB.hint then
                          let (ub, c4a) := hApplyUnfoldInfo infoB b' c4
                          if hExprNeedsWhnfCore ub then
                            match whnfCoreCached fuel ctx true depth ub c4a with
                            | .err => .err
                            | .ok b₂' c5 => defeqCoreCached fuel ctx depth false a' b₂' c5
                          else defeqCoreCached fuel ctx depth false a' ub c4a
                        else if reducibilityHintSameRegularFO infoA.hint infoB.hint &&
                            keyEqArr infoA.key infoB.key then
                          let sameHeadStep : CacheBoolRes md :=
                            match hSameHeadMatch a' b' with
                            | .constEq us us' as bs =>
                              match isEquivLvlListCached fuel us us' c4 with
                              | .err => .ok false c4
                              | .ok true c4a => defEqListCached fuel ctx depth as bs c4a
                              | .ok false c4a => .ok false c4a
                            | .fvarEq _ _ => .ok false c4
                            | .none => .ok false c4
                          match sameHeadStep with
                          | .err => .err
                          | .ok true c5 => .ok true c5
                          | .ok false c5 =>
                            let (ua, c5a) := hApplyUnfoldInfo infoA a' c5
                            let (ub, c5b) := hApplyUnfoldInfo infoB b' c5a
                            defeqCached fuel ctx depth false ua ub c5b
                        else
                          let (ua, c4a) := hApplyUnfoldInfo infoA a' c4
                          let (ub, c4b) := hApplyUnfoldInfo infoB b' c4a
                          defeqCached fuel ctx depth false ua ub c4b
                      | none =>
                        if hHeadIsProj b' then
                          match whnfCoreCached fuel ctx false depth b' c4 with
                          | .err => .err
                          | .ok b₂ c5 =>
                            if !hexprEqFO b₂ b' then defeqCoreCached fuel ctx depth true a' b₂ c5
                            else
                              let (ua, c5a) := hApplyUnfoldInfo infoA a' c5
                              if hExprNeedsWhnfCore ua then
                                match whnfCoreCached fuel ctx true depth ua c5a with
                                | .err => .err
                                | .ok a₂' c6 => defeqCoreCached fuel ctx depth false a₂' b' c6
                              else defeqCoreCached fuel ctx depth false ua b' c5a
                        else
                          let (ua, c4a) := hApplyUnfoldInfo infoA a' c4
                          if hExprNeedsWhnfCore ua then
                            match whnfCoreCached fuel ctx true depth ua c4a with
                            | .err => .err
                            | .ok a₂' c5 => defeqCoreCached fuel ctx depth false a₂' b' c5
                          else defeqCoreCached fuel ctx depth false ua b' c4a
                    | none =>
                      match hUnfoldInfo ctx b' with
                      | some infoB =>
                        if hHeadIsProj a' then
                          match whnfCoreCached fuel ctx false depth a' c4 with
                          | .err => .err
                          | .ok a₂ c5 =>
                            if !hexprEqFO a₂ a' then defeqCoreCached fuel ctx depth true a₂ b' c5
                            else
                              let (ub, c5a) := hApplyUnfoldInfo infoB b' c5
                              if hExprNeedsWhnfCore ub then
                                match whnfCoreCached fuel ctx true depth ub c5a with
                                | .err => .err
                                | .ok b₂' c6 => defeqCoreCached fuel ctx depth false a' b₂' c6
                              else defeqCoreCached fuel ctx depth false a' ub c5a
                        else
                          let (ub, c4a) := hApplyUnfoldInfo infoB b' c4
                          if hExprNeedsWhnfCore ub then
                            match whnfCoreCached fuel ctx true depth ub c4a with
                            | .err => .err
                            | .ok b₂' c5 => defeqCoreCached fuel ctx depth false a' b₂' c5
                          else defeqCoreCached fuel ctx depth false a' ub c4a
                      | none =>
                        let hpA := hHeadIsProj a'
                        let hpB := hHeadIsProj b'
                        if !hpA && !hpB then
                          defeqStuckCached fuel ctx depth a' b' c4
                        else
                          let projPairRes : CacheBoolRes md :=
                            if hpA && hpB then
                              let spA := hCollectAppSpineRev a'
                              let spB := hCollectAppSpineRev b'
                              match spA.fn, spB.fn with
                              | .proj _ _ s₁ i₁ e₁, .proj _ _ s₂ i₂ e₂ =>
                                if keyEqArr s₁ s₂ && Nat.beq i₁ i₂ &&
                                    Nat.beq spA.argsRev.length spB.argsRev.length then
                                  match defeqCached fuel ctx depth true e₁ e₂ c4 with
                                  | .err => .err
                                  | .ok false c5 => .ok false c5
                                  | .ok true c5 =>
                                    match spA.argsRev with
                                    | [] => .ok true c5
                                    | _ :: _ =>
                                      defEqListCached fuel ctx depth spA.argsRev spB.argsRev c5
                                else .ok false c4
                              | _, _ => .ok false c4
                            else .ok false c4
                          match projPairRes with
                          | .err => .err
                          | .ok true c5 => .ok true c5
                          | .ok false c5 =>
                            let fullA : CacheRes md :=
                              if hpA then whnfCoreCached fuel ctx false depth a' c5 else .ok a' c5
                            match fullA with
                            | .err => .err
                            | .ok a₂ c6 =>
                              let fullB : CacheRes md :=
                                if hpB then whnfCoreCached fuel ctx false depth b' c6 else .ok b' c6
                              match fullB with
                              | .err => .err
                              | .ok b₂ c7 =>
                                if hexprEqFO a₂ a' && hexprEqFO b₂ b' then
                                  defeqStuckCached fuel ctx depth a' b' c7
                                else defeqCoreCached fuel ctx depth true a₂ b₂ c7 := by
  cases fuel <;> rfl

end Ix.Kernel
