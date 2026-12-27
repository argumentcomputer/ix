import IxCK.ConIx.ABI
import IxCK.Kernel.Native
import IxCC.Nat.Proof.LibEqns
import IxCC.Nat.Rep
import Lean.Elab.Command

/-!
# `ConIx` 7-Root Closure Export Entrypoints (`tools/con-ix-export/ExportEntry.lean`)

Mirrors `tools/ixck-native-export/ExportEntry.lean` for the `ConIx-KHM` dual-ingress
kernel (`IxCK.ConIx.ABI`) so `ix-compile` freezes `con_ix_7roots.ixe` bundling:
* The 7 placed `ConIxABI` roots (`conix_env_empty`, `conix_env_add_batch`,
  `conix_check_batch`, `conix_self_test`, `conix_worker_cache_empty`,
  `conix_check_batch_cached`, `conix_env_task_count`);
* The 16 `IxCC.NatEntry.*` primitives (including `IxCC.NatEntry.gcd`), their 16
  canonical `IxCC.NatEntry.*_eqn` theorems (including `IxCC.NatEntry.gcd_eqn`),
  and the 4 `IxCC.NatRep.*_eqn` theorems (`toLimbs_zero_eqn`, `toLimbs_succ_eqn`,
  `ofLimbs_nil_eqn`, `ofLimbs_cons_eqn`);
* Hand-written `Ix.Kernel.majorToCtorCached_eqn` and `Ix.Kernel.defeqCoreCached_eqn`
  unfolding equations for the verified `IxCK.Kernel.Checker.Native` fallback path.

Freeze command (run from `IxCC/`):
```
ix-compile --no-build --consts-file con_ix_7roots.consts --equations \
  -o con_ix_7roots.ixe ../tools/con-ix-export/ExportEntry.lean
```

Compile command (`ixcc`):
```
ixcc compile con_ix_7roots.ixe \
  --root conix_env_empty \
  --root conix_env_add_batch \
  --root conix_check_batch \
  --root conix_self_test \
  --root conix_worker_cache_empty \
  --root conix_check_batch_cached \
  --root conix_env_task_count \
  --nat-cells --packed-exports --replay-only --opt \
  --emit-cert con_ix.cert -o con_ix.o
```
-/

set_option autoImplicit false

/-- Phase-A root 1: allocate an empty `ConIxPhaseAEnv` sized for `capHint` constants.
Placed symbol: `cx_conix_env_empty.placed`. -/
def conix_env_empty (capHint : Nat) : Ix.ConIx.ConIxPhaseAEnv :=
  Ix.ConIx.conix_env_empty capHint

/-- Phase-A root 2: ingest one flat `Array UInt32` buffer (`byteLen` valid bytes)
into `ConIxPhaseAEnv`, auto-dispatching `.ixe` v6 (`0x060000E9`), `.olean`
(`"olea"` / `"OLPK"`), `CFK1` (`0x314B4643`), and `lean4export` `3.1.0`/`3.2.0`
NDJSON (`'{'`).
Placed symbol: `cx_conix_env_add_batch.placed`. -/
def conix_env_add_batch (env : Ix.ConIx.ConIxPhaseAEnv) (words : Array UInt32) (byteLen : Nat) :
    Ix.ConIx.ConIxPhaseAEnv :=
  Ix.ConIx.conix_env_add_batch env words byteLen

/-- Phase-B root 3: verify tasks `[lo, hi)` over `mprotect(PROT_READ)`-sealed
`ConIxPhaseAEnv` with a fresh worker cache. Returns `hi - lo` on 100% accept,
`conixCheckErrBit + idx` (`0x80000000 + idx`) on REJECT, or
`conixDeclineBit + idx` (`0x40000000 + idx`) on DECLINE.
Placed symbol: `cx_conix_check_batch.placed`. -/
def conix_check_batch (env : Ix.ConIx.ConIxPhaseAEnv) (lo : Nat) (hi : Nat) (fuel : Nat) : Nat :=
  Ix.ConIx.conix_check_batch env lo hi fuel

/-- Phase-B root 5: allocate a persistent per-worker `ConIxWorkerCache` (`small = 0`
for full runs, non-zero for compact tests).
Placed symbol: `cx_conix_worker_cache_empty.placed`. -/
def conix_worker_cache_empty (small : Nat) : Ix.ConIx.ConIxWorkerCache :=
  Ix.ConIx.conix_worker_cache_empty small

/-- Phase-B root 6: verify tasks `[lo, hi)` over `mprotect(PROT_READ)`-sealed
`ConIxPhaseAEnv`, threading the worker's persistent `ConIxWorkerCache` across slices.
Placed symbol: `cx_conix_check_batch_cached.placed`. -/
def conix_check_batch_cached (env : Ix.ConIx.ConIxPhaseAEnv)
    (cache : Ix.ConIx.ConIxWorkerCache) (lo : Nat) (hi : Nat) (fuel : Nat) :
    Ix.ConIx.ConIxBatchRes :=
  Ix.ConIx.conix_check_batch_cached env cache lo hi fuel

/-- Phase-A root 7: return the exact number of Phase-B tasks queued in `env`, or
`conixCheckErrBit` (`conixDeclineBit` on Arena decline) if `env.failed = true`.
Placed symbol: `cx_conix_env_task_count.placed`. -/
def conix_env_task_count (env : Ix.ConIx.ConIxPhaseAEnv) : Nat :=
  Ix.ConIx.conix_env_task_count env

/-- Root 4: grounded `Nat -> Nat` self-test (`0 -> 1`, `1 -> 0`, `2 -> 1`), exercising the
7-root `ConIxABI` end-to-end on valid & adversarial `CFK1` payloads without bundling the
55K-node Lean elaboration test fixtures into the standalone ELF closure.
Placed symbol: `cx_conix_self_test.placed`. -/
def conix_self_test (caseId : Nat) : Nat :=
  if Nat.beq caseId 0 || Nat.beq caseId 1 then
    let isGood := Nat.beq caseId 0
    let chunk := Ix.Kernel.cfSelfTestChunk (if isGood then 1 else 0)
    let byteLen := if isGood then 208 else 136
    let env1 := conix_env_add_batch (conix_env_empty 16) chunk byteLen
    let tc1 := conix_env_task_count env1
    let r1 := conix_check_batch env1 0 tc1 100000
    if isGood then
      if !env1.failed && Nat.beq tc1 1 && Nat.beq r1 1 then 1 else 0
    else
      if Nat.ble Ix.ConIx.conixCheckErrBit r1 then 0 else 1
  else if Nat.beq caseId 2 then
    let bad := (((Ix.ConIx.emptyU32 4).push (0xDEADBEEF : UInt32)).push 1).push 1 |>.push 1
    let env1 := conix_env_add_batch (conix_env_empty 16) bad 16
    if env1.failed then 1 else 0
  else 0

namespace Ix.Kernel

/-- Hand-written unfolding equation for `majorToCtorCached` so `AutoHints` does not fall back
to `Nat.brecOn` when compiling the `IxCK.Kernel.Checker.Native` fallback closure. -/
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
to `Nat.brecOn` when compiling the `IxCK.Kernel.Checker.Native` fallback closure. -/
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
          else
            let piRes : ProofFastResult :=
              if pi && !hExprQuickPair a' b' then hProofFastPair ctx a' b' else .no
            match (if proofFastIsYesFO piRes then CacheBoolRes.ok true cache
                   else if proofFastIsNoFO piRes then .ok false cache
                   else propIrrelCached fuel ctx depth a' b' cache) with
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

namespace Ix.ConIx

local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-- Hand-written unfolding equation for `lvlLeqCore` so `ix-compile --equations` does not
blow up Lean's auto `.eq_def` generator on the nested `if` chains. -/
theorem lvlLeqCore_eqn (fuel : Nat) (st : WmState) (uIn : LevelId) (kuIn : Nat)
    (vIn : LevelId) (kvIn : Nat) :
    lvlLeqCore fuel st uIn kuIn vIn kvIn =
      match fuel with
      | 0 => (st, false)
      | fuel + 1 =>
        let (u, du) := peelLvlSucc st.arena uIn
        let (v, dv) := peelLvlSucc st.arena vIn
        let ku0 := kuIn + du
        let kv0 := kvIn + dv
        let common := natMin ku0 kv0
        let ku := ku0 - common
        let kv := kv0 - common
        if u == v then (st, Nat.ble ku kv)
        else if st.arena.lvlIsAlwaysZero u && Nat.ble ku kv then (st, true)
        else if st.arena.lvlIsAlwaysZero v && Nat.blt kv ku then (st, false)
        else
          let canCache := lvlLeqCanCache u v ku kv
          let key := packLvlLeqKey u v ku kv
          if canCache && st.lvlLeqC.getSessionRaw key st.curEpoch == acceptVerdict32 then
            (st, true)
          else
            let tu := st.arena.lvlTag u
            let tv := st.arena.lvlTag v
            let (stRes, ok) :=
              if tu == ltagMax then
                let u0 := st.arena.lvlArg0 u
                let u1 := st.arena.lvlArg1 u
                let (st1, ok1) := lvlLeqCore fuel st u0 ku v kv
                if !ok1 then (st1, false) else lvlLeqCore fuel st1 u1 ku v kv
              else if tu == ltagIMax then
                let u1 := st.arena.lvlArg0 u
                let u2 := st.arena.lvlArg1 u
                if st.arena.lvlIsAlwaysZero u2 then
                  lvlLeqCore fuel st (0 : UInt32) ku v kv
                else if st.arena.lvlIsNeverZero u2 then
                  let (st1, ok1) := lvlLeqCore fuel st u1 ku v kv
                  if !ok1 then (st1, false) else lvlLeqCore fuel st1 u2 ku v kv
                else if st.arena.lvlTag u2 == ltagParam then
                  lvlLeqSplitParam fuel st (st.arena.lvlArg0 u2) u ku v kv
                else if st.arena.lvlTag u2 == ltagMax then
                  let ep := st.curEpoch
                  let (a1, ia) := st.arena.mkLvlIMax u1 (st.arena.lvlArg0 u2) ep
                  let (a2, ib) := a1.mkLvlIMax u1 (st.arena.lvlArg1 u2) ep
                  if isSentinel32 ia || isSentinel32 ib then ({ st with arena := a2 }, false)
                  else
                    let (st1, ok1) := lvlLeqCore fuel { st with arena := a2 } ia ku v kv
                    if !ok1 then (st1, false) else lvlLeqCore fuel st1 ib ku v kv
                else if st.arena.lvlTag u2 == ltagIMax then
                  let ep := st.curEpoch
                  let (a1, ia) := st.arena.mkLvlIMax u1 (st.arena.lvlArg1 u2) ep
                  if isSentinel32 ia then ({ st with arena := a1 }, false)
                  else
                    let (st1, ok1) := lvlLeqCore fuel { st with arena := a1 } ia ku v kv
                    if !ok1 then (st1, false) else lvlLeqCore fuel st1 u2 ku v kv
                else (st, false)
              else if tv == ltagMax then
                let v0 := st.arena.lvlArg0 v
                let v1 := st.arena.lvlArg1 v
                let (st1, ok1) := lvlLeqCore fuel st u ku v0 kv
                if ok1 then (st1, true)
                else
                  let (st2, ok2) := lvlLeqCore fuel st1 u ku v1 kv
                  if ok2 then (st2, true)
                  else
                    let p := findIMaxParam st2.arena 32 v
                    if p == notFound32 then (st2, false)
                    else lvlLeqSplitParam fuel st2 p u ku v kv
              else if tv == ltagIMax then
                let v1 := st.arena.lvlArg0 v
                let v2 := st.arena.lvlArg1 v
                if st.arena.lvlIsAlwaysZero v2 then
                  lvlLeqCore fuel st u ku (0 : UInt32) kv
                else if st.arena.lvlIsNeverZero v2 then
                  let (st1, ok1) := lvlLeqCore fuel st u ku v1 kv
                  if ok1 then (st1, true) else lvlLeqCore fuel st1 u ku v2 kv
                else if st.arena.lvlTag v2 == ltagParam then
                  lvlLeqSplitParam fuel st (st.arena.lvlArg0 v2) u ku v kv
                else if st.arena.lvlTag v2 == ltagMax then
                  let ep := st.curEpoch
                  let (a1, ia) := st.arena.mkLvlIMax v1 (st.arena.lvlArg0 v2) ep
                  let (a2, ib) := a1.mkLvlIMax v1 (st.arena.lvlArg1 v2) ep
                  if isSentinel32 ia || isSentinel32 ib then ({ st with arena := a2 }, false)
                  else
                    let (st1, ok1) := lvlLeqCore fuel { st with arena := a2 } u ku ia kv
                    if ok1 then (st1, true) else lvlLeqCore fuel st1 u ku ib kv
                else if st.arena.lvlTag v2 == ltagIMax then
                  let ep := st.curEpoch
                  let (a1, ia) := st.arena.mkLvlIMax v1 (st.arena.lvlArg1 v2) ep
                  if isSentinel32 ia then ({ st with arena := a1 }, false)
                  else
                    let (st1, ok1) := lvlLeqCore fuel { st with arena := a1 } u ku ia kv
                    if ok1 then (st1, true) else lvlLeqCore fuel st1 u ku v2 kv
                else (st, false)
              else (st, false)
            if ok then
              if canCache then
                ({ stRes with lvlLeqC := stRes.lvlLeqC.insertSession key acceptVerdict32 stRes.curEpoch }, true)
              else (stRes, true)
            else (stRes, false) := by
  cases fuel <;> rfl

/-- Hand-written unfolding equation for `inferSpineWalkKhm` so `ix-compile --equations` does not
blow up Lean's auto `.eq_def` generator. -/
theorem inferSpineWalkKhm_eqn (fuel : Nat) (isIO : Bool) (w : ConIxWorker)
    (curTy : ExprId) (argBase argCount k envBase envLen : UInt32) :
    inferSpineWalkKhm fuel isIO w curTy argBase argCount k envBase envLen =
      match fuel with
      | 0 => ({ w with wm := (w.wm.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32)
      | fuel' + 1 =>
        if u32Le argCount k then
          let (a1, resTy) :=
            if envLen == (0 : UInt32) then (w.arena, curTy)
            else wmInstEnv w.wm envBase envLen w.curEpoch 1024 w.arena (0 : UInt32) curTy
          ({ w with arena := a1, wm := (w.wm.setEnvSp envBase).setArgSp argBase }, resTy)
        else
          let (w1, piTy, curEnvLen) :=
            if w.arena.exprTag curTy == etagForallE then (w, curTy, envLen)
            else
              let (aMat, matTy) :=
                if envLen == (0 : UInt32) then (w.arena, curTy)
                else wmInstEnv w.wm envBase envLen w.curEpoch 1024 w.arena (0 : UInt32) curTy
              let wMat := { w with arena := aMat, wm := w.wm.setEnvSp envBase }
              if isSentinel32 matTy then (wMat, fallbackSentinel32, (0 : UInt32))
              else
                let (wW, wh) := whnfKhm fuel' true wMat matTy
                (wW, wh, (0 : UInt32))
          if isSentinel32 piTy || w1.arena.exprTag piTy != etagForallE then
            ({ w1 with wm := (w1.wm.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32)
          else
            let domRaw := w1.arena.exprArg0 piTy
            let codBody := w1.arena.exprArg1 piTy
            let pw := w1.arena.exprPwCode piTy
            let arg := w1.wm.argAt (argBase + argCount - (1 : UInt32) - k)
            if !exprMaskClosed w1.arena arg then
              ({ w1 with wm := (w1.wm.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32)
            else
              let (w2, okArg) :=
                if isIO && pw == pwCodeNever then (w1, acceptVerdict32)
                else
                  let (aDom, domMat) :=
                    if curEnvLen == (0 : UInt32) || exprMaskClosed w1.arena domRaw then (w1.arena, domRaw)
                    else wmInstEnv w1.wm envBase curEnvLen w1.curEpoch 1024 w1.arena (0 : UInt32) domRaw
                  let wDom := { w1 with arena := aDom }
                  if isSentinel32 domMat then (wDom, fallbackVerdict32)
                  else
                    let (wA, ta) := inferKhm fuel' isIO wDom arg
                    if isSentinel32 ta then (wA, fallbackVerdict32)
                    else defEqKhm fuel' wA ta domMat
              if okArg != acceptVerdict32 then
                ({ w2 with wm := (w2.wm.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32)
              else
                if curEnvLen == (0 : UInt32) && exprMaskClosed w2.arena codBody then
                  inferSpineWalkKhm fuel' isIO w2 codBody argBase argCount (k + (1 : UInt32)) envBase (0 : UInt32)
                else
                  let (wmPush, okP) := w2.wm.pushEnv arg
                  if !okP then
                    ({ w2 with wm := (wmPush.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32)
                  else
                    inferSpineWalkKhm fuel' isIO { w2 with wm := wmPush }
                      codBody argBase argCount (k + (1 : UInt32)) envBase (curEnvLen + (1 : UInt32)) := by
  cases fuel <;> rfl

/-- Hand-written unfolding equation for `inferCoreKhm` so `ix-compile --equations` does not
blow up Lean's auto `.eq_def` generator. -/
private theorem brec_zero_gen_exp {motive : Nat → Type}
    (F : (n : Nat) → Nat.below (motive := motive) n → motive n) :
    @Nat.brecOn motive 0 F = F 0 PUnit.unit := rfl

private theorem brec_succ_gen_exp {motive : Nat → Type}
    (F : (n : Nat) → Nat.below (motive := motive) n → motive n) (n : Nat) :
    ∃ rest : Nat.below (motive := motive) n,
      @Nat.brecOn motive (Nat.succ n) F =
        F (Nat.succ n) ⟨@Nat.brecOn motive n F, rest⟩ :=
  ⟨_, rfl⟩

private theorem pprod4_inj_exp {T1 T2 T3 T4 R : Type}
    {a1 b1 : T1} {a2 b2 : T2} {a3 b3 : T3} {a4 b4 : T4} {r1 r2 : R}
    (h : (⟨a1, ⟨a2, ⟨a3, ⟨a4, r1⟩⟩⟩⟩ : PProd T1 (PProd T2 (PProd T3 (PProd T4 R)))) =
         ⟨b1, ⟨b2, ⟨b3, ⟨b4, r2⟩⟩⟩⟩) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ r1 = r2 := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem pprod2_eta_exp {T1 T2 : Type} (p : PProd T1 T2) :
    p = ⟨p.1, p.2⟩ := by
  rcases p with ⟨_, _⟩; rfl

private theorem pprod17_eta_exp
    {T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 : Type}
    (p : PProd T1 (PProd T2 (PProd T3 (PProd T4 (PProd T5 (PProd T6 (PProd T7 (PProd T8
      (PProd T9 (PProd T10 (PProd T11 (PProd T12 (PProd T13 (PProd T14 (PProd T15
      (PProd T16 T17)))))))))))))))) :
    p = ⟨p.1, ⟨p.2.1, ⟨p.2.2.1, ⟨p.2.2.2.1, ⟨p.2.2.2.2.1, ⟨p.2.2.2.2.2.1, ⟨p.2.2.2.2.2.2.1,
      ⟨p.2.2.2.2.2.2.2.1, ⟨p.2.2.2.2.2.2.2.2.1, ⟨p.2.2.2.2.2.2.2.2.2.1, ⟨p.2.2.2.2.2.2.2.2.2.2.1,
      ⟨p.2.2.2.2.2.2.2.2.2.2.2.1, ⟨p.2.2.2.2.2.2.2.2.2.2.2.2.1, ⟨p.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ⟨p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ⟨p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ := by
  rcases p with ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rfl

private abbrev FastBrecMExp : Nat → Type := fun _ =>
  PProd (Bool → ConIxWorker → ExprId → ConIxWorker × ExprId)
  (PProd (Bool → ConIxWorker → ExprId → UInt32 → UInt32 → ConIxWorker × ExprId)
  (PProd (ConIxWorker → UInt32 → UInt32 → Nat → Nat → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (Bool → ConIxWorker → ExprId → ConIxWorker × ExprId)
  (PProd (Bool → ConIxWorker → ExprId → ConIxWorker × ExprId)
  (PProd (Bool → ConIxWorker → ExprId → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → ConIxWorker × ExprId)
  (PProd (ConIxWorker → ExprId → ConIxWorker × LevelId)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → ConIxWorker × Bool)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (ConIxWorker → UInt32 → UInt32 → UInt32 → UInt32 → Nat → Nat → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × ExprId × ExprId × Bool)
   (ConIxWorker → ExprId → UInt32 → UInt32 → UInt32 → ExprId → ConIxWorker × UInt32))))))))))))))))

private noncomputable abbrev fastBrecFExp :
    (n : Nat) → Nat.below (motive := FastBrecMExp) n → FastBrecMExp n := fun n x =>
  ⟨whnfKhm._f n x, ⟨whnfResumeLoop._f n x, ⟨checkArgSlicesDefEq._f n x,
    ⟨defEqKhm._f n x, ⟨defEqCoreKhm._f n x, ⟨defEqStuckKhm._f n x,
    ⟨tryFunEtaKhm._f n x, ⟨inferKhm._f n x, ⟨inferCoreKhm._f n x,
    ⟨inferSpineWalkKhm._f n x, ⟨ensureSortKhm._f n x, ⟨tryProofIrrelOrUnitKhm._f n x,
    ⟨isProofSlowKhm._f n x, ⟨trySameConstSpineKhm._f n x,
    ⟨defEqConstSpineMaskedLoop._f n x, ⟨defEqLazyDeltaKhm._f n x,
    checkTelescopeCertsKhm._f n x⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem fastBrecTuple_exp (fuel : Nat) :
    @Nat.brecOn FastBrecMExp fuel fastBrecFExp =
      ⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
        ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
        ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
        ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
        ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
        ⟨defEqConstSpineMaskedLoop fuel, ⟨defEqLazyDeltaKhm fuel,
        fun w ty ab ac k lo => checkTelescopeCertsKhm fuel w ty ab ac k lo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ := by
  have h := pprod17_eta_exp (@Nat.brecOn FastBrecMExp fuel fastBrecFExp)
  delta whnfKhm whnfResumeLoop checkArgSlicesDefEq defEqKhm defEqCoreKhm defEqStuckKhm
        tryFunEtaKhm inferKhm inferCoreKhm inferSpineWalkKhm ensureSortKhm
        tryProofIrrelOrUnitKhm isProofSlowKhm trySameConstSpineKhm
        defEqConstSpineMaskedLoop defEqLazyDeltaKhm checkTelescopeCertsKhm
  exact h

theorem inferCoreKhm_zero_pt (isIO : Bool) (w : ConIxWorker) (e : ExprId) :
    inferCoreKhm 0 isIO w e = (w, fallbackSentinel32) := by
  delta inferCoreKhm; rfl

private theorem pprod2_inj_exp {T1 T2 : Type} {a1 b1 : T1} {a2 b2 : T2}
    (h : (⟨a1, a2⟩ : PProd T1 T2) = ⟨b1, b2⟩) : a1 = b1 ∧ a2 = b2 := by
  cases h; exact ⟨rfl, rfl⟩

private abbrev LvlLeqBrecMExp : Nat → Type := fun _ =>
  PProd (WmState → UInt32 → LevelId → Nat → LevelId → Nat → WmState × Bool)
        (WmState → LevelId → Nat → LevelId → Nat → WmState × Bool)

private noncomputable abbrev lvlLeqBrecFExp :
    (n : Nat) → Nat.below (motive := LvlLeqBrecMExp) n → LvlLeqBrecMExp n := fun n x =>
  ⟨lvlLeqSplitParam._f n x, lvlLeqCore._f n x⟩

private theorem lvlLeqBrecTuple_exp (fuel : Nat) :
    @Nat.brecOn LvlLeqBrecMExp fuel lvlLeqBrecFExp =
      ⟨lvlLeqSplitParam fuel, lvlLeqCore fuel⟩ := by
  have h := pprod2_eta_exp (@Nat.brecOn LvlLeqBrecMExp fuel lvlLeqBrecFExp)
  delta lvlLeqSplitParam lvlLeqCore
  exact h

theorem lvlLeqSplitParam_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := LvlLeqBrecMExp) fuel,
      let prev : Nat.below (motive := LvlLeqBrecMExp) (Nat.succ fuel) :=
        ⟨⟨lvlLeqSplitParam fuel, lvlLeqCore fuel⟩, rest⟩
      lvlLeqSplitParam (Nat.succ fuel) = lvlLeqSplitParam._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := LvlLeqBrecMExp) lvlLeqBrecFExp fuel
  rw [lvlLeqBrecTuple_exp (Nat.succ fuel), lvlLeqBrecTuple_exp fuel] at h1
  exact ⟨rest, (pprod2_inj_exp h1).1⟩

private abbrev WmBrecMExp : Nat → Type := fun _ =>
  PProd (WmState → ExprId → UInt32 → WmState × ExprId)
  (PProd (Bool → Bool → WmState → ExprId → UInt32 → UInt32 → WmState × WmStepRes)
  (PProd (Bool → WmState → ExprId → UInt32 → UInt32 → WmState × WmStepRes)
         (WmState → ExprId → UInt32 → UInt32 → UInt32 → WmState × WmStepRes)))

private noncomputable abbrev wmBrecFExp :
    (n : Nat) → Nat.below (motive := WmBrecMExp) n → WmBrecMExp n := fun n x =>
  ⟨wmNatLit._f n x, ⟨wmRunLoop._f n x, ⟨wmFinishStuck._f n x, wmIota._f n x⟩⟩⟩

private theorem wmBrecTuple_exp (fuel : Nat) :
    @Nat.brecOn WmBrecMExp fuel wmBrecFExp =
      ⟨wmNatLit fuel, ⟨wmRunLoop fuel, ⟨wmFinishStuck fuel,
        fun st e f a l => wmIota fuel st e f a l⟩⟩⟩ := by
  have h : ∀ {T1 T2 T3 T4 : Type} (p : PProd T1 (PProd T2 (PProd T3 T4))),
      p = ⟨p.1, ⟨p.2.1, ⟨p.2.2.1, p.2.2.2⟩⟩⟩ := by
    intro _ _ _ _ ⟨_, ⟨_, ⟨_, _⟩⟩⟩; rfl
  have h0 := h (@Nat.brecOn WmBrecMExp fuel wmBrecFExp)
  delta wmNatLit wmRunLoop wmFinishStuck wmIota
  exact h0

theorem wmRunLoop_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := WmBrecMExp) fuel,
      let prev : Nat.below (motive := WmBrecMExp) (Nat.succ fuel) :=
        ⟨⟨wmNatLit fuel, ⟨wmRunLoop fuel, ⟨wmFinishStuck fuel,
          fun st e f a l => wmIota fuel st e f a l⟩⟩⟩, rest⟩
      wmRunLoop (Nat.succ fuel) = wmRunLoop._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := WmBrecMExp) wmBrecFExp fuel
  rw [wmBrecTuple_exp (Nat.succ fuel), wmBrecTuple_exp fuel] at h1
  exact ⟨rest, (pprod2_inj_exp (pprod2_inj_exp h1).2).1⟩

theorem whnfResumeLoop_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecMExp) fuel,
      let prev : Nat.below (motive := FastBrecMExp) (Nat.succ fuel) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, ⟨defEqLazyDeltaKhm fuel,
          fun w ty ab ac k lo => checkTelescopeCertsKhm fuel w ty ab ac k lo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      whnfResumeLoop (Nat.succ fuel) = whnfResumeLoop._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := FastBrecMExp) fastBrecFExp fuel
  rw [fastBrecTuple_exp (Nat.succ fuel), fastBrecTuple_exp fuel] at h1
  exact ⟨rest, (pprod4_inj_exp h1).2.1⟩

theorem defEqCoreKhm_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecMExp) fuel,
      let prev : Nat.below (motive := FastBrecMExp) (Nat.succ fuel) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, ⟨defEqLazyDeltaKhm fuel,
          fun w ty ab ac k lo => checkTelescopeCertsKhm fuel w ty ab ac k lo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      defEqCoreKhm (Nat.succ fuel) = defEqCoreKhm._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := FastBrecMExp) fastBrecFExp fuel
  rw [fastBrecTuple_exp (Nat.succ fuel), fastBrecTuple_exp fuel] at h1
  have h1' := pprod4_inj_exp h1
  exact ⟨rest, (pprod4_inj_exp h1'.2.2.2.2).1⟩

theorem tryFunEtaKhm_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecMExp) fuel,
      let prev : Nat.below (motive := FastBrecMExp) (Nat.succ fuel) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, ⟨defEqLazyDeltaKhm fuel,
          fun w ty ab ac k lo => checkTelescopeCertsKhm fuel w ty ab ac k lo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      tryFunEtaKhm (Nat.succ fuel) = tryFunEtaKhm._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := FastBrecMExp) fastBrecFExp fuel
  rw [fastBrecTuple_exp (Nat.succ fuel), fastBrecTuple_exp fuel] at h1
  have h1' := pprod4_inj_exp h1
  exact ⟨rest, (pprod4_inj_exp h1'.2.2.2.2).2.2.1⟩

theorem defEqLazyDeltaKhm_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecMExp) fuel,
      let prev : Nat.below (motive := FastBrecMExp) (Nat.succ fuel) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, ⟨defEqLazyDeltaKhm fuel,
          fun w ty ab ac k lo => checkTelescopeCertsKhm fuel w ty ab ac k lo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      defEqLazyDeltaKhm (Nat.succ fuel) = defEqLazyDeltaKhm._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := FastBrecMExp) fastBrecFExp fuel
  rw [fastBrecTuple_exp (Nat.succ fuel), fastBrecTuple_exp fuel] at h1
  have h1' := pprod4_inj_exp h1
  have h2' := pprod4_inj_exp h1'.2.2.2.2
  have h3' := pprod4_inj_exp h2'.2.2.2.2
  exact ⟨rest, (pprod4_inj_exp h3'.2.2.2.2).2.2.2.1⟩

theorem checkTelescopeCertsKhm_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecMExp) fuel,
      let prev : Nat.below (motive := FastBrecMExp) (Nat.succ fuel) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, ⟨defEqLazyDeltaKhm fuel,
          fun w ty ab ac k lo => checkTelescopeCertsKhm fuel w ty ab ac k lo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      (fun w ty ab ac k lo => checkTelescopeCertsKhm (Nat.succ fuel) w ty ab ac k lo) =
        checkTelescopeCertsKhm._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := FastBrecMExp) fastBrecFExp fuel
  rw [fastBrecTuple_exp (Nat.succ fuel), fastBrecTuple_exp fuel] at h1
  have h1' := pprod4_inj_exp h1
  have h2' := pprod4_inj_exp h1'.2.2.2.2
  have h3' := pprod4_inj_exp h2'.2.2.2.2
  exact ⟨rest, (pprod4_inj_exp h3'.2.2.2.2).2.2.2.2⟩

theorem inferCoreKhm_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecMExp) fuel,
      let prev : Nat.below (motive := FastBrecMExp) (Nat.succ fuel) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, ⟨defEqLazyDeltaKhm fuel,
          fun w ty ab ac k lo => checkTelescopeCertsKhm fuel w ty ab ac k lo⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      inferCoreKhm (Nat.succ fuel) = inferCoreKhm._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := FastBrecMExp) fastBrecFExp fuel
  rw [fastBrecTuple_exp (Nat.succ fuel), fastBrecTuple_exp fuel] at h1
  have h1' := pprod4_inj_exp h1
  have h2' := pprod4_inj_exp h1'.2.2.2.2
  have h3' := pprod4_inj_exp h2'.2.2.2.2
  exact ⟨rest, h3'.1⟩

theorem congr5_exp {A B C D E R : Type} (G : A → B → C → D → E → R)
    {a1 a2 : A} {b1 b2 : B} {c1 c2 : C} {d1 d2 : D} {e1 e2 : E}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2) (he : e1 = e2) :
    G a1 b1 c1 d1 e1 = G a2 b2 c2 d2 e2 := by
  cases ha; cases hb; cases hc; cases hd; cases he; rfl

/-- Hand-written unfolding equation for `materializeDagToEnvLoop` so `ix-compile --equations` does not
blow up Lean's auto `.eq_def` generator. -/
theorem materializeDagToEnvLoop_eqn (bs : Array UInt8) (ix : IxeV6Index) (dag : ParsedV6Dag)
    (refCids natBlobRanks strBlobRanks univIds : Array UInt32) (marks : Array UInt8)
    (rem i : Nat) (env : ConIxEnv) (out : Array ExprId) :
    materializeDagToEnvLoop bs ix dag refCids natBlobRanks strBlobRanks univIds marks rem i env out =
      match rem with
      | 0 => (true, env, out)
      | rem + 1 =>
        if Nat.ble dag.nodeOp.size i then (true, env, out)
        else if marks.getD i (0 : UInt8) == (0 : UInt8) then
          materializeDagToEnvLoop bs ix dag refCids natBlobRanks strBlobRanks univIds marks
            rem (i + 1) env (out.push nullHandle)
        else
          let op := dag.nodeOp.getD i 0
          let a0 := dag.nodeAux0.getD i 0
          let a1 := dag.nodeAux1.getD i 0
          let sOff := (dag.nodeSlotOff.getD i 0).toNat
          let sLen := (dag.nodeSlotLen.getD i 0).toNat
          let (ok, env1, eid) : Bool × ConIxEnv × ExprId :=
            if op == (0x0 : UInt32) then
              let (e1, id) := env.mkSort (univIds.getD a0.toNat 0)
              (!isSentinel32 id, e1, id)
            else if op == (0x1 : UInt32) then
              let (e1, id) := env.mkBVar a0
              (!isSentinel32 id, e1, id)
            else if op == (0x2 : UInt32) then
              let cid := refCids.getD a0.toNat notFound32
              if cid == notFound32 then (false, env, nullHandle)
              else
                let lSt := lvlSliceStart a1
                let lLn := lvlSliceLen a1
                let us := materializeDagToEnvLoop.gatherUs dag univIds lSt lLn 0 (emptyU32 lLn)
                let (e1, id) := env.mkConst cid us
                (!isSentinel32 id, e1, id)
            else if op == (0x4 : UInt32) then
              let scid := refCids.getD a0.toNat notFound32
              let subN := (dag.resolvedIds.getD sOff 0).toNat
              let subId := out.getD subN nullHandle
              if scid == notFound32 || subId == nullHandle then (false, env, nullHandle)
              else
                let (e1, id) := env.mkProj scid a1 subId
                (!isSentinel32 id, e1, id)
            else if op == (0x5 : UInt32) then
              let bRank := (strBlobRanks.getD a0.toNat notFound32).toNat
              let (okB, bOff, bLen, _) := ixeBlobSpanAt bs ix bRank
              if !okB then (false, env, nullHandle)
              else
                let (e1, id) := env.mkStrLit (bsSliceU8 bs bOff bLen)
                (!isSentinel32 id, e1, id)
            else if op == (0x6 : UInt32) then
              let v := dag.natImmPool.getD a0.toNat 0
              let (e1, id) := env.mkNatLit v
              (!isSentinel32 id, e1, id)
            else if op == (0x7 : UInt32) then
              let bRank := (natBlobRanks.getD a0.toNat notFound32).toNat
              let (okB, bOff, bLen, _) := ixeBlobSpanAt bs ix bRank
              if !okB then (false, env, nullHandle)
              else
                let (okN, v) := decodeBigNatV6Slice bs bOff bLen
                if !okN then (false, env, nullHandle)
                else
                  let (e1, id) := env.mkNatLit v
                  (!isSentinel32 id, e1, id)
            else if op == (0x8 : UInt32) then
              let fnN := (dag.resolvedIds.getD sOff 0).toNat
              let fnId := out.getD fnN nullHandle
              let (e1, id) := buildAppSpineEnvLoop dag sOff out (sLen - 1) 1 env fnId
              (!isSentinel32 id, e1, id)
            else if op == (0x9 : UInt32) || op == (0xD : UInt32) then
              let bodyN := (dag.resolvedIds.getD (sOff + sLen - 1) 0).toNat
              let bodyId := out.getD bodyN nullHandle
              let (e1, id) := buildBinderSpineEnvLoop true dag sOff (sLen - 1) out (sLen - 1) env bodyId
              (!isSentinel32 id, e1, id)
            else if op == (0xA : UInt32) || op == (0xE : UInt32) then
              let bodyN := (dag.resolvedIds.getD (sOff + sLen - 1) 0).toNat
              let bodyId := out.getD bodyN nullHandle
              let (e1, id) := buildBinderSpineEnvLoop false dag sOff (sLen - 1) out (sLen - 1) env bodyId
              (!isSentinel32 id, e1, id)
            else if op == (0xB : UInt32) || op == (0xC : UInt32) then
              let tyId := out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle
              let valId := out.getD (dag.resolvedIds.getD (sOff + 1) 0).toNat nullHandle
              let bodyId := out.getD (dag.resolvedIds.getD (sOff + 2) 0).toNat nullHandle
              let (e1, id) := env.mkLetE tyId valId bodyId
              (!isSentinel32 id, e1, id)
            else (false, env, nullHandle)
          if !ok then (false, env1, out)
          else
            materializeDagToEnvLoop bs ix dag refCids natBlobRanks strBlobRanks univIds marks
              rem (i + 1) env1 (out.push eid) := by
  cases rem <;> rfl

/-- Hand-written unfolding equation for `materializeDagToScratchLoop` so `ix-compile --equations`
does not blow up Lean's auto `.eq_def` generator. -/
theorem materializeDagToScratchLoop_eqn (bs : Array UInt8) (ix : IxeV6Index) (dag : ParsedV6Dag)
    (refCids natBlobRanks strBlobRanks univIds : Array UInt32) (marks : Array UInt8)
    (epoch : UInt32) (rem i : Nat) (a : ConIxArena) (out : Array ExprId) :
    materializeDagToScratchLoop bs ix dag refCids natBlobRanks strBlobRanks univIds marks epoch rem i a out =
      match rem with
      | 0 => (true, a, out)
      | rem + 1 =>
        if Nat.ble dag.nodeOp.size i then (true, a, out)
        else if marks.getD i (0 : UInt8) == (0 : UInt8) then
          materializeDagToScratchLoop bs ix dag refCids natBlobRanks strBlobRanks univIds marks epoch
            rem (i + 1) a (out.push nullHandle)
        else
          let op := dag.nodeOp.getD i 0
          let a0 := dag.nodeAux0.getD i 0
          let a1 := dag.nodeAux1.getD i 0
          let sOff := (dag.nodeSlotOff.getD i 0).toNat
          let sLen := (dag.nodeSlotLen.getD i 0).toNat
          let (ok, a', eid) : Bool × ConIxArena × ExprId :=
            if op == (0x0 : UInt32) then
              let (a1', id) := a.mkSort (univIds.getD a0.toNat 0) epoch
              (!isSentinel32 id, a1', id)
            else if op == (0x1 : UInt32) then
              let (a1', id) := a.mkBVar a0 epoch
              (!isSentinel32 id, a1', id)
            else if op == (0x2 : UInt32) then
              let cid := refCids.getD a0.toNat notFound32
              if cid == notFound32 then (false, a, nullHandle)
              else
                let lSt := lvlSliceStart a1
                let lLn := lvlSliceLen a1
                let us := materializeDagToScratchLoop.gatherUs dag univIds lSt lLn 0 (emptyU32 lLn)
                let (a1', id) := a.mkConst cid us epoch
                (!isSentinel32 id, a1', id)
            else if op == (0x4 : UInt32) then
              let scid := refCids.getD a0.toNat notFound32
              let subId := out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle
              if scid == notFound32 || subId == nullHandle then (false, a, nullHandle)
              else
                let (a1', id) := a.mkProj scid a1 subId epoch
                (!isSentinel32 id, a1', id)
            else if op == (0x5 : UInt32) then
              let bRank := (strBlobRanks.getD a0.toNat notFound32).toNat
              let (okB, bOff, bLen, _) := ixeBlobSpanAt bs ix bRank
              if !okB then (false, a, nullHandle)
              else
                let (a1', id) := a.mkStrLit (bsSliceU8 bs bOff bLen) epoch
                (!isSentinel32 id, a1', id)
            else if op == (0x6 : UInt32) then
              let v := dag.natImmPool.getD a0.toNat 0
              let (a1', id) := a.mkNatLit v epoch
              (!isSentinel32 id, a1', id)
            else if op == (0x7 : UInt32) then
              let bRank := (natBlobRanks.getD a0.toNat notFound32).toNat
              let (okB, bOff, bLen, _) := ixeBlobSpanAt bs ix bRank
              if !okB then (false, a, nullHandle)
              else
                let (okN, v) := decodeBigNatV6Slice bs bOff bLen
                if !okN then (false, a, nullHandle)
                else
                  let (a1', id) := a.mkNatLit v epoch
                  (!isSentinel32 id, a1', id)
            else if op == (0x8 : UInt32) then
              let fnId := out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle
              let (a1', id) := buildAppSpineScratchLoop dag sOff out epoch (sLen - 1) 1 a fnId
              (!isSentinel32 id, a1', id)
            else if op == (0x9 : UInt32) || op == (0xD : UInt32) then
              let bodyId := out.getD (dag.resolvedIds.getD (sOff + sLen - 1) 0).toNat nullHandle
              let (a1', id) := buildBinderSpineScratchLoop true dag sOff (sLen - 1) out epoch (sLen - 1) a bodyId
              (!isSentinel32 id, a1', id)
            else if op == (0xA : UInt32) || op == (0xE : UInt32) then
              let bodyId := out.getD (dag.resolvedIds.getD (sOff + sLen - 1) 0).toNat nullHandle
              let (a1', id) := buildBinderSpineScratchLoop false dag sOff (sLen - 1) out epoch (sLen - 1) a bodyId
              (!isSentinel32 id, a1', id)
            else if op == (0xB : UInt32) || op == (0xC : UInt32) then
              let tyId := out.getD (dag.resolvedIds.getD sOff 0).toNat nullHandle
              let valId := out.getD (dag.resolvedIds.getD (sOff + 1) 0).toNat nullHandle
              let bodyId := out.getD (dag.resolvedIds.getD (sOff + 2) 0).toNat nullHandle
              let (a1', id) := a.mkLetE tyId valId bodyId epoch
              (!isSentinel32 id, a1', id)
            else (false, a, nullHandle)
          if !ok then (false, a', out)
          else
            materializeDagToScratchLoop bs ix dag refCids natBlobRanks strBlobRanks univIds marks epoch
              rem (i + 1) a' (out.push eid) := by
  cases rem <;> rfl

/-- Hand-written unfolding equation for `oleanDecodeExprToScratch` so `ix-compile --equations`
does not blow up Lean's auto `.eq_def` generator. -/
theorem oleanDecodeExprToScratch_eqn (bs : Array UInt8) (rs : OleanRegionSet)
    (nt : ExportNameTable) (keyToCid : Ix.Kernel.KeyTrie .anon ConstId)
    (lpSlots : Array UInt32) (inertMask epoch : UInt32)
    (fuel : Nat) (ptr : UInt64) (a : ConIxArena) (memo : EpochMap64) :
    oleanDecodeExprToScratch bs rs nt keyToCid lpSlots inertMask epoch fuel ptr a memo =
      match fuel with
      | 0 => (1, a, memo, nullHandle)
      | fuel + 1 =>
        let pKey0 := (ptr >>> (3 : UInt64)) &&& keyMask63
        let pKey := if pKey0 == (0 : UInt64) || pKey0 == emptyKey64 then (1 : UInt64) else pKey0
        let hit := memo.getSessionRaw pKey epoch
        if hit != notFound32 then (0, a, memo, hit)
        else
          let h := oleanReadHdr bs rs ptr
          if !h.ok then (3, a, memo, nullHandle)
          else if h.tag == (0 : UInt8) || h.tag == (3 : UInt8) || h.tag == (4 : UInt8) || h.tag == (9 : UInt8) then
            oleanDecodeExprScratchLeaf bs rs nt keyToCid lpSlots inertMask epoch pKey h a memo
          else if h.tag == (5 : UInt8) || h.tag == (6 : UInt8) || h.tag == (7 : UInt8) then
            let fIdx0 := if h.tag == (5 : UInt8) then 0 else 1
            let fIdx1 := if h.tag == (5 : UInt8) then 1 else 2
            let (ok0, p0) := oleanCtorField bs h fIdx0
            let (ok1, p1) := oleanCtorField bs h fIdx1
            if !ok0 || !ok1 then (3, a, memo, nullHandle)
            else
              let (st0, a1, m1, id0) := oleanDecodeExprToScratch bs rs nt keyToCid lpSlots inertMask epoch fuel p0 a memo
              if st0 != (0 : UInt32) then (st0, a1, m1, nullHandle)
              else
                let (st1, a2, m2, id1) := oleanDecodeExprToScratch bs rs nt keyToCid lpSlots inertMask epoch fuel p1 a1 m1
                if st1 != (0 : UInt32) then (st1, a2, m2, nullHandle)
                else
                  let (a3, id) :=
                    if h.tag == (5 : UInt8) then a2.mkApp id0 id1 epoch
                    else if h.tag == (6 : UInt8) then a2.mkLam id0 id1 (inferScratchLamPwCode a2 id0 id1) epoch
                    else a2.mkForallE id0 id1 (inferScratchBinderPwCode a2 id0 id1) epoch
                  scratchMemoFinish pKey epoch a3 m2 id
          else if h.tag == (8 : UInt8) then
            let (ok1, tyPtr) := oleanCtorField bs h 1
            let (ok2, vlPtr) := oleanCtorField bs h 2
            let (ok3, bdPtr) := oleanCtorField bs h 3
            if !ok1 || !ok2 || !ok3 then (3, a, memo, nullHandle)
            else
              let (stT, a1, m1, tid) := oleanDecodeExprToScratch bs rs nt keyToCid lpSlots inertMask epoch fuel tyPtr a memo
              if stT != (0 : UInt32) then (stT, a1, m1, nullHandle)
              else
                let (stV, a2, m2, vid) := oleanDecodeExprToScratch bs rs nt keyToCid lpSlots inertMask epoch fuel vlPtr a1 m1
                if stV != (0 : UInt32) then (stV, a2, m2, nullHandle)
                else
                  let (stB, a3, m3, bid) := oleanDecodeExprToScratch bs rs nt keyToCid lpSlots inertMask epoch fuel bdPtr a2 m2
                  if stB != (0 : UInt32) then (stB, a3, m3, nullHandle)
                  else
                    let (a4, id) := a3.mkLetE tid vid bid epoch
                    scratchMemoFinish pKey epoch a4 m3 id
          else if h.tag == (10 : UInt8) then
            let (ok1, ePtr) := oleanCtorField bs h 1
            if !ok1 then (3, a, memo, nullHandle)
            else oleanDecodeExprToScratch bs rs nt keyToCid lpSlots inertMask epoch fuel ePtr a memo
          else if h.tag == (11 : UInt8) then
            let (stP, scid, fIdx32, sPtr) := oleanDecodeExprScratchProj bs rs nt keyToCid inertMask h
            if stP != (0 : UInt32) then (stP, a, memo, nullHandle)
            else
              let (stS, a1, m1, sid) := oleanDecodeExprToScratch bs rs nt keyToCid lpSlots inertMask epoch fuel sPtr a memo
              if stS != (0 : UInt32) then (stS, a1, m1, nullHandle)
              else
                let (a2, id) := a1.mkProj scid fIdx32 sid epoch
                scratchMemoFinish pKey epoch a2 m1 id
          else (3, a, memo, nullHandle) := by
  cases fuel <;> rfl

/-- Hand-written unfolding equation for `oleanDecodeExprToEHGo` (`O(1)` by `cases fuel <;> rfl`). -/
theorem oleanDecodeExprToEHGo_eqn (bs : Array UInt8) (rs : OleanRegionSet)
    (lpNames lpNums : Array UInt32) (inertMask : UInt32)
    (fuel : Nat) (ptr : UInt64) (nt : ExportNameTable) (memo : EHMemo) :
    oleanDecodeExprToEHGo bs rs lpNames lpNums inertMask fuel ptr nt memo =
      match fuel with
      | 0 => (arenaDecline, nt, memo, .sort .zero, Ix.Kernel.HExpr.mkSort .zero)
      | fuel + 1 =>
        let pKey0 := (ptr >>> (3 : UInt64)) &&& keyMask63
        let pKey := if pKey0 == (0 : UInt64) || pKey0 == emptyKey64 then (1 : UInt64) else pKey0
        let hit := memo.map.getRaw pKey
        if hit != notFound32 then
          let hi := hit.toNat
          (arenaAccept, nt, memo, memo.exprs.getD hi (.sort .zero), memo.hexprs.getD hi (Ix.Kernel.HExpr.mkSort .zero))
        else
          let h := oleanReadHdr bs rs ptr
          if !h.ok then (arenaReject, nt, memo, .sort .zero, Ix.Kernel.HExpr.mkSort .zero)
          else if h.tag == (0 : UInt8) || h.tag == (3 : UInt8) || h.tag == (4 : UInt8) || h.tag == (9 : UInt8) then
            oleanDecodeExprEHLeaf bs rs lpNames lpNums inertMask pKey h nt memo
          else if h.tag == (5 : UInt8) || h.tag == (6 : UInt8) || h.tag == (7 : UInt8) then
            let fIdx0 := if h.tag == (5 : UInt8) then 0 else 1
            let fIdx1 := if h.tag == (5 : UInt8) then 1 else 2
            let (ok0, p0) := oleanCtorField bs h fIdx0
            let (ok1, p1) := oleanCtorField bs h fIdx1
            if !ok0 || !ok1 then (arenaReject, nt, memo, .sort .zero, Ix.Kernel.HExpr.mkSort .zero)
            else
              let (st1, nt1, m1, e1, h1) := oleanDecodeExprToEHGo bs rs lpNames lpNums inertMask fuel p0 nt memo
              if st1 != arenaAccept then (st1, nt1, m1, .sort .zero, Ix.Kernel.HExpr.mkSort .zero)
              else
                let (st2, nt2, m2, e2, h2) := oleanDecodeExprToEHGo bs rs lpNames lpNums inertMask fuel p1 nt1 m1
                if st2 != arenaAccept then (st2, nt2, m2, .sort .zero, Ix.Kernel.HExpr.mkSort .zero)
                else if h.tag == (5 : UInt8) then
                  ehMemoStore pKey nt2 m2 (.app e1 e2) (Ix.Kernel.HExpr.mkApp h1 h2)
                else if h.tag == (6 : UInt8) then
                  ehMemoStore pKey nt2 m2 (.lam e1 e2 { pw := .never }) (Ix.Kernel.HExpr.mkLam h1 h2 { pw := .never })
                else
                  ehMemoStore pKey nt2 m2 (.forallE e1 e2 { pw := .never }) (Ix.Kernel.HExpr.mkForallE h1 h2 { pw := .never })
          else if h.tag == (8 : UInt8) then
            let (ok1, tyPtr) := oleanCtorField bs h 1
            let (ok2, vlPtr) := oleanCtorField bs h 2
            let (ok3, bdPtr) := oleanCtorField bs h 3
            if !ok1 || !ok2 || !ok3 then (arenaReject, nt, memo, .sort .zero, Ix.Kernel.HExpr.mkSort .zero)
            else
              let (st1, nt1, m1, et, ht) := oleanDecodeExprToEHGo bs rs lpNames lpNums inertMask fuel tyPtr nt memo
              if st1 != arenaAccept then (st1, nt1, m1, .sort .zero, Ix.Kernel.HExpr.mkSort .zero)
              else
                let (st2, nt2, m2, ev, hv) := oleanDecodeExprToEHGo bs rs lpNames lpNums inertMask fuel vlPtr nt1 m1
                if st2 != arenaAccept then (st2, nt2, m2, .sort .zero, Ix.Kernel.HExpr.mkSort .zero)
                else
                  let (st3, nt3, m3, eb, hb) := oleanDecodeExprToEHGo bs rs lpNames lpNums inertMask fuel bdPtr nt2 m2
                  if st3 != arenaAccept then (st3, nt3, m3, .sort .zero, Ix.Kernel.HExpr.mkSort .zero)
                  else ehMemoStore pKey nt3 m3 (.letE et ev eb { nonDep := false }) (Ix.Kernel.HExpr.mkLetE ht hv hb { nonDep := false })
          else if h.tag == (10 : UInt8) then
            let (ok1, ePtr) := oleanCtorField bs h 1
            if !ok1 then (arenaReject, nt, memo, .sort .zero, Ix.Kernel.HExpr.mkSort .zero)
            else
              let (st1, nt1, m1, e, he) := oleanDecodeExprToEHGo bs rs lpNames lpNums inertMask fuel ePtr nt memo
              if st1 != arenaAccept then (st1, nt1, m1, .sort .zero, Ix.Kernel.HExpr.mkSort .zero)
              else ehMemoStore pKey nt1 m1 e he
          else if h.tag == (11 : UInt8) then
            let (stP, nt1, sKey, fIdx, sPtr) := oleanDecodeExprEHProj bs rs inertMask h nt
            if stP != arenaAccept then (stP, nt1, memo, .sort .zero, Ix.Kernel.HExpr.mkSort .zero)
            else
              let (st1, nt2, m1, es, hs) := oleanDecodeExprToEHGo bs rs lpNames lpNums inertMask fuel sPtr nt1 memo
              if st1 != arenaAccept then (st1, nt2, m1, .sort .zero, Ix.Kernel.HExpr.mkSort .zero)
              else ehMemoStore pKey nt2 m1 (.proj sKey fIdx es) (Ix.Kernel.HExpr.mkProj sKey fIdx hs)
          else (arenaReject, nt, memo, .sort .zero, Ix.Kernel.HExpr.mkSort .zero) := by
  cases fuel <;> rfl

end Ix.ConIx

/-- Generic O(1) `Nat.brecOn` successor unfolding lemma used by `RegisterHandWrittenEqDefs`
so Lean's kernel checks mutual `Nat.brecOn` `.eq_def`s without reducing `Nat.brecOn (n + 1)`. -/
theorem Ix.ConIx.brec_succ_gen_any {motive : Nat → Type}
    (F : (n : Nat) → Nat.below (motive := motive) n → motive n) (n : Nat) :
    ∃ rest : Nat.below (motive := motive) n,
      @Nat.brecOn motive (n + 1) F =
        F (n + 1) ⟨@Nat.brecOn motive n F, rest⟩ :=
  ⟨_, rfl⟩

section RegisterHandWrittenEqDefs

open Lean Elab Command Meta in
private def countPProdSnds (x : Expr) : Expr → Nat → Option Nat
  | e, k =>
    if e == x then some k
    else match e with
      | .proj ``PProd 1 s => countPProdSnds x s (k + 1)
      | _ => none

open Lean Elab Command Meta in
private def peelPProdIdx (total : Nat) (x : Expr) (e : Expr) : Option Nat :=
  if total == 1 then (if e == x then some 0 else none)
  else match e with
    | .proj ``PProd 0 inner =>
      match countPProdSnds x inner 0 with
      | some k => if k + 1 < total then some k else none
      | none => none
    | _ =>
      match countPProdSnds x e 0 with
      | some k => if k + 1 == total then some k else none
      | none => none

open Lean Elab Command Meta in
private def mkPProdProj (total : Nat) (base : Expr) (idx : Nat) : Expr := Id.run do
  let mut cur := base
  for _ in [0:idx] do cur := Expr.proj ``PProd 1 cur
  if idx + 1 < total then cur := Expr.proj ``PProd 0 cur
  cur

open Lean Elab Command Meta in
private def stepOneHead (fnFName : Name) (e : Expr) : MetaM Expr := do
  let mut cur := e.headBeta
  for _ in [0:12] do
    cur := cur.headBeta
    if let some e' ← reduceProj? cur then
      cur := e'.headBeta
      continue
    let head := cur.getAppFn
    if head.isConstOf fnFName then
      let some (.defnInfo fdi) := (← getEnv).find? fnFName | break
      let lvls := head.constLevels!
      cur := ((fdi.value.instantiateLevelParams fdi.levelParams lvls).beta cur.getAppArgs).headBeta
      continue
    if head.isConstOf ``Nat.casesOn && cur.getAppArgs.size >= 4 then
      let a := cur.getAppArgs
      let maj := a[1]!
      let rest := a.extract 4 a.size
      if maj == mkNatLit 0 || maj.isConstOf ``Nat.zero then
        cur := (mkAppN a[2]! rest).headBeta
        continue
      else if maj.isAppOfArity ``Nat.succ 1 then
        cur := (mkAppN (a[3]!.beta #[maj.appArg!]) rest).headBeta
        continue
    match ← Meta.reduceMatcher? cur with
    | .reduced e' =>
      cur := e'.headBeta
      continue
    | _ =>
      if let .const mName _ := head then
        if let some info ← getMatcherInfo? mName then
          let ar := info.arity
          let args := cur.getAppArgs
          if args.size > ar then
            let inner := mkAppN head (args.extract 0 ar)
            match ← Meta.reduceMatcher? inner with
            | .reduced e' =>
              cur := (mkAppN e' (args.extract ar args.size)).headBeta
              continue
            | _ => break
      break
  return cur

open Lean Elab Command Meta in
private def registerNatBrecEqDef (fNames : Array Name) (targetIdx : Nat)
    (succThmOpt : Option Name := none) : MetaM Unit := do
  let fnName := fNames[targetIdx]!
  let fnFName := fnName ++ `_f
  let env ← getEnv
  let dstName := Lean.Meta.mkEqLikeNameFor env fnName Lean.Meta.unfoldThmSuffix
  if env.contains dstName then return
  let N := fNames.size
  let some (.defnInfo di) := env.find? fnName | throwError "missing {fnName}"
  let lvls := di.levelParams.map Level.param
  lambdaTelescope di.value fun xs body => do
    let mut head := body.getAppFn
    let mut extraArgs := body.getAppArgs
    if head.isConstOf ``Nat.brecOn then
      let bArgs := extraArgs
      extraArgs := bArgs.extract 3 bArgs.size
      head := mkAppN head (bArgs.extract 0 3)
    else
      while head.isProj do
        match head with
        | .proj _ _ inner => head := inner
        | _ => break
    if !head.getAppFn.isConstOf ``Nat.brecOn then
      throwError "{fnName}: expected Nat.brecOn, got {head.getAppFn}"
    let bArgs := head.getAppArgs
    let motive := bArgs[0]!
    let major := bArgs[1]!
    let F := bArgs[2]!
    let some fuelIdx := xs.idxOf? major | throwError "{fnName}: major not in xs"
    let prefixXs := xs.extract 0 fuelIdx
    let lhs := mkAppN (mkConst fnName lvls) xs
    let resTy ← inferType lhs
    let resLvl ← getLevel resTy
    let anyExtraInPrefix := prefixXs.any (fun x => extraArgs.contains x)
    let mkPrev (fuel' : Expr) : MetaM (Array Expr) := do
      if N == 1 && anyExtraInPrefix then
        let app := mkAppN (mkConst fnName lvls) (xs.map fun x => if x == major then fuel' else x)
        let lam ← mkLambdaFVars extraArgs app
        return #[lam]
      else
        return fNames.map fun nm => mkAppN (mkConst nm lvls) (prefixXs.push fuel')
    let evalF (argN argBelow : Expr) : MetaM Expr := do
      let tup := F.beta #[argN, argBelow]
      let proj := if N == 1 then tup else mkPProdProj N tup targetIdx
      let proj' ← stepOneHead fnFName proj
      stepOneHead fnFName (mkAppN proj' extraArgs)
    let zBranch ← evalF (mkNatLit 0) (mkConst ``PUnit.unit)
    let buildGAndClean (fuel' : Expr) : MetaM (Expr × Expr × Array Nat × Array Expr) := do
      let prev ← mkPrev fuel'
      let fSucc ← mkAppM ``Nat.succ #[fuel']
      let belowTy := mkApp2 (mkConst ``Nat.below [1]) motive fSucc
      withLocalDeclD `below belowTy fun below => do
        let bStep ← evalF fSucc below
        let belowFst := Expr.proj ``PProd 0 below
        let usedRef ← IO.mkRef (#[] : Array Nat)
        let bClean ← Meta.transform bStep (pre := fun sub => do
          match peelPProdIdx N belowFst sub with
          | some idx =>
            usedRef.modify fun u => if u.contains idx then u else u.push idx
            return .done prev[idx]!
          | none => return .continue)
        let used ← usedRef.get
        let tys ← used.mapM fun idx => inferType prev[idx]!
        let rec absLoop (k : Nat) (fvs : Array Expr) : MetaM Expr := do
          if h : k < used.size then
            withLocalDeclD (Name.mkSimple s!"f{k}") tys[k]! fun fv =>
              absLoop (k + 1) (fvs.push fv)
          else
            let bAbs ← Meta.transform bStep (pre := fun sub => do
              match peelPProdIdx N belowFst sub with
              | some idx =>
                match used.idxOf? idx with
                | some j => return .done fvs[j]!
                | none => return .continue
              | none => return .continue)
            mkLambdaFVars fvs bAbs
        let G ← absLoop 0 #[]
        let bClean ← if N == 1 && anyExtraInPrefix then
          Meta.transform bClean (post := fun e => return .done e.headBeta)
        else pure bClean
        return (G, bClean, used, tys)
    let succBranch ← withLocalDeclD `fuel' (mkConst ``Nat) fun fuel' => do
      let (_, bClean, _, _) ← buildGAndClean fuel'
      mkLambdaFVars #[fuel'] bClean
    let motiveRhs := mkLambda `n .default (mkConst ``Nat) resTy
    let rhs ← mkAppOptM ``Nat.casesOn #[some motiveRhs, some major, some zBranch, some succBranch]
    let eqTy ← mkForallFVars xs (← mkEq lhs rhs)
    let motivePf ← mkLambdaFVars #[major] (← mkEq lhs rhs)
    let pfZero := mkApp2 (mkConst ``Eq.refl [resLvl]) resTy zBranch
    let pfSucc ← withLocalDeclD `fuel' (mkConst ``Nat) fun fuel' => do
      let prev ← mkPrev fuel'
      let (G, bClean, used, tys) ← buildGAndClean fuel'
      let fSucc ← mkAppM ``Nat.succ #[fuel']
      let lhsFull := mkAppN (mkConst fnName lvls) (xs.map fun x => if x == major then fSucc else x)
      let buildCongr (pArgs cArgs : Array Expr) : MetaM (Expr × Expr × Expr) := do
        let gTy ← inferType G
        let hLam ← withLocalDeclD `g gTy fun g => do
          let mut hC ← mkEqRefl g
          let mut lC := g
          let mut rC := g
          for k in [0:used.size] do
            let hk := mkApp2 (mkConst ``Eq.refl [1]) tys[k]! cArgs[k]!
            let fTy ← inferType lC
            let .forallE _ α β _ := fTy | throwError "expected arrow"
            let u1 ← getLevel α
            let u2 ← getLevel β
            hC := mkAppN (mkConst ``congr [u1, u2]) #[α, β, lC, rC, pArgs[k]!, cArgs[k]!, hC, hk]
            lC := mkApp lC pArgs[k]!
            rC := mkApp rC cArgs[k]!
          mkLambdaFVars #[g] hC
        let hCongr := mkApp hLam G
        let lhsCur := mkAppN G pArgs
        let rhsCur := mkAppN G cArgs
        return (hCongr, lhsCur, rhsCur)
      match succThmOpt with
      | none =>
        let brecPrev := mkApp3 (mkConst ``Nat.brecOn [1]) motive fuel' F
        let pArgs := used.map (mkPProdProj N brecPrev ·)
        let cArgs := used.map (fun idx => prev[idx]!)
        let (hCongr, lhsCur, rhsCur) ← buildCongr pArgs cArgs
        let h1 := mkAppN (mkConst ``Eq.trans [resLvl]) #[resTy, lhsFull, lhsCur, rhsCur,
          mkApp2 (mkConst ``Eq.refl [resLvl]) resTy lhsCur, hCongr]
        let h2 := mkAppN (mkConst ``Eq.trans [resLvl]) #[resTy, lhsFull, rhsCur, bClean,
          h1, mkApp2 (mkConst ``Eq.refl [resLvl]) resTy bClean]
        mkLambdaFVars #[fuel'] h2
      | some succThmName =>
        let some (.thmInfo sInfo) := env.find? succThmName | throwError "missing {succThmName}"
        let exPf := mkApp (mkConst succThmName) fuel'
        let sTy := sInfo.type.bindingBody!.instantiate1 fuel'
        let .app (.app (.const ``Exists _) restTy) (.lam restNm _ body _) := sTy | throwError "bad sTy for {succThmName}"
        let targetProp ← mkEq lhsFull bClean
        let inner ← withLocalDeclD restNm restTy fun rest => do
          let hTy := body.instantiate1 rest
          let .letE _ _ prevVal (.app (.app (.app (.const ``Eq _) _) lhsS) rhsS) _ := hTy | throwError "bad hTy for {succThmName}"
          let rhsS' := rhsS.instantiate1 prevVal
          withLocalDeclD `h hTy fun h => do
            -- Apply `congrFun` for every arg in `extraArgs` (ZERO `Nat.brecOn` anywhere!)
            let mut curH := h
            let mut curL := lhsS
            let mut curR := rhsS'
            for a in extraArgs do
              let curTy ← inferType curL
              let .forallE _ tyA tyB _ := curTy | throwError "expected forall in congrFun for {fnName}"
              let uA ← getLevel tyA
              let uB ← getLevel tyB
              curH := mkAppN (mkConst ``congrFun [uA, uB]) #[tyA, mkLambda `_ .default tyA tyB, curL, curR, curH, a]
              curL := mkApp curL a
              curR := mkApp curR a
            let prevFst := Expr.proj ``PProd 0 prevVal
            let pArgs := used.map (mkPProdProj N prevFst ·)
            let cArgs := used.map (fun idx => prev[idx]!)
            let (hCongr, lhsCur, rhsCur) ← buildCongr pArgs cArgs
            let midLhs := curR
            let h1 := mkAppN (mkConst ``Eq.trans [resLvl]) #[resTy, lhsFull, midLhs, lhsCur, curH,
              mkApp2 (mkConst ``Eq.refl [resLvl]) resTy lhsCur]
            let h2 := mkAppN (mkConst ``Eq.trans [resLvl]) #[resTy, lhsFull, lhsCur, rhsCur, h1, hCongr]
            let h3 := mkAppN (mkConst ``Eq.trans [resLvl]) #[resTy, lhsFull, rhsCur, bClean, h2,
              mkApp2 (mkConst ``Eq.refl [resLvl]) resTy bClean]
            mkLambdaFVars #[rest, h] h3
        let pred := Expr.lam restNm restTy body .default
        let elim := mkAppN (mkConst ``Exists.elim [1]) #[restTy, pred, targetProp, exPf, inner]
        mkLambdaFVars #[fuel'] elim
    let pfBody ← mkAppOptM ``Nat.casesOn #[some motivePf, some major, some pfZero, some pfSucc]
    let pf ← mkLambdaFVars xs pfBody
    let env' ← Lean.ofExceptKernelException <| (← getEnv).addDeclCore 0 (0 : USize) (.thmDecl {
      name := dstName
      levelParams := di.levelParams
      type := eqTy
      value := pf
    }) none true
    setEnv env'

open Lean Elab Command Meta in
#eval show CommandElabM Unit from do
  -- 1. Register direct hand-written `.eq_def` theorems (proved by `cases ... <;> rfl`).
  let pairs : List (Name × Name) := [
    (`Ix.Kernel.majorToCtorCached_eqn, `Ix.Kernel.majorToCtorCached.eq_def),
    (`Ix.Kernel.defeqCoreCached_eqn, `Ix.Kernel.defeqCoreCached.eq_def),
    (`Ix.ConIx.lvlLeqCore_eqn, `Ix.ConIx.lvlLeqCore.eq_def),
    (`Ix.ConIx.inferSpineWalkKhm_eqn, `Ix.ConIx.inferSpineWalkKhm.eq_def),
    (`Ix.ConIx.materializeDagToEnvLoop_eqn, `Ix.ConIx.materializeDagToEnvLoop.eq_def),
    (`Ix.ConIx.materializeDagToScratchLoop_eqn, `Ix.ConIx.materializeDagToScratchLoop.eq_def),
    (`Ix.ConIx.oleanDecodeExprToScratch_eqn, `Ix.ConIx.oleanDecodeExprToScratch.eq_def),
    (`Ix.ConIx.oleanDecodeExprToEHGo_eqn, `Ix.ConIx.oleanDecodeExprToEHGo.eq_def)
  ]
  for (srcName, dstName) in pairs do
    let env ← getEnv
    if !env.contains dstName then
      let some (.thmInfo tv) := env.find? srcName
        | throwError "missing hand-written unfolding equation {srcName}"
      liftCoreM <| Lean.addDecl <| .thmDecl { tv with name := dstName }
  -- 2. Register O(1) kernel-checked `.eq_def` theorems for all remaining complex single & mutual `Nat.brecOn` defs.
  liftTermElabM do
    let singles : List Name := [
      `Ix.ConIx.ExportNameTable.classifyScanLoop,
      `Ix.ConIx.parseIndTypesLoop, `Ix.ConIx.parseIndCtorsLoop, `Ix.ConIx.parseIndRecsLoop,
      `Ix.ConIx.oleanDecodeLevelToScratch, `Ix.ConIx.oleanDecodeLevelToKernel,
      `Ix.ConIx.oleanDecodeRecRulesLoop, `Ix.ConIx.oleanExprRefsReadyGo,
      `Ix.ConIx.oleanParseIndTysLoop, `Ix.ConIx.oleanParseIndCtorsLoop,
      `Ix.ConIx.oleanParseIndRecsLoop
    ]
    for n in singles do
      registerNatBrecEqDef #[n] 0
    registerNatBrecEqDef #[`Ix.ConIx.lvlLeqSplitParam, `Ix.ConIx.lvlLeqCore] 0
      (some `Ix.ConIx.lvlLeqSplitParam_succ_exp)
    registerNatBrecEqDef #[`Ix.ConIx.wmNatLit, `Ix.ConIx.wmRunLoop, `Ix.ConIx.wmFinishStuck, `Ix.ConIx.wmIota] 1
      (some `Ix.ConIx.wmRunLoop_succ_exp)
    let mut17 : Array Name := #[
      `Ix.ConIx.whnfKhm, `Ix.ConIx.whnfResumeLoop, `Ix.ConIx.checkArgSlicesDefEq,
      `Ix.ConIx.defEqKhm, `Ix.ConIx.defEqCoreKhm, `Ix.ConIx.defEqStuckKhm,
      `Ix.ConIx.tryFunEtaKhm, `Ix.ConIx.inferKhm, `Ix.ConIx.inferCoreKhm,
      `Ix.ConIx.inferSpineWalkKhm, `Ix.ConIx.ensureSortKhm, `Ix.ConIx.tryProofIrrelOrUnitKhm,
      `Ix.ConIx.isProofSlowKhm, `Ix.ConIx.trySameConstSpineKhm, `Ix.ConIx.defEqConstSpineMaskedLoop,
      `Ix.ConIx.defEqLazyDeltaKhm, `Ix.ConIx.checkTelescopeCertsKhm
    ]
    let mut17Succs : List (Nat × Name) := [
      (1, `Ix.ConIx.whnfResumeLoop_succ_exp),
      (4, `Ix.ConIx.defEqCoreKhm_succ_exp),
      (6, `Ix.ConIx.tryFunEtaKhm_succ_exp),
      (8, `Ix.ConIx.inferCoreKhm_succ_exp),
      (15, `Ix.ConIx.defEqLazyDeltaKhm_succ_exp),
      (16, `Ix.ConIx.checkTelescopeCertsKhm_succ_exp)
    ]
    for (idx, thmNm) in mut17Succs do
      registerNatBrecEqDef mut17 idx (some thmNm)

end RegisterHandWrittenEqDefs
