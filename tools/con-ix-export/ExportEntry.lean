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
        else if st.arena.lvlTag u == ltagParam && st.arena.lvlTag v == ltagParam &&
            st.arena.lvlArg0 u == st.arena.lvlArg0 v then (st, Nat.ble ku kv)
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
                  let p := st.arena.lvlArg0 u2
                  lvlLeqSplitParam fuel st p u ku v kv
                else if st.arena.lvlTag u2 == ltagMax then
                  let u2a := st.arena.lvlArg0 u2
                  let u2b := st.arena.lvlArg1 u2
                  let (st2, ia, ib) := wmStateMkLvlIMax2 st u1 u2a u2b
                  if isSentinel32 ia || isSentinel32 ib then (st2, false)
                  else
                    let (st1, ok1) := lvlLeqCore fuel st2 ia ku v kv
                    if !ok1 then (st1, false) else lvlLeqCore fuel st1 ib ku v kv
                else if st.arena.lvlTag u2 == ltagIMax then
                  let u2b := st.arena.lvlArg1 u2
                  let (st2, ia) := wmStateMkLvlIMax1 st u1 u2b
                  if isSentinel32 ia then (st2, false)
                  else
                    let (st1, ok1) := lvlLeqCore fuel st2 ia ku v kv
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
                  let p := st.arena.lvlArg0 v2
                  lvlLeqSplitParam fuel st p u ku v kv
                else if st.arena.lvlTag v2 == ltagMax then
                  let v2a := st.arena.lvlArg0 v2
                  let v2b := st.arena.lvlArg1 v2
                  let (st2, ia, ib) := wmStateMkLvlIMax2 st v1 v2a v2b
                  if isSentinel32 ia || isSentinel32 ib then (st2, false)
                  else
                    let (st1, ok1) := lvlLeqCore fuel st2 u ku ia kv
                    if ok1 then (st1, true) else lvlLeqCore fuel st1 u ku ib kv
                else if st.arena.lvlTag v2 == ltagIMax then
                  let v2b := st.arena.lvlArg1 v2
                  let (st2, ia) := wmStateMkLvlIMax1 st v1 v2b
                  if isSentinel32 ia then (st2, false)
                  else
                    let (st1, ok1) := lvlLeqCore fuel st2 u ku ia kv
                    if ok1 then (st1, true) else lvlLeqCore fuel st1 u ku v2 kv
                else (st, false)
              else (st, false)
            if ok then
              if canCache then
                (stRes.insertLvlLeqC key acceptVerdict32, true)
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
          let ⟨w1, resTy⟩ := w.runWmInstEnv envBase envLen 1024 curTy
          ({ w1 with wm := (w1.wm.setEnvSp envBase).setArgSp argBase }, resTy)
        else
          let (w1, piTy, curEnvLen) :=
            if w.arena.exprTag curTy == etagForallE then (w, curTy, envLen)
            else
              let ⟨wMat0, matTy⟩ := w.runWmInstEnv envBase envLen 1024 curTy
              let wMat := { wMat0 with wm := wMat0.wm.setEnvSp envBase }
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
            if !w1.arena.isClosedExact arg then
              ({ w1 with wm := (w1.wm.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32)
            else
              let (w2, okArg) :=
                if isIO && pw == pwCodeNever then (w1, acceptVerdict32)
                else
                  let ⟨wDom, domMat⟩ :=
                    if curEnvLen == (0 : UInt32) || w1.arena.isClosedExact domRaw then ⟨w1, domRaw⟩
                    else w1.runWmInstEnv envBase curEnvLen 1024 domRaw
                  if isSentinel32 domMat then (wDom, fallbackVerdict32)
                  else
                    let (wA, ta) := inferKhm fuel' isIO wDom arg
                    if isSentinel32 ta then (wA, fallbackVerdict32)
                    else defEqKhm fuel' wA ta domMat
              if okArg != acceptVerdict32 then
                ({ w2 with wm := (w2.wm.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32)
              else
                if curEnvLen == (0 : UInt32) && w2.arena.isClosedExact codBody then
                  inferSpineWalkKhm fuel' isIO w2 codBody argBase argCount (k + (1 : UInt32)) envBase (0 : UInt32)
                else
                  let (w2p, okP) := w2.withPushEnv arg
                  if !okP then
                    ({ w2p with wm := (w2p.wm.setEnvSp envBase).setArgSp argBase }, fallbackSentinel32)
                  else
                    inferSpineWalkKhm fuel' isIO w2p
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
  (PProd (ConIxWorker → ExprId → UInt32 → UInt32 → UInt32 → ExprId → Bool → ConIxWorker × ExprId)
  (PProd (ConIxWorker → ExprId → ConIxWorker × Bool)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (ConIxWorker → UInt32 → UInt32 → UInt32 → UInt32 → Nat → Nat → ConIxWorker × UInt32)
   (ConIxWorker → ExprId → ExprId → ConIxWorker × ExprId × ExprId × Bool))))))))))))))))

private noncomputable abbrev fastBrecFExp :
    (n : Nat) → Nat.below (motive := FastBrecMExp) n → FastBrecMExp n := fun n x =>
  ⟨whnfKhm._f n x, ⟨whnfResumeLoop._f n x, ⟨checkArgSlicesDefEq._f n x,
    ⟨defEqKhm._f n x, ⟨defEqCoreKhm._f n x, ⟨defEqStuckKhm._f n x,
    ⟨tryFunEtaKhm._f n x, ⟨inferKhm._f n x, ⟨inferCoreKhm._f n x,
    ⟨inferSpineWalkKhm._f n x, ⟨ensureSortKhm._f n x, ⟨tryProofIrrelOrUnitKhm._f n x,
    ⟨checkTelescopeCertsKhm._f n x, ⟨isProofSlowKhm._f n x, ⟨trySameConstSpineKhm._f n x,
    ⟨defEqConstSpineMaskedLoop._f n x, defEqLazyDeltaKhm._f n x⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem fastBrecTuple_exp (fuel : Nat) :
    @Nat.brecOn FastBrecMExp fuel fastBrecFExp =
      ⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
        ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
        ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
        ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
        ⟨fun w ty ab ac k lo lic => checkTelescopeCertsKhm fuel w ty ab ac k lo lic,
        ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
        ⟨defEqConstSpineMaskedLoop fuel, defEqLazyDeltaKhm fuel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ := by
  have h := pprod17_eta_exp (@Nat.brecOn FastBrecMExp fuel fastBrecFExp)
  delta whnfKhm whnfResumeLoop checkArgSlicesDefEq defEqKhm defEqCoreKhm defEqStuckKhm
        tryFunEtaKhm inferKhm inferCoreKhm inferSpineWalkKhm ensureSortKhm
        tryProofIrrelOrUnitKhm checkTelescopeCertsKhm isProofSlowKhm trySameConstSpineKhm
        defEqConstSpineMaskedLoop defEqLazyDeltaKhm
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

theorem wmNatLit_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := WmBrecMExp) fuel,
      let prev : Nat.below (motive := WmBrecMExp) (Nat.succ fuel) :=
        ⟨⟨wmNatLit fuel, ⟨wmRunLoop fuel, ⟨wmFinishStuck fuel,
          fun st e f a l => wmIota fuel st e f a l⟩⟩⟩, rest⟩
      wmNatLit (Nat.succ fuel) = wmNatLit._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := WmBrecMExp) wmBrecFExp fuel
  rw [wmBrecTuple_exp (Nat.succ fuel), wmBrecTuple_exp fuel] at h1
  exact ⟨rest, (pprod2_inj_exp h1).1⟩

theorem wmRunLoop_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := WmBrecMExp) fuel,
      let prev : Nat.below (motive := WmBrecMExp) (Nat.succ fuel) :=
        ⟨⟨wmNatLit fuel, ⟨wmRunLoop fuel, ⟨wmFinishStuck fuel,
          fun st e f a l => wmIota fuel st e f a l⟩⟩⟩, rest⟩
      wmRunLoop (Nat.succ fuel) = wmRunLoop._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := WmBrecMExp) wmBrecFExp fuel
  rw [wmBrecTuple_exp (Nat.succ fuel), wmBrecTuple_exp fuel] at h1
  exact ⟨rest, (pprod2_inj_exp (pprod2_inj_exp h1).2).1⟩

theorem wmFinishStuck_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := WmBrecMExp) fuel,
      let prev : Nat.below (motive := WmBrecMExp) (Nat.succ fuel) :=
        ⟨⟨wmNatLit fuel, ⟨wmRunLoop fuel, ⟨wmFinishStuck fuel,
          fun st e f a l => wmIota fuel st e f a l⟩⟩⟩, rest⟩
      wmFinishStuck (Nat.succ fuel) = wmFinishStuck._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := WmBrecMExp) wmBrecFExp fuel
  rw [wmBrecTuple_exp (Nat.succ fuel), wmBrecTuple_exp fuel] at h1
  exact ⟨rest, (pprod2_inj_exp (pprod2_inj_exp (pprod2_inj_exp h1).2).2).1⟩

theorem wmIota_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := WmBrecMExp) fuel,
      let prev : Nat.below (motive := WmBrecMExp) (Nat.succ fuel) :=
        ⟨⟨wmNatLit fuel, ⟨wmRunLoop fuel, ⟨wmFinishStuck fuel,
          fun st e f a l => wmIota fuel st e f a l⟩⟩⟩, rest⟩
      (fun st e f a l => wmIota (Nat.succ fuel) st e f a l) = wmIota._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := WmBrecMExp) wmBrecFExp fuel
  rw [wmBrecTuple_exp (Nat.succ fuel), wmBrecTuple_exp fuel] at h1
  exact ⟨rest, (pprod2_inj_exp (pprod2_inj_exp (pprod2_inj_exp h1).2).2).2⟩

theorem whnfKhm_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecMExp) fuel,
      let prev : Nat.below (motive := FastBrecMExp) (Nat.succ fuel) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨fun w ty ab ac k lo lic => checkTelescopeCertsKhm fuel w ty ab ac k lo lic,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, defEqLazyDeltaKhm fuel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      whnfKhm (Nat.succ fuel) = whnfKhm._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := FastBrecMExp) fastBrecFExp fuel
  rw [fastBrecTuple_exp (Nat.succ fuel), fastBrecTuple_exp fuel] at h1
  exact ⟨rest, (pprod4_inj_exp h1).1⟩

theorem defEqKhm_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecMExp) fuel,
      let prev : Nat.below (motive := FastBrecMExp) (Nat.succ fuel) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨fun w ty ab ac k lo lic => checkTelescopeCertsKhm fuel w ty ab ac k lo lic,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, defEqLazyDeltaKhm fuel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      defEqKhm (Nat.succ fuel) = defEqKhm._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := FastBrecMExp) fastBrecFExp fuel
  rw [fastBrecTuple_exp (Nat.succ fuel), fastBrecTuple_exp fuel] at h1
  exact ⟨rest, (pprod4_inj_exp h1).2.2.2.1⟩

theorem defEqStuckKhm_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecMExp) fuel,
      let prev : Nat.below (motive := FastBrecMExp) (Nat.succ fuel) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨fun w ty ab ac k lo lic => checkTelescopeCertsKhm fuel w ty ab ac k lo lic,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, defEqLazyDeltaKhm fuel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      defEqStuckKhm (Nat.succ fuel) = defEqStuckKhm._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := FastBrecMExp) fastBrecFExp fuel
  rw [fastBrecTuple_exp (Nat.succ fuel), fastBrecTuple_exp fuel] at h1
  have h1' := pprod4_inj_exp h1
  exact ⟨rest, (pprod4_inj_exp h1'.2.2.2.2).2.1⟩

theorem inferKhm_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecMExp) fuel,
      let prev : Nat.below (motive := FastBrecMExp) (Nat.succ fuel) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨fun w ty ab ac k lo lic => checkTelescopeCertsKhm fuel w ty ab ac k lo lic,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, defEqLazyDeltaKhm fuel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      inferKhm (Nat.succ fuel) = inferKhm._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := FastBrecMExp) fastBrecFExp fuel
  rw [fastBrecTuple_exp (Nat.succ fuel), fastBrecTuple_exp fuel] at h1
  have h1' := pprod4_inj_exp h1
  exact ⟨rest, (pprod4_inj_exp h1'.2.2.2.2).2.2.2.1⟩

theorem trySameConstSpineKhm_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecMExp) fuel,
      let prev : Nat.below (motive := FastBrecMExp) (Nat.succ fuel) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨fun w ty ab ac k lo lic => checkTelescopeCertsKhm fuel w ty ab ac k lo lic,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, defEqLazyDeltaKhm fuel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      trySameConstSpineKhm (Nat.succ fuel) = trySameConstSpineKhm._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := FastBrecMExp) fastBrecFExp fuel
  rw [fastBrecTuple_exp (Nat.succ fuel), fastBrecTuple_exp fuel] at h1
  have h1' := pprod4_inj_exp h1
  have h2' := pprod4_inj_exp h1'.2.2.2.2
  have h3' := pprod4_inj_exp h2'.2.2.2.2
  exact ⟨rest, (pprod4_inj_exp h3'.2.2.2.2).2.2.1⟩

theorem whnfResumeLoop_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecMExp) fuel,
      let prev : Nat.below (motive := FastBrecMExp) (Nat.succ fuel) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨fun w ty ab ac k lo lic => checkTelescopeCertsKhm fuel w ty ab ac k lo lic,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, defEqLazyDeltaKhm fuel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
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
          ⟨fun w ty ab ac k lo lic => checkTelescopeCertsKhm fuel w ty ab ac k lo lic,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, defEqLazyDeltaKhm fuel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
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
          ⟨fun w ty ab ac k lo lic => checkTelescopeCertsKhm fuel w ty ab ac k lo lic,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, defEqLazyDeltaKhm fuel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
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
          ⟨fun w ty ab ac k lo lic => checkTelescopeCertsKhm fuel w ty ab ac k lo lic,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, defEqLazyDeltaKhm fuel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      defEqLazyDeltaKhm (Nat.succ fuel) = defEqLazyDeltaKhm._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := FastBrecMExp) fastBrecFExp fuel
  rw [fastBrecTuple_exp (Nat.succ fuel), fastBrecTuple_exp fuel] at h1
  have h1' := pprod4_inj_exp h1
  have h2' := pprod4_inj_exp h1'.2.2.2.2
  have h3' := pprod4_inj_exp h2'.2.2.2.2
  exact ⟨rest, (pprod4_inj_exp h3'.2.2.2.2).2.2.2.2⟩

theorem checkTelescopeCertsKhm_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecMExp) fuel,
      let prev : Nat.below (motive := FastBrecMExp) (Nat.succ fuel) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨fun w ty ab ac k lo lic => checkTelescopeCertsKhm fuel w ty ab ac k lo lic,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, defEqLazyDeltaKhm fuel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      (fun w ty ab ac k lo lic => checkTelescopeCertsKhm (Nat.succ fuel) w ty ab ac k lo lic) =
        checkTelescopeCertsKhm._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := FastBrecMExp) fastBrecFExp fuel
  rw [fastBrecTuple_exp (Nat.succ fuel), fastBrecTuple_exp fuel] at h1
  have h1' := pprod4_inj_exp h1
  have h2' := pprod4_inj_exp h1'.2.2.2.2
  have h3' := pprod4_inj_exp h2'.2.2.2.2
  exact ⟨rest, (pprod4_inj_exp h3'.2.2.2.2).1⟩

theorem inferCoreKhm_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecMExp) fuel,
      let prev : Nat.below (motive := FastBrecMExp) (Nat.succ fuel) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨fun w ty ab ac k lo lic => checkTelescopeCertsKhm fuel w ty ab ac k lo lic,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, defEqLazyDeltaKhm fuel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      inferCoreKhm (Nat.succ fuel) = inferCoreKhm._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := FastBrecMExp) fastBrecFExp fuel
  rw [fastBrecTuple_exp (Nat.succ fuel), fastBrecTuple_exp fuel] at h1
  have h1' := pprod4_inj_exp h1
  have h2' := pprod4_inj_exp h1'.2.2.2.2
  have h3' := pprod4_inj_exp h2'.2.2.2.2
  exact ⟨rest, h3'.1⟩

theorem tryProofIrrelOrUnitKhm_succ_exp (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecMExp) fuel,
      let prev : Nat.below (motive := FastBrecMExp) (Nat.succ fuel) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨fun w ty ab ac k lo lic => checkTelescopeCertsKhm fuel w ty ab ac k lo lic,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, defEqLazyDeltaKhm fuel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      tryProofIrrelOrUnitKhm (Nat.succ fuel) = tryProofIrrelOrUnitKhm._f (Nat.succ fuel) prev := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_exp (motive := FastBrecMExp) fastBrecFExp fuel
  rw [fastBrecTuple_exp (Nat.succ fuel), fastBrecTuple_exp fuel] at h1
  have h1' := pprod4_inj_exp h1
  have h2' := pprod4_inj_exp h1'.2.2.2.2
  have h3' := pprod4_inj_exp h2'.2.2.2.2
  exact ⟨rest, h3'.2.2.2.1⟩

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
          let (ok, env1, eid) :=
            materializeOneDagNodeToEnv bs ix dag refCids natBlobRanks strBlobRanks univIds i env out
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
          let (ok, a', eid) :=
            materializeOneDagNodeToScratch bs ix dag refCids natBlobRanks strBlobRanks univIds epoch i a out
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

section CfkEqns

open Ix.Kernel (Key Role Level LevelParam Literal BinderMeta PropWhen ReducibilityHint
  HExpr HConstantVal HConstInfo HRecRule HProjTable FinalHEnv HDeclTask
  hHashKey hNonZeroHash32 keyEqArr hexprEqFO natListNodupFO hMetaBVarRaw hMetaFVarRaw
  projTableName reservedBasisNames keyListContainsFO optKeyEqFO)

local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) : BEq Bool := ⟨beqBool⟩

theorem cfkMirrorConst_eqn (ctx : FinalHEnv .anon) (ceilLim : Nat) (fuel : Nat)
    (k : Key .anon) (env : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo) :
    cfkMirrorConst ctx ceilLim fuel k env km nuc enm =
      match fuel with
      | 0 => (false, env, km, nuc, enm, notFound32)
      | fuel' + 1 =>
        let hit := km.getRaw k
        if hit == cfkFailedCid32 then
          (false, env, km, nuc, enm, notFound32)
        else if hit != notFound32 then
          if cmetaKind (env.consts.meta0At hit) != ckindEmpty then
            (u32Lt (env.consts.declLimitAt hit) (UInt32.ofNat ceilLim), env, km, nuc, enm, hit)
          else
            (true, env, km, nuc, enm, hit)
        else
          match ctx.findSlot? k with
          | none => (false, env, km, nuc, enm, notFound32)
          | some (slot, hci) =>
            if !Nat.ble slot.toNat ceilLim || slot == (0 : UInt32) ||
               isReservedCfkEmptyKey k || !u32Lt nuc (0x10000000 : UInt32) then
              (false, env, km, nuc, enm, notFound32)
            else
              let declLim : UInt32 := slot - (1 : UInt32)
              let (env0, km1, nuc1, cid) := reserveCfkCid env km nuc k
              match hci with
              | .projInfo _ => (false, env0, km1.insert k cfkFailedCid32, nuc1, enm, notFound32)
              | _ =>
                let cv := hci.toConstantVal
                let lps := cv.levelParams
                if !Nat.blt lps.length 64 || !natListNodupFO lps then
                  (false, env0, km1.insert k cfkFailedCid32, nuc1, enm, notFound32)
                else
                let lpsTag := cfkPackLpsTag lps
                let nLvls := UInt32.ofNat lps.length
                let (okT, env1, km2, nuc2, enm1, tyId, _) :=
                  cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' cv.type env0 km1 nuc1 enm cfkEnvInternBudget
                if !okT then
                  (false, env1, km2.insert k cfkFailedCid32, nuc2, enm1, notFound32)
                else
                  let declLimEff := cfkEffDeclLimForTy env1 tyId declLim
                  match hci with
                  | .axiomInfo _ =>
                    let envF := installConstWithMasks env1 cid cv.name ckindAxiom hintOpaque false
                      nLvls tyId nullHandle 0 0 declLimEff 0 0
                    (true, envF, km2, nuc2, enm1, cid)
                  | .thmInfo _ _ =>
                    let envF := installConstWithMasks env1 cid cv.name ckindThm hintOpaque false
                      nLvls tyId nullHandle 0 0 declLimEff 0 0
                    (true, envF, km2, nuc2, enm1, cid)
                  | .defnInfo _ valH hint =>
                    let (okV, env2, km3, nuc3, enm2, valId, _) :=
                      cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' valH env1 km2 nuc2 enm1 cfkEnvInternBudget
                    let safeVal := if okV then valId else nullHandle
                    let (hKind, hHeight) := match hint with
                      | .abbrev => (hintAbbrev, (0 : UInt32))
                      | .regular h => (hintRegular, UInt32.ofNat h)
                      | .opaque => (hintOpaque, (0 : UInt32))
                    let envF := installConstWithMasks env2 cid cv.name ckindDefn hKind okV
                      nLvls tyId safeVal hHeight 0 (cfkEffDeclLimForTy env2 tyId declLim) 0 0
                    (true, envF, km3, nuc3, enm2, cid)
                  | .ctorInfo _ nP nF _ _ =>
                    if !Nat.blt nP 65536 || !Nat.blt nF 65536 then
                      (false, env1, km2.insert k cfkFailedCid32, nuc2, enm1, notFound32)
                    else
                    let a0 := packHiLo16 (UInt32.ofNat nP) (UInt32.ofNat nF)
                    let envF := installConstWithMasks env1 cid cv.name ckindCtor hintOpaque false
                      nLvls tyId nullHandle a0 (0 : UInt32) declLimEff 0 0
                    (true, envF, km2, nuc2, enm1, cid)
                  | .indInfo _ caps =>
                    let okUnit := caps.unitlike && !keyListContainsFO reservedBasisNames cv.name &&
                      match cfkPiSortArity cv.type 0 with
                      | some n => Nat.beq n caps.unitParams
                      | none => false
                    let cBits : UInt32 :=
                      (if okUnit then indCapUnitLike else 0) |||
                      (if caps.ruleK then indCapRuleK else 0)
                    let envInd := installConstWithMasks env1 cid cv.name ckindInd hintOpaque false
                      nLvls tyId nullHandle cBits 0 declLimEff 0 0
                    match ctx.findSlot? (projTableName cv.name) with
                    | some (pSlot, .projInfo tbl) =>
                      let (ctorMatch, cSlot, etaCtorOk) := match ctx.findSlot? tbl.ctor with
                        | some (cs, .ctorInfo cvC cnP cnF _ _) =>
                          (Nat.ble cs.toNat ceilLim && cs != (0 : UInt32) &&
                           Nat.beq cvC.levelParams.length tbl.levelParams.length,
                           cs,
                           Nat.beq cnP tbl.numParams && Nat.beq cnF tbl.numFields &&
                           cfkNatListEq cvC.levelParams cv.levelParams)
                        | _ => (false, (0 : UInt32), false)
                      if !Nat.ble pSlot.toNat ceilLim || pSlot == (0 : UInt32) ||
                          !Nat.blt tbl.levelParams.length 64 || !natListNodupFO tbl.levelParams ||
                          !cfkNatListEq tbl.levelParams cv.levelParams || !ctorMatch ||
                          !Nat.blt tbl.numParams 65536 ||
                          !Nat.beq tbl.bodies.size tbl.numFields || !Nat.beq tbl.guards.length tbl.numFields ||
                          !Nat.blt (tbl.numParams + tbl.numFields) 0x100000000 then
                        (true, envInd, km2, nuc2, enm1, cid)
                      else
                        let (okC, env2, km3, nuc3, enm2, cCid) :=
                          cfkMirrorConst ctx ceilLim fuel' tbl.ctor envInd km2 nuc2 enm1
                        if !okC then (true, env2, km3, nuc3, enm2, cid)
                        else
                          let ⟨el0, ex0, cs0, rr0, pt0, tk0, ck0, fl0⟩ := env2
                          let (l1, sSortId) := cfkInternEnvLevel el0 tbl.levelParams tbl.structSort
                          let env2a : ConIxEnv := ⟨l1, ex0, cs0, rr0, pt0, tk0, ck0, fl0⟩
                          if isSentinel32 sSortId ||
                              (Ix.Kernel.Level.isEquiv tbl.structSort .zero == some true && !l1.isAlwaysZeroAt sSortId.toNat) then
                            (true, env2a, km3, nuc3, enm2, cid)
                          else
                            let (okBs, env3, km4, nuc4, enm3, bodyIds) :=
                              cfkInternProjBodies ctx ceilLim tbl.levelParams (cfkPackLpsTag tbl.levelParams) tbl.bodies
                                fuel' 0 env2a km3 nuc3 enm2 (emptyU32 tbl.bodies.size)
                            if !okBs then (true, env3, km4, nuc4, enm3, cid)
                            else
                              let ⟨el3, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩ := env3
                              let (okGs, l2, guardIds) :=
                                cfkInternEnvLevels tbl.levelParams tbl.guards el3 (emptyU32 tbl.guards.length)
                              if !okGs || !Nat.blt pt3.structCid.size 16777216 ||
                                  !Nat.blt pt3.bodies.size 0x100000000 || !Nat.blt pt3.guards.size 0x100000000 then
                                (true, ⟨l2, ex3, cs3, rr3, pt3, tk3, ck3, fl3⟩, km4, nuc4, enm3, cid)
                              else
                                let (pt', ptIdx) := pt3.pushTable cid cCid
                                  (UInt32.ofNat tbl.levelParams.length) (UInt32.ofNat tbl.numParams)
                                  sSortId bodyIds guardIds
                                let effDeclLim := u32Max (u32Max declLimEff (pSlot - (1 : UInt32))) (cSlot - (1 : UInt32))
                                let okEta := caps.eta && etaCtorOk &&
                                  optKeyEqFO caps.etaCtor (some tbl.ctor) &&
                                  Nat.beq caps.etaParams tbl.numParams &&
                                  Nat.beq caps.etaFields tbl.numFields &&
                                  !keyListContainsFO reservedBasisNames cv.name &&
                                  !keyListContainsFO reservedBasisNames tbl.ctor
                                let ⟨m0, ty, val, a0, a1, dl, nLo, nHi, md, cp⟩ := cs3
                                let a0' := if okEta then
                                  let oldA0 := a0.getD cid.toNat 0
                                  a0.setIfInBounds cid.toNat (oldA0 ||| indCapEta)
                                else a0
                                let cs' : ConstSoA :=
                                  ⟨m0, ty, val, a0', a1.setIfInBounds cid.toNat ptIdx,
                                   dl.setIfInBounds cid.toNat effDeclLim, nLo, nHi, md, cp⟩
                                (true, ⟨l2, ex3, cs', rr3, pt', tk3, ck3, fl3⟩, km4, nuc4, enm3, cid)
                    | _ => (true, envInd, km2, nuc2, enm1, cid)
                  | .recInfo _ mI rP rules _ =>
                    if !Nat.blt mI 65536 || !Nat.blt rP 65536 then
                      (false, env1, km2.insert k cfkFailedCid32, nuc2, enm1, notFound32)
                    else
                    let (okRs, env2, km3, nuc3, enm2, rBuf) :=
                      if Nat.ble rP mI && cfkRecRulesUniqueCtors rules then
                        cfkInternRecRules ctx slot.toNat lps lpsTag rP fuel' rules env1 km2 nuc2 enm1 (RecRuleSoA.empty 4)
                      else (false, env1, km2, nuc2, enm1, RecRuleSoA.empty 0)
                    let a0 := packHiLo16 (UInt32.ofNat mI) (UInt32.ofNat rP)
                    let (env3, a1, recDeclLim) :=
                      if okRs && !Nat.beq rBuf.size 0 && Nat.blt env2.recRules.size 16777216 && Nat.blt rBuf.size 256 then
                        let rStart := UInt32.ofNat env2.recRules.size
                        let rCnt := UInt32.ofNat rBuf.size
                        let ⟨elR, exR, csR, rrR, ptR, tkR, ckR, flR⟩ := env2
                        let envA : ConIxEnv := ⟨elR, exR, csR, cfkAppendRecRules rrR rBuf, ptR, tkR, ckR, flR⟩
                        (envA, packRecRulesSlice rStart rCnt,
                         cfkRecRulesMaxDeclLim envA rBuf rBuf.size 0 (cfkEffDeclLimForTy envA tyId declLim))
                      else (env2, (0 : UInt32), cfkEffDeclLimForTy env2 tyId declLim)
                    let envF := installConstWithMasks env3 cid cv.name ckindRec hintOpaque false
                      nLvls tyId nullHandle a0 a1 recDeclLim 0 0
                    (true, envF, km3, nuc3, enm2, cid)
                  | .projInfo _ => (false, env1, km2.insert k cfkFailedCid32, nuc2, enm1, notFound32) := by
  cases fuel <;> rfl

theorem cfkInternProjBodies_eqn (ctx : FinalHEnv .anon) (ceilLim : Nat) (lps : List Nat) (lpsTag : UInt64)
    (bodies : Array (HExpr .anon)) (fuel : Nat) (i : Nat)
    (env : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo) (acc : Array ExprId) :
    cfkInternProjBodies ctx ceilLim lps lpsTag bodies fuel i env km nuc enm acc =
      match fuel with
      | 0 => (Nat.ble bodies.size i, env, km, nuc, enm, acc)
      | fuel' + 1 =>
        if Nat.ble bodies.size i then (true, env, km, nuc, enm, acc)
        else
          let bH := bodies.getD i HExpr.dummy
          let (okB, env1, km1, nuc1, enm1, bid, _) :=
            cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' bH env km nuc enm cfkEnvInternBudget
          if !okB then (false, env1, km1, nuc1, enm1, acc)
          else cfkInternProjBodies ctx ceilLim lps lpsTag bodies fuel' (i + 1) env1 km1 nuc1 enm1 (acc.push bid) := by
  cases fuel <;> rfl

theorem cfkInternRecRules_eqn (ctx : FinalHEnv .anon) (ceilLim : Nat) (lps : List Nat) (lpsTag : UInt64) (rP fuel : Nat)
    (rules : List (HRecRule .anon)) (env : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo) (buf : RecRuleSoA) :
    cfkInternRecRules ctx ceilLim lps lpsTag rP fuel rules env km nuc enm buf =
      match fuel with
      | 0 => (match rules with | [] => true | _ => false, env, km, nuc, enm, buf)
      | fuel' + 1 =>
        match rules with
        | [] => (true, env, km, nuc, enm, buf)
        | rl :: rest =>
          let ctorLpsOk := match ctx.findSlot? rl.ctor with
            | some (cSlot, .ctorInfo cvC _ _ _ _) =>
              Nat.ble cSlot.toNat ceilLim && cfkRecLpsSuffixOk lps cvC.levelParams
            | _ => false
          if !Nat.blt rl.ctorParams 65536 || !Nat.blt rl.nfields 65536 ||
             !Nat.ble rl.ctorParams rP || !Nat.blt (rl.ctorParams + rl.nfields) 0x100000000 ||
             !ctorLpsOk then (false, env, km, nuc, enm, buf)
          else
          let (okC, env1, km1, nuc1, enm1, cCid) := cfkMirrorConst ctx ceilLim fuel' rl.ctor env km nuc enm
          if !okC then (false, env1, km1, nuc1, enm1, buf)
          else
            let (okR, env2, km2, nuc2, enm2, rhsId, _) :=
              cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' rl.rhs env1 km1 nuc1 enm1 cfkEnvInternBudget
            if !okR then (false, env2, km2, nuc2, enm2, buf)
            else
              let fl : UInt32 :=
                (match rl.fire with | .inert => rflagInert | .plain => rflagPlain | .nested _ _ => rflagInert) |||
                (if rl.k then rflagIsK else 0) |||
                (if rl.eta then rflagIsEta else 0) |||
                (if rl.paramsBlind then rflagParamsBlind else 0)
              let (buf', _) := buf.pushRule cCid (UInt32.ofNat rl.ctorParams)
                (UInt32.ofNat rl.nfields) rhsId fl
              cfkInternRecRules ctx ceilLim lps lpsTag rP fuel' rest env2 km2 nuc2 enm2 buf' := by
  cases fuel <;> rfl

theorem cfkInternEnvExpr_eqn (ctx : FinalHEnv .anon) (ceilLim : Nat) (lps : List Nat) (lpsTag : UInt64) (fuel : Nat)
    (e : HExpr .anon) (env : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo) (budget : Nat) :
    cfkInternEnvExpr ctx ceilLim lps lpsTag fuel e env km nuc enm budget =
      match fuel with
      | 0 => (false, env, km, nuc, enm, nullHandle, 0)
      | fuel' + 1 =>
        let canMemo := lpsTag != (0xFFFFFFFFFFFFFFFF : UInt64)
        let hit := if canMemo then enm.getRaw e lpsTag (1 : UInt32) false else notFound32
        if hit != notFound32 then (true, env, km, nuc, enm, hit, budget)
        else if Nat.beq budget 0 || !u32Lt env.exprs.totalSize (393216 : UInt32) then
          (false, env, km, nuc, enm, nullHandle, 0)
        else
          let b0 := budget - 1
          match e with
          | .bvar _ _ i =>
            if !Nat.blt i 0x100000000 then (false, env, km, nuc, enm, nullHandle, b0)
            else
            let (e1, id) := env.mkBVar (UInt32.ofNat i)
            if isSentinel32 id then (false, e1, km, nuc, enm, nullHandle, b0)
            else (true, e1, km, nuc, if canMemo then enm.insert e lpsTag id (1 : UInt32) false else enm, id, b0)
          | .fvar _ _ _ _ => (false, env, km, nuc, enm, nullHandle, b0)
          | .sort _ _ u =>
            let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env
            let (l1, uid) := cfkInternEnvLevel levels lps u
            let env1 : ConIxEnv := ⟨l1, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩
            if isSentinel32 uid then (false, env1, km, nuc, enm, nullHandle, b0)
            else
              let (e1, id) := env1.mkSort uid
              if isSentinel32 id then (false, e1, km, nuc, enm, nullHandle, b0)
              else (true, e1, km, nuc, if canMemo then enm.insert e lpsTag id (1 : UInt32) false else enm, id, b0)
          | .const _ _ k us =>
            let (okC, env1, km1, nuc1, enm1, cid) := cfkMirrorConst ctx ceilLim fuel' k env km nuc enm
            if !okC then (false, env1, km1, nuc1, enm1, nullHandle, b0)
            else
              let ⟨levels, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩ := env1
              let (okU, l1, uIds) := cfkInternEnvLevels lps us levels (emptyU32 us.length)
              let env2 : ConIxEnv := ⟨l1, exprs, consts, recRules, projTbls, tasks, constKeys, failed⟩
              if !okU then (false, env2, km1, nuc1, enm1, nullHandle, b0)
              else
                let (e1, id) := env2.mkConst cid uIds
                if isSentinel32 id then (false, e1, km1, nuc1, enm1, nullHandle, b0)
                else (true, e1, km1, nuc1, if canMemo then enm1.insert e lpsTag id (1 : UInt32) false else enm1, id, b0)
          | .app _ _ f a =>
            let (ok1, e1, km1, nuc1, enm1, fid, b1) := cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' f env km nuc enm b0
            if !ok1 then (false, e1, km1, nuc1, enm1, nullHandle, b1)
            else
              let (ok2, e2, km2, nuc2, enm2, aid, b2) := cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' a e1 km1 nuc1 enm1 b1
              if !ok2 then (false, e2, km2, nuc2, enm2, nullHandle, b2)
              else
                let (e3, id) := e2.mkApp fid aid
                if isSentinel32 id then (false, e3, km2, nuc2, enm2, nullHandle, b2)
                else (true, e3, km2, nuc2, if canMemo then enm2.insert e lpsTag id (1 : UInt32) false else enm2, id, b2)
          | .lam _ _ ty bd bm =>
            let pw := cfkEncodePwCode lps bm.pw
            if !pwCodeValid pw then (false, env, km, nuc, enm, nullHandle, b0)
            else
            let (ok1, e1, km1, nuc1, enm1, tid, b1) := cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' ty env km nuc enm b0
            if !ok1 then (false, e1, km1, nuc1, enm1, nullHandle, b1)
            else
              let (ok2, e2, km2, nuc2, enm2, bid, b2) := cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' bd e1 km1 nuc1 enm1 b1
              if !ok2 then (false, e2, km2, nuc2, enm2, nullHandle, b2)
              else
                let (e3, id) := e2.mkLam tid bid pw
                if isSentinel32 id then (false, e3, km2, nuc2, enm2, nullHandle, b2)
                else (true, e3, km2, nuc2, if canMemo then enm2.insert e lpsTag id (1 : UInt32) false else enm2, id, b2)
          | .forallE _ _ ty bd bm =>
            let pw := cfkEncodePwCode lps bm.pw
            if !pwCodeValid pw then (false, env, km, nuc, enm, nullHandle, b0)
            else
            let (ok1, e1, km1, nuc1, enm1, tid, b1) := cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' ty env km nuc enm b0
            if !ok1 then (false, e1, km1, nuc1, enm1, nullHandle, b1)
            else
              let (ok2, e2, km2, nuc2, enm2, bid, b2) := cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' bd e1 km1 nuc1 enm1 b1
              if !ok2 then (false, e2, km2, nuc2, enm2, nullHandle, b2)
              else
                let (e3, id) := e2.mkForallE tid bid pw
                if isSentinel32 id then (false, e3, km2, nuc2, enm2, nullHandle, b2)
                else (true, e3, km2, nuc2, if canMemo then enm2.insert e lpsTag id (1 : UInt32) false else enm2, id, b2)
          | .letE _ _ _ _ _ _ =>
            (false, env, km, nuc, enm, nullHandle, b0)
          | .lit _ _ (.natVal n) =>
            let (e1, id) := env.mkNatLit n
            if isSentinel32 id then (false, e1, km, nuc, enm, nullHandle, b0)
            else (true, e1, km, nuc, if canMemo then enm.insert e lpsTag id (1 : UInt32) false else enm, id, b0)
          | .lit _ _ (.strVal s) =>
            let bs := s.toUTF8.data
            if !Nat.blt bs.size 0x100000000 then (false, env, km, nuc, enm, nullHandle, b0)
            else
            let (e1, id) := env.mkStrLit bs
            if isSentinel32 id then (false, e1, km, nuc, enm, nullHandle, b0)
            else (true, e1, km, nuc, if canMemo then enm.insert e lpsTag id (1 : UInt32) false else enm, id, b0)
          | .proj _ _ sn i sub =>
            if !Nat.blt i 0x100000000 then (false, env, km, nuc, enm, nullHandle, b0)
            else
            let (okC, e1, km1, nuc1, enm1, scid) := cfkMirrorConst ctx ceilLim fuel' sn env km nuc enm
            if !okC then (false, e1, km1, nuc1, enm1, nullHandle, b0)
            else
              let (ok1, e2, km2, nuc2, enm2, sid, b1) := cfkInternEnvExpr ctx ceilLim lps lpsTag fuel' sub e1 km1 nuc1 enm1 b0
              if !ok1 then (false, e2, km2, nuc2, enm2, nullHandle, b1)
              else
                let (e3, id) := e2.mkProj scid (UInt32.ofNat i) sid
                if isSentinel32 id then (false, e3, km2, nuc2, enm2, nullHandle, b1)
                else (true, e3, km2, nuc2, if canMemo then enm2.insert e lpsTag id (1 : UInt32) false else enm2, id, b1) := by
  cases fuel <;> rfl

end CfkEqns

end Ix.ConIx

/-- Generic O(1) `Nat.brecOn` successor unfolding lemma used by `RegisterHandWrittenEqDefs`
so Lean's kernel checks mutual `Nat.brecOn` `.eq_def`s without reducing `Nat.brecOn (n + 1)`. -/
theorem Ix.ConIx.brec_succ_gen_any {motive : Nat → Type}
    (F : (n : Nat) → Nat.below (motive := motive) n → motive n) (n : Nat) :
    ∃ rest : Nat.below (motive := motive) n,
      @Nat.brecOn motive (Nat.succ n) F =
        F (Nat.succ n) ⟨@Nat.brecOn motive n F, rest⟩ :=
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
private def isNatCtorDiscr (e : Expr) : MetaM Bool := do
  let head := e.getAppFn
  let .const mName _ := head | return false
  let some info ← getMatcherInfo? mName | return false
  let args := e.getAppArgs
  if args.size < info.arity then return false
  let first := info.getFirstDiscrPos
  for i in [0:info.numDiscrs] do
    let d := args[first + i]!
    if d == mkNatLit 0 || d.isConstOf ``Nat.zero || d.isAppOfArity ``Nat.succ 1 then
      return true
  return false

open Lean Elab Command Meta in
private def stepOneHead (fnFName : Name) (e : Expr) : MetaM (Expr × Bool) := do
  let mut cur := e.headBeta
  let mut matched := false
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
    if matched then break
    if head.isConstOf ``Nat.casesOn && cur.getAppArgs.size >= 4 then
      let a := cur.getAppArgs
      let maj := a[1]!
      let rest := a.extract 4 a.size
      if maj == mkNatLit 0 || maj.isConstOf ``Nat.zero then
        cur := (mkAppN a[2]! rest).headBeta
        matched := true
        break
      else if maj.isAppOfArity ``Nat.succ 1 then
        cur := (mkAppN (a[3]!.beta #[maj.appArg!]) rest).headBeta
        matched := true
        break
    -- Reduce ONLY the outer `Nat` match whose single discriminant is syntactically
    -- `0`, `Nat.zero`, or `Nat.succ _` — never inner `match`es like `let ⟨w1, stepRes⟩ := w.runWmRunLoop ...`!
    if ← isNatCtorDiscr cur then
      match ← Meta.reduceMatcher? cur with
      | .reduced e' =>
        cur := e'.headBeta
        matched := true
        break
      | _ => break
    else
      if let .const mName _ := head then
        if let some info ← getMatcherInfo? mName then
          let ar := info.arity
          let args := cur.getAppArgs
          if args.size > ar then
            let inner := mkAppN head (args.extract 0 ar)
            if ← isNatCtorDiscr inner then
              match ← Meta.reduceMatcher? inner with
              | .reduced e' =>
                cur := (mkAppN e' (args.extract ar args.size)).headBeta
                matched := true
                break
              | _ => break
      break
  return (cur, matched)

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
      let (proj', matched) ← stepOneHead fnFName proj
      if matched then
        return (mkAppN proj' extraArgs).headBeta
      else
        let (res, _) ← stepOneHead fnFName (mkAppN proj' extraArgs)
        return res
    let zBranch ← evalF (mkNatLit 0) (mkConst ``PUnit.unit [1])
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
        let exPf := mkAppN (mkConst ``Ix.ConIx.brec_succ_gen_any) #[motive, F, fuel']
        let restTy := mkApp2 (mkConst ``Nat.below [1]) motive fuel'
        let brecPrev := mkApp3 (mkConst ``Nat.brecOn [1]) motive fuel' F
        let brecSucc := mkApp3 (mkConst ``Nat.brecOn [1]) motive fSucc F
        let targetProp ← mkEq lhsFull bClean
        let pred ← withLocalDeclD `rest restTy fun rest => do
          let belowVal := mkAppN (mkConst ``PProd.mk [1, 1]) #[motive.beta #[fuel'], restTy, brecPrev, rest]
          let fApp := mkApp2 F fSucc belowVal
          mkLambdaFVars #[rest] (← mkEq brecSucc fApp)
        let inner ← withLocalDeclD `rest restTy fun rest => do
          let belowVal := mkAppN (mkConst ``PProd.mk [1, 1]) #[motive.beta #[fuel'], restTy, brecPrev, rest]
          let fApp := mkApp2 F fSucc belowVal
          let hTy ← mkEq brecSucc fApp
          withLocalDeclD `h hTy fun h => do
            let tupTy := motive.beta #[fSucc]
            let tupLvl ← getLevel tupTy
            let projFn ← withLocalDeclD `tup tupTy fun tup => do
              let p := if N == 1 then tup else mkPProdProj N tup targetIdx
              mkLambdaFVars #[tup] (mkAppN p extraArgs)
            let curH := mkAppN (mkConst ``congrArg [tupLvl, resLvl]) #[tupTy, resTy, brecSucc, fApp, projFn, h]
            let midLhs := mkApp projFn fApp
            let pArgs := used.map (mkPProdProj N brecPrev ·)
            let cArgs := used.map (fun idx => prev[idx]!)
            let (hCongr, lhsCur, rhsCur) ← buildCongr pArgs cArgs
            let h1 := mkAppN (mkConst ``Eq.trans [resLvl]) #[resTy, lhsFull, midLhs, lhsCur, curH,
              mkApp2 (mkConst ``Eq.refl [resLvl]) resTy lhsCur]
            let h2 := mkAppN (mkConst ``Eq.trans [resLvl]) #[resTy, lhsFull, lhsCur, rhsCur, h1, hCongr]
            let h3 := mkAppN (mkConst ``Eq.trans [resLvl]) #[resTy, lhsFull, rhsCur, bClean, h2,
              mkApp2 (mkConst ``Eq.refl [resLvl]) resTy bClean]
            mkLambdaFVars #[rest, h] h3
        let elim := mkAppN (mkConst ``Exists.elim [1]) #[restTy, pred, targetProp, exPf, inner]
        mkLambdaFVars #[fuel'] elim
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
run_cmd do
  -- 1. Register direct hand-written `.eq_def` theorems (proved by `cases ... <;> rfl`).
  let pairs : List (Name × Name) := [
    (`Ix.Kernel.majorToCtorCached_eqn, `Ix.Kernel.majorToCtorCached.eq_def),
    (`Ix.Kernel.defeqCoreCached_eqn, `Ix.Kernel.defeqCoreCached.eq_def),
    (`Ix.ConIx.lvlLeqCore_eqn, `Ix.ConIx.lvlLeqCore.eq_def),
    (`Ix.ConIx.inferSpineWalkKhm_eqn, `Ix.ConIx.inferSpineWalkKhm.eq_def),
    (`Ix.ConIx.materializeDagToEnvLoop_eqn, `Ix.ConIx.materializeDagToEnvLoop.eq_def),
    (`Ix.ConIx.materializeDagToScratchLoop_eqn, `Ix.ConIx.materializeDagToScratchLoop.eq_def),
    (`Ix.ConIx.oleanDecodeExprToScratch_eqn, `Ix.ConIx.oleanDecodeExprToScratch.eq_def),
    (`Ix.ConIx.oleanDecodeExprToEHGo_eqn, `Ix.ConIx.oleanDecodeExprToEHGo.eq_def),
    (`Ix.ConIx.cfkMirrorConst_eqn, `Ix.ConIx.cfkMirrorConst.eq_def),
    (`Ix.ConIx.cfkInternProjBodies_eqn, `Ix.ConIx.cfkInternProjBodies.eq_def),
    (`Ix.ConIx.cfkInternRecRules_eqn, `Ix.ConIx.cfkInternRecRules.eq_def),
    (`Ix.ConIx.cfkInternEnvExpr_eqn, `Ix.ConIx.cfkInternEnvExpr.eq_def)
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
      `Ix.ConIx.ExportNameTable.classifyScanSliceLoop,
      `Ix.ConIx.ExportNameTable.bindNumGo,
      `Ix.ConIx.ExportNameTable.bindStrGo,
      `Ix.ConIx.ExportNameTable.bindStrSliceGo,
      `Ix.ConIx.parseIndTypesLoop, `Ix.ConIx.parseIndCtorsLoop, `Ix.ConIx.parseIndRecsLoop,
      `Ix.ConIx.convertNdIndTypesLoop, `Ix.ConIx.convertNdIndCtorsLoop,
      `Ix.ConIx.convertNdIndRecsLoop, `Ix.ConIx.convertNdIndRecRulesLoop,
      `Ix.ConIx.processExportLineBaGo, `Ix.ConIx.applyNdDeclGo,
      `Ix.ConIx.tryFastNdExportLineGo, `Ix.ConIx.tryFastNdIeAfterIdGo,
      `Ix.ConIx.loadExportBytesGo, `Ix.ConIx.loadExportLinesBaLoop,
      `Ix.ConIx.matExportExprToEHGo, `Ix.ConIx.matExportExprToScratchMemo,
      `Ix.ConIx.oleanDecodeLevelToScratch, `Ix.ConIx.oleanDecodeLevelToKernel,
      `Ix.ConIx.oleanDecodeRecRulesLoop, `Ix.ConIx.oleanExprRefsReadyGo,
      `Ix.ConIx.oleanParseIndTysLoop, `Ix.ConIx.oleanParseIndCtorsLoop,
      `Ix.ConIx.oleanParseIndRecsLoop,
      `Ix.ConIx.cfkTranslateToScratchGo, `Ix.ConIx.cfkAnnotateScratchGoParam,
      `Ix.ConIx.cfkEnvExprMaxDeclLim, `Ix.ConIx.cfkRecRulesMaxDeclLim,
      `Ix.ConIx.checkNbECfkBatchLoop, `Ix.ConIx.checkNbECfkOneTaskGo,
      `Ix.ConIx.hDomUsesOnlyNonProofGo, `Ix.ConIx.hComputeConstMaskLoop,
      `Ix.ConIx.hRefineCallSiteMaskLoop,
      `Ix.ConIx.hHasBVarAtGo, `Ix.ConIx.nbeExpandLetsDeep,
      `Ix.ConIx.nbeLamPwFuel, `Ix.ConIx.nbeIsEquivLvlList,
      `Ix.ConIx.nbeCheckPreAnnAppSpine
    ]
    for n in singles do
      -- Only register if the compiled definition actually uses `Nat.brecOn` (simple recursions use `Nat.rec`).
      let env ← getEnv
      if let some (.defnInfo di) := env.find? n then
        let hasBrec := Option.isSome <| di.value.find? (·.isConstOf ``Nat.brecOn)
        if hasBrec then
          registerNatBrecEqDef #[n] 0
    -- Direct zero-translation NbE + Proof-Blanking mutual blocks (in exact Lean SCC `PProd` order):
    let mutNbERed : Array Name := #[
      `Ix.ConIx.nbeReduceNat, `Ix.ConIx.nbeWhnf, `Ix.ConIx.nbeWhnfCore,
      `Ix.ConIx.nbeWhnfCoreStep, `Ix.ConIx.nbeIotaCertsSpine, `Ix.ConIx.nbeDefEq,
      `Ix.ConIx.nbeDefEqCore, `Ix.ConIx.nbeDefEqStuck, `Ix.ConIx.nbeEtaCert,
      `Ix.ConIx.nbeInferIO, `Ix.ConIx.nbeInferIOStep, `Ix.ConIx.nbeInferIOAppSpine,
      `Ix.ConIx.nbeInferIOLamTele, `Ix.ConIx.nbeInferIOForallTele, `Ix.ConIx.nbeDefEqList,
      `Ix.ConIx.nbeDefEqConstSpineMasked, `Ix.ConIx.nbeDefEqMaskedProofs,
      `Ix.ConIx.nbeProofIrrel, `Ix.ConIx.nbeDefEqMaskedNonProof, `Ix.ConIx.nbeDefEqTele,
      `Ix.ConIx.nbeStuckIrrel, `Ix.ConIx.nbeStructUnitCert, `Ix.ConIx.nbeStructEtaCertWith,
      `Ix.ConIx.nbeStructEtaProjCerts, `Ix.ConIx.nbePropIrrel, `Ix.ConIx.nbeIotaRec,
      `Ix.ConIx.nbeMajorToCtor, `Ix.ConIx.nbeWhnfBetaSpine, `Ix.ConIx.nbeWhnfLoop
    ]
    for idx in [0:mutNbERed.size] do
      registerNatBrecEqDef mutNbERed idx
    let mutNbEPreAnnCheck : Array Name := #[
      `Ix.ConIx.nbeCheckPreAnn, `Ix.ConIx.nbeCheckPreAnnLamTele
    ]
    for idx in [0:mutNbEPreAnnCheck.size] do
      registerNatBrecEqDef mutNbEPreAnnCheck idx
    let mutNbEPreAnnInfer : Array Name := #[
      `Ix.ConIx.nbeInferPreAnn, `Ix.ConIx.nbeInferPreAnnStep,
      `Ix.ConIx.nbeInferPreAnnAppSpine, `Ix.ConIx.nbeInferPreAnnLamTele,
      `Ix.ConIx.nbeInferPreAnnForallTele
    ]
    for idx in [0:mutNbEPreAnnInfer.size] do
      registerNatBrecEqDef mutNbEPreAnnInfer idx
    let mutNbEUnann : Array Name := #[
      `Ix.ConIx.nbeCheckUnann, `Ix.ConIx.nbeCheckUnannAppSpine,
      `Ix.ConIx.nbeAnnotInferUnann, `Ix.ConIx.nbeAnnotInferUnannStep,
      `Ix.ConIx.nbeAnnotInferAppSpine, `Ix.ConIx.nbeInferUnann,
      `Ix.ConIx.nbeInferUnannStep, `Ix.ConIx.nbeInferUnannLamTele,
      `Ix.ConIx.nbeInferUnannForallTele, `Ix.ConIx.nbeInferUnannAppSpine,
      `Ix.ConIx.nbeCheckUnannLamTele
    ]
    for idx in [0:mutNbEUnann.size] do
      registerNatBrecEqDef mutNbEUnann idx
    registerNatBrecEqDef #[`Ix.ConIx.lvlLeqSplitParam, `Ix.ConIx.lvlLeqCore] 0
      (some `Ix.ConIx.lvlLeqSplitParam_succ_exp)
    registerNatBrecEqDef #[`Ix.ConIx.wmNatLit, `Ix.ConIx.wmRunLoop, `Ix.ConIx.wmFinishStuck, `Ix.ConIx.wmIota] 0
      (some `Ix.ConIx.wmNatLit_succ_exp)
    registerNatBrecEqDef #[`Ix.ConIx.wmNatLit, `Ix.ConIx.wmRunLoop, `Ix.ConIx.wmFinishStuck, `Ix.ConIx.wmIota] 1
      (some `Ix.ConIx.wmRunLoop_succ_exp)
    registerNatBrecEqDef #[`Ix.ConIx.wmNatLit, `Ix.ConIx.wmRunLoop, `Ix.ConIx.wmFinishStuck, `Ix.ConIx.wmIota] 2
      (some `Ix.ConIx.wmFinishStuck_succ_exp)
    registerNatBrecEqDef #[`Ix.ConIx.wmNatLit, `Ix.ConIx.wmRunLoop, `Ix.ConIx.wmFinishStuck, `Ix.ConIx.wmIota] 3
      (some `Ix.ConIx.wmIota_succ_exp)
    let mut17 : Array Name := #[
      `Ix.ConIx.whnfKhm, `Ix.ConIx.whnfResumeLoop, `Ix.ConIx.checkArgSlicesDefEq,
      `Ix.ConIx.defEqKhm, `Ix.ConIx.defEqCoreKhm, `Ix.ConIx.defEqStuckKhm,
      `Ix.ConIx.tryFunEtaKhm, `Ix.ConIx.inferKhm, `Ix.ConIx.inferCoreKhm,
      `Ix.ConIx.inferSpineWalkKhm, `Ix.ConIx.ensureSortKhm, `Ix.ConIx.tryProofIrrelOrUnitKhm,
      `Ix.ConIx.checkTelescopeCertsKhm, `Ix.ConIx.isProofSlowKhm, `Ix.ConIx.trySameConstSpineKhm,
      `Ix.ConIx.defEqConstSpineMaskedLoop, `Ix.ConIx.defEqLazyDeltaKhm
    ]
    let mut17Succs : List (Nat × Name) := [
      (0, `Ix.ConIx.whnfKhm_succ_exp),
      (1, `Ix.ConIx.whnfResumeLoop_succ_exp),
      (3, `Ix.ConIx.defEqKhm_succ_exp),
      (4, `Ix.ConIx.defEqCoreKhm_succ_exp),
      (5, `Ix.ConIx.defEqStuckKhm_succ_exp),
      (6, `Ix.ConIx.tryFunEtaKhm_succ_exp),
      (7, `Ix.ConIx.inferKhm_succ_exp),
      (8, `Ix.ConIx.inferCoreKhm_succ_exp),
      (11, `Ix.ConIx.tryProofIrrelOrUnitKhm_succ_exp),
      (12, `Ix.ConIx.checkTelescopeCertsKhm_succ_exp),
      (14, `Ix.ConIx.trySameConstSpineKhm_succ_exp),
      (16, `Ix.ConIx.defEqLazyDeltaKhm_succ_exp)
    ]
    for (idx, thmNm) in mut17Succs do
      registerNatBrecEqDef mut17 idx (some thmNm)

end RegisterHandWrittenEqDefs
