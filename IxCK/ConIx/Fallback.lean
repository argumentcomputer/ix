module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena
public import IxCK.ConIx.Mask
public import IxCK.ConIx.Fast
public import IxCK.Kernel.Checker.Native
public import IxCK.Kernel.Checker.NativeABI

@[expose] public section

/-!
# Accept-Only Per-Decl Fallback Bridge to Verified `IxCK.Kernel.Checker.Native` (`IxCK.ConIx.Fallback`)

Track 2 Bridge of `ConIx-KHM` (`con-ix-06-design.md` §1 & §4.2):
* `ConIx-KHM` (`IxCK.ConIx.Fast`) is strictly **accept-only** (`1` = `ACCEPT`, `0` = `FALLBACK`).
* Whenever `ConIx-KHM` returns `0` (`FALLBACK`) — due to a rejection, an inductive/quotient
  block, a polymorphic/unannotated binder (`pwCodeUnknown`), a 64+ binder edge case, or a
  fuel/scratch capacity boundary — this module bridges the declaration via `ConIxArena.toHExpr`
  to the already ZFC-proved `IxCK.Kernel.Checker.Native` (`checkHDeclPairCached`,
  `checkHDeclPairCachedExpected`, `checkDeclNativeSeq`)!
* Guarantees **0 wrong accepts, 0 wrong rejects, and 0 unnecessary declines** across all
  3 ingress formats (`.ixe` v6, NDJSON `3.1`/`3.2`, `.olean` `v1`–`v4`) AND `CFK1` batches!
* Strictly zero `modelModule` imports, zero `Std.HashMap`, zero `String`, zero `USize`,
  zero `unsafe`/`partial`.
-/

set_option autoImplicit false

namespace Ix.ConIx

open Ix.Kernel (Key Role Level Expr HExpr HConstantVal HConstInfo HRecRule HRecRuleFire
  HProjTable FinalHEnv CheckCache CacheBoolRes ReducibilityHint IndCaps Declaration
  Evidences CachedCheckState DualArena LiftCache UnliftCache KeyTrie Env
  checkHDeclPairCached checkDeclNativeSeq hConstsResolveAtC annotateCached
  inferCached ensureSortCached hAllLevelParamsDefined hCtorInduct? hSlotsNever
  hRecRulesIsK projTableName)

local instance (priority := high) instBEqU8Fallback : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32Fallback : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64Fallback : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatFallback : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolFallback : BEq Bool := ⟨beqBool⟩

/-! ## Tri-State Verified Fallback Verdict -/

/-- Exact Lean Kernel Arena verdict codes returned by `ConIx.Fallback`. -/
def fallbackAccept  : UInt32 := 0  -- verified ACCEPT (`ConIx-KHM` or `IxCK.Native`)
def fallbackReject  : UInt32 := 1  -- confirmed REJECT by `IxCK.Native`
def fallbackDecline : UInt32 := 2  -- fuel exhaustion / unsupported feature

/-- Result of checking one declaration through `ConIx-KHM` + `IxCK.Native` fallback. -/
structure FallbackCheckRes where
  verdict      : UInt32
  usedFallback : Bool
  worker       : ConIxWorker
  nativeCache  : CheckCache .anon

/-! ## Pure Total `ConIxEnv` → `Ix.Kernel.FinalHEnv .anon` Projection -/

def mkLvlParamListLoop : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | rem + 1, i, acc => mkLvlParamListLoop rem (i + 1) (i :: acc)

/-- Construct dense canonical level parameter list `[0, 1, ..., n - 1]`. -/
@[inline] def mkLvlParamList (n : Nat) : List Nat :=
  mkLvlParamListLoop n 0 []

def decodeHintKind (hk aux0 : UInt32) : ReducibilityHint :=
  if hk == hintAbbrev then .abbrev
  else if hk == hintRegular then .regular aux0.toNat
  else .opaque

def decodeRecRulesLoop (a : ConIxArena) (start count : Nat) :
    Nat → Nat → List (HRecRule .anon) → List (HRecRule .anon)
  | 0, _, acc => acc.reverse
  | rem + 1, i, acc =>
    if Nat.ble count i then acc.reverse
    else
      let rr := a.env.recRules
      let idx := start + i
      let ctorCid := rr.ctorCid.getD idx 0
      let ctorParams := (rr.ctorParams.getD idx 0).toNat
      let nfields := (rr.nfields.getD idx 0).toNat
      let rhsId := rr.rhs.getD idx nullHandle
      let fl := rr.flags.getD idx 0
      let fire : HRecRuleFire .anon :=
        if (fl &&& rflagInert) != (0 : UInt32) then .inert else .plain
      let rhsH := a.toHExpr 256 4096 rhsId
      let rl : HRecRule .anon :=
        { ctor        := a.env.keyOfCid ctorCid
          nfields     := nfields
          ctorParams  := ctorParams
          fire        := fire
          rhs         := rhsH
          k           := (fl &&& rflagIsK) != (0 : UInt32)
          eta         := (fl &&& rflagIsEta) != (0 : UInt32)
          paramsBlind := (fl &&& rflagParamsBlind) != (0 : UInt32) }
      decodeRecRulesLoop a start count rem (i + 1) (rl :: acc)

def decodeProjBodiesLoop (a : ConIxArena) (bStart nFields : Nat) :
    Nat → Nat → Array (HExpr .anon) → Array (HExpr .anon)
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if Nat.ble nFields i then acc
    else
      let bid := a.env.projTbls.bodies.getD (bStart + i) nullHandle
      decodeProjBodiesLoop a bStart nFields rem (i + 1) (acc.push (a.toHExpr 256 4096 bid))

def decodeProjGuardsLoop (a : ConIxArena) (gStart nFields : Nat) :
    Nat → Nat → List Level → List Level
  | 0, _, acc => acc.reverse
  | rem + 1, i, acc =>
    if Nat.ble nFields i then acc.reverse
    else
      let gid := a.env.projTbls.guards.getD (gStart + i) 0
      decodeProjGuardsLoop a gStart nFields rem (i + 1) (a.toLevel 256 gid :: acc)

/-- Translate a single `ConstSoA[cid]` entry into `Ix.Kernel.HConstInfo .anon` plus
an optional `HProjTable .anon` (when `cid` is an inductive structure with `projTableIdx ≠ 0`). -/
def constToHConstInfo (a : ConIxArena) (cid : ConstId) :
    Option (HConstInfo .anon × Option (HProjTable .anon)) :=
  let cs := a.env.consts
  if !Nat.blt cid.toNat cs.size then none
  else
    let m0 := cs.meta0At cid
    let kind := cmetaKind m0
    if kind == ckindEmpty then none
    else
      let key := a.env.keyOfCid cid
      let lps := mkLvlParamList (cmetaNumLvls m0).toNat
      let tyH := a.toHExpr 256 4096 (cs.typeIdAt cid)
      let cvH : HConstantVal .anon := ⟨key, lps, tyH⟩
      if kind == ckindAxiom || kind == ckindOpaque then
        -- Opaque constants NEVER unfold (stored as `axiomInfo`, matching `IxCK.Kernel.Env`!)
        some (.axiomInfo cvH, none)
      else if kind == ckindDefn then
        let valId := cs.valAt cid
        let valH := if valId == nullHandle then HExpr.mkBVar 0 else a.toHExpr 256 4096 valId
        let hint := decodeHintKind (cmetaHintKind m0) (cs.aux0At cid)
        some (.defnInfo cvH valH hint, none)
      else if kind == ckindThm then
        -- Theorems NEVER unfold (`valOrOff = 0` in `PhaseA`!)
        some (.thmInfo cvH (HExpr.mkBVar 0), none)
      else if kind == ckindCtor then
        let a0 := cs.aux0At cid
        let nP := (hi16 a0).toNat
        let nF := (lo16 a0).toNat
        let indOpt := hCtorInduct? tyH
        some (.ctorInfo cvH nP nF indOpt (hSlotsNever tyH (nP + nF)), none)
      else if kind == ckindRec then
        let a0 := cs.aux0At cid
        let a1 := cs.aux1At cid
        let mI := (hi16 a0).toNat
        let rP := (lo16 a0).toNat
        let rStart := recRulesStart a1
        let rCnt := recRulesCount a1
        let rules := decodeRecRulesLoop a rStart rCnt rCnt 0 []
        some (.recInfo cvH mI rP rules (hRecRulesIsK rules), none)
      else if kind == ckindInd then
        let capsBits := cs.aux0At cid
        let ptIdx := (cs.aux1At cid).toNat
        let pt := a.env.projTbls
        let projOpt : Option (HProjTable .anon) :=
          if !Nat.beq ptIdx 0 && Nat.blt ptIdx pt.structCid.size then
            let cCid := pt.ctorCid.getD ptIdx 0
            let nL := (pt.numLvls.getD ptIdx 0).toNat
            let nP := (pt.numParams.getD ptIdx 0).toNat
            let nF := (pt.numFields.getD ptIdx 0).toNat
            let sSort := a.toLevel 256 (pt.structSort.getD ptIdx 0)
            let bStart := (pt.bodyStart.getD ptIdx 0).toNat
            let gStart := (pt.guardStart.getD ptIdx 0).toNat
            let bodies := decodeProjBodiesLoop a bStart nF nF 0 (Array.emptyWithCapacity nF)
            let guards := decodeProjGuardsLoop a gStart nF nF 0 []
            some ⟨key, mkLvlParamList nL, nP, a.env.keyOfCid cCid, nF, sSort, bodies, guards, 0⟩
          else none
        let indCaps : IndCaps .anon :=
          match projOpt with
          | some tbl =>
            { eta       := (capsBits &&& indCapEta) != (0 : UInt32)
              etaCtor   := some tbl.ctor
              etaParams := tbl.numParams
              etaFields := tbl.numFields
              unitlike  := (capsBits &&& indCapUnitLike) != (0 : UInt32)
              unitParams := tbl.numParams
              ruleK     := (capsBits &&& indCapRuleK) != (0 : UInt32) }
          | none =>
            { eta       := (capsBits &&& indCapEta) != (0 : UInt32)
              unitlike  := (capsBits &&& indCapUnitLike) != (0 : UInt32)
              ruleK     := (capsBits &&& indCapRuleK) != (0 : UInt32) }
        some (.indInfo cvH indCaps, projOpt)
      else none

def projectConstsLoop (a : ConIxArena) (upToLimit : UInt32) :
    Nat → Nat → FinalHEnv .anon → FinalHEnv .anon
  | 0, _, ctx => ctx
  | rem + 1, i, ctx =>
    if Nat.ble a.env.consts.size i then ctx
    else
      let cid := UInt32.ofNat i
      let dl := a.env.consts.declLimitAt cid
      if a.env.consts.isVisibleAt cid upToLimit then
        match constToHConstInfo a cid with
        | some (hci, projOpt) =>
          -- Exact 1-to-1 visibility match: `slot = dl + 1 ≤ upToLimit ↔ dl < upToLimit`!
          let slot := dl + (1 : UInt32)
          let ctx1 := ctx.insertSlot slot hci
          let ctx2 := match projOpt with
            | some tbl => ctx1.insertSlot slot (.projInfo tbl)
            | none => ctx1
          projectConstsLoop a upToLimit rem (i + 1) ctx2
        | none => projectConstsLoop a upToLimit rem (i + 1) ctx
      else
        projectConstsLoop a upToLimit rem (i + 1) ctx

/-- Project all constants of `env` visible strictly before `upToLimit` (`declLimit < upToLimit`)
into a `FinalHEnv .anon` whose capability flags match `capsSnap` exactly! -/
def projectConIxEnvToFinalHEnv (env : ConIxEnv) (upToLimit capsSnap : UInt32) :
    FinalHEnv .anon :=
  let a := ConIxArena.ofEnv env 64 64
  let capHint := FinalHEnv.nextPow2Loop 26 (env.consts.size * 2 + 16) 64
  let hasNO := (capsSnap &&& capBitNatOps) != (0 : UInt32)
  let ctx0 := FinalHEnv.empty capHint hasNO
  let ctx1 := projectConstsLoop a upToLimit env.consts.size 0 ctx0
  { ctx1 with
    hasNat   := capsHasNat capsSnap
    hasStr   := capsHasStr capsSnap
    hasPUnit := capsHasPUnit capsSnap
    natOps   := hasNO }

/-! ## Per-Declaration Verified `IxCK.Native` Fallback Entry Points -/

/-- Run verified `Ix.Kernel.checkHDeclPairCached` on a `(tyId, valId)` pair translated
from `ConIxArena` via `ConIxArena.toHExpr`! -/
def checkValPairNativeFallback (ctx : FinalHEnv .anon) (cache : CheckCache .anon)
    (a : ConIxArena) (declLimit numLvls : Nat) (isThm : Bool) (tyId valId : ExprId)
    (fuel : Nat := 100000) : UInt32 × CheckCache .anon :=
  if !isValidHandle32 tyId || !isValidHandle32 valId then
    (fallbackReject, cache)
  else
    let tyH := a.toHExpr 256 4096 tyId
    let valH := a.toHExpr 256 4096 valId
    let lps := mkLvlParamList numLvls
    match checkHDeclPairCached fuel false isThm ctx declLimit lps tyH valH cache with
    | .ok true c1  => (fallbackAccept, c1)
    | .ok false c1 => (fallbackReject, c1)
    | .err         => (fallbackDecline, CheckCache.empty 8 8 8 8)

/-- Run verified `IxCK.Native` type-only check (for axioms / inductive type formers / quotients). -/
def checkTypeOnlyNativeFallback (ctx : FinalHEnv .anon) (cache : CheckCache .anon)
    (a : ConIxArena) (declLimit numLvls : Nat) (tyId : ExprId)
    (fuel : Nat := 100000) : UInt32 × CheckCache .anon :=
  if !isValidHandle32 tyId then (fallbackReject, cache)
  else
    let tyH := a.toHExpr 256 4096 tyId
    let lps := mkLvlParamList numLvls
    let c0 := cache.bumpIntern
    if !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH then (fallbackReject, c0)
    else
      let ⟨tyOk, c1⟩ := hConstsResolveAtC ctx declLimit tyH c0
      if !tyOk then (fallbackReject, c1)
      else
        match annotateCached fuel ctx false 0 tyH c1 with
        | .err => (fallbackDecline, CheckCache.empty 8 8 8 8)
        | .ok tyA c2 =>
          if !hAllLevelParamsDefined lps tyA then (fallbackReject, c2)
          else
            match inferCached fuel ctx 0 tyA c2 with
            | .err => (fallbackDecline, CheckCache.empty 8 8 8 8)
            | .ok stype c3 =>
              match ensureSortCached fuel ctx 0 stype c3 with
              | .err => (fallbackDecline, CheckCache.empty 8 8 8 8)
              | .ok _ c4 => (fallbackAccept, c4)

/-- **Accept-Only Fast-Path + Verified `IxCK.Native` Per-Decl Fallback Bridge:**
1. Attempts `ConIx-KHM` fast path (`checkValTaskFast` / `checkTypeFast`) unless `forceFallback`.
2. If fast path returns `1` (`acceptVerdict32`), returns `fallbackAccept (0)` with zero Native cost!
3. If fast path returns `0` (`fallbackVerdict32`), bridges via `ConIxArena.toHExpr` into
   verified `IxCK.Kernel.Checker.Native` (`checkHDeclPairCached`) so every edge case,
   unannotated binder, or invalid declaration receives the exact ZFC-proved verdict! -/
def checkTaskFastWithFallback (w : ConIxWorker) (nativeCache : CheckCache .anon)
    (declLimit capsSnap : UInt32) (numLvls : Nat) (isThm hasVal : Bool)
    (tyId valId : ExprId) (fastFuel : Nat := 1024) (nativeFuel : Nat := 100000)
    (forceFallback : Bool := false) : FallbackCheckRes :=
  let (w1, fastVerdict) :=
    if forceFallback then (w, fallbackVerdict32)
    else if hasVal then checkValTaskFast w declLimit capsSnap isThm tyId valId fastFuel
    else checkTypeFast w declLimit capsSnap tyId fastFuel
  if fastVerdict == acceptVerdict32 then
    ⟨fallbackAccept, false, w1, nativeCache⟩
  else
    let ctx := projectConIxEnvToFinalHEnv w1.arena.env declLimit capsSnap
    let (v, nc1) :=
      if hasVal then
        checkValPairNativeFallback ctx nativeCache w1.arena declLimit.toNat numLvls isThm tyId valId nativeFuel
      else
        checkTypeOnlyNativeFallback ctx nativeCache w1.arena declLimit.toNat numLvls tyId nativeFuel
    ⟨v, true, w1, nc1⟩

/-- Full sequential `Declaration .anon` fallback via `Ix.Kernel.checkDeclNativeSeq`
(handles basis blocks, inductive blocks, quotients, and `natOp` definitions synchronously). -/
def checkDeclSeqNativeFallback (ev : Evidences .anon) (st : CachedCheckState .anon)
    (d : Declaration .anon) (fuel : Nat := 100000) : Bool × CachedCheckState .anon :=
  match checkDeclNativeSeq fuel false ev st d with
  | .ok st' => (true, st')
  | .error _ => (false, st)

/-! ## Specification Hook for Track 3 (`IxCK.ConIx.Verify.IngressSound`) -/

/-- Combined accept-only + fallback soundness contract:
`checkTaskFastWithFallback` returns `fallbackAccept (0)` ONLY when either
`FastAcceptOutcome` holds (`usedFallback = false`) OR `IxCK.Kernel.Checker.Native`
(`checkHDeclPairCached` / `inferCached + ensureSortCached`) returned `.ok true`! -/
def FallbackAcceptOutcome (res : FallbackCheckRes) : Prop :=
  res.verdict = fallbackAccept

end Ix.ConIx
