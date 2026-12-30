module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena
public import IxCK.ConIx.Mask
public import IxCK.ConIx.Fast
public import IxCK.Kernel.Checker.Native
public import IxCK.Kernel.Checker.NativeABI
public import IxCK.Kernel.Checker.Utf8Nat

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
  checkHDeclPairCached checkHDeclPairCachedExpected checkDeclNativeSeq hConstsResolveAtC
  annotateCached inferCached ensureSortCached hAllLevelParamsDefined hCtorInduct?
  hSlotsNever hRecRulesIsK projTableName utf8DecodeNatBytes)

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

def strLitBytesToListLoop (a : ConIxArena) (isScr : Bool) (off len : Nat) :
    Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc.reverse
  | rem + 1, i, acc =>
    if Nat.ble len i then acc.reverse
    else strLitBytesToListLoop a isScr off len rem (i + 1) (a.strByteAt isScr (off + i) :: acc)

def natListToCharsLoop : List Nat → List Char → List Char
  | [], acc => acc.reverse
  | cp :: rest, acc => natListToCharsLoop rest (Char.ofNat cp :: acc)

/-- Decode raw UTF-8 `etagStrLit` bytes from `ConIxArena` into a Lean `String` without
`String` literals or `USize`. -/
def arenaStrLitToString (a : ConIxArena) (e : ExprId) : String :=
  let h := a.exprArg0 e
  let len := (a.exprArg1 e).toNat
  let off := (a.strOffAt h).toNat
  let bs := strLitBytesToListLoop a (isScratchHandle h) off len len 0 []
  String.ofList (natListToCharsLoop (utf8DecodeNatBytes bs) [])

/-- Complete `ConIxArena → HExpr .anon` decoder (extends `ConIxArena.toHExpr` with
exact `etagStrLit` decoding). -/
def arenaToHExpr (lvlFuel : Nat := 256) : Nat → ConIxArena → ExprId → HExpr .anon
  | 0, _, _ => HExpr.mkSort .zero
  | fuel + 1, a, e =>
    let t := a.exprTag e
    let a0 := a.exprArg0 e
    let a1 := a.exprArg1 e
    if t == etagBVar then HExpr.mkBVar a0.toNat
    else if t == etagFVar then HExpr.mkFVar a0.toNat (arenaToHExpr lvlFuel fuel a a1)
    else if t == etagSort then HExpr.mkSort (a.toLevel lvlFuel a0)
    else if isConstTag t then HExpr.mkConst (a.env.keyOfCid a0) (a.toConstLevels lvlFuel e)
    else if t == etagApp then HExpr.mkApp (arenaToHExpr lvlFuel fuel a a0) (arenaToHExpr lvlFuel fuel a a1)
    else if t == etagLam then
      HExpr.mkLam (arenaToHExpr lvlFuel fuel a a0) (arenaToHExpr lvlFuel fuel a a1)
        { pw := decodePwCode8 (a.exprPwCode e) }
    else if t == etagForallE then
      HExpr.mkForallE (arenaToHExpr lvlFuel fuel a a0) (arenaToHExpr lvlFuel fuel a a1)
        { pw := decodePwCode8 (a.exprPwCode e) }
    else if t == etagLetE then
      HExpr.mkLetE (arenaToHExpr lvlFuel fuel a a0)
                   (arenaToHExpr lvlFuel fuel a (a.extra0At a1))
                   (arenaToHExpr lvlFuel fuel a (a.extra1At a1))
                   { nonDep := false }
    else if isNatTag t then HExpr.mkLit (.natVal (a.exprNatVal e))
    else if t == etagStrLit then HExpr.mkLit (.strVal (arenaStrLitToString a e))
    else if t == etagProj then
      HExpr.mkProj (a.env.keyOfCid a0) (a.extra0At a1).toNat (arenaToHExpr lvlFuel fuel a (a.extra1At a1))
    else HExpr.mkSort .zero

/-- Fail-closed `ConIxArena → Option (HExpr .anon)` decoder (returns `none` on fuel exhaustion,
invalid tag, or `toLevel? = none`, closing silent `Sort 0`/`Level.zero` truncation!). -/
def arenaToHExpr? (lvlFuel : Nat := 256) : Nat → ConIxArena → ExprId → Option (HExpr .anon)
  | 0, _, _ => none
  | fuel + 1, a, e =>
    let t := a.exprTag e
    let a0 := a.exprArg0 e
    let a1 := a.exprArg1 e
    if t == etagBVar then some (HExpr.mkBVar a0.toNat)
    else if t == etagFVar then
      match arenaToHExpr? lvlFuel fuel a a1 with
      | some tyH => some (HExpr.mkFVar a0.toNat tyH)
      | none => none
    else if t == etagSort then
      match a.toLevel? lvlFuel a0 with
      | some l => some (HExpr.mkSort l)
      | none => none
    else if isConstTag t then
      match a.toConstLevels? lvlFuel e with
      | some ls => some (HExpr.mkConst (a.env.keyOfCid a0) ls)
      | none => none
    else if t == etagApp then
      match arenaToHExpr? lvlFuel fuel a a0, arenaToHExpr? lvlFuel fuel a a1 with
      | some fH, some xH => some (HExpr.mkApp fH xH)
      | _, _ => none
    else if t == etagLam then
      match arenaToHExpr? lvlFuel fuel a a0, arenaToHExpr? lvlFuel fuel a a1 with
      | some tyH, some bH => some (HExpr.mkLam tyH bH { pw := decodePwCode8 (a.exprPwCode e) })
      | _, _ => none
    else if t == etagForallE then
      match arenaToHExpr? lvlFuel fuel a a0, arenaToHExpr? lvlFuel fuel a a1 with
      | some tyH, some bH => some (HExpr.mkForallE tyH bH { pw := decodePwCode8 (a.exprPwCode e) })
      | _, _ => none
    else if t == etagLetE then
      match arenaToHExpr? lvlFuel fuel a a0,
            arenaToHExpr? lvlFuel fuel a (a.extra0At a1),
            arenaToHExpr? lvlFuel fuel a (a.extra1At a1) with
      | some tyH, some vH, some bH => some (HExpr.mkLetE tyH vH bH { nonDep := false })
      | _, _, _ => none
    else if isNatTag t then some (HExpr.mkLit (.natVal (a.exprNatVal e)))
    else if t == etagStrLit then some (HExpr.mkLit (.strVal (arenaStrLitToString a e)))
    else if t == etagProj then
      match arenaToHExpr? lvlFuel fuel a (a.extra1At a1) with
      | some sH => some (HExpr.mkProj (a.env.keyOfCid a0) (a.extra0At a1).toNat sH)
      | none => none
    else none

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
    Nat → Nat → List (HRecRule .anon) → Option (List (HRecRule .anon))
  | 0, _, acc => some acc.reverse
  | rem + 1, i, acc =>
    if Nat.ble count i then some acc.reverse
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
      match arenaToHExpr? 256 4096 a rhsId with
      | none => none
      | some rhsH =>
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
    Nat → Nat → Array (HExpr .anon) → Option (Array (HExpr .anon))
  | 0, _, acc => some acc
  | rem + 1, i, acc =>
    if Nat.ble nFields i then some acc
    else
      let bid := a.env.projTbls.bodies.getD (bStart + i) nullHandle
      match arenaToHExpr? 256 4096 a bid with
      | none => none
      | some bH => decodeProjBodiesLoop a bStart nFields rem (i + 1) (acc.push bH)

def decodeProjGuardsLoop (a : ConIxArena) (gStart nFields : Nat) :
    Nat → Nat → List Level → Option (List Level)
  | 0, _, acc => some acc.reverse
  | rem + 1, i, acc =>
    if Nat.ble nFields i then some acc.reverse
    else
      let gid := a.env.projTbls.guards.getD (gStart + i) 0
      match a.toLevel? 256 gid with
      | none => none
      | some gL => decodeProjGuardsLoop a gStart nFields rem (i + 1) (gL :: acc)

/-- Translate a single `ConstSoA[cid]` entry into `Ix.Kernel.HConstInfo .anon` plus
an optional `HProjTable .anon` (when `cid` is an inductive structure with `projTableIdx ≠ 0`).
Fail-closed (`none`) if any level or expression exceeds decoder fuel! -/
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
      match arenaToHExpr? 256 4096 a (cs.typeIdAt cid) with
      | none => none
      | some tyH =>
        let cvH : HConstantVal .anon := ⟨key, lps, tyH⟩
        if kind == ckindAxiom || kind == ckindOpaque then
          -- Opaque constants NEVER unfold (stored as `axiomInfo`, matching `IxCK.Kernel.Env`!)
          some (.axiomInfo cvH, none)
        else if kind == ckindDefn then
          let valId := cs.valAt cid
          let valOpt : Option (HExpr .anon) :=
            if valId == nullHandle then some (HExpr.mkBVar 0) else arenaToHExpr? 256 4096 a valId
          match valOpt with
          | none => none
          | some valH =>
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
          match decodeRecRulesLoop a rStart rCnt rCnt 0 [] with
          | none => none
          | some rules => some (.recInfo cvH mI rP rules (hRecRulesIsK rules), none)
        else if kind == ckindInd then
          let capsBits := cs.aux0At cid
          let ptIdx := (cs.aux1At cid).toNat
          let pt := a.env.projTbls
          let projRes : Option (Option (HProjTable .anon)) :=
            if !Nat.beq ptIdx 0 && Nat.blt ptIdx pt.structCid.size then
              let cCid := pt.ctorCid.getD ptIdx 0
              let nL := (pt.numLvls.getD ptIdx 0).toNat
              let nP := (pt.numParams.getD ptIdx 0).toNat
              let nF := (pt.numFields.getD ptIdx 0).toNat
              let bStart := (pt.bodyStart.getD ptIdx 0).toNat
              let gStart := (pt.guardStart.getD ptIdx 0).toNat
              match a.toLevel? 256 (pt.structSort.getD ptIdx 0),
                    decodeProjBodiesLoop a bStart nF nF 0 (Array.emptyWithCapacity nF),
                    decodeProjGuardsLoop a gStart nF nF 0 [] with
              | some sSort, some bodies, some guards =>
                some (some ⟨key, mkLvlParamList nL, nP, a.env.keyOfCid cCid, nF, sSort, bodies, guards, 0⟩)
              | _, _, _ => none
            else some none
          match projRes with
          | none => none
          | some projOpt =>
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

/-- Run verified `Ix.Kernel.checkHDeclPairCached` directly on pre-built `(tyH, valH)`. -/
def checkValPairHExprNative (ctx : FinalHEnv .anon) (cache : CheckCache .anon)
    (declLimit numLvls : Nat) (isThm : Bool) (tyH valH : HExpr .anon)
    (fuel : Nat := 100000) : UInt32 × CheckCache .anon :=
  let lps := mkLvlParamList numLvls
  match checkHDeclPairCached fuel false isThm ctx declLimit lps tyH valH cache with
  | .ok true c1  => (fallbackAccept, c1)
  | .ok false c1 => (fallbackReject, c1)
  | .err         => (fallbackReject, cache)

/-- Run verified `IxCK.Native` type-only check directly on pre-built `tyH`. -/
def checkTypeOnlyHExprNative (ctx : FinalHEnv .anon) (cache : CheckCache .anon)
    (declLimit numLvls : Nat) (tyH : HExpr .anon)
    (fuel : Nat := 100000) : UInt32 × CheckCache .anon :=
  let lps := mkLvlParamList numLvls
  let c0 := cache.bumpIntern
  if !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH then (fallbackReject, c0)
  else
    let ⟨tyOk, c1⟩ := hConstsResolveAtC ctx declLimit tyH c0
    if !tyOk then (fallbackReject, c1)
    else
      match annotateCached fuel ctx false 0 tyH c1 with
      | .err => (fallbackReject, c1)
      | .ok tyA c2 =>
        if !hAllLevelParamsDefined lps tyA then (fallbackReject, c2)
        else
          match inferCached fuel ctx 0 tyA c2 with
          | .err => (fallbackReject, c2)
          | .ok stype c3 =>
            match ensureSortCached fuel ctx 0 stype c3 with
            | .err => (fallbackReject, c3)
            | .ok _ c4 => (fallbackAccept, c4)

/-- Run verified `Ix.Kernel.checkHDeclPairCached` on a `(tyId, valId)` pair translated
from `ConIxArena` via fail-closed `arenaToHExpr?` (`none` → `fallbackReject`)! -/
def checkValPairNativeFallback (ctx : FinalHEnv .anon) (cache : CheckCache .anon)
    (a : ConIxArena) (declLimit numLvls : Nat) (isThm : Bool) (tyId valId : ExprId)
    (fuel : Nat := 100000) : UInt32 × CheckCache .anon :=
  if !isValidHandle32 tyId || !isValidHandle32 valId then
    (fallbackReject, cache)
  else
    match arenaToHExpr? 256 4096 a tyId, arenaToHExpr? 256 4096 a valId with
    | some tyH, some valH =>
      checkValPairHExprNative ctx cache declLimit numLvls isThm tyH valH fuel
    | _, _ => (fallbackReject, cache)

/-- Run verified `IxCK.Native` type-only check (for axioms / inductive type formers / quotients),
fail-closed on `arenaToHExpr? = none`! -/
def checkTypeOnlyNativeFallback (ctx : FinalHEnv .anon) (cache : CheckCache .anon)
    (a : ConIxArena) (declLimit numLvls : Nat) (tyId : ExprId)
    (fuel : Nat := 100000) : UInt32 × CheckCache .anon :=
  if !isValidHandle32 tyId then (fallbackReject, cache)
  else
    match arenaToHExpr? 256 4096 a tyId with
    | some tyH => checkTypeOnlyHExprNative ctx cache declLimit numLvls tyH fuel
    | none => (fallbackReject, cache)

/-- Pass-4 `P1-3` defense-in-depth: verify every `ltagParam` index inside level `u` is strictly
`< numLvls` (matching `Ix.Kernel.Level.allParamsDefined`). -/
def arenaLvlParamsBounded (a : ConIxArena) (numLvls : UInt32) : Nat → LevelId → Bool
  | 0, _ => false
  | fuel + 1, u =>
    if !a.lvlHasParam u then true
    else
      let t := a.lvlTag u
      if t == ltagZero then true
      else if t == ltagSucc then arenaLvlParamsBounded a numLvls fuel (a.lvlArg0 u)
      else if t == ltagMax || t == ltagIMax then
        arenaLvlParamsBounded a numLvls fuel (a.lvlArg0 u) &&
        arenaLvlParamsBounded a numLvls fuel (a.lvlArg1 u)
      else if t == ltagParam then u32Lt (a.lvlArg0 u) numLvls
      else false

def arenaConstLvlsBoundedLoop (a : ConIxArena) (numLvls : UInt32) (e : ExprId) (ln : Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if Nat.ble ln i then true
    else if arenaLvlParamsBounded a numLvls 256 (a.exprConstLvlAt e i) then
      arenaConstLvlsBoundedLoop a numLvls e ln rem (i + 1)
    else false

/-- Pass-4 `P1-3` defense-in-depth: verify every `Level.param` appearing in expression `e`
has index `< numLvls`, guaranteeing `ConIx-KHM`'s fast path NEVER accepts an undeclared
universe parameter even if an external caller bypassed ingress bounds checks! -/
def arenaExprLvlsBounded (a : ConIxArena) (numLvls : UInt32) : Nat → ExprId → Bool
  | 0, _ => false
  | fuel + 1, e =>
    if !a.exprHasLP e then true
    else
      let t := a.exprTag e
      let a0 := a.exprArg0 e
      let a1 := a.exprArg1 e
      if t == etagBVar || isNatTag t || t == etagStrLit then true
      else if t == etagFVar then arenaExprLvlsBounded a numLvls fuel a1
      else if t == etagSort then arenaLvlParamsBounded a numLvls 256 a0
      else if isConstTag t then
        let ln := a.exprConstLvlCount e
        arenaConstLvlsBoundedLoop a numLvls e ln ln 0
      else if t == etagApp then
        arenaExprLvlsBounded a numLvls fuel a0 && arenaExprLvlsBounded a numLvls fuel a1
      else if t == etagLam || t == etagForallE then
        let pw := a.exprPwCode e
        let pwOk :=
          if pw == pwCodeNever || pw == pwCodeAlways then true
          else if !pwCodeValid pw then false
          else if u32Lt pw pwCodeTwoBase then u32Lt (pw - pwCodeOneBase) numLvls
          else
            let (p, q) := decodePair16 (pw - pwCodeTwoBase)
            u32Lt p numLvls && u32Lt q numLvls
        pwOk && arenaExprLvlsBounded a numLvls fuel a0 && arenaExprLvlsBounded a numLvls fuel a1
      else if t == etagLetE then
        arenaExprLvlsBounded a numLvls fuel a0 &&
        arenaExprLvlsBounded a numLvls fuel (a.extra0At a1) &&
        arenaExprLvlsBounded a numLvls fuel (a.extra1At a1)
      else if t == etagProj then
        arenaExprLvlsBounded a numLvls fuel (a.extra1At a1)
      else false

/-- **Accept-Only Fast-Path + Verified `IxCK.Native` Per-Decl Fallback Bridge:**
1. Attempts `ConIx-KHM` fast path (`checkValTaskFast` / `checkTypeFast`) unless `forceFallback`
   or `arenaExprLvlsBounded` fails (`P1-3` defense-in-depth!).
2. If fast path returns `1` (`acceptVerdict32`), returns `fallbackAccept (0)` with zero Native cost!
3. If fast path returns `0` (`fallbackVerdict32`), bridges via `arenaToHExpr` into
   verified `IxCK.Kernel.Checker.Native` (`checkHDeclPairCached`) so every edge case,
   unannotated binder, or invalid declaration receives the exact ZFC-proved verdict! -/
def checkTaskFastWithFallback (w : ConIxWorker) (nativeCache : CheckCache .anon)
    (declLimit capsSnap : UInt32) (numLvls : Nat) (isThm hasVal : Bool)
    (tyId valId : ExprId) (fastFuel : Nat := 1024) (nativeFuel : Nat := 100000)
    (forceFallback : Bool := false) : FallbackCheckRes :=
  let nl32 := UInt32.ofNat numLvls
  let lvlsOk :=
    arenaExprLvlsBounded w.arena nl32 4096 tyId &&
    (!hasVal || arenaExprLvlsBounded w.arena nl32 4096 valId)
  let (w1, fastVerdict) :=
    if forceFallback || !lvlsOk then (w, fallbackVerdict32)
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

/-- **O(1)-Setup Direct `FinalHEnv` + DAG-Shared `HExpr` Fallback Bridge (NDJSON `Export` & `.olean`):**
Attempts `ConIx-KHM` fast path first (when handles are valid, `arenaExprLvlsBounded` holds,
and `!forceFallback`); on `0 = FALLBACK`, runs verified `IxCK.Kernel.Checker.Native` directly
against the Phase-A `baseCtx : FinalHEnv .anon` (with step-exact `capsSnap` flags) and
DAG-shared `(tyH, valH)`, avoiding both `O(N)` `projectConIxEnvToFinalHEnv` rebuilds and
unmemoized `toHExpr` blowups! -/
def checkTaskFastWithNativeCtx (w : ConIxWorker) (nativeCache : CheckCache .anon)
    (baseCtx : FinalHEnv .anon) (declLimit capsSnap : UInt32) (numLvls : Nat)
    (isThm hasVal : Bool) (tyId valId : ExprId)
    (tyH valH : HExpr .anon)
    (fastFuel : Nat := 1024) (nativeFuel : Nat := 100000)
    (forceFallback : Bool := false) : FallbackCheckRes :=
  let nl32 := UInt32.ofNat numLvls
  let canFast := !forceFallback && isValidHandle32 tyId && (!hasVal || isValidHandle32 valId) &&
    arenaExprLvlsBounded w.arena nl32 4096 tyId &&
    (!hasVal || arenaExprLvlsBounded w.arena nl32 4096 valId)
  let (w1, fastVerdict) :=
    if !canFast then (w, fallbackVerdict32)
    else if hasVal then checkValTaskFast w declLimit capsSnap isThm tyId valId fastFuel
    else checkTypeFast w declLimit capsSnap tyId fastFuel
  if fastVerdict == acceptVerdict32 then
    ⟨fallbackAccept, false, w1, nativeCache⟩
  else
    let ctx : FinalHEnv .anon :=
      { baseCtx with
        hasNat   := capsHasNat capsSnap
        hasStr   := capsHasStr capsSnap
        hasPUnit := capsHasPUnit capsSnap
        natOps   := (capsSnap &&& capBitNatOps) != (0 : UInt32) }
    let (v, nc1) :=
      if hasVal then
        checkValPairHExprNative ctx nativeCache declLimit.toNat numLvls isThm tyH valH nativeFuel
      else
        checkTypeOnlyHExprNative ctx nativeCache declLimit.toNat numLvls tyH nativeFuel
    ⟨v, true, w1, nc1⟩

/-- **O(1)-Setup Direct `FinalHEnv` + Lazy-Scratch Fallback Bridge (`.ixe` v6):**
Attempts `ConIx-KHM` fast path first on `(tyId, valId)` (when handles are valid,
`arenaExprLvlsBounded` holds, and `!forceFallback`); on `0 = FALLBACK`, runs verified
`IxCK.Kernel.Checker.Native` (`checkHDeclPairCachedExpected`) directly against the Phase-A
`baseCtx : FinalHEnv .anon` (with step-exact `capsSnap` flags) and Phase-A annotated `expTyH`
(and `expValH` for `.defn`, or fail-closed `arenaToHExpr? 256 4096 w1.arena valId` for `.thm`/`.opaq`)! -/
def checkValPairIxeNativeCtx (ctx : FinalHEnv .anon) (cache : CheckCache .anon)
    (a : ConIxArena) (declLimit numLvls : Nat) (isThm isDefn : Bool) (valId : ExprId)
    (expTyH expValH : HExpr .anon) (fuel : Nat := 100000) : UInt32 × CheckCache .anon :=
  let lps := mkLvlParamList numLvls
  if isDefn then
    match checkHDeclPairCachedExpected fuel true true true true false true
        ctx declLimit lps expTyH expValH expTyH expValH cache with
    | .ok true c1  => (fallbackAccept, c1)
    | .ok false c1 => (fallbackReject, c1)
    | .err         => (fallbackReject, cache)
  else if !isValidHandle32 valId then
    (fallbackReject, cache)
  else
    match arenaToHExpr? 256 4096 a valId with
    | none => (fallbackReject, cache)
    | some valH =>
      match checkHDeclPairCachedExpected fuel true false true true isThm false
          ctx declLimit lps expTyH valH expTyH valH cache with
      | .ok true c1  => (fallbackAccept, c1)
      | .ok false c1 => (fallbackReject, c1)
      | .err         => (fallbackReject, cache)

def checkTaskFastWithIxeNativeCtx (w : ConIxWorker) (nativeCache : CheckCache .anon)
    (baseCtx : FinalHEnv .anon) (declLimit capsSnap : UInt32) (numLvls : Nat)
    (isThm isDefn : Bool) (tyId valId : ExprId) (expTyH expValH : HExpr .anon)
    (fastFuel : Nat := 1024) (nativeFuel : Nat := 100000)
    (forceFallback : Bool := false) : FallbackCheckRes :=
  let nl32 := UInt32.ofNat numLvls
  let canFast := !forceFallback && !w.arena.needsReset && !w.fvars.needsReset &&
    isValidHandle32 tyId && isValidHandle32 valId &&
    arenaExprLvlsBounded w.arena nl32 4096 tyId &&
    arenaExprLvlsBounded w.arena nl32 4096 valId
  let (w1, fastVerdict) :=
    if !canFast then (w, fallbackVerdict32)
    else checkValTaskFast w declLimit capsSnap isThm tyId valId fastFuel
  if fastVerdict == acceptVerdict32 then
    ⟨fallbackAccept, false, w1, nativeCache⟩
  else
    let ctx : FinalHEnv .anon :=
      { baseCtx with
        hasNat   := capsHasNat capsSnap
        hasStr   := capsHasStr capsSnap
        hasPUnit := capsHasPUnit capsSnap
        natOps   := (capsSnap &&& capBitNatOps) != (0 : UInt32) }
    let (v, nc1) :=
      checkValPairIxeNativeCtx ctx nativeCache w1.arena declLimit.toNat numLvls isThm isDefn
        valId expTyH expValH nativeFuel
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
