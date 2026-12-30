module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Mask
public import IxCK.ConIx.ProofBlankHExpr
public import IxCK.ConIx.NbECache
public import IxCK.Kernel.Checker.NativeTypes
public import IxCK.Kernel.Checker.Native

@[expose] public section

/-!
# Direct Zero-Translation NbE Reduction, Definitional Equality & IO-Inference (`IxCK.ConIx.NbERed`)

Operates **directly** on immutable `mprotect(PROT_READ)` `FinalHEnv .anon` + `HExpr .anon`
with ZERO `ConIxEnv` / `ScratchExprSoA` translation overhead, combining:
1. **L2-Resident Epoch-Stamped Caches (`NbEWorkerState`, `~1.7 MiB`):**
   - Cross-task positive caches (`whnfC`, `whnfCoreC`, `whnfCoreCheapC`, `inferIOC`, `defeqC`)
     guarded by `(curEpoch, reqLim ≤ taskLimit, nbeCapsOk, fvarBound < 32768)`.
   - `100%`-`.packed` task-local negative cache (`defeqFailC`, `96 KiB`) wiped in 1 instruction
     on `beginTask` (`taskEpoch + 1`) — killing dirty-cache eviction thrashing (`task=75687`)!
   - Slot-indexed constant instantiation caches (`constTyC`, `constValC`) keyed by `FinalHEnv`
     `slot : UInt32` instead of 32-byte keys.
2. **Direct Zero-Translation Proof-Blanking (`ProofBlankHExpr`):**
   - Per-constant + call-site 64-bit `(npLo, npHi)` non-proof argument masks (`npMaskC`).
   - `nbeDefEqConstSpineMasked`: right-to-left non-proof-first spine comparison with O(1)
     `hProofFastPair` / `nbeProofIrrel` proof-slot skipping on both regular definitions and
     stuck constructor/inductive/axiom spines!
   - O(1) `hIsNeverProofFast` short-circuit skipping double-`inferIO` in `nbePropIrrel`!
3. **Lazy `let` Zeta Unfolding (`NbELetStore`, `nbeLetFVarBase = 32768`):**
   - Same-head `let` congruence BEFORE unfolding, higher-index-first lazy zeta in `nbeDefEqCore`,
     and on-demand zeta in `nbeWhnf` — killing exponential `let`-substitution blowups (`task=99773`)!
4. **Full Kernel Rule Coverage (including `String` literals!):**
   - β, lazy ζ, lazy δ, ι (+ K/η/`And` rescue), projections (cheap/full + applied congruence),
     all 15 `Nat` ops + offsets, `String` literal WHNF/DefEq expansion (fixing `oflist_lits`
     `task=342`!), structure-η, unit-like, `PUnit`, function-η, and proof irrelevance.

Strict `IxCC --nat-cells` linear `rc = 0` hygiene: zero `Std.HashMap`, zero `String` literals,
zero `USize`, zero `unsafe`/`partial`/`sorry`.
-/

set_option autoImplicit false

namespace Ix.ConIx

open Ix.Kernel (Mode Key Role Level LevelParam Literal BinderMeta PropWhen ReducibilityHint
  HExpr HConstantVal HConstInfo HRecRule HProjEntry FinalHEnv
  HIotaRecHead HIotaMajorRule HIotaMajorHit HStructEtaHead HStructUnitHead HRescuePlan
  HExprPair HStrLitStep ProofFastResult CtorPairAction
  hexprEqFO keyEqArr keyEqFO litEqFO levelEqFO levelListEqFO pwEqFO pwIsPropFO natListEqFO natMaxFO
  proofFastIsYesFO proofFastIsNoFO reducibilityHintLtFO reducibilityHintSameRegularFO
  natName natZeroName natSuccName natPredName natAddName natMulName natPowName natShiftLeftName
  stringName andName
  projFnName isNatBinOp hNatBitLenFast hNatBitLenGo
  hExprAsSort? hExprAsFvarIdx? hExprAsConst? hExprAsLam? hExprAsForall? hExprAsProj?
  hExprAsStrLit? hExtractBinderPair hExprIsLit hExprIsLam hHeadIsProj hExprNeedsWhnfCore
  hExprQuickPair hIsNatRedCandidate hRawNatLit? hClassifyLit hClassifyNatRed
  hNatFitsHalfMax hNatOpResult hNatOpStored hNatAddTyOk hNatAddSuccStep hLitToCtorIfNat
  hStrLitToCtor hStrLitToCtorListNat hMatchStringOfList hMatchNatOffsetPair
  hGetAppFn hGetAppArgs hNumArgs hCollectAppSpineAcc hCollectAppSpineRev hCollectAppSpineArr
  hListRevFast hArrRevToList hArrSliceToList hArrRevDropFwdToList
  hMkAppN hAllBVarClosed hPeelBetaNever hPeelBetaNeverArr hEqInstListClosed
  hSlotsNever hPiResidual hStripPis hLamPw hTypeSortPW hProofFastPair
  hRecHead hRecHeadArr hIotaMajorRule hRecRuleK hRecRuleFireIsInert hRecFireComparands
  hRescuePlan hStructEtaHead hStructUnitHead hAndRescueSlots
  hTowerSlotsAll hEtaProjs hEtaCtorShape hEtaFabArgsE hIsUnitLikeTy
  hClassifyCtorPair hClosedCtorHead hClassifyProjHead hSameHeadMatch hClassifyStuck
  hIsSmallMeta hInstLevelParams hInstListClosed)

local instance (priority := high) instBEqU8NbER : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32NbER : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64NbER : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatNbER : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolNbER : BEq Bool := ⟨beqBool⟩

/-! ## Monomorphic Linear-RC Result Types (Thread `NbEWorkerState` Even on `.err`!) -/

inductive NbEExprRes where
  | ok (val : HExpr .anon) (st : NbEWorkerState)
  | err (st : NbEWorkerState)

inductive NbEBoolRes where
  | ok (val : Bool) (st : NbEWorkerState)
  | err (st : NbEWorkerState)

inductive NbEOptRes where
  | ok (val : Option (HExpr .anon)) (st : NbEWorkerState)
  | err (st : NbEWorkerState)

inductive NbELvlPwRes where
  | ok (val : Level) (pw : PropWhen) (st : NbEWorkerState)
  | err (st : NbEWorkerState)

inductive NbEIotaPrepRes where
  | ok (hit : Option (HIotaMajorHit .anon)) (st : NbEWorkerState)
  | err (st : NbEWorkerState)

/-- Slot-aware constant unfolding descriptor (single `ctx.findSlot?` lookup!). -/
structure NbEUnfoldInfo where
  slot        : UInt32
  key         : Key .anon
  hint        : ReducibilityHint
  levelParams : List LevelParam
  us          : List Level
  value       : HExpr .anon
  ty          : HExpr .anon

/-- Lazy `let` head descriptor. -/
structure NbELetHead where
  idx : Nat
  val : HExpr .anon

/-! ## Non-Mutual Slot-Indexed Helpers -/

/-- Exact lazy-`let`-aware `lamPw` matching `(expandLets lts e.toExpr).lamPw`.
O(1) zero-overhead on non-let-fvar expressions; follows `lts.getVal?` only on bare let-fvars. -/
def nbeLamPwFuel : Nat → NbELetStore → HExpr .anon → Option PropWhen
  | 0, _, e => hLamPw e
  | fuel + 1, lts, e =>
    match e with
    | .lam _ _ _ _ mb => some mb.pw
    | .fvar _ _ idx _ =>
      match lts.getVal? idx with
      | some v => nbeLamPwFuel fuel lts v
      | none => none
    | _ => none

@[inline] def nbeLamPw (lts : NbELetStore) (e : HExpr .anon) : Option PropWhen :=
  match e with
  | .lam _ _ _ _ mb => some mb.pw
  | .fvar _ _ idx _ =>
    match lts.getVal? idx with
    | some v => nbeLamPwFuel lts.count.toNat lts v
    | none => none
  | _ => none

/-- Cached level equivalence (`u ≡ v`) probing `st.lvlEquivC` + `levelEqFO` (`PtrEqReflect`). -/
@[inline] def nbeIsEquivLvl (fuel : Nat) (u v : Level) (st : NbEWorkerState) : NbEBoolRes :=
  if levelEqFO u v then .ok true st
  else
    let hit := st.lvlEquivC.getRaw u v
    if hit == (2 : UInt8) then .ok true st
    else if hit == (1 : UInt8) then .ok false st
    else
      match Level.isEquivPure fuel u v with
      | none => .err st
      | some b => .ok b (st.setLvlEquiv u v b)

def nbeIsEquivLvlList (fuel : Nat) : List Level → List Level → NbEWorkerState → NbEBoolRes
  | [], [], st => .ok true st
  | l :: ls, r :: rs, st =>
    match nbeIsEquivLvl fuel l r st with
    | .err st1 => .err st1
    | .ok false st1 => .ok false st1
    | .ok true st1 => nbeIsEquivLvlList fuel ls rs st1
  | _, _, st => .ok false st

/-- Slot-indexed level-instantiated constant type (zero cache touch when `us = []` or `maxLP = 0`). -/
@[inline] def nbeConstTyAt (slot : UInt32) (cv : HConstantVal .anon) (us : List Level)
    (st : NbEWorkerState) : NbESubstRes :=
  match us with
  | [] => ⟨cv.type, st⟩
  | _ :: _ =>
    if Nat.beq (HExpr.maxLP cv.type) 0 then ⟨cv.type, st⟩
    else
      match st.constTyC.get? slot us with
      | some ty => ⟨ty, st⟩
      | none =>
        let ⟨ty, st1⟩ := st.instLevelParamsS cv.levelParams us cv.type
        ⟨ty, st1.setConstTy slot us ty⟩

/-- Key-based fallback when only `cv` is available (resolves `slot` via `ctx.findSlot?`). -/
@[inline] def nbeConstTyAtCtx (ctx : FinalHEnv .anon) (cv : HConstantVal .anon) (us : List Level)
    (st : NbEWorkerState) : NbESubstRes :=
  match us with
  | [] => ⟨cv.type, st⟩
  | _ :: _ =>
    if Nat.beq (HExpr.maxLP cv.type) 0 then ⟨cv.type, st⟩
    else
      match ctx.findSlot? cv.name with
      | some p => nbeConstTyAt p.1 cv us st
      | none => st.instLevelParamsS cv.levelParams us cv.type

/-- Slot-indexed level-instantiated definition value. -/
@[inline] def nbeConstValAt (slot : UInt32) (lps : List LevelParam) (us : List Level)
    (val : HExpr .anon) (st : NbEWorkerState) : NbESubstRes :=
  match us with
  | [] => ⟨val, st⟩
  | _ :: _ =>
    if Nat.beq (HExpr.maxLP val) 0 then ⟨val, st⟩
    else
      match st.constValC.get? slot us with
      | some v => ⟨v, st⟩
      | none =>
        let ⟨v, st1⟩ := st.instLevelParamsS lps us val
        ⟨v, st1.setConstVal slot us v⟩

/-- Look up an unfoldable definition at the head of `e`, returning its `slot` + `ty` + `value` in 1 probe. -/
def nbeUnfoldInfo (ctx : FinalHEnv .anon) (e : HExpr .anon) : Option NbEUnfoldInfo :=
  match hGetAppFn e with
  | .const _ _ n us =>
    match ctx.findSlot? n with
    | some (slot, .defnInfo cv value hint) =>
      if Nat.beq us.length cv.levelParams.length then
        some ⟨slot, n, hint, cv.levelParams, us, value, cv.type⟩
      else none
    | _ => none
  | _ => none

/-- Check whether the spine head of `e` is a task-local lazy `let` fvar (`idx ≥ 32768`). -/
@[inline] def nbeLetHead? (lets : NbELetStore) (e : HExpr .anon) : Option NbELetHead :=
  if Nat.blt (HExpr.fvarBound e) nbeLetFVarBase then none
  else
    match hGetAppFn e with
    | .fvar _ _ idx _ =>
      match lets.getVal? idx with
      | some v => some ⟨idx, v⟩
      | none => none
    | _ => none

/-- Apply a head replacement `v` (from delta or lazy zeta) to the application spine of `e`,
eagerly peeling `.never`-`PropWhen` β-redexes in one pass without intermediate `App` nodes! -/
@[inline] def nbeApplyHeadVal (v e : HExpr .anon) (st : NbEWorkerState) : NbESubstRes :=
  match e with
  | .app _ _ _ _ =>
    let sp := hCollectAppSpineArr e
    if hExprIsLam v && Nat.beq (HExpr.bvarBound e) 0 then
      let bp := hPeelBetaNeverArr v sp.argsRev.size
      if Nat.beq bp.consumed 0 then
        st.mkAppNArrRevS v sp.argsRev
      else
        let rem := sp.argsRev.size - bp.consumed
        let ⟨body', st1⟩ := st.instArrRevRangeS bp.expr sp.argsRev rem bp.consumed 0
        if Nat.beq rem 0 then ⟨body', st1⟩
        else st1.mkAppNArrRevDropS body' sp.argsRev bp.consumed
    else
      st.mkAppNArrRevS v sp.argsRev
  | _ => ⟨v, st⟩

@[inline] def nbeApplyUnfoldInfo (info : NbEUnfoldInfo) (e : HExpr .anon)
    (st : NbEWorkerState) : NbESubstRes :=
  let ⟨v, st1⟩ := nbeConstValAt info.slot info.levelParams info.us info.value st
  nbeApplyHeadVal v e st1

def nbeUnfoldDefinition (ctx : FinalHEnv .anon) (e : HExpr .anon)
    (st : NbEWorkerState) : NbEOptRes :=
  match nbeUnfoldInfo ctx e with
  | none => .ok none st
  | some info =>
    let ⟨v, st1⟩ := nbeApplyUnfoldInfo info e st
    .ok (some v) st1

def nbeUnfoldConstHead (ctx : FinalHEnv .anon) (e : HExpr .anon)
    (st : NbEWorkerState) : NbEOptRes :=
  match e with
  | .const _ _ n us =>
    match ctx.findSlot? n with
    | some (slot, .defnInfo cv value _) =>
      if Nat.beq us.length cv.levelParams.length then
        let ⟨v, st1⟩ := nbeConstValAt slot cv.levelParams us value st
        .ok (some v) st1
      else .ok none st
    | _ => .ok none st
  | _ => .ok none st

def nbeStrLitWhnfStep (ctx : FinalHEnv .anon) (s : String) (st : NbEWorkerState) :
    HStrLitStep .anon × NbEWorkerState :=
  if ctx.hasStr then
    let eStr := hStrLitToCtor s
    match nbeUnfoldDefinition ctx eStr st with
    | .ok (some eStr') st1 => (.cont eStr', st1)
    | .ok none st1 => (.done eStr, st1)
    | .err st1 => (.done eStr, st1)
  else (.done (HExpr.mkLit (.strVal s)), st)

def nbeStrLitDefEqStepL (ctx : FinalHEnv .anon) (stLit : String) (b' : HExpr .anon)
    (st : NbEWorkerState) : Option (HExprPair .anon) × NbEWorkerState :=
  if ctx.hasStr then
    match nbeUnfoldDefinition ctx (hStrLitToCtor stLit) st with
    | .ok (some eStr') st1 => (some ⟨eStr', b'⟩, st1)
    | .ok none st1 =>
      match hMatchStringOfList b' with
      | some x => (some ⟨hStrLitToCtorListNat stLit, x⟩, st1)
      | none => (none, st1)
    | .err st1 => (none, st1)
  else (none, st)

def nbeStrLitDefEqStepR (ctx : FinalHEnv .anon) (a' : HExpr .anon) (stLit : String)
    (st : NbEWorkerState) : Option (HExprPair .anon) × NbEWorkerState :=
  if ctx.hasStr then
    match nbeUnfoldDefinition ctx (hStrLitToCtor stLit) st with
    | .ok (some eStr') st1 => (some ⟨a', eStr'⟩, st1)
    | .ok none st1 =>
      match hMatchStringOfList a' with
      | some x => (some ⟨x, hStrLitToCtorListNat stLit⟩, st1)
      | none => (none, st1)
    | .err st1 => (none, st1)
  else (none, st)

@[inline] def nbeProjEntryTypeAtClosedRevS (entry : HProjEntry .anon)
    (us : List Level) (targsRev : List (HExpr .anon)) (pe : HExpr .anon)
    (st : NbEWorkerState) : NbEExprRes :=
  let subs := pe :: targsRev
  if hAllBVarClosed subs then
    let ⟨b1, st1⟩ := st.instLevelParamsS entry.levelParams us entry.body
    let ⟨b2, st2⟩ := st1.instListClosedS b1 subs 0
    .ok b2 st2
  else .err st

@[inline] def nbeFlushWhnfPend (depth : Nat) (pend : List (HExpr .anon))
    (out : HExpr .anon) (st : NbEWorkerState) : NbEExprRes :=
  match pend with
  | [] => .ok out st
  | _ :: _ =>
    if hHasNoLetFVar out && HExpr.fvarBoundLe depth out then
      .ok out (st.storeWhnfChain pend out depth)
    else .ok out st

structure NbEStripRes where
  remIdx : Nat
  remA : List (HExpr .anon)
  remB : List (HExpr .anon)

/-- Fast strip of trailing pointer-equal argument pairs before touching `ctx.findSlot?`! -/
def nbeStripEqSuffix (argIdx : Nat) :
    List (HExpr .anon) → List (HExpr .anon) → NbEStripRes
  | a :: as', b :: bs' =>
    if hexprEqFO a b then nbeStripEqSuffix (argIdx - 1) as' bs'
    else ⟨argIdx, a :: as', b :: bs'⟩
  | as, bs => ⟨argIdx, as, bs⟩

structure NbEMaskRes where
  st : NbEWorkerState
  isAll : Bool
  lo : UInt32
  hi : UInt32

/-- Compute the call-site proof-blanking mask for `headKey`/`us` in 1 probe (zero `Prod` tuples in mutual). -/
@[inline] def nbeConstSpineMask (ctx : FinalHEnv .anon) (headKey : Key .anon)
    (us : List Level) (st : NbEWorkerState) : NbEMaskRes :=
  match ctx.findSlot? headKey with
  | some (slot, hci) =>
    if hci.isTowerEntry then ⟨st, true, 0, 0⟩
    else
      let cv := hci.toConstantVal
      let r := st.getOrComputeNpMask ctx slot cv.type
      let np := hComputeCallSiteNonProofMask ctx cv us (r.2.1 ||| (0 : UInt32)) (r.2.2.1 ||| (0 : UInt32)) r.2.2.2
      ⟨r.1, np.1 == (0xFFFFFFFF : UInt32) && np.2 == (0xFFFFFFFF : UInt32), np.1, np.2⟩
  | none => ⟨st, true, 0, 0⟩

/-! ## Core Mutual Engine: `nbeWhnf`, `nbeWhnfCore`, `nbeDefEq`, `nbeInferIO` -/

mutual

/-- First-order arbitrary-precision `Nat` literal/op reduction (all 15 certified ops). -/
def nbeReduceNat : Nat → FinalHEnv .anon → Nat → HExpr .anon → NbEWorkerState → NbEOptRes
  | 0, _, _, _, st => .err st
  | fuel + 1, ctx, depth, e, st =>
    match hClassifyNatRed e with
    | .none => .ok none st
    | .succ b =>
      if ctx.hasNat then
        match nbeWhnf fuel ctx depth b st with
        | .err st1 => .err st1
        | .ok wa st1 =>
          match hRawNatLit? wa with
          | some n =>
            if hNatFitsHalfMax n then .ok (some (HExpr.mkLit (.natVal (n + 1)))) st1
            else .ok none st1
          | none => .ok none st1
      else .ok none st
    | .pred b =>
      if hNatOpStored ctx natPredName then
        match nbeWhnf fuel ctx depth b st with
        | .err st1 => .err st1
        | .ok wa st1 =>
          match hRawNatLit? wa with
          | some n => .ok (some (HExpr.mkLit (.natVal (n - 1)))) st1
          | none => .ok none st1
      else .ok none st
    | .bin c a b =>
      if isNatBinOp c && hNatOpStored ctx c then
        match nbeWhnf fuel ctx depth a st with
        | .err st1 => .err st1
        | .ok wa st1 =>
          match hRawNatLit? wa with
          | some n₁ =>
            match nbeWhnf fuel ctx depth b st1 with
            | .err st2 => .err st2
            | .ok wb st2 =>
              match hRawNatLit? wb with
              | some n₂ => .ok (hNatOpResult c n₁ n₂) st2
              | none => .ok none st2
          | none =>
            if keyEqArr c natAddName && ctx.hasNat && hNatAddTyOk ctx then
              match hRawNatLit? b with
              | some n₂ => if Nat.beq n₂ 0 then .ok (some a) st1 else .ok none st1
              | none => .ok none st1
            else .ok none st1
      else .ok none st
termination_by structural fuel => fuel

/-- Certified ι-reduction over `FinalHEnv` (direct K-major, `Nat`/`String` literal major,
`hSlotsNever`, and `.never`-λ peeling). -/
def nbeIotaRec : Nat → FinalHEnv .anon → Nat → HIotaRecHead .anon → NbEWorkerState → NbEOptRes
  | 0, _, _, _, st => .err st
  | fuel + 1, ctx, depth, h, st =>
    let rawMajor := h.args.getD h.majorIdx HExpr.dummy
    let prepHit : NbEIotaPrepRes :=
      if hRecRuleK h.rules then
        match hIotaMajorRule ctx h.rules rawMajor with
        | some mr => .ok (some ⟨rawMajor, mr⟩) st
        | none =>
          match nbeMajorToCtor fuel ctx depth h.rules rawMajor st with
          | .err st1 => .err st1
          | .ok majorK st1 =>
            if hexprEqFO majorK rawMajor then .ok none st1
            else
              match hIotaMajorRule ctx h.rules majorK with
              | some mr => .ok (some ⟨majorK, mr⟩) st1
              | none => .ok none st1
      else
        match hNatAddSuccStep ctx rawMajor with
        | some majorS =>
          match hIotaMajorRule ctx h.rules majorS with
          | some mr => .ok (some ⟨majorS, mr⟩) st
          | none => .ok none st
        | none =>
          match nbeWhnf fuel ctx depth rawMajor st with
          | .err st1 => .err st1
          | .ok major₀ st1 =>
            match hNatAddSuccStep ctx major₀ with
            | some majorS =>
              match hIotaMajorRule ctx h.rules majorS with
              | some mr => .ok (some ⟨majorS, mr⟩) st1
              | none => .ok none st1
            | none =>
              let litRes : NbEExprRes :=
                match hClassifyLit major₀ with
                | .strExpand s =>
                  let (step, st2) := nbeStrLitWhnfStep ctx s st1
                  match step with
                  | .cont eStr' => nbeWhnf fuel ctx depth eStr' st2
                  | .done eStr => .ok eStr st2
                | .natCtor n => .ok (hLitToCtorIfNat ctx (HExpr.mkLit (.natVal n))) st1
                | .keep => .ok major₀ st1
              match litRes with
              | .err st2 => .err st2
              | .ok major₁ st2 =>
                match hIotaMajorRule ctx h.rules major₁ with
                | some mr => .ok (some ⟨major₁, mr⟩) st2
                | none =>
                  match nbeMajorToCtor fuel ctx depth h.rules major₁ st2 with
                  | .err st3 => .err st3
                  | .ok major st3 =>
                    if hexprEqFO major major₁ then .ok none st3
                    else
                      match hIotaMajorRule ctx h.rules major with
                      | some mr => .ok (some ⟨major, mr⟩) st3
                      | none => .ok none st3
    match prepHit with
    | .err st1 => .err st1
    | .ok none st1 => .ok none st1
    | .ok (some hit) st1 =>
      let major := hit.major
      let mr := hit.mr
      if hRecRuleFireIsInert mr.rule.fire then .err st1
      else
        let comps := hRecFireComparands mr.rule h.cv.levelParams h.us
          mr.cvj.levelParams h.args h.ruleParams
        match nbeIsEquivLvlList fuel mr.usj comps.1 st1 with
        | .err st2 => .err st2
        | .ok false st2 => .ok none st2
        | .ok true st2 =>
          let paramStep : NbEBoolRes :=
            if mr.rule.compareParams then
              nbeDefEqList fuel ctx depth (mr.margs.take mr.rule.ctorParams) comps.2 st2
            else .ok true st2
          match paramStep with
          | .err st3 => .err st3
          | .ok false st3 => .ok none st3
          | .ok true st3 =>
            let recArity := h.majorIdx + 1
            let ok1Step : NbEBoolRes :=
              if hSlotsNever h.cv.type recArity then .ok true st3
              else
                let ⟨recTyInst, st3a⟩ := nbeConstTyAtCtx ctx h.cv h.us st3
                if hSlotsNever recTyInst recArity then .ok true st3a
                else nbeIotaCertsSpine fuel ctx depth true recTyInst []
                  (h.args.take h.majorIdx ++ [major]) st3a
            match ok1Step with
            | .err st4 => .err st4
            | .ok false st4 => .ok none st4
            | .ok true st4 =>
              let ctorArity := mr.rule.ctorParams + mr.rule.nfields
              let needIdx := !Nat.beq h.majorIdx h.ruleParams
              let ok2Step : NbEBoolRes :=
                if hSlotsNever mr.cvj.type ctorArity && !needIdx then .ok true st4
                else
                  let ⟨ctorTyInst, st4a⟩ := nbeConstTyAtCtx ctx mr.cvj mr.usj st4
                  let step2 : NbEBoolRes :=
                    if hSlotsNever mr.cvj.type ctorArity || hSlotsNever ctorTyInst ctorArity then
                      .ok true st4a
                    else nbeIotaCertsSpine fuel ctx depth true ctorTyInst [] mr.margs st4a
                  match step2 with
                  | .err st5 => .err st5
                  | .ok false st5 => .ok false st5
                  | .ok true st5 =>
                    if !needIdx then .ok true st5
                    else
                      match hPiResidual ctorTyInst mr.margs with
                      | some residual =>
                        match nbeLetHead? st5.lets residual with
                        | some _ => .ok false st5
                        | none =>
                          nbeDefEqList fuel ctx depth
                            ((hGetAppArgs residual).drop mr.rule.ctorParams)
                            ((h.args.take h.majorIdx).drop h.ruleParams) st5
                      | none => .ok false st5
              match ok2Step with
              | .err st5 => .err st5
              | .ok false st5 => .ok none st5
              | .ok true st5 =>
                let ⟨rhsInst, st6⟩ := st5.instLevelParamsS h.cv.levelParams h.us mr.rule.rhs
                let rhsArgs := h.args.take h.ruleParams ++ mr.margs.drop mr.rule.ctorParams
                if hExprIsLam rhsInst && hAllBVarClosed rhsArgs then
                  let bp := hPeelBetaNever rhsInst [] rhsArgs
                  let ⟨body', st7⟩ := st6.instListClosedS bp.expr bp.subsRev 0
                  match bp.rest with
                  | [] => .ok (some body') st7
                  | _ :: _ =>
                    let ⟨appR, st8⟩ := st7.mkAppNS body' bp.rest
                    .ok (some appR) st8
                else
                  let ⟨appR, st7⟩ := st6.mkAppNS rhsInst rhsArgs
                  .ok (some appR) st7
termination_by structural fuel => fuel

/-- Major-premise rescue (K rescue, structure-η rescue, `And` rescue). -/
def nbeMajorToCtor :
    Nat → FinalHEnv .anon → Nat → List (HRecRule .anon) → HExpr .anon → NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, rules, major, st =>
    match hRescuePlan ctx rules major with
    | .none => .ok major st
    | .k rl cvj cnP T =>
      match nbeInferIO fuel ctx depth major st with
      | .err st1 => .err st1
      | .ok tm st1 =>
        match nbeWhnf fuel ctx depth tm st1 with
        | .err st2 => .err st2
        | .ok tmaj st2 =>
          let sp := hCollectAppSpineAcc tmaj []
          match hExprAsConst? sp.fn with
          | none => .ok major st2
          | some hd =>
            if keyEqArr hd.name T && Nat.beq cvj.levelParams.length hd.levels.length &&
                Nat.ble cnP sp.args.length then
              let kArgs := sp.args.take cnP
              let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) kArgs
              if !HExpr.looseBVarsBounded 0 fab then .ok major st2
              else
                let ⟨wsOk, st2w⟩ := st2.exprListWscopedS depth kArgs
                if !wsOk then .ok major st2w
                else
                  let ⟨subOk, st2s⟩ := st2w.exprListFvarLeavesSubS major kArgs
                  if !subOk then .ok major st2s
                  else
                    let ⟨ctorTy, st2a⟩ := nbeConstTyAtCtx ctx cvj hd.levels st2s
                    match nbeIotaCertsSpine fuel ctx depth false ctorTy [] kArgs st2a with
                    | .err st3 => .err st3
                    | .ok false st3 => .ok major st3
                    | .ok true st3 =>
                      match nbeInferIO fuel ctx depth fab st3 with
                      | .err st4 => .err st4
                      | .ok tf st4 =>
                        match nbeDefEq fuel ctx depth true tmaj tf st4 with
                        | .err st5 => .err st5
                        | .ok false st5 => .ok major st5
                        | .ok true st5 =>
                          match nbeProofIrrel fuel ctx depth fab major st5 with
                          | .err st6 => .err st6
                          | .ok true st6 => .ok fab st6
                          | .ok false st6 => .ok major st6
            else .ok major st2
    | .eta rl cvj T cvT caps =>
      match nbeInferIO fuel ctx depth major st with
      | .err st1 => .err st1
      | .ok tm st1 =>
        match nbeWhnf fuel ctx depth tm st1 with
        | .err st2 => .err st2
        | .ok tmaj st2 =>
          let sp := hCollectAppSpineAcc tmaj []
          match hExprAsConst? sp.fn with
          | none => .ok major st2
          | some hd =>
            if keyEqArr hd.name T && Nat.beq sp.args.length caps.etaParams &&
                Nat.beq hd.levels.length cvT.levelParams.length &&
                Ix.Kernel.capsNeverZeroFO cvT.levelParams hd.levels caps &&
                (hTowerSlotsAll ctx T caps.etaFields || Ix.Kernel.hRecSlotsAll ctx T caps.etaFields) then
              let fabArgs := hEtaFabArgsE ctx T hd.levels sp.args major caps.etaFields
              let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) fabArgs
              if !HExpr.looseBVarsBounded 0 fab then .ok major st2
              else
                let ⟨majOk, st2m⟩ :=
                  if Nat.beq caps.etaFields 0 then ⟨true, st2⟩ else st2.wscopedS depth major
                if !majOk then .ok major st2m
                else
                  let ⟨wsOk, st2w⟩ := st2m.exprListWscopedS depth sp.args
                  if !wsOk then .ok major st2w
                  else
                    let ⟨subOk, st2s⟩ := st2w.exprListFvarLeavesSubS major sp.args
                    if !subOk then .ok major st2s
                    else
                      let ⟨ctorTy, st2a⟩ := nbeConstTyAtCtx ctx cvj hd.levels st2s
                      match nbeIotaCertsSpine fuel ctx depth false ctorTy [] fabArgs st2a with
                      | .err st3 => .err st3
                      | .ok false st3 => .ok major st3
                      | .ok true st3 =>
                        match nbeStructEtaCertWith fuel ctx depth fab major tmaj st3 with
                        | .err st4 => .err st4
                        | .ok true st4 => .ok fab st4
                        | .ok false st4 =>
                          if Nat.beq caps.etaFields 0 then
                            match nbeProofIrrel fuel ctx depth fab major st4 with
                            | .err st5 => .err st5
                            | .ok true st5 => .ok fab st5
                            | .ok false st5 => .ok major st5
                          else .ok major st4
            else .ok major st2
    | .andR rl cvj cnP =>
      match nbeInferIO fuel ctx depth major st with
      | .err st1 => .err st1
      | .ok tm st1 =>
        match nbeWhnf fuel ctx depth tm st1 with
        | .err st2 => .err st2
        | .ok tmaj st2 =>
          let sp := hCollectAppSpineAcc tmaj []
          match hExprAsConst? sp.fn with
          | none => .ok major st2
          | some hd =>
            if keyEqArr hd.name andName && Nat.beq sp.args.length cnP &&
                Nat.beq cvj.levelParams.length hd.levels.length &&
                hAndRescueSlots ctx rl.ctor cnP hd.levels then
              let fabArgs := sp.args ++ [HExpr.mkProj andName 0 major, HExpr.mkProj andName 1 major]
              let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) fabArgs
              if !HExpr.looseBVarsBounded 0 fab then .ok major st2
              else
                let ⟨majOk, st2m⟩ := st2.wscopedS depth major
                if !majOk then .ok major st2m
                else
                  let ⟨wsOk, st2w⟩ := st2m.exprListWscopedS depth sp.args
                  if !wsOk then .ok major st2w
                  else
                    let ⟨subOk, st2s⟩ := st2w.exprListFvarLeavesSubS major sp.args
                    if !subOk then .ok major st2s
                    else
                      let ⟨ctorTy, st2a⟩ := nbeConstTyAtCtx ctx cvj hd.levels st2s
                      match nbeIotaCertsSpine fuel ctx depth false ctorTy [] fabArgs st2a with
                      | .err st3 => .err st3
                      | .ok false st3 => .ok major st3
                      | .ok true st3 =>
                        match nbeInferIO fuel ctx depth fab st3 with
                        | .err st4 => .err st4
                        | .ok tf st4 =>
                          match nbeDefEq fuel ctx depth true tmaj tf st4 with
                          | .err st5 => .err st5
                          | .ok false st5 => .ok major st5
                          | .ok true st5 =>
                            match nbeProofIrrel fuel ctx depth fab major st5 with
                            | .err st6 => .err st6
                            | .ok true st6 => .ok fab st6
                            | .ok false st6 => .ok major st6
            else .ok major st2
termination_by structural fuel => fuel

/-- Certified structure-η check. -/
def nbeStructEtaCertWith :
    Nat → FinalHEnv .anon → Nat → HExpr .anon → HExpr .anon → HExpr .anon →
    NbEWorkerState → NbEBoolRes
  | 0, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, a, b, wtb, st =>
    match hStructEtaHead ctx a wtb with
    | none => .ok false st
    | some h =>
      match nbeIsEquivLvlList fuel h.us h.us' st with
      | .err st1 => .err st1
      | .ok false st1 => .ok false st1
      | .ok true st1 =>
        let ⟨indTy, st1a⟩ := nbeConstTyAtCtx ctx h.cvT h.us' st1
        match nbeIotaCertsSpine fuel ctx depth false indTy [] h.wArgs st1a with
        | .err st2 => .err st2
        | .ok false st2 => .ok false st2
        | .ok true st2 =>
          let projStep : NbEBoolRes :=
            if hTowerSlotsAll ctx h.T h.caps.etaFields then .ok true st2
            else nbeStructEtaProjCerts fuel ctx depth h.T h.us' h.wArgs b
              h.cvT.levelParams (List.range h.caps.etaFields) st2
          match projStep with
          | .err st3 => .err st3
          | .ok false st3 => .ok false st3
          | .ok true st3 =>
            match nbeDefEqList fuel ctx depth (h.aArgs.take h.caps.etaParams) h.wArgs st3 with
            | .err st4 => .err st4
            | .ok false st4 => .ok false st4
            | .ok true st4 =>
              nbeDefEqList fuel ctx depth (h.aArgs.drop h.caps.etaParams)
                (hEtaProjs ctx h.T h.us' h.wArgs b h.caps.etaFields) st4
termination_by structural fuel => fuel

/-- **Proof-Blanked Right-to-Left Spine Comparison (`nbeDefEqConstSpineMasked`):**
Walks reversed argument spines `asRev`/`bsRev` (`pos = 0` is rightmost arg `nArgs - 1`):
* **Pass 1 (`nbeDefEqMaskedNonProof`):** compares ONLY `1`-bit (non-proof) slots right-to-left!
  Any non-proof mismatch fails immediately without ever touching proof terms!
* **Pass 2 (`nbeDefEqMaskedProofs`):** verifies every `0`-bit (proof) slot via O(1) `hexprEqFO`
  → O(1) `hProofFastPair` → `nbeProofIrrel` → conservative `nbeDefEq`, producing an explicit
  `DefEq` derivation for every slot with zero deep proof-term defEq! -/
def nbeDefEqMaskedNonProof :
    Nat → FinalHEnv .anon → Nat → UInt32 → UInt32 → Nat →
    List (HExpr .anon) → List (HExpr .anon) → NbEWorkerState → NbEBoolRes
  | 0, _, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, npLo, npHi, argIdx, asRev, bsRev, st =>
    match asRev with
    | [] => match bsRev with | [] => .ok true st | _ :: _ => .ok false st
    | a :: as' =>
      match bsRev with
      | [] => .ok false st
      | b :: bs' =>
        if !npMaskShouldCompare npLo npHi argIdx then
          nbeDefEqMaskedNonProof fuel ctx depth npLo npHi (argIdx - 1) as' bs' st
        else if hexprEqFO a b then
          nbeDefEqMaskedNonProof fuel ctx depth npLo npHi (argIdx - 1) as' bs' st
        else
          match nbeDefEq fuel ctx depth true a b st with
          | .err st1 => .err st1
          | .ok false st1 => .ok false st1
          | .ok true st1 =>
            nbeDefEqMaskedNonProof fuel ctx depth npLo npHi (argIdx - 1) as' bs' st1
termination_by structural fuel => fuel

def nbeDefEqMaskedProofs :
    Nat → FinalHEnv .anon → Nat → UInt32 → UInt32 → Nat →
    List (HExpr .anon) → List (HExpr .anon) → NbEWorkerState → NbEBoolRes
  | 0, _, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, npLo, npHi, argIdx, asRev, bsRev, st =>
    match asRev with
    | [] => match bsRev with | [] => .ok true st | _ :: _ => .ok false st
    | a :: as' =>
      match bsRev with
      | [] => .ok false st
      | b :: bs' =>
        if npMaskShouldCompare npLo npHi argIdx then
          nbeDefEqMaskedProofs fuel ctx depth npLo npHi (argIdx - 1) as' bs' st
        else if hexprEqFO a b then
          nbeDefEqMaskedProofs fuel ctx depth npLo npHi (argIdx - 1) as' bs' st
        else if hHasNoLetFVar a && hHasNoLetFVar b && proofFastIsYesFO (hProofFastPair ctx a b) then
          nbeDefEqMaskedProofs fuel ctx depth npLo npHi (argIdx - 1) as' bs' st
        else
          match nbeProofIrrel fuel ctx depth a b st with
          | .err st1 => .err st1
          | .ok true st1 =>
            nbeDefEqMaskedProofs fuel ctx depth npLo npHi (argIdx - 1) as' bs' st1
          | .ok false st1 =>
            match nbeDefEq fuel ctx depth true a b st1 with
            | .err st2 => .err st2
            | .ok false st2 => .ok false st2
            | .ok true st2 =>
              nbeDefEqMaskedProofs fuel ctx depth npLo npHi (argIdx - 1) as' bs' st2
termination_by structural fuel => fuel

def nbeDefEqConstSpineMasked :
    Nat → FinalHEnv .anon → Nat → Key .anon → List Level →
    List (HExpr .anon) → List (HExpr .anon) → NbEWorkerState → NbEBoolRes
  | 0, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, headKey, us, asRev, bsRev, st =>
    match asRev with
    | [] =>
      match bsRev with
      | [] => .ok true st
      | _ :: _ => .ok false st
    | [a] =>
      match bsRev with
      | [b] =>
        if hexprEqFO a b then .ok true st
        else nbeDefEq fuel ctx depth true a b st
      | _ => .ok false st
    | _ :: _ :: _ =>
      let sr := nbeStripEqSuffix (asRev.length - 1) asRev bsRev
      match sr.remA with
      | [] =>
        match sr.remB with
        | [] => .ok true st
        | _ :: _ => .ok false st
      | [a] =>
        match sr.remB with
        | [b] => nbeDefEq fuel ctx depth true a b st
        | _ => .ok false st
      | _ :: _ :: _ =>
        let mr := nbeConstSpineMask ctx headKey us st
        if mr.isAll then
          nbeDefEqList fuel ctx depth sr.remA sr.remB mr.st
        else
          match nbeDefEqMaskedNonProof fuel ctx depth (mr.lo ||| (0 : UInt32)) (mr.hi ||| (0 : UInt32)) sr.remIdx sr.remA sr.remB mr.st with
          | .err st2 => .err st2
          | .ok false st2 => .ok false st2
          | .ok true st2 =>
            nbeDefEqMaskedProofs fuel ctx depth (mr.lo ||| (0 : UInt32)) (mr.hi ||| (0 : UInt32)) sr.remIdx sr.remA sr.remB st2
termination_by structural fuel => fuel

/-- Core definitional equality on already-`whnfCore`'d `(a', b')`. -/
def nbeDefEqCore :
    Nat → FinalHEnv .anon → Nat → Bool → HExpr .anon → HExpr .anon → NbEWorkerState → NbEBoolRes
  | 0, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, pi, a', b', st =>
    if hexprEqFO a' b' then .ok true st
    else
      let k := HExpr.clampDepthPair depth a' b'
      if Nat.blt k depth then nbeDefEqCore fuel ctx k pi a' b' st
      else
        let piRes : ProofFastResult :=
          if pi && !hExprQuickPair a' b' then
            if hHasNoLetFVar a' && hHasNoLetFVar b' then hProofFastPair ctx a' b' else .slow
          else .no
        match (if proofFastIsYesFO piRes then NbEBoolRes.ok true st
               else if proofFastIsNoFO piRes then .ok false st
               else nbePropIrrel fuel ctx depth a' b' st) with
        | .err st1 => .err st1
        | .ok true st1 => .ok true st1
        | .ok false st1 =>
          let redL : NbEOptRes :=
            if hIsNatRedCandidate a' && (Nat.beq (HExpr.fvarBound a') 0 || !hHasNoLetFVar a') then
              nbeReduceNat fuel ctx depth a' st1
            else .ok none st1
          match redL with
          | .err st2 => .err st2
          | .ok (some a₂) st2 =>
            if hExprIsLit a₂ then nbeDefEqCore fuel ctx depth true a₂ b' st2
            else
              match nbeWhnfCore fuel ctx true depth a₂ st2 with
              | .err st3 => .err st3
              | .ok a₂' st3 => nbeDefEqCore fuel ctx depth true a₂' b' st3
          | .ok none st2 =>
            let redR : NbEOptRes :=
              if hIsNatRedCandidate b' && (Nat.beq (HExpr.fvarBound b') 0 || !hHasNoLetFVar b') then
                nbeReduceNat fuel ctx depth b' st2
              else .ok none st2
            match redR with
            | .err st3 => .err st3
            | .ok (some b₂) st3 =>
              if hExprIsLit b₂ then nbeDefEqCore fuel ctx depth true a' b₂ st3
              else
                match nbeWhnfCore fuel ctx true depth b₂ st3 with
                | .err st4 => .err st4
                | .ok b₂' st4 => nbeDefEqCore fuel ctx depth true a' b₂' st4
            | .ok none st3 =>
              let offStep : NbEBoolRes :=
                if hHasNoLetFVar a' && hHasNoLetFVar b' then
                  match hMatchNatOffsetPair a' b' with
                  | .none => .ok false st3
                  | .eq ba bb needsAdd =>
                    if ctx.hasNat && (!needsAdd || hNatAddTyOk ctx) then
                      nbeDefEq fuel ctx depth true ba bb st3
                    else .ok false st3
                  | .zeroL ba =>
                    if ctx.hasNat && hNatAddTyOk ctx then nbeDefEq fuel ctx depth true ba b' st3
                    else .ok false st3
                  | .zeroR bb =>
                    if ctx.hasNat && hNatAddTyOk ctx then nbeDefEq fuel ctx depth true a' bb st3
                    else .ok false st3
                else .ok false st3
              match offStep with
              | .err st4 => .err st4
              | .ok true st4 => .ok true st4
              | .ok false st4 =>
                -- Lazy `let` zeta handling (same-head congruence BEFORE unfolding; higher-idx first!)
                match nbeLetHead? st4.lets a', nbeLetHead? st4.lets b' with
                | some la, some lb =>
                  if Nat.beq la.idx lb.idx then
                    let sameLetStep : NbEBoolRes :=
                      match hSameHeadMatch a' b' with
                      | .fvarEq as bs => nbeDefEqList fuel ctx depth as bs st4
                      | _ => .ok false st4
                    match sameLetStep with
                    | .err st5 => .err st5
                    | .ok true st5 => .ok true st5
                    | .ok false st5 =>
                      let ⟨ua, st5a⟩ := nbeApplyHeadVal la.val a' st5
                      let ⟨ub, st5b⟩ := nbeApplyHeadVal lb.val b' st5a
                      nbeDefEq fuel ctx depth true ua ub st5b
                  else if Nat.blt lb.idx la.idx then
                    let ⟨ua, st4a⟩ := nbeApplyHeadVal la.val a' st4
                    nbeDefEq fuel ctx depth true ua b' st4a
                  else
                    let ⟨ub, st4a⟩ := nbeApplyHeadVal lb.val b' st4
                    nbeDefEq fuel ctx depth true a' ub st4a
                | some la, none =>
                  let ⟨ua, st4a⟩ := nbeApplyHeadVal la.val a' st4
                  nbeDefEq fuel ctx depth true ua b' st4a
                | none, some lb =>
                  let ⟨ub, st4a⟩ := nbeApplyHeadVal lb.val b' st4
                  nbeDefEq fuel ctx depth true a' ub st4a
                | none, none =>
                  -- Standard lazy delta with Proof-Blanked same-head regular congruence
                  match nbeUnfoldInfo ctx a' with
                  | some infoA =>
                    match nbeUnfoldInfo ctx b' with
                    | some infoB =>
                      if reducibilityHintLtFO infoB.hint infoA.hint then
                        let ⟨ua, st4a⟩ := nbeApplyUnfoldInfo infoA a' st4
                        nbeDefEq fuel ctx depth true ua b' st4a
                      else if reducibilityHintLtFO infoA.hint infoB.hint then
                        let ⟨ub, st4a⟩ := nbeApplyUnfoldInfo infoB b' st4
                        nbeDefEq fuel ctx depth true a' ub st4a
                      else if reducibilityHintSameRegularFO infoA.hint infoB.hint &&
                          keyEqArr infoA.key infoB.key then
                        let sameHeadStep : NbEBoolRes :=
                          match hSameHeadMatch a' b' with
                          | .constEq us us' asRev bsRev =>
                            match nbeIsEquivLvlList fuel us us' st4 with
                            | .err st4a => .ok false st4a
                            | .ok true st4a =>
                              nbeDefEqConstSpineMasked fuel ctx depth infoA.key us asRev bsRev st4a
                            | .ok false st4a => .ok false st4a
                          | .fvarEq _ _ => .ok false st4
                          | .none => .ok false st4
                        match sameHeadStep with
                        | .err st5 => .err st5
                        | .ok true st5 => .ok true st5
                        | .ok false st5 =>
                          let ⟨ua, st5a⟩ := nbeApplyUnfoldInfo infoA a' st5
                          let ⟨ub, st5b⟩ := nbeApplyUnfoldInfo infoB b' st5a
                          nbeDefEq fuel ctx depth true ua ub st5b
                      else
                        let ⟨ua, st4a⟩ := nbeApplyUnfoldInfo infoA a' st4
                        let ⟨ub, st4b⟩ := nbeApplyUnfoldInfo infoB b' st4a
                        nbeDefEq fuel ctx depth true ua ub st4b
                    | none =>
                      if hHeadIsProj b' then
                        match nbeWhnfCore fuel ctx false depth b' st4 with
                        | .err st5 => .err st5
                        | .ok b₂ st5 =>
                          if !hexprEqFO b₂ b' then nbeDefEq fuel ctx depth true a' b₂ st5
                          else
                            let ⟨ua, st5a⟩ := nbeApplyUnfoldInfo infoA a' st5
                            nbeDefEq fuel ctx depth true ua b' st5a
                      else
                        let ⟨ua, st4a⟩ := nbeApplyUnfoldInfo infoA a' st4
                        nbeDefEq fuel ctx depth true ua b' st4a
                  | none =>
                    match nbeUnfoldInfo ctx b' with
                    | some infoB =>
                      if hHeadIsProj a' then
                        match nbeWhnfCore fuel ctx false depth a' st4 with
                        | .err st5 => .err st5
                        | .ok a₂ st5 =>
                          if !hexprEqFO a₂ a' then nbeDefEq fuel ctx depth true a₂ b' st5
                          else
                            let ⟨ub, st5a⟩ := nbeApplyUnfoldInfo infoB b' st5
                            nbeDefEq fuel ctx depth true a' ub st5a
                      else
                        let ⟨ub, st4a⟩ := nbeApplyUnfoldInfo infoB b' st4
                        nbeDefEq fuel ctx depth true a' ub st4a
                    | none =>
                      let hpA := hHeadIsProj a'
                      let hpB := hHeadIsProj b'
                      if !hpA && !hpB then
                        nbeDefEqStuck fuel ctx depth a' b' st4
                      else
                        let projPairRes : NbEBoolRes :=
                          if hpA && hpB then
                            let spA := hCollectAppSpineRev a'
                            let spB := hCollectAppSpineRev b'
                            match spA.fn, spB.fn with
                            | .proj _ _ s₁ i₁ e₁, .proj _ _ s₂ i₂ e₂ =>
                              if keyEqArr s₁ s₂ && Nat.beq i₁ i₂ &&
                                  Nat.beq spA.argsRev.length spB.argsRev.length then
                                match nbeDefEq fuel ctx depth true e₁ e₂ st4 with
                                | .err st5 => .err st5
                                | .ok false st5 => .ok false st5
                                | .ok true st5 =>
                                  match spA.argsRev with
                                  | [] => .ok true st5
                                  | _ :: _ =>
                                    nbeDefEqList fuel ctx depth spA.argsRev spB.argsRev st5
                              else .ok false st4
                            | _, _ => .ok false st4
                          else .ok false st4
                        match projPairRes with
                        | .err st5 => .err st5
                        | .ok true st5 => .ok true st5
                        | .ok false st5 =>
                          let fullA : NbEExprRes :=
                            if hpA then nbeWhnfCore fuel ctx false depth a' st5 else .ok a' st5
                          match fullA with
                          | .err st6 => .err st6
                          | .ok a₂ st6 =>
                            let fullB : NbEExprRes :=
                              if hpB then nbeWhnfCore fuel ctx false depth b' st6 else .ok b' st6
                            match fullB with
                            | .err st7 => .err st7
                            | .ok b₂ st7 =>
                              if hexprEqFO a₂ a' && hexprEqFO b₂ b' then
                                nbeDefEqStuck fuel ctx depth a' b' st7
                              else nbeDefEqCore fuel ctx depth true a₂ b₂ st7
termination_by structural fuel => fuel

/-- Internal non-caching `whnfCore` body (β / ι / proj; keeps lazy `let` fvars unexpanded!). -/
def nbeWhnfCoreStep :
    Nat → FinalHEnv .anon → Bool → Nat → HExpr .anon → NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, st => .err st
  | fuel + 1, ctx, cheap, depth, e, st =>
    match e with
    | .sort _ _ _ | .fvar _ _ _ _ | .forallE _ _ _ _ _ | .lam _ _ _ _ _
    | .const _ _ _ _ | .lit _ _ _ => .ok e st
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err st
    | .app _ _ _ _ =>
      let k := HExpr.clampDepth depth e
      if Nat.blt k depth then
        match nbeWhnfCoreStep fuel ctx cheap k e st with
        | .ok out st1 => if HExpr.fvarBoundLe k out then .ok out st1 else .err st1
        | .err st1 => .err st1
      else
        let sp := hCollectAppSpineArr e
        match sp.fn with
        | .lam _ _ _ _ _ =>
          if Nat.beq (HExpr.bvarBound e) 0 then
            let bp := hPeelBetaNeverArr sp.fn sp.argsRev.size
            let rem := sp.argsRev.size - bp.consumed
            if Nat.beq rem 0 then
              let ⟨e', st1⟩ := st.instArrRevRangeS bp.expr sp.argsRev 0 bp.consumed 0
              if hExprIsLam e' then .ok e' st1
              else if hExprNeedsWhnfCore e' then nbeWhnfCoreStep fuel ctx cheap depth e' st1
              else .ok e' st1
            else if hExprIsLam bp.expr then
              let subsRev := hArrSliceToList sp.argsRev rem bp.consumed
              let rest := hArrRevDropFwdToList sp.argsRev bp.consumed
              nbeWhnfBetaSpine fuel ctx cheap depth bp.expr subsRev rest st
            else
              let ⟨h', st1⟩ := st.instArrRevRangeS bp.expr sp.argsRev rem bp.consumed 0
              let ⟨e', st2⟩ := st1.mkAppNArrRevDropS h' sp.argsRev bp.consumed
              if hExprNeedsWhnfCore e' then nbeWhnfCoreStep fuel ctx cheap depth e' st2
              else .ok e' st2
          else nbeWhnfBetaSpine fuel ctx cheap depth sp.fn [] (hArrRevToList sp.argsRev) st
        | .const _ _ n us =>
          match hRecHeadArr ctx n us sp.argsRev with
          | none => .ok e st
          | some h =>
            match nbeIotaRec fuel ctx depth h st with
            | .err st1 => .err st1
            | .ok none st1 => .ok e st1
            | .ok (some r) st1 =>
              let need := h.majorIdx + 1
              if Nat.beq sp.argsRev.size need then
                if hExprNeedsWhnfCore r then nbeWhnfCore fuel ctx cheap depth r st1 else .ok r st1
              else
                let ⟨e', st2⟩ := st1.mkAppNArrRevDropS r sp.argsRev need
                nbeWhnfCore fuel ctx cheap depth e' st2
        | .proj _ _ _ _ _ =>
          match nbeWhnfCore fuel ctx cheap depth sp.fn st with
          | .err st1 => .err st1
          | .ok fn' st1 =>
            if hexprEqFO fn' sp.fn then .ok e st1
            else match hClassifyProjHead fn' sp.argsRev.toList with
            | .beta lamFn bArgs =>
              if Nat.beq (HExpr.bvarBound e) 0 then
                let bp := hPeelBetaNever lamFn [] bArgs
                match bp.rest with
                | [] =>
                  let ⟨e', st2⟩ := st1.instListClosedS bp.expr bp.subsRev 0
                  if hExprIsLam e' then .ok e' st2
                  else if hExprNeedsWhnfCore e' then nbeWhnfCoreStep fuel ctx cheap depth e' st2
                  else .ok e' st2
                | _ :: _ =>
                  if hExprIsLam bp.expr then
                    nbeWhnfBetaSpine fuel ctx cheap depth bp.expr bp.subsRev bp.rest st1
                  else
                    let ⟨h', st2⟩ := st1.instListClosedS bp.expr bp.subsRev 0
                    let ⟨e', st3⟩ := st2.mkAppNS h' bp.rest
                    if hExprNeedsWhnfCore e' then nbeWhnfCoreStep fuel ctx cheap depth e' st3
                    else .ok e' st3
              else nbeWhnfBetaSpine fuel ctx cheap depth lamFn [] bArgs st1
            | .constSpine n us cArgsRev =>
              match hRecHead ctx n us cArgsRev with
              | none =>
                let ⟨e', st2⟩ := st1.mkAppNArrRevS fn' sp.argsRev
                .ok e' st2
              | some h =>
                match nbeIotaRec fuel ctx depth h st1 with
                | .err st2 => .err st2
                | .ok none st2 =>
                  let ⟨e', st3⟩ := st2.mkAppNArrRevS fn' sp.argsRev
                  .ok e' st3
                | .ok (some r) st2 =>
                  let need := h.majorIdx + 1
                  if Nat.beq cArgsRev.length need then
                    if hExprNeedsWhnfCore r then nbeWhnfCore fuel ctx cheap depth r st2 else .ok r st2
                  else
                    let ⟨e', st3⟩ := st2.mkAppNS r ((hListRevFast cArgsRev).drop need)
                    nbeWhnfCoreStep fuel ctx cheap depth e' st3
            | .stuck =>
              let ⟨e', st2⟩ := st1.mkAppNArrRevS fn' sp.argsRev
              .ok e' st2
        | .fvar _ _ _ _ | .sort _ _ _ | .forallE _ _ _ _ _ | .lit _ _ _ | .app _ _ _ _ =>
          .ok e st
        | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err st
    | .proj _ _ sn i pe =>
      let k := HExpr.clampDepth depth e
      if Nat.blt k depth then
        match nbeWhnfCoreStep fuel ctx cheap k e st with
        | .ok out st1 => if HExpr.fvarBoundLe k out then .ok out st1 else .err st1
        | .err st1 => .err st1
      else
        let scrutStep : NbEExprRes :=
          if cheap then nbeWhnfCore fuel ctx true depth pe st
          else nbeWhnf fuel ctx depth pe st
        match scrutStep with
        | .err st1 => .err st1
        | .ok e₀ st1 =>
          let litStep : NbEExprRes :=
            if cheap then .ok e₀ st1
            else
              match hExprAsStrLit? e₀ with
              | some s =>
                let (step, st1a) := nbeStrLitWhnfStep ctx s st1
                match step with
                | .cont eStr' => nbeWhnf fuel ctx depth eStr' st1a
                | .done eStr => .ok eStr st1a
              | none => .ok e₀ st1
          match litStep with
          | .err st2 => .err st2
          | .ok e' st2 =>
            match ctx.findProj? sn i with
            | none => .ok e st2
            | some entry =>
              let sp := hCollectAppSpineArr e'
              match hExprAsConst? sp.fn with
              | none => .ok e st2
              | some hd =>
                if keyEqArr hd.name entry.ctor && Nat.blt i entry.numFields &&
                    Nat.beq sp.argsRev.size (entry.numParams + entry.numFields) &&
                    Nat.beq hd.levels.length entry.levelParams.length &&
                    entry.fireOk hd.levels then
                  match ctx.find? hd.name with
                  | some (.ctorInfo cvC nP nF _ snFlag) =>
                    let ctorArity := entry.numParams + entry.numFields
                    let okicStep : NbEBoolRes :=
                      if snFlag && Nat.beq (nP + nF) ctorArity then .ok true st2
                      else
                        let ⟨ctorTyInst, st2a⟩ := nbeConstTyAtCtx ctx cvC hd.levels st2
                        if hSlotsNever ctorTyInst ctorArity then .ok true st2a
                        else nbeIotaCertsSpine fuel ctx depth true ctorTyInst []
                          (hArrRevToList sp.argsRev) st2a
                    match okicStep with
                    | .err st3 => .err st3
                    | .ok true st3 =>
                      let projOut := sp.argsRev.getD (entry.numFields - 1 - i) HExpr.dummy
                      if hExprNeedsWhnfCore projOut then nbeWhnfCore fuel ctx cheap depth projOut st3
                      else .ok projOut st3
                    | .ok false st3 => .ok e st3
                  | _ => .ok e st2
                else .ok e st2
termination_by structural fuel => fuel

/-- Top-level epoch-cached `whnfCore`. -/
def nbeWhnfCore :
    Nat → FinalHEnv .anon → Bool → Nat → HExpr .anon → NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, st => .err st
  | fuel + 1, ctx, cheap, depth, e, st =>
    match e with
    | .sort _ _ _ | .fvar _ _ _ _ | .forallE _ _ _ _ _ | .lam _ _ _ _ _
    | .const _ _ _ _ | .lit _ _ _ => .ok e st
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err st
    | .app _ _ _ _ =>
      let canStep : Bool :=
        match hGetAppFn e with
        | .lam _ _ _ _ _ | .proj _ _ _ _ _ | .letE _ _ _ _ _ _ | .bvar _ _ _ => true
        | .const _ _ n _ =>
          match ctx.find? n with
          | some (.recInfo _ mI _ _ _) => Nat.ble (mI + 1) (hNumArgs e)
          | _ => false
        | _ => false
      if !canStep then .ok e st
      else
        let effCheap := cheap && hHeadIsProj e
        let k := HExpr.fvarBound e
        if hHasNoLetFVar e && Nat.ble k depth then
          let hit? : Option (HExpr .anon) :=
            match st.whnfCoreC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
            | some hit => some hit
            | none =>
              if effCheap then st.whnfCoreCheapC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
              else none
          match hit? with
          | some hit => .ok hit st
          | none =>
            match nbeWhnfCoreStep fuel ctx effCheap k e st with
            | .err st1 => .err st1
            | .ok out st1 =>
              if hHasNoLetFVar out && HExpr.fvarBoundLe k out then
                if effCheap then .ok out (st1.setWhnfCoreCheap e out k)
                else if hexprEqFO e out then .ok out st1
                else .ok out (st1.setWhnfCore e out k)
              else if HExpr.fvarBoundLe k out then .ok out st1
              else .err st1
        else if !hHasNoLetFVar e then
          let hit? : Option (HExpr .anon) :=
            match st.whnfCoreC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
            | some hit => some hit
            | none =>
              if effCheap then st.whnfCoreCheapC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
              else none
          match hit? with
          | some hit => .ok hit st
          | none =>
            match nbeWhnfCoreStep fuel ctx effCheap depth e st with
            | .err st1 => .err st1
            | .ok out st1 =>
              if effCheap then .ok out (st1.setWhnfCoreCheap e out depth)
              else if hexprEqFO e out then .ok out st1
              else .ok out (st1.setWhnfCore e out depth)
        else nbeWhnfCoreStep fuel ctx effCheap depth e st
    | .proj _ _ _ _ _ =>
      let k := HExpr.fvarBound e
      if hHasNoLetFVar e && Nat.ble k depth then
        let hit? : Option (HExpr .anon) :=
          match st.whnfCoreC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some hit => some hit
          | none =>
            if cheap then st.whnfCoreCheapC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
            else none
        match hit? with
        | some hit => .ok hit st
        | none =>
          match nbeWhnfCoreStep fuel ctx cheap k e st with
          | .err st1 => .err st1
          | .ok out st1 =>
            if hHasNoLetFVar out && HExpr.fvarBoundLe k out then
              if cheap then .ok out (st1.setWhnfCoreCheap e out k)
              else .ok out (st1.setWhnfCore e out k)
            else if HExpr.fvarBoundLe k out then .ok out st1
            else .err st1
      else if !hHasNoLetFVar e then
        let hit? : Option (HExpr .anon) :=
          match st.whnfCoreC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some hit => some hit
          | none =>
            if cheap then st.whnfCoreCheapC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
            else none
        match hit? with
        | some hit => .ok hit st
        | none =>
          match nbeWhnfCoreStep fuel ctx cheap depth e st with
          | .err st1 => .err st1
          | .ok out st1 =>
            if cheap then .ok out (st1.setWhnfCoreCheap e out depth)
            else .ok out (st1.setWhnfCore e out depth)
      else nbeWhnfCoreStep fuel ctx cheap depth e st
termination_by structural fuel => fuel

/-- Epoch-cached IO-grade type inference (`inferIO`), supporting lazy `let` fvars (`idx ≥ 32768`). -/
def nbeInferIO : Nat → FinalHEnv .anon → Nat → HExpr .anon → NbEWorkerState → NbEExprRes
  | 0, _, _, _, st => .err st
  | fuel + 1, ctx, depth, e, st =>
    match e with
    | .sort _ _ u => .ok (HExpr.mkSort (.succ u)) st
    | .fvar _ _ idx ty =>
      if Nat.blt idx depth then .ok ty st
      else if st.lets.checkLetFVar idx depth ty then .ok ty st
      else .err st
    | .const _ _ n us =>
      match ctx.findSlot? n with
      | none => .err st
      | some (slot, ci) =>
        if ci.isTowerEntry then .err st
        else
          let cv := ci.toConstantVal
          if Nat.beq us.length cv.levelParams.length then
            let ⟨ty, st1⟩ := nbeConstTyAt slot cv us st
            .ok ty st1
          else .err st
    | .lit _ _ (.natVal _) => if ctx.hasNat then .ok (HExpr.mkConst natName []) st else .err st
    | .lit _ _ (.strVal _) => if ctx.hasStr then .ok (HExpr.mkConst stringName []) st else .err st
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err st
    | .forallE _ _ _ _ _ | .lam _ _ _ _ _ | .app _ _ _ _ | .proj _ _ _ _ _ =>
      let k := HExpr.fvarBound e
      if hHasNoLetFVar e && Nat.ble k depth then
        match st.inferIOC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match st.inferC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some hit => .ok hit st
          | none =>
            match nbeInferIOStep fuel ctx k e st with
            | .err st1 => .err st1
            | .ok out st1 =>
              if hHasNoLetFVar out && HExpr.fvarBoundLe k out then
                .ok out (st1.setInferIO e out k)
              else if HExpr.fvarBoundLe k out then .ok out st1
              else .err st1
      else if !hHasNoLetFVar e then
        match st.inferIOC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match nbeInferIOStep fuel ctx depth e st with
          | .err st1 => .err st1
          | .ok out st1 => .ok out (st1.setInferIO e out depth)
      else nbeInferIOStep fuel ctx depth e st
termination_by structural fuel => fuel

def nbeInferIOStep : Nat → FinalHEnv .anon → Nat → HExpr .anon → NbEWorkerState → NbEExprRes
  | 0, _, _, _, st => .err st
  | fuel + 1, ctx, depth, e, st =>
    match e with
    | .forallE _ _ ty body mb =>
      if !Nat.blt depth nbeLetFVarBase then .err st
      else
        match nbeInferIO fuel ctx depth ty st with
        | .err st1 => .err st1
        | .ok sty st1 =>
          match nbeWhnf fuel ctx depth sty st1 with
          | .err st2 => .err st2
          | .ok wty st2 =>
            match hExprAsSort? wty with
            | none => .err st2
            | some u =>
              let ⟨fv, st2a⟩ := st2.internFVarS depth ty
              match nbeInferIOForallTele fuel ctx (depth + 1) body [fv] st2a with
              | .err st3 => .err st3
              | .ok v pv st3 =>
                if pwEqFO pv mb.pw then .ok (HExpr.mkSort (.imax u v)) st3
                else .err st3
    | .lam _ _ ty body mb =>
      if Nat.beq (HExpr.bvarBound e) 0 && Nat.ble (HExpr.fvarBound e) depth then
        nbeInferIOLamTele fuel ctx depth 0 e [] st
      else if !Nat.blt depth nbeLetFVarBase then .err st
      else
        let ⟨fv, st00⟩ := st.internFVarS depth ty
        let ⟨bOpen, st0⟩ := st00.inst1S body fv 0
        match nbeInferIO fuel ctx (depth + 1) bOpen st0 with
        | .err st1 => .err st1
        | .ok bt st1 =>
          match nbeLamPw st1.lets body with
          | some pwI =>
            if pwEqFO mb.pw pwI then
              let ⟨bAbs, st2⟩ := st1.abstract1S bt depth 0
              let ⟨res, st3⟩ := st2.internForallES ty bAbs mb
              .ok res st3
            else .err st1
          | none =>
            match (if hHasNoLetFVar bt then hTypeSortPW ctx bt else none) with
            | some pw =>
              if pwEqFO pw mb.pw then
                let ⟨bAbs, st2⟩ := st1.abstract1S bt depth 0
                let ⟨res, st3⟩ := st2.internForallES ty bAbs mb
                .ok res st3
              else .err st1
            | none =>
              match nbeInferIO fuel ctx (depth + 1) bt st1 with
              | .err st2 => .err st2
              | .ok btt st2 =>
                match nbeWhnf fuel ctx (depth + 1) btt st2 with
                | .err st3 => .err st3
                | .ok wb st3 =>
                  match hExprAsSort? wb with
                  | none => .err st3
                  | some vb =>
                    if pwEqFO (Level.zeronessOf vb) mb.pw then
                      let ⟨bAbs, st4⟩ := st3.abstract1S bt depth 0
                      let ⟨res, st5⟩ := st4.internForallES ty bAbs mb
                      .ok res st5
                    else .err st3
    | .app _ _ _ _ =>
      let sp := hCollectAppSpineAcc e []
      match nbeInferIO fuel ctx depth sp.fn st with
      | .err st1 => .err st1
      | .ok tf st1 => nbeInferIOAppSpine fuel ctx depth tf [] sp.args st1
    | .proj _ _ sn i pe =>
      match nbeInferIO fuel ctx depth pe st with
      | .err st1 => .err st1
      | .ok tpe st1 =>
        match nbeWhnf fuel ctx depth tpe st1 with
        | .err st2 => .err st2
        | .ok te st2 =>
          let sp := hCollectAppSpineRev te
          match hExprAsConst? sp.fn with
          | none => .err st2
          | some hd =>
            match ctx.findProj? hd.name i with
            | some entry =>
              if keyEqArr hd.name sn && Nat.beq sp.argsRev.length entry.numParams &&
                  Nat.beq hd.levels.length entry.levelParams.length &&
                  entry.fireOk hd.levels then
                nbeProjEntryTypeAtClosedRevS entry hd.levels sp.argsRev pe st2
              else .err st2
            | none => .err st2
    | _ => nbeInferIO fuel ctx depth e st
termination_by structural fuel => fuel

def nbeStructUnitCert :
    Nat → FinalHEnv .anon → Nat → HExpr .anon → HExpr .anon → NbEWorkerState → NbEBoolRes
  | 0, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, a, b, st =>
    match nbeInferIO fuel ctx depth a st with
    | .err st1 => .err st1
    | .ok ta st1 =>
      match nbeWhnf fuel ctx depth ta st1 with
      | .err st2 => .err st2
      | .ok wta st2 =>
        match hStructUnitHead ctx wta with
        | none => .ok false st2
        | some h =>
          match nbeInferIO fuel ctx depth b st2 with
          | .err st3 => .err st3
          | .ok tb st3 =>
            match nbeWhnf fuel ctx depth tb st3 with
            | .err st4 => .err st4
            | .ok wtb st4 =>
              match nbeDefEq fuel ctx depth true wta wtb st4 with
              | .err st5 => .err st5
              | .ok false st5 => .ok false st5
              | .ok true st5 =>
                let ⟨indTy, st5a⟩ := nbeConstTyAtCtx ctx h.cvT h.us' st5
                nbeIotaCertsSpine fuel ctx depth false indTy [] h.wArgs st5a
termination_by structural fuel => fuel

/-- Certified proof-irrelevance + `PUnit` irrelevance (with O(1) `hProofFastPair` & `hIsNeverProofFast`!). -/
def nbeProofIrrel :
    Nat → FinalHEnv .anon → Nat → HExpr .anon → HExpr .anon → NbEWorkerState → NbEBoolRes
  | 0, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, a, b, st =>
    if hHasNoLetFVar a && hHasNoLetFVar b && proofFastIsYesFO (hProofFastPair ctx a b) then .ok true st
    else if !ctx.hasPUnit && (hIsNeverProofFast ctx a || hIsNeverProofFast ctx b) then .ok false st
    else
      match nbeInferIO fuel ctx depth a st with
      | .err st1 => .err st1
      | .ok ta st1 =>
        match nbeWhnf fuel ctx depth ta st1 with
        | .err st2 => .err st2
        | .ok wta st2 =>
          if hIsUnitLikeTy ctx wta then
            match nbeInferIO fuel ctx depth b st2 with
            | .err st3 => .err st3
            | .ok tb st3 =>
              match nbeWhnf fuel ctx depth tb st3 with
              | .err st4 => .err st4
              | .ok wtb st4 => .ok (hIsUnitLikeTy ctx wtb) st4
          else if hIsNeverProofFast ctx a || hIsNeverProofFast ctx b then .ok false st2
          else
            let maybePropA : Bool :=
              match hTypeSortPW ctx ta with
              | some pw => pwIsPropFO pw
              | none => true
            if !maybePropA then .ok false st2
            else
              match nbeInferIO fuel ctx depth ta st2 with
              | .err st3 => .err st3
              | .ok tta st3 =>
                match nbeWhnf fuel ctx depth tta st3 with
                | .err st4 => .err st4
                | .ok wa st4 =>
                  match hExprAsSort? wa with
                  | none => .ok false st4
                  | some uT =>
                    if Level.isAlwaysZero uT then
                      match nbeInferIO fuel ctx depth b st4 with
                      | .err st5 => .err st5
                      | .ok tb st5 =>
                        let maybePropB : Bool :=
                          match hTypeSortPW ctx tb with
                          | some pw => pwIsPropFO pw
                          | none => true
                        if !maybePropB then .ok false st5
                        else
                          match nbeInferIO fuel ctx depth tb st5 with
                          | .err st6 => .err st6
                          | .ok ttb st6 =>
                            match nbeWhnf fuel ctx depth ttb st6 with
                            | .err st7 => .err st7
                            | .ok wb st7 =>
                              match hExprAsSort? wb with
                              | none => .ok false st7
                              | some vT => .ok (Level.isAlwaysZero vT) st7
                    else .ok false st4
termination_by structural fuel => fuel

/-- `Prop`-only irrelevance slow path (guarded by O(1) `hIsNeverProofFast`!). -/
def nbePropIrrel :
    Nat → FinalHEnv .anon → Nat → HExpr .anon → HExpr .anon → NbEWorkerState → NbEBoolRes
  | 0, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, a, b, st =>
    if hIsNeverProofFast ctx a || hIsNeverProofFast ctx b then .ok false st
    else
      match nbeInferIO fuel ctx depth a st with
      | .err st1 => .err st1
      | .ok ta st1 =>
        let maybePropA : Bool :=
          match hTypeSortPW ctx ta with
          | some pw => pwIsPropFO pw
          | none => true
        if !maybePropA then .ok false st1
        else
          match nbeInferIO fuel ctx depth ta st1 with
          | .err st2 => .err st2
          | .ok tta st2 =>
            match nbeWhnf fuel ctx depth tta st2 with
            | .err st3 => .err st3
            | .ok wa st3 =>
              match hExprAsSort? wa with
              | none => .ok false st3
              | some uT =>
                if Level.isAlwaysZero uT then
                  match nbeInferIO fuel ctx depth b st3 with
                  | .err st4 => .err st4
                  | .ok tb st4 =>
                    let maybePropB : Bool :=
                      match hTypeSortPW ctx tb with
                      | some pw => pwIsPropFO pw
                      | none => true
                    if !maybePropB then .ok false st4
                    else
                      match nbeInferIO fuel ctx depth tb st4 with
                      | .err st5 => .err st5
                      | .ok ttb st5 =>
                        match nbeWhnf fuel ctx depth ttb st5 with
                        | .err st6 => .err st6
                        | .ok wb st6 =>
                          match hExprAsSort? wb with
                          | none => .ok false st6
                          | some vT => .ok (Level.isAlwaysZero vT) st6
                else .ok false st3
termination_by structural fuel => fuel

def nbeStuckIrrel :
    Nat → FinalHEnv .anon → Nat → HExpr .anon → HExpr .anon → NbEWorkerState → NbEBoolRes
  | 0, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, a, b, st =>
    let tryEtaL : NbEBoolRes :=
      if hEtaCtorShape ctx a then
        match nbeInferIO fuel ctx depth b st with
        | .err st1 => .err st1
        | .ok tb st1 =>
          match nbeWhnf fuel ctx depth tb st1 with
          | .err st2 => .err st2
          | .ok wtb st2 => nbeStructEtaCertWith fuel ctx depth a b wtb st2
      else .ok false st
    match tryEtaL with
    | .err st1 => .err st1
    | .ok true st1 => .ok true st1
    | .ok false st1 =>
      let tryEtaR : NbEBoolRes :=
        if hEtaCtorShape ctx b then
          match nbeInferIO fuel ctx depth a st1 with
          | .err st2 => .err st2
          | .ok ta st2 =>
            match nbeWhnf fuel ctx depth ta st2 with
            | .err st3 => .err st3
            | .ok wta st3 => nbeStructEtaCertWith fuel ctx depth b a wta st3
        else .ok false st1
      match tryEtaR with
      | .err st2 => .err st2
      | .ok true st2 => .ok true st2
      | .ok false st2 =>
        match nbeStructUnitCert fuel ctx depth a b st2 with
        | .err st3 => .err st3
        | .ok true st3 => .ok true st3
        | .ok false st3 => nbeProofIrrel fuel ctx depth a b st3
termination_by structural fuel => fuel

/-- Stuck structural definitional equality with Proof-Blanked masked constant spines! -/
def nbeDefEqStuck :
    Nat → FinalHEnv .anon → Nat → HExpr .anon → HExpr .anon → NbEWorkerState → NbEBoolRes
  | 0, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, a', b', st =>
    match hClassifyStuck a' b' with
    | .okTrue => .ok true st
    | .okFalse => .ok false st
    | .eqLevel u v => nbeIsEquivLvl fuel u v st
    | .eqConst us us' =>
      match nbeIsEquivLvlList fuel us us' st with
      | .err st1 => .err st1
      | .ok true st1 => .ok true st1
      | .ok false st1 => nbeStuckIrrel fuel ctx depth a' b' st1
    | .defeqPair x y => nbeDefEq fuel ctx depth true x y st
    | .strLitL stLit =>
      let (step, st1) := nbeStrLitDefEqStepL ctx stLit b' st
      match step with
      | some p => nbeDefEq fuel ctx depth true p.lhs p.rhs st1
      | none => nbeStuckIrrel fuel ctx depth a' b' st1
    | .strLitR stLit =>
      let (step, st1) := nbeStrLitDefEqStepR ctx a' stLit st
      match step with
      | some p => nbeDefEq fuel ctx depth true p.lhs p.rhs st1
      | none => nbeStuckIrrel fuel ctx depth a' b' st1
    | .binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
      if !Nat.blt depth nbeLetFVarBase then .err st
      else
        match nbeDefEq fuel ctx depth true ty₁ ty₂ st with
        | .err st1 => .err st1
        | .ok false st1 => .ok false st1
        | .ok true st1 =>
          let ⟨fv, st1a⟩ := st1.internFVarS depth ty₂
          match nbeDefEqTele fuel ctx (depth + 1) isForall body₁ body₂ [fv] st1a with
          | .err st2 => .err st2
          | .ok false st2 => .ok false st2
          | .ok true st2 => if pwEqFO m₁.pw m₂.pw then .ok true st2 else .err st2
    | .appApp fn₁ fn₂ as₁ as₂ =>
      -- Fast Proof-Blanked path for same-constant stuck spines (ctors, inductives, axioms, opaques)!
      let sameConstRes : NbEBoolRes :=
        match fn₁, fn₂ with
        | .const _ _ n₁ us₁, .const _ _ n₂ us₂ =>
          if keyEqArr n₁ n₂ then
            match nbeIsEquivLvlList fuel us₁ us₂ st with
            | .err st1 => .err st1
            | .ok false st1 => .ok false st1
            | .ok true st1 => nbeDefEqConstSpineMasked fuel ctx depth n₁ us₁ as₁ as₂ st1
          else .ok false st
        | _, _ =>
          match nbeDefEq fuel ctx depth true fn₁ fn₂ st with
          | .err st1 => .err st1
          | .ok false st1 => .ok false st1
          | .ok true st1 => nbeDefEqList fuel ctx depth as₁ as₂ st1
      match sameConstRes with
      | .err st1 => .err st1
      | .ok true st1 => .ok true st1
      | .ok false st1 => nbeStuckIrrel fuel ctx depth a' b' st1
    | .projSub e₁ e₂ =>
      match nbeDefEq fuel ctx depth true e₁ e₂ st with
      | .err st1 => .err st1
      | .ok true st1 => .ok true st1
      | .ok false st1 => nbeStuckIrrel fuel ctx depth a' b' st1
    | .etaL ty₁ body₁ m₁ =>
      match nbeEtaCert fuel ctx depth ty₁ body₁ m₁ b' st with
      | .err st1 => .err st1
      | .ok true st1 => .ok true st1
      | .ok false st1 => nbeStuckIrrel fuel ctx depth a' b' st1
    | .etaR ty₂ body₂ m₂ =>
      match nbeEtaCert fuel ctx depth ty₂ body₂ m₂ a' st with
      | .err st1 => .err st1
      | .ok true st1 => .ok true st1
      | .ok false st1 => nbeStuckIrrel fuel ctx depth a' b' st1
    | .irrel => nbeStuckIrrel fuel ctx depth a' b' st
termination_by structural fuel => fuel

/-- Tail-recursive WHNF loop handling lazy `let` zeta, `Nat` reduction, and delta chains. -/
def nbeWhnfLoop :
    Nat → FinalHEnv .anon → Nat → List (HExpr .anon) → HExpr .anon → NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, pend, e, st =>
    match e with
    | .sort _ _ _ | .forallE _ _ _ _ _ | .lam _ _ _ _ _ | .lit _ _ _ =>
      nbeFlushWhnfPend depth pend e st
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err st
    | .fvar _ _ idx _ =>
      match st.lets.getVal? idx with
      | some v => nbeWhnfLoop fuel ctx depth pend v st
      | none => nbeFlushWhnfPend depth pend e st
    | .const _ _ _ _ =>
      match st.whnfC.get? e 0 st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
      | some hit => nbeFlushWhnfPend depth pend hit st
      | none =>
        match nbeUnfoldConstHead ctx e st with
        | .err st1 => .err st1
        | .ok (some e₂) st1 => nbeWhnfLoop fuel ctx 0 (e :: pend) e₂ st1
        | .ok none st1 => nbeFlushWhnfPend depth pend e st1
    | .app _ _ _ _ | .proj _ _ _ _ _ =>
      let k := HExpr.fvarBound e
      let canCache := hHasNoLetFVar e && Nat.ble k depth
      let effDepth := if canCache then k else depth
      let hit? : Option (HExpr .anon) :=
        if canCache || !hHasNoLetFVar e then
          st.whnfC.get? e effDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
        else none
      match hit? with
      | some hit => nbeFlushWhnfPend depth pend hit st
      | none =>
        match nbeWhnfCore fuel ctx false effDepth e st with
        | .err st1 => .err st1
        | .ok e₁ st1 =>
          let natStep : NbEOptRes :=
            if hIsNatRedCandidate e₁ then nbeReduceNat fuel ctx effDepth e₁ st1
            else .ok none st1
          match natStep with
          | .err st2 => .err st2
          | .ok (some e₂) st2 =>
            let pend' := if canCache then e :: pend else pend
            if hExprIsLit e₂ then nbeFlushWhnfPend effDepth pend' e₂ st2
            else nbeWhnfLoop fuel ctx effDepth pend' e₂ st2
          | .ok none st2 =>
            match nbeLetHead? st2.lets e₁ with
            | some lh =>
              let ⟨e₂, st2a⟩ := nbeApplyHeadVal lh.val e₁ st2
              nbeWhnfLoop fuel ctx effDepth pend e₂ st2a
            | none =>
              match nbeUnfoldDefinition ctx e₁ st2 with
              | .err st2a => .err st2a
              | .ok (some e₂) st2a =>
                let pend' := if canCache then e :: pend else pend
                nbeWhnfLoop fuel ctx effDepth pend' e₂ st2a
              | .ok none st2a =>
                let pend' := if canCache && !hexprEqFO e e₁ then e :: pend else pend
                nbeFlushWhnfPend effDepth pend' e₁ st2a
termination_by structural fuel => fuel

/-- Top-level epoch-cached WHNF (with lazy `let` zeta support). -/
def nbeWhnf : Nat → FinalHEnv .anon → Nat → HExpr .anon → NbEWorkerState → NbEExprRes
  | 0, _, _, _, st => .err st
  | fuel + 1, ctx, depth, e, st =>
    match e with
    | .sort _ _ _ | .forallE _ _ _ _ _ | .lam _ _ _ _ _ | .lit _ _ _ => .ok e st
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err st
    | .fvar _ _ idx _ =>
      match st.lets.getVal? idx with
      | some v =>
        match st.whnfC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match nbeWhnfLoop fuel ctx depth [] v st with
          | .err st1 => .err st1
          | .ok out st1 => .ok out (st1.setWhnf e out depth)
      | none => .ok e st
    | .const _ _ _ _ =>
      match st.whnfC.get? e 0 st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
      | some hit => .ok hit st
      | none =>
        match nbeUnfoldConstHead ctx e st with
        | .err st1 => .err st1
        | .ok (some e₂) st1 =>
          match nbeWhnfLoop fuel ctx 0 [] e₂ st1 with
          | .err st2 => .err st2
          | .ok out st2 =>
            if !HExpr.hasFvar out then .ok out (st2.setWhnf e out 0)
            else .err st2
        | .ok none st1 => .ok e st1
    | .app _ _ _ _ | .proj _ _ _ _ _ =>
      let k := HExpr.fvarBound e
      if hHasNoLetFVar e && Nat.ble k depth then
        match st.whnfC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match nbeWhnfCore fuel ctx false k e st with
          | .err st1 => .err st1
          | .ok e₁ st1 =>
            let natStep : NbEOptRes :=
              if hIsNatRedCandidate e₁ then nbeReduceNat fuel ctx k e₁ st1
              else .ok none st1
            match natStep with
            | .err st2 => .err st2
            | .ok (some e₂) st2 =>
              if hExprIsLit e₂ then
                if HExpr.fvarBoundLe k e₂ then .ok e₂ (st2.setWhnf e e₂ k) else .err st2
              else
                match nbeWhnfLoop fuel ctx k [] e₂ st2 with
                | .err st3 => .err st3
                | .ok out st3 =>
                  if hHasNoLetFVar out && HExpr.fvarBoundLe k out then .ok out (st3.setWhnf e out k)
                  else if HExpr.fvarBoundLe k out then .ok out st3
                  else .err st3
            | .ok none st2 =>
              match nbeLetHead? st2.lets e₁ with
              | some lh =>
                let ⟨e₂, st2a⟩ := nbeApplyHeadVal lh.val e₁ st2
                nbeWhnfLoop fuel ctx depth [] e₂ st2a
              | none =>
                match nbeUnfoldDefinition ctx e₁ st2 with
                | .err st2a => .err st2a
                | .ok (some e₂) st2a =>
                  match nbeWhnfLoop fuel ctx k [] e₂ st2a with
                  | .err st3 => .err st3
                  | .ok out st3 =>
                    if hHasNoLetFVar out && HExpr.fvarBoundLe k out then .ok out (st3.setWhnf e out k)
                    else if HExpr.fvarBoundLe k out then .ok out st3
                    else .err st3
                | .ok none st2a =>
                  if hHasNoLetFVar e₁ && HExpr.fvarBoundLe k e₁ then
                    if hexprEqFO e e₁ then .ok e₁ st2a
                    else .ok e₁ (st2a.setWhnf e e₁ k)
                  else if HExpr.fvarBoundLe k e₁ then .ok e₁ st2a
                  else .err st2a
      else if !hHasNoLetFVar e then
        match st.whnfC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match nbeWhnfLoop fuel ctx depth [] e st with
          | .err st1 => .err st1
          | .ok out st1 =>
            if hexprEqFO e out then .ok out st1
            else .ok out (st1.setWhnf e out depth)
      else nbeWhnfLoop fuel ctx depth [] e st
termination_by structural fuel => fuel

def nbeIotaCertsSpine :
    Nat → FinalHEnv .anon → Nat → Bool → HExpr .anon → List (HExpr .anon) →
    List (HExpr .anon) → NbEWorkerState → NbEBoolRes
  | 0, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, lic, tySpine, subsRev, args, st =>
    match args with
    | [] => .ok true st
    | arg :: rest =>
      match hExprAsForall? tySpine with
      | none => .ok false st
      | some p =>
        if Nat.beq (HExpr.bvarBound arg) 0 then
          if lic && p.bmeta.pw.isNever then
            nbeIotaCertsSpine fuel ctx depth lic p.body (arg :: subsRev) rest st
          else
            match nbeInferIO fuel ctx depth arg st with
            | .err st1 => .err st1
            | .ok ta st1 =>
              if hEqInstListClosed ta p.ty subsRev 0 then
                nbeIotaCertsSpine fuel ctx depth lic p.body (arg :: subsRev) rest st1
              else
                let ⟨pty, st1a⟩ := st1.instListClosedS p.ty subsRev 0
                match nbeDefEq fuel ctx depth true ta pty st1a with
                | .err st2 => .err st2
                | .ok true st2 =>
                  nbeIotaCertsSpine fuel ctx depth lic p.body (arg :: subsRev) rest st2
                | .ok false st2 => .ok false st2
        else .ok false st
termination_by structural fuel => fuel

def nbeStructEtaProjCerts :
    Nat → FinalHEnv .anon → Nat → Key .anon → List Level → List (HExpr .anon) →
    HExpr .anon → List LevelParam → List Nat → NbEWorkerState → NbEBoolRes
  | 0, _, _, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, T, us', targs, b, lpsT, idxs, st =>
    match idxs with
    | [] => .ok true st
    | i :: rest =>
      match ctx.findSlot? (projFnName T i) with
      | some (slot, .recInfo cv _ _ _ _) =>
        if natListEqFO cv.levelParams lpsT && hStripPis (targs.length + 1) cv.type then
          let ⟨recTy, st0⟩ := nbeConstTyAt slot cv us' st
          match nbeIotaCertsSpine fuel ctx depth false recTy [] (targs ++ [b]) st0 with
          | .err st1 => .err st1
          | .ok true st1 => nbeStructEtaProjCerts fuel ctx depth T us' targs b lpsT rest st1
          | .ok false st1 => .ok false st1
        else .ok false st
      | _ => .ok false st
termination_by structural fuel => fuel

def nbeEtaCert :
    Nat → FinalHEnv .anon → Nat → HExpr .anon → HExpr .anon → BinderMeta → HExpr .anon →
    NbEWorkerState → NbEBoolRes
  | 0, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, ty₁, body₁, m₁, b, st =>
    if !Nat.blt depth nbeLetFVarBase then .err st
    else
      match nbeInferIO fuel ctx depth b st with
      | .err st1 => .err st1
      | .ok tb st1 =>
        match nbeWhnf fuel ctx depth tb st1 with
        | .err st2 => .err st2
        | .ok wtb st2 =>
          match hExprAsForall? wtb with
          | none => .ok false st2
          | some p =>
            match nbeDefEq fuel ctx depth true p.ty ty₁ st2 with
            | .err st3 => .err st3
            | .ok false st3 => .ok false st3
            | .ok true st3 =>
              let ⟨fv, st30⟩ := st3.internFVarS depth ty₁
              let ⟨bOpen, st3a⟩ := st30.inst1S body₁ fv 0
              let ⟨bApp, st3b⟩ := st3a.internAppS b fv
              match nbeDefEq fuel ctx (depth + 1) true bOpen bApp st3b with
              | .err st4 => .err st4
              | .ok false st4 => .ok false st4
              | .ok true st4 => if pwEqFO m₁.pw p.bmeta.pw then .ok true st4 else .err st4
termination_by structural fuel => fuel

def nbeDefEqList :
    Nat → FinalHEnv .anon → Nat → List (HExpr .anon) → List (HExpr .anon) →
    NbEWorkerState → NbEBoolRes
  | 0, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, as, bs, st =>
    match as with
    | [] => match bs with | [] => .ok true st | _ :: _ => .ok false st
    | a :: as' =>
      match bs with
      | [] => .ok false st
      | b :: bs' =>
        match nbeDefEq fuel ctx depth true a b st with
        | .err st1 => .err st1
        | .ok true st1 => nbeDefEqList fuel ctx depth as' bs' st1
        | .ok false st1 => .ok false st1
termination_by structural fuel => fuel

/-- Top-level definitional equality with strictly separated positive cross-task cache (`defeqC`)
and `100%`-`.packed` task-local negative cache (`defeqFailC`, zero dirty-eviction thrashing!). -/
def nbeDefEq :
    Nat → FinalHEnv .anon → Nat → Bool → HExpr .anon → HExpr .anon → NbEWorkerState → NbEBoolRes
  | 0, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, pi, a, b, st =>
    if hexprEqFO a b then .ok true st
    else if st.defeqFailC.contains a b st.taskEpoch then .ok false st
    else
      let k := natMaxFO (HExpr.fvarBound a) (HExpr.fvarBound b)
      let noLetPair := hHasNoLetFVar a && hHasNoLetFVar b
      let canClamp := noLetPair && Nat.ble k depth
      let canCache := canClamp || !noLetPair
      let effDepth := if canClamp then k else depth
      if canCache && st.defeqC.contains a b effDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps then
        .ok true st
      else
        let piRes : ProofFastResult :=
          if pi && !hExprQuickPair a b && hHasNoLetFVar a && hHasNoLetFVar b then
            hProofFastPair ctx a b
          else .slow
        if proofFastIsYesFO piRes then
          .ok true (if canCache then st.setDefEqPos a b effDepth else st)
        else
          let pi' : Bool := if proofFastIsNoFO piRes then false else pi
          let ctorAct : CtorPairAction .anon :=
            if proofFastIsNoFO piRes && Nat.beq effDepth 0 && hHasNoLetFVar a && hHasNoLetFVar b then
              hClassifyCtorPair ctx a b
            else .neither
          let bodyRes : NbEBoolRes :=
            match ctorAct with
            | .diffCtor => .ok false st
            | .sameCtor => nbeDefEqCore fuel ctx effDepth pi' a b st
            | .rightCtor cB =>
              match nbeWhnf fuel ctx 0 a st with
              | .err st1 => .err st1
              | .ok w st1 =>
                if hexprEqFO w b then .ok true st1
                else
                  match hClosedCtorHead ctx w with
                  | some cW =>
                    if keyEqArr cW cB then nbeDefEqCore fuel ctx 0 pi' w b st1
                    else .ok false st1
                  | none => nbeDefEqCore fuel ctx 0 pi' w b st1
            | .leftCtor cA =>
              match nbeWhnf fuel ctx 0 b st with
              | .err st1 => .err st1
              | .ok w st1 =>
                if hexprEqFO a w then .ok true st1
                else
                  match hClosedCtorHead ctx w with
                  | some cW =>
                    if keyEqArr cA cW then nbeDefEqCore fuel ctx 0 pi' a w st1
                    else .ok false st1
                  | none => nbeDefEqCore fuel ctx 0 pi' a w st1
            | .neither =>
              let stepA : NbEExprRes :=
                if hExprNeedsWhnfCore a then nbeWhnfCore fuel ctx true effDepth a st
                else .ok a st
              match stepA with
              | .err st1 => .err st1
              | .ok a' st1 =>
                let stepB : NbEExprRes :=
                  if hExprNeedsWhnfCore b then nbeWhnfCore fuel ctx true effDepth b st1
                  else .ok b st1
                match stepB with
                | .err st2 => .err st2
                | .ok b' st2 => nbeDefEqCore fuel ctx effDepth pi' a' b' st2
          match bodyRes with
          | .err stEnd => .err stEnd
          | .ok true stEnd =>
            .ok true (if canCache then stEnd.setDefEqPos a b effDepth else stEnd)
          | .ok false stEnd =>
            .ok false (if pi then stEnd.setDefEqFail a b else stEnd)
termination_by structural fuel => fuel

def nbeWhnfBetaSpine :
    Nat → FinalHEnv .anon → Bool → Nat → HExpr .anon → List (HExpr .anon) →
    List (HExpr .anon) → NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, cheap, depth, e, subsRev, args, st =>
    match args with
    | [] =>
      let ⟨e', st0⟩ := st.instListClosedS e subsRev 0
      match hExprAsLam? e' with
      | some _ => .ok e' st0
      | none => nbeWhnfCoreStep fuel ctx cheap depth e' st0
    | arg :: rest =>
      match hExprAsLam? e with
      | none =>
        let ⟨e', st0⟩ := st.instListClosedS e subsRev 0
        let ⟨appE, st1⟩ := st0.mkAppNS e' (arg :: rest)
        nbeWhnfCoreStep fuel ctx cheap depth appE st1
      | some p =>
        if Nat.beq (HExpr.bvarBound arg) 0 then
          if p.bmeta.pw.isNever then
            nbeWhnfBetaSpine fuel ctx cheap depth p.body (arg :: subsRev) rest st
          else
            match nbeInferIO fuel ctx depth arg st with
            | .err st1 => .err st1
            | .ok ta st1 =>
              if hEqInstListClosed ta p.ty subsRev 0 then
                nbeWhnfBetaSpine fuel ctx cheap depth p.body (arg :: subsRev) rest st1
              else
                let ⟨pty, st1a⟩ := st1.instListClosedS p.ty subsRev 0
                match nbeDefEq fuel ctx depth true ta pty st1a with
                | .err st2 => .err st2
                | .ok true st2 =>
                  nbeWhnfBetaSpine fuel ctx cheap depth p.body (arg :: subsRev) rest st2
                | .ok false st2 =>
                  let ⟨e', st3⟩ := st2.instListClosedS e subsRev 0
                  let ⟨appE, st4⟩ := st3.mkAppNS e' (arg :: rest)
                  .ok appE st4
        else
          let ⟨e', st0⟩ := st.instListClosedS e subsRev 0
          let ⟨appE, st1⟩ := st0.mkAppNS e' (arg :: rest)
          .ok appE st1
termination_by structural fuel => fuel

def nbeInferIOAppSpine :
    Nat → FinalHEnv .anon → Nat → HExpr .anon → List (HExpr .anon) →
    List (HExpr .anon) → NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, tySpine, subsRev, args, st =>
    match args with
    | [] =>
      let ⟨v, st0⟩ := st.instListClosedS tySpine subsRev 0
      .ok v st0
    | arg :: rest =>
      if Nat.beq (HExpr.bvarBound arg) 0 then
        match hExprAsForall? tySpine with
        | some p =>
          if p.bmeta.pw.isNever then
            nbeInferIOAppSpine fuel ctx depth p.body (arg :: subsRev) rest st
          else
            match nbeInferIO fuel ctx depth arg st with
            | .err st1 => .err st1
            | .ok ta st1 =>
              if hEqInstListClosed ta p.ty subsRev 0 then
                nbeInferIOAppSpine fuel ctx depth p.body (arg :: subsRev) rest st1
              else
                let ⟨pty, st1a⟩ := st1.instListClosedS p.ty subsRev 0
                match nbeDefEq fuel ctx depth true ta pty st1a with
                | .err st2 => .err st2
                | .ok true st2 => nbeInferIOAppSpine fuel ctx depth p.body (arg :: subsRev) rest st2
                | .ok false st2 => .err st2
        | none =>
          let ⟨sp', st0⟩ := st.instListClosedS tySpine subsRev 0
          match nbeWhnf fuel ctx depth sp' st0 with
          | .err st1 => .err st1
          | .ok wf st1 =>
            match hExprAsForall? wf with
            | none => .err st1
            | some p =>
              if p.bmeta.pw.isNever then
                nbeInferIOAppSpine fuel ctx depth p.body [arg] rest st1
              else
                match nbeInferIO fuel ctx depth arg st1 with
                | .err st2 => .err st2
                | .ok ta st2 =>
                  match nbeDefEq fuel ctx depth true ta p.ty st2 with
                  | .err st3 => .err st3
                  | .ok true st3 => nbeInferIOAppSpine fuel ctx depth p.body [arg] rest st3
                  | .ok false st3 => .err st3
      else .err st
termination_by structural fuel => fuel

def nbeInferIOForallTele :
    Nat → FinalHEnv .anon → Nat → HExpr .anon → List (HExpr .anon) →
    NbEWorkerState → NbELvlPwRes
  | 0, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, e, fvsRev, st =>
    let closedHit : Option Level :=
      if !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
          hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) depth then
        match st.inferIOC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some (.sort _ _ v) => some v
        | _ =>
          match st.inferC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some (.sort _ _ v) => some v
          | _ => none
      else none
    match closedHit with
    | some v => .ok v (Level.zeronessOf v) st
    | none =>
      match hExprAsForall? e with
      | some p =>
        if !Nat.blt depth nbeLetFVarBase then .err st
        else
          let ⟨ty', st0⟩ := st.instListClosedS p.ty fvsRev 0
          match nbeInferIO fuel ctx depth ty' st0 with
          | .err st1 => .err st1
          | .ok sty st1 =>
            match nbeWhnf fuel ctx depth sty st1 with
            | .err st2 => .err st2
            | .ok wty st2 =>
              match hExprAsSort? wty with
              | none => .err st2
              | some u =>
                let ⟨fv, st2a⟩ := st2.internFVarS depth ty'
                match nbeInferIOForallTele fuel ctx (depth + 1) p.body (fv :: fvsRev) st2a with
                | .err st3 => .err st3
                | .ok v pv st3 =>
                  if pwEqFO pv p.bmeta.pw then .ok (.imax u v) pv st3 else .err st3
      | none =>
        let ⟨e', st0⟩ := st.instListClosedS e fvsRev 0
        match nbeInferIO fuel ctx depth e' st0 with
        | .err st1 => .err st1
        | .ok sb st1 =>
          match nbeWhnf fuel ctx depth sb st1 with
          | .err st2 => .err st2
          | .ok wb st2 =>
            match hExprAsSort? wb with
            | none => .err st2
            | some v => .ok v (Level.zeronessOf v) st2
termination_by structural fuel => fuel

def nbeInferIOLamTele :
    Nat → FinalHEnv .anon → Nat → Nat → HExpr .anon → List (HExpr .anon) →
    NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, baseDepth, k, e, fvsRev, st =>
    let closedHit : Option (HExpr .anon) :=
      if !Nat.beq k 0 && !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
          hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) baseDepth then
        match st.inferIOC.get? e baseDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => some hit
        | none => st.inferC.get? e baseDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
      else none
    match closedHit with
    | some hit => .ok hit st
    | none =>
      match hExprAsLam? e with
      | none => .err st
      | some p =>
        let curDepth := baseDepth + k
        if !Nat.blt curDepth nbeLetFVarBase then .err st
        else
          let ⟨ty', st00⟩ := st.instListClosedS p.ty fvsRev 0
          let ⟨fv, st0⟩ := st00.internFVarS curDepth ty'
          let fvsRev' := fv :: fvsRev
          match hLamPw p.body with
          | some pwI =>
            if pwEqFO p.bmeta.pw pwI then
              match nbeInferIOLamTele fuel ctx baseDepth (k + 1) p.body fvsRev' st0 with
              | .err st1 => .err st1
              | .ok resBody st1 =>
                let ⟨res, st2⟩ := st1.internForallES p.ty resBody p.bmeta
                .ok res st2
            else .err st0
          | none =>
            let ⟨bOpen, st0a⟩ := st0.instListClosedS p.body fvsRev' 0
            match nbeInferIO fuel ctx (curDepth + 1) bOpen st0a with
            | .err st1 => .err st1
            | .ok bt st1 =>
              match (if hHasNoLetFVar bt then hTypeSortPW ctx bt else none) with
              | some pw =>
                if pwEqFO pw p.bmeta.pw then
                  let ⟨bAbs, st2⟩ := st1.abstractRangeS bt baseDepth (k + 1) 0
                  let ⟨res, st3⟩ := st2.internForallES p.ty bAbs p.bmeta
                  .ok res st3
                else .err st1
              | none =>
                match nbeInferIO fuel ctx (curDepth + 1) bt st1 with
                | .err st2 => .err st2
                | .ok btt st2 =>
                  match nbeWhnf fuel ctx (curDepth + 1) btt st2 with
                  | .err st3 => .err st3
                  | .ok wb st3 =>
                    match hExprAsSort? wb with
                    | none => .err st3
                    | some vb =>
                      if pwEqFO (Level.zeronessOf vb) p.bmeta.pw then
                        let ⟨bAbs, st4⟩ := st3.abstractRangeS bt baseDepth (k + 1) 0
                        let ⟨res, st5⟩ := st4.internForallES p.ty bAbs p.bmeta
                        .ok res st5
                      else .err st3
termination_by structural fuel => fuel

def nbeDefEqTele :
    Nat → FinalHEnv .anon → Nat → Bool → HExpr .anon → HExpr .anon →
    List (HExpr .anon) → NbEWorkerState → NbEBoolRes
  | 0, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, depth, isForall, a, b, fvsRev, st =>
    if hexprEqFO a b then .ok true st
    else
      match hExtractBinderPair isForall a b with
      | some bp =>
        if !Nat.blt depth nbeLetFVarBase then .err st
        else
          let ⟨ty₂', st0⟩ := st.instListClosedS bp.ty₂ fvsRev 0
          let domStep : NbEBoolRes :=
            if hexprEqFO bp.ty₁ bp.ty₂ then .ok true st0
            else
              let ⟨ty₁', st0a⟩ := st0.instListClosedS bp.ty₁ fvsRev 0
              nbeDefEq fuel ctx depth true ty₁' ty₂' st0a
          match domStep with
          | .err st1 => .err st1
          | .ok false st1 => .ok false st1
          | .ok true st1 =>
            let ⟨fv, st1a⟩ := st1.internFVarS depth ty₂'
            match nbeDefEqTele fuel ctx (depth + 1) isForall bp.body₁ bp.body₂ (fv :: fvsRev) st1a with
            | .err st2 => .err st2
            | .ok false st2 => .ok false st2
            | .ok true st2 => if pwEqFO bp.m₁.pw bp.m₂.pw then .ok true st2 else .err st2
      | none =>
        let ⟨a', st0⟩ := st.instListClosedS a fvsRev 0
        let ⟨b', st1⟩ := st0.instListClosedS b fvsRev 0
        nbeDefEq fuel ctx depth true a' b' st1
termination_by structural fuel => fuel

end

/-- Helper: compute `PropWhen` of a well-typed type `ty` (O(1) via `hTypeSortPW`, else `inferIO + whnf`). -/
@[inline] def nbeTypeSortPW (fuel : Nat) (ctx : FinalHEnv .anon) (depth : Nat)
    (ty : HExpr .anon) (st : NbEWorkerState) : Option PropWhen × NbEWorkerState :=
  match (if hHasNoLetFVar ty then hTypeSortPW ctx ty else none) with
  | some pw => (some pw, st)
  | none =>
    match nbeInferIO fuel ctx depth ty st with
    | .err st1 => (none, st1)
    | .ok sty st1 =>
      match nbeWhnf fuel ctx depth sty st1 with
      | .err st2 => (none, st2)
      | .ok wty st2 =>
        match hExprAsSort? wty with
        | some u => (some (Level.zeronessOf u), st2)
        | none => (none, st2)

/-- Helper: ensure `e` reduces to `Sort u`, returning `some u`. -/
@[inline] def nbeEnsureSort (fuel : Nat) (ctx : FinalHEnv .anon) (depth : Nat)
    (e : HExpr .anon) (st : NbEWorkerState) : Option Level × NbEWorkerState :=
  match nbeWhnf fuel ctx depth e st with
  | .err st1 => (none, st1)
  | .ok w st1 => (hExprAsSort? w, st1)

end Ix.ConIx
