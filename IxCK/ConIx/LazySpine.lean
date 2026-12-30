module

public import IxCK.ConIx.Table
public import IxCK.ConIx.Arena
public import IxCK.ConIx.Mask
public import IxCK.ConIx.Machine

@[expose] public section

/-!
# Zero-Allocation Lazy Application-Spine Typing & General BVar Instantiation (`IxCK.ConIx.LazySpine`)

Wave-2 Multiplier for `ConIx-KHM` (`Ix 0.6.0` "Bourbaki"):
1. **Exact `O(1)` Closedness (`isExactClosedArena`):**
   - Checks `exprMaskClosed a e || a.exprBVarBound e == 0`, closing the depth-`≥ 64`
     false-negative gap where sticky bit 63 (`bvarOverflowBit32`) remains set after
     exiting `≥ 64` binders while `bvarBound16` has cleanly decremented to `0`!
2. **Open-Argument Safe Lifting & Substitution (`wmLiftBVar`, `wmInstEnvGeneral`, `wmInst1General`):**
   - Implements `Ix.Kernel.Expr.liftLooseBVars` directly on `ConIxArena` (`wmLiftBVar`) with
     `O(1)` bypasses (`delta == 0`, `isExactClosedArena`, `bvarBound ≤ cutoff`).
   - Extends `wmInstEnv` / `wmInst1` so replacement arguments carrying loose `bvar`s are
     shifted cleanly by `depth` via `wmLiftBVar` instead of bailing out at `Machine.lean:766`
     or `Fast.lean:805`!
3. **Zero-Allocation Open Type Closure `(typeExprId, envOff, lvlSlice)` (`LazyTypeClo`) &
   Fused Single-Pass `(lvlBuf + envExprs)` Instantiation (`wmInstLvlAndEnv`):**
   - Represents an open application-spine type as `(typeExpr, envBase, envLen, lvlBase, lvlLen)`
     directly on `WmArea`, so typing `c.{u_0..u_{r-1}} a_0 ... a_{k-1}` walks `c`'s raw Phase-A
     `typeId` directly **without** eagerly materializing `c`'s universe-instantiated type or
     ANY intermediate substituted `Π`-types!
   - `wmInstLvlAndEnv` fuses level parameter instantiation and parallel `bvar` substitution into
     ONE traversal, materializing only checked domains and the final residual type ONCE!
   - `lazySpineStep` / `lazySpineFinish` expose a clean first-order step API (zero `Fast.lean`
     coupling, zero closures) formally proved sound against `Ix.Kernel.Rules.Infer` in
     `IxCK.ConIx.Verify.LazySpineSound`.
* Pure total `Nat`-fueled definitions: zero `modelModule` imports, zero `Std.HashMap`,
  zero `String`, zero `USize`, zero `unsafe`/`partial`.
-/

set_option autoImplicit false

namespace Ix.ConIx

local instance (priority := high) instBEqU8LS : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32LS : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64LS : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatLS : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolLS : BEq Bool := ⟨beqBool⟩

/-! ## 1. Exact `O(1)` Closedness & Open-Term `wmLiftBVar` -/

/-- Exact `O(1)` closedness test: returns `true` iff `e` has zero loose `bvar`s,
handling BOTH the 64-bit bitmask fast-path (`exprMaskClosed`) AND depth-`≥ 64` closed terms
where sticky bit 63 remained set while `bvarBound16` decremented cleanly to `0`! -/
@[inline] def isExactClosedArena (a : ConIxArena) (e : ExprId) : Bool :=
  exprMaskClosed a e || a.exprBVarBound e == (0 : UInt32)

/-- Pure total arena implementation of `Ix.Kernel.Expr.liftLooseBVars delta cutoff e`:
shifts every loose `bvar i` with `i ≥ cutoff` to `bvar (i + delta)`!
`O(1)` no-op whenever `delta == 0`, `isExactClosedArena a e`, or `bvarBound ≤ cutoff`. -/
def wmLiftBVar (delta epoch : UInt32) :
    Nat → ConIxArena → UInt32 → ExprId → ConIxArena × ExprId
  | 0, a, _, _ => (a, fallbackSentinel32)
  | fuel + 1, a, cutoff, e =>
    if delta == (0 : UInt32) || isExactClosedArena a e then (a, e)
    else
      let inf := a.exprInfo e
      let bvb := infoBVarBound inf
      if bvb != bvarSat16 && u32Le bvb cutoff then (a, e)
      else
        let t := infoTag inf
        let a0 := a.exprArg0 e
        let a1 := a.exprArg1 e
        if t == etagBVar then
          if u32Lt a0 cutoff then (a, e)
          else if !Nat.blt (a0.toNat + delta.toNat) 0x80000000 then (a, fallbackSentinel32)
          else a.mkBVar (a0 + delta) epoch
        else if t == etagApp then
          let (a1r, f') := wmLiftBVar delta epoch fuel a cutoff a0
          if isSentinel32 f' then (a1r, f')
          else
            let (a2r, x') := wmLiftBVar delta epoch fuel a1r cutoff a1
            if isSentinel32 x' then (a2r, x')
            else if f' == a0 && x' == a1 then (a2r, e)
            else a2r.mkApp f' x' epoch
        else if t == etagLam then
          let pw := infoPwCode inf
          let (a1r, ty') := wmLiftBVar delta epoch fuel a cutoff a0
          if isSentinel32 ty' then (a1r, ty')
          else
            let (a2r, b') := wmLiftBVar delta epoch fuel a1r (cutoff + (1 : UInt32)) a1
            if isSentinel32 b' then (a2r, b')
            else if ty' == a0 && b' == a1 then (a2r, e)
            else a2r.mkLam ty' b' pw epoch
        else if t == etagForallE then
          let pw := infoPwCode inf
          let (a1r, ty') := wmLiftBVar delta epoch fuel a cutoff a0
          if isSentinel32 ty' then (a1r, ty')
          else
            let (a2r, b') := wmLiftBVar delta epoch fuel a1r (cutoff + (1 : UInt32)) a1
            if isSentinel32 b' then (a2r, b')
            else if ty' == a0 && b' == a1 then (a2r, e)
            else a2r.mkForallE ty' b' pw epoch
        else if t == etagLetE then
          let v0 := a.extra0At a1
          let b0 := a.extra1At a1
          let (a1r, ty') := wmLiftBVar delta epoch fuel a cutoff a0
          if isSentinel32 ty' then (a1r, ty')
          else
            let (a2r, v') := wmLiftBVar delta epoch fuel a1r cutoff v0
            if isSentinel32 v' then (a2r, v')
            else
              let (a3r, b') := wmLiftBVar delta epoch fuel a2r (cutoff + (1 : UInt32)) b0
              if isSentinel32 b' then (a3r, b')
              else if ty' == a0 && v' == v0 && b' == b0 then (a3r, e)
              else a3r.mkLetE ty' v' b' epoch
        else if t == etagProj then
          let fIdx := a.extra0At a1
          let sub := a.extra1At a1
          let (a1r, sub') := wmLiftBVar delta epoch fuel a cutoff sub
          if isSentinel32 sub' then (a1r, sub')
          else if sub' == sub then (a1r, e)
          else a1r.mkProj a0 fIdx sub' epoch
        else (a, e)

/-! ## 2. Open-Arg-Safe Parallel & Single Substitution (`wmInstEnvGeneral`, `wmInst1General`) -/

/-- General parallel `bvar` substitution replacing `bvar (depth + k)` (`k < envLen`) with
`wm.envExprs[envBase + envLen - 1 - k]`, lifting open replacement terms by `depth` via
`wmLiftBVar` (and zero-overhead fast path when `depth == 0 || isExactClosedArena a rep`)! -/
def wmInstEnvGeneral (wm : WmArea) (envBase envLen epoch : UInt32) :
    Nat → ConIxArena → UInt32 → ExprId → ConIxArena × ExprId
  | 0, a, _, _ => (a, fallbackSentinel32)
  | fuel + 1, a, depth, e =>
    if envLen == (0 : UInt32) || isExactClosedArena a e then (a, e)
    else
      let inf := a.exprInfo e
      let bvb := infoBVarBound inf
      if bvb != bvarSat16 && u32Le bvb depth then (a, e)
      else
        let t := infoTag inf
        let a0 := a.exprArg0 e
        let a1 := a.exprArg1 e
        if t == etagBVar then
          if u32Lt a0 depth then (a, e)
          else
            let rel := a0 - depth
            if u32Lt rel envLen then
              let rep := wm.envAt (envBase + envLen - (1 : UInt32) - rel)
              if depth == (0 : UInt32) || isExactClosedArena a rep then (a, rep)
              else wmLiftBVar depth epoch fuel a (0 : UInt32) rep
            else
              a.mkBVar (a0 - envLen) epoch
        else if t == etagApp then
          let (a1r, f') := wmInstEnvGeneral wm envBase envLen epoch fuel a depth a0
          if isSentinel32 f' then (a1r, f')
          else
            let (a2r, x') := wmInstEnvGeneral wm envBase envLen epoch fuel a1r depth a1
            if isSentinel32 x' then (a2r, x')
            else if f' == a0 && x' == a1 then (a2r, e)
            else a2r.mkApp f' x' epoch
        else if t == etagLam then
          let pw := infoPwCode inf
          let (a1r, ty') := wmInstEnvGeneral wm envBase envLen epoch fuel a depth a0
          if isSentinel32 ty' then (a1r, ty')
          else
            let (a2r, b') := wmInstEnvGeneral wm envBase envLen epoch fuel a1r (depth + (1 : UInt32)) a1
            if isSentinel32 b' then (a2r, b')
            else if ty' == a0 && b' == a1 then (a2r, e)
            else a2r.mkLam ty' b' pw epoch
        else if t == etagForallE then
          let pw := infoPwCode inf
          let (a1r, ty') := wmInstEnvGeneral wm envBase envLen epoch fuel a depth a0
          if isSentinel32 ty' then (a1r, ty')
          else
            let (a2r, b') := wmInstEnvGeneral wm envBase envLen epoch fuel a1r (depth + (1 : UInt32)) a1
            if isSentinel32 b' then (a2r, b')
            else if ty' == a0 && b' == a1 then (a2r, e)
            else a2r.mkForallE ty' b' pw epoch
        else if t == etagLetE then
          let v0 := a.extra0At a1
          let b0 := a.extra1At a1
          let (a1r, ty') := wmInstEnvGeneral wm envBase envLen epoch fuel a depth a0
          if isSentinel32 ty' then (a1r, ty')
          else
            let (a2r, v') := wmInstEnvGeneral wm envBase envLen epoch fuel a1r depth v0
            if isSentinel32 v' then (a2r, v')
            else
              let (a3r, b') := wmInstEnvGeneral wm envBase envLen epoch fuel a2r (depth + (1 : UInt32)) b0
              if isSentinel32 b' then (a3r, b')
              else if ty' == a0 && v' == v0 && b' == b0 then (a3r, e)
              else a3r.mkLetE ty' v' b' epoch
        else if t == etagProj then
          let fIdx := a.extra0At a1
          let sub := a.extra1At a1
          let (a1r, sub') := wmInstEnvGeneral wm envBase envLen epoch fuel a depth sub
          if isSentinel32 sub' then (a1r, sub')
          else if sub' == sub then (a1r, e)
          else a1r.mkProj a0 fIdx sub' epoch
        else (a, e)

/-- Open-arg-safe single substitution `body.instantiate1 arg` (closes `Machine.lean:766`
depth-`≥ 64` sticky-bit AND genuine open-arg bailouts!). -/
def wmInst1General (fuel : Nat) (a : ConIxArena) (wm : WmArea) (body arg epoch : UInt32) :
    ConIxArena × WmArea × ExprId :=
  if isExactClosedArena a body then (a, wm, body)
  else if a.exprTag body == etagBVar && a.exprArg0 body == (0 : UInt32) then (a, wm, arg)
  else
    let envBase := wm.envSp
    let (wm1, ok) := wm.pushEnv arg
    if !ok then (a, wm1, fallbackSentinel32)
    else
      let (a1, res) := wmInstEnvGeneral wm1 envBase (1 : UInt32) epoch fuel a (0 : UInt32) body
      (a1, wm1.setEnvSp envBase, res)

/-! ## 3. Fused Single-Pass `(lvlBuf + envExprs)` Instantiation (`wmInstLvlAndEnv`) -/

/-- **Fused single-pass universe-level + parallel `bvar` instantiation (`wmInstLvlAndEnv`):**
Simultaneously instantiates `Level.param p ↦ wm.lvlBuf[lvlBase + p]` (`p < lvlLen`) AND
`bvar (depth + k) ↦ wm.envExprs[envBase + envLen - 1 - k]` (`k < envLen`) in **ONE pass**,
allocating ZERO intermediate level-instantiated expressions!
All replacement terms in `wm.envExprs[envBase .. envBase + envLen)` are already universe-
instantiated (they are the concrete application arguments!). -/
def wmInstLvlAndEnv (wm : WmArea) (lvlBase lvlLen envBase envLen epoch : UInt32) :
    Nat → ConIxArena → UInt32 → ExprId → ConIxArena × ExprId
  | 0, a, _, _ => (a, fallbackSentinel32)
  | fuel + 1, a, depth, e =>
    let inf := a.exprInfo e
    let needLP := lvlLen != (0 : UInt32) && infoHasLP inf
    let bvb := infoBVarBound inf
    let needBV := envLen != (0 : UInt32) && !isExactClosedArena a e &&
                  (bvb == bvarSat16 || u32Lt depth bvb)
    if !needLP && !needBV then (a, e)
    else if !needLP then
      wmInstEnvGeneral wm envBase envLen epoch (fuel + 1) a depth e
    else if !needBV then
      exprInstLevels wm lvlBase lvlLen epoch (fuel + 1) a e
    else
      let t := infoTag inf
      let a0 := a.exprArg0 e
      let a1 := a.exprArg1 e
      if t == etagBVar then
        if u32Lt a0 depth then (a, e)
        else
          let rel := a0 - depth
          if u32Lt rel envLen then
            let rep := wm.envAt (envBase + envLen - (1 : UInt32) - rel)
            if depth == (0 : UInt32) || isExactClosedArena a rep then (a, rep)
            else wmLiftBVar depth epoch fuel a (0 : UInt32) rep
          else
            a.mkBVar (a0 - envLen) epoch
      else if t == etagApp then
        let (ar1, f') := wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel a depth a0
        if isSentinel32 f' then (ar1, f')
        else
          let (ar2, x') := wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel ar1 depth a1
          if isSentinel32 x' then (ar2, x')
          else if f' == a0 && x' == a1 then (ar2, e)
          else ar2.mkApp f' x' epoch
      else if t == etagLam then
        let pw := infoPwCode inf
        let (ar1, ty') := wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel a depth a0
        if isSentinel32 ty' then (ar1, ty')
        else
          let (ar2, b') := wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel ar1 (depth + (1 : UInt32)) a1
          if isSentinel32 b' then (ar2, b')
          else
            let pw' := pwCodeSubstFromBuf ar2 wm lvlBase lvlLen pw
            if !pwCodeValid pw' then (ar2, fallbackSentinel32)
            else if ty' == a0 && b' == a1 && pw' == pw then (ar2, e)
            else ar2.mkLam ty' b' pw' epoch
      else if t == etagForallE then
        let pw := infoPwCode inf
        let (ar1, ty') := wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel a depth a0
        if isSentinel32 ty' then (ar1, ty')
        else
          let (ar2, b') := wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel ar1 (depth + (1 : UInt32)) a1
          if isSentinel32 b' then (ar2, b')
          else
            let pw' := pwCodeSubstFromBuf ar2 wm lvlBase lvlLen pw
            if !pwCodeValid pw' then (ar2, fallbackSentinel32)
            else if ty' == a0 && b' == a1 && pw' == pw then (ar2, e)
            else ar2.mkForallE ty' b' pw' epoch
      else if t == etagLetE then
        let v0 := a.extra0At a1
        let b0 := a.extra1At a1
        let (ar1, ty') := wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel a depth a0
        if isSentinel32 ty' then (ar1, ty')
        else
          let (ar2, v') := wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel ar1 depth v0
          if isSentinel32 v' then (ar2, v')
          else
            let (ar3, b') := wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel ar2 (depth + (1 : UInt32)) b0
            if isSentinel32 b' then (ar3, b')
            else if ty' == a0 && v' == v0 && b' == b0 then (ar3, e)
            else ar3.mkLetE ty' v' b' epoch
      else if t == etagProj then
        let fIdx := a.extra0At a1
        let sub := a.extra1At a1
        let (ar1, sub') := wmInstLvlAndEnv wm lvlBase lvlLen envBase envLen epoch fuel a depth sub
        if isSentinel32 sub' then (ar1, sub')
        else if sub' == sub then (ar1, e)
        else ar1.mkProj a0 fIdx sub' epoch
      else
        -- Closed leaf nodes (`sort`, `const0`, `const1`, `const`, `fvar`, `natImm`, `natBig`, `strLit`):
        -- zero loose `bvar`s to substitute, so delegate directly to `exprInstLevels`!
        exprInstLevels wm lvlBase lvlLen epoch (fuel + 1) a e

/-! ## 4. Zero-Allocation Open Type Closure (`LazyTypeClo`) & Telescope Step API -/

/-- Zero-allocation open type closure `(typeExpr, envBase, envLen, lvlBase, lvlLen)`
living over `WmArea.envExprs` and `WmArea.lvlBuf`.
Represents the substituted type:
`((typeExpr).instantiateLevelParams (0..lvlLen-1) lvlBuf[lvlBase..lvlBase+lvlLen)).instantiateList envExprs[envBase..envBase+envLen) 0`
without allocating a single intermediate `Π`-node while traversing an application spine! -/
structure LazyTypeClo where
  typeExpr : ExprId
  envBase  : UInt32
  envLen   : UInt32
  lvlBase  : UInt32
  lvlLen   : UInt32
  deriving Inhabited

namespace LazyTypeClo

/-- Wrap an already-instantiated closed type `ty` as an empty closure (0 allocations). -/
@[inline] def ofClosed (ty : ExprId) (envBase lvlBase : UInt32) : LazyTypeClo :=
  ⟨ty, envBase, (0 : UInt32), lvlBase, (0 : UInt32)⟩

/-- Restore `WmArea`'s `envSp` and `lvlSp` back to the closure's base watermarks. -/
@[inline] def restoreWm (clo : LazyTypeClo) (wm : WmArea) : WmArea :=
  (wm.setEnvSp clo.envBase).setLvlSp clo.lvlBase

/-- Materialize `clo` into a concrete `ExprId` ONCE (zero allocations when closed & no LP). -/
@[inline] def materialize (clo : LazyTypeClo) (a : ConIxArena) (wm : WmArea)
    (epoch : UInt32) (fuel : Nat := 1024) : ConIxArena × ExprId :=
  wmInstLvlAndEnv wm clo.lvlBase clo.lvlLen clo.envBase clo.envLen epoch fuel a (0 : UInt32) clo.typeExpr

/-- Initialize a zero-allocation `LazyTypeClo` directly from a visible constant head
`constHead = c.{u_0..u_{r-1}}`: pushes `u_0..u_{r-1}` onto `wm.lvlBuf` and points `typeExpr`
directly at `ConstSoA.typeIdAt cid` — allocating **ZERO** scratch expression nodes!
Returns `(wm', clo, reqLim, ok)`. -/
def fromConstHead (a : ConIxArena) (wm : WmArea) (constHead : ExprId) (taskLimit : UInt32) :
    WmArea × LazyTypeClo × UInt32 × Bool :=
  if !isConstTag (a.exprTag constHead) then
    (wm, ofClosed nullHandle wm.envSp wm.lvlSp, (0 : UInt32), false)
  else
    let cid := a.exprArg0 constHead
    let cs := a.env.consts
    if !cs.isVisibleAt cid taskLimit then
      (wm, ofClosed nullHandle wm.envSp wm.lvlSp, (0 : UInt32), false)
    else
      let m0 := cs.meta0At cid
      let rawTy := cs.typeIdAt cid
      let nLvls := a.exprConstLvlCount constHead
      if rawTy == nullHandle || !Nat.beq nLvls (cmetaNumLvls m0).toNat then
        (wm, ofClosed nullHandle wm.envSp wm.lvlSp, (0 : UInt32), false)
      else
        let reqLim := cs.declLimitAt cid + (1 : UInt32)
        let envBase := wm.envSp
        let lvlBase := wm.lvlSp
        if Nat.beq nLvls 0 || !a.exprHasLP rawTy then
          (wm, ⟨rawTy, envBase, (0 : UInt32), lvlBase, (0 : UInt32)⟩, reqLim, true)
        else
          let (wm1, okL) := pushConstLvlsLoop a constHead nLvls nLvls 0 wm
          if !okL then
            (wm1.setLvlSp lvlBase, ofClosed nullHandle envBase lvlBase, reqLim, false)
          else
            (wm1, ⟨rawTy, envBase, (0 : UInt32), lvlBase, UInt32.ofNat nLvls⟩, reqLim, true)

end LazyTypeClo

/-- First-order result of advancing a `LazyTypeClo` across one spine argument `arg`. -/
inductive LazySpineStepRes where
  /-- `clo.typeExpr` was not syntactically `etagForallE`; caller must WHNF `matTy` and
  re-enter with `LazyTypeClo.ofClosed whTy envBase lvlBase` (clearing `envLen`/`lvlLen`). -/
  | needWhnf (matTy : ExprId)
  /-- At `.io` grade with `effPw == pwCodeNever`, argument check is skipped (`Infer.appSkip`);
  zero domain materialization and zero `Π`-node allocation! -/
  | skipArg (nextClo : LazyTypeClo)
  /-- Caller must check `Infer arg ta ∧ DefEq ta domMat`, then advance with `nextClo`! -/
  | needArgCheck (domMat : ExprId) (arg : ExprId) (nextClo : LazyTypeClo)
  /-- Fuel/capacity/invalid-`pwCode` bailout. -/
  | fallback
  deriving Inhabited

/-- Advance `clo` by ONE application-spine argument `arg` with ZERO intermediate `Π`-node
allocations:
1. If `clo.typeExpr` is NOT `etagForallE`, materializes `clo` ONCE and requests `.needWhnf`.
2. If `clo.typeExpr = ∀ (x : domRaw), codBody` with effective `pwCode = effPw`:
   - Computes `nextClo` by pushing `arg` onto `wm.envExprs` (or keeping `envLen = 0` when
     `clo.envLen == 0 && isExactClosedArena a codBody`!).
   - If `isIO && effPw == pwCodeNever`, skips materializing `domRaw` completely (`.skipArg`)!
   - Otherwise materializes ONLY `domRaw` via fused `wmInstLvlAndEnv` (`.needArgCheck`)! -/
def lazySpineStep (isIO : Bool) (epoch : UInt32) (instFuel : Nat)
    (a : ConIxArena) (wm : WmArea) (clo : LazyTypeClo) (arg : ExprId) :
    ConIxArena × WmArea × LazySpineStepRes :=
  if !isValidHandle32 clo.typeExpr || !isValidHandle32 arg then
    (a, wm, .fallback)
  else if a.exprTag clo.typeExpr != etagForallE then
    let (a1, matTy) := clo.materialize a wm epoch instFuel
    let wm1 := clo.restoreWm wm
    if isSentinel32 matTy then (a1, wm1, .fallback)
    else (a1, wm1, .needWhnf matTy)
  else
    let domRaw := a.exprArg0 clo.typeExpr
    let codBody := a.exprArg1 clo.typeExpr
    let pwRaw := a.exprPwCode clo.typeExpr
    let effPw :=
      if clo.lvlLen == (0 : UInt32) then pwRaw
      else pwCodeSubstFromBuf a wm clo.lvlBase clo.lvlLen pwRaw
    if !pwCodeValid effPw then
      (a, wm, .fallback)
    else
      -- Advance `wm.envExprs` for `codBody` with strict RC=0 on `wm`:
      -- materialize `domRaw` BEFORE pushing `arg` onto `wm.envExprs`!
      let codClosed := clo.envLen == (0 : UInt32) && isExactClosedArena a codBody
      if isIO && effPw == pwCodeNever then
        if codClosed then
          (a, wm, .skipArg ⟨codBody, clo.envBase, (0 : UInt32), clo.lvlBase, clo.lvlLen⟩)
        else
          let (wmP, okP) := wm.pushEnv arg
          if !okP then (a, wmP, .fallback)
          else (a, wmP, .skipArg ⟨codBody, clo.envBase, clo.envLen + (1 : UInt32), clo.lvlBase, clo.lvlLen⟩)
      else
        let (a1, domMat) :=
          wmInstLvlAndEnv wm clo.lvlBase clo.lvlLen clo.envBase clo.envLen epoch instFuel a (0 : UInt32) domRaw
        if isSentinel32 domMat then (a1, wm, .fallback)
        else if codClosed then
          (a1, wm, .needArgCheck domMat arg ⟨codBody, clo.envBase, (0 : UInt32), clo.lvlBase, clo.lvlLen⟩)
        else
          let (wmP, okP) := wm.pushEnv arg
          if !okP then (a1, wmP, .fallback)
          else (a1, wmP, .needArgCheck domMat arg ⟨codBody, clo.envBase, clo.envLen + (1 : UInt32), clo.lvlBase, clo.lvlLen⟩)

/-- Materialize the final residual type at the end of a lazy application spine and restore
`wm`'s `(envSp, lvlSp, argSp)` watermarks cleanly! -/
@[inline] def lazySpineFinish (epoch : UInt32) (instFuel : Nat)
    (a : ConIxArena) (wm : WmArea) (clo : LazyTypeClo) (argBase : UInt32) :
    ConIxArena × WmArea × ExprId :=
  let (a1, resTy) := clo.materialize a wm epoch instFuel
  let wm1 := (clo.restoreWm wm).setArgSp argBase
  (a1, wm1, resTy)

end Ix.ConIx
