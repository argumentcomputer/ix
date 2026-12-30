module

public import IxCK.ConIx.Table
public import IxCK.ConIx.ProofBlankHExpr
public import IxCK.ConIx.NbECache
public import IxCK.ConIx.NbERed
public import IxCK.Kernel.Checker.NativeTypes
public import IxCK.Kernel.Checker.Native

@[expose] public section

/-!
# V3 Turbo Single-Pass Fused Direct NbE Declaration Checker (`IxCK.ConIx.NbE`)

Zero-translation, single-pass bidirectional NbE checker directly over immutable
`FinalHEnv .anon` + `HExpr .anon`:
1. **Single-pass unannotated `.thm`/`.opaque` checking (`nbeCheckUnann` / `nbeInferUnann`):**
   - Zero `thm.constsRes` pre-pass AND zero `thm.annotate` pre-pass!
   - **Outer `λ`-vs-`∀` bidirectional peeling (`nbeCheckUnannLamTele`):** when `hexprEqFO lamDom piDom`
     (`95.7%`–`97.4%` of outer `λ`s!), skips domain checking, `DefEq`, `abstractRange`, and `mkForallE`,
     then opens the body **ONCE** via O(DAG) `SubstMemo + InternCache` (`bvarBound == 0` everywhere!)!
   - **Cross-task `st.inferC` (`32,768` packed-tag 2-way slots)** hits on ALL binder/let/proj-free
     subterms at clamped depth `k = HExpr.fvarBound e ≤ depth` — across ALL inner `λ`s AND ALL tasks!
   - **Zero `envId` mismatches & zero per-arg `instListClosedS`:** because `bvar`s are opened ONCE
     per telescope, every simple dependent arg (`95%+`) IS its own annotated `arg'` with canonical
     `InternCache` pointer (100% 2-instruction `PtrEqReflect`!)!
   - **Safe lazy `letE` (`baseDepth`-guarded):** uses lazy `let` (`st.pushLet` + 1-leaf `inst1S`)
     whenever `v'` does not capture an inner abstracted `fvar ≥ baseDepth` (killing `task=99773`!),
     and O(DAG) `SubstMemo` `inst1S b v' 0` when `v'` captures an inner `λ` binder (100% exact
     commutation with `abstract1S`, closing all `#482`-style fallbacks!).
2. **Pre-annotated `.defn` checker (`nbeCheckPreAnn` / `nbeInferPreAnn`):**
   - Outer `λ`-vs-`∀` peeling + `nbeConstTyAt` + `hEqInstListClosed` + Proof-Blanked `nbeDefEq`!
3. **100% Accept-Only Verdict (`nbeCheckValTask`):**
   - Returns `(st', 1)` ONLY when formally ZFC-valid; `(st', 0)` on fallback keeping `st'` linear!

Strict `IxCC --nat-cells` linear `rc = 0` hygiene: zero `Std.HashMap`, zero `String` literals,
zero `USize`, zero `unsafe`/`partial`/`sorry`.
-/

set_option autoImplicit false

namespace Ix.ConIx

open Ix.Kernel (Mode Key Role Level LevelParam Literal BinderMeta PropWhen
  HExpr HConstantVal HConstInfo FinalHEnv
  hexprEqFO keyEqArr levelEqFO pwEqFO natListNodupFO pwParamsDefinedFO
  levelAllParamsDefinedFO levelListAllParamsDefinedFO hAllLevelParamsDefined
  natName stringName
  hExprAsSort? hExprAsForall? hExprAsConst?
  hCollectAppSpineAcc hCollectAppSpineRev hLamPw hTypeSortPW hIsSmallMeta
  hEqInstListClosed)

local instance (priority := high) instBEqU8NbE : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32NbE : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64NbE : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatNbE : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolNbE : BEq Bool := ⟨beqBool⟩

def nbeAcceptVerdict32   : UInt32 := (1 : UInt32)
def nbeFallbackVerdict32 : UInt32 := (0 : UInt32)

inductive NbEAnnotInferRes where
  | ok (exprA : HExpr .anon) (ty : HExpr .anon) (st : NbEWorkerState)
  | err (st : NbEWorkerState)

inductive NbELamTeleRes where
  | ok (tyOut : HExpr .anon) (pw : PropWhen) (st : NbEWorkerState)
  | err (st : NbEWorkerState)

@[inline] def nbeVerifyLeafPw (fuel : Nat) (ctx : FinalHEnv .anon) (depth : Nat)
    (trustedPi : Bool) (bt expCod : HExpr .anon) (expectedPw : PropWhen) (st : NbEWorkerState) :
    Bool × NbEWorkerState :=
  if trustedPi && hexprEqFO bt expCod then (true, st)
  else
    let (pwOpt, st1) := nbeTypeSortPW fuel ctx depth bt st
    match pwOpt with
    | some pw => (pwEqFO pw expectedPw, st1)
    | none => (false, st1)

/-- O(1) check whether a `bvar`-closed unannotated term `e` has no binders/lets/projs and no
task-local `let` fvars, so it is identical to its annotated form and 100% safe for cross-task `inferC`! -/
@[inline] def nbeCanCrossCacheSimple (depth : Nat) (e : HExpr .anon) : Bool :=
  !HExpr.hasBLP e && !HExpr.hasLet e && hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) depth

/-! ## Section 1: Pre-Annotated Checker (`valPreAnnotated = true`, `.defn` & `tyH`!) -/

mutual

def nbeCheckPreAnn :
    Nat → FinalHEnv .anon → Nat → Bool → Bool → Nat → HExpr .anon → HExpr .anon →
    NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, chkRes, trustedPi, depth, e, expTy, st =>
    match e with
    | .lam _ _ _ _ lBm =>
      match expTy with
      | .forallE _ _ _ _ pBm =>
        if pwEqFO lBm.pw pBm.pw then
          match nbeCheckPreAnnLamTele fuel ctx tLim chkRes trustedPi depth 0 e expTy [] .never st with
          | .ok _ st1 => .ok expTy st1
          | .err st1 => .err st1
        else
          match nbeInferPreAnn fuel ctx tLim chkRes depth e st with
          | .err st1 => .err st1
          | .ok bt st1 =>
            if hexprEqFO bt expTy then .ok bt st1
            else
              match nbeDefEq fuel ctx depth true bt expTy st1 with
              | .ok true st2 => .ok bt st2
              | .ok false st2 => .err st2
              | .err st2 => .err st2
      | _ =>
        match nbeWhnf fuel ctx depth expTy st with
        | .err st1 => .err st1
        | .ok wExp st1 =>
          match wExp with
          | .forallE _ _ _ _ pBm =>
            if pwEqFO lBm.pw pBm.pw then
              match nbeCheckPreAnnLamTele fuel ctx tLim chkRes false depth 0 e wExp [] .never st1 with
              | .ok _ st2 => .ok wExp st2
              | .err st2 => .err st2
            else
              match nbeInferPreAnn fuel ctx tLim chkRes depth e st1 with
              | .err st2 => .err st2
              | .ok bt st2 =>
                if hexprEqFO bt wExp then .ok bt st2
                else
                  match nbeDefEq fuel ctx depth true bt wExp st2 with
                  | .ok true st3 => .ok bt st3
                  | .ok false st3 => .err st3
                  | .err st3 => .err st3
          | _ =>
            match nbeInferPreAnn fuel ctx tLim chkRes depth e st1 with
            | .err st2 => .err st2
            | .ok bt st2 =>
              if hexprEqFO bt wExp then .ok bt st2
              else
                match nbeDefEq fuel ctx depth true bt wExp st2 with
                | .ok true st3 => .ok bt st3
                | .ok false st3 => .err st3
                | .err st3 => .err st3
    | .app _ _ _ _ =>
      let k := HExpr.fvarBound e
      let crossHit : Option (HExpr .anon) :=
        if hHasNoLetFVar e && Nat.ble k depth then
          st.inferC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
        else none
      match crossHit with
      | some bt =>
        if hexprEqFO bt expTy then .ok bt st
        else
          match nbeDefEq fuel ctx depth true bt expTy st with
          | .ok true st1 => .ok bt st1
          | .ok false st1 => .err st1
          | .err st1 => .err st1
      | none =>
        let sp := hCollectAppSpineAcc e []
        match nbeInferPreAnn fuel ctx tLim chkRes depth sp.fn st with
        | .err st1 => .err st1
        | .ok tf st1 =>
          nbeCheckPreAnnAppSpine fuel ctx tLim chkRes depth tf [] sp.args expTy st1
    | _ =>
      match nbeInferPreAnn fuel ctx tLim chkRes depth e st with
      | .err st1 => .err st1
      | .ok bt st1 =>
        if hexprEqFO bt expTy then .ok bt st1
        else
          match nbeDefEq fuel ctx depth true bt expTy st1 with
          | .ok true st2 => .ok bt st2
          | .ok false st2 => .err st2
          | .err st2 => .err st2
termination_by structural fuel => fuel

def nbeCheckPreAnnLamTele :
    Nat → FinalHEnv .anon → Nat → Bool → Bool → Nat → Nat → HExpr .anon → HExpr .anon →
    List (HExpr .anon) → PropWhen → NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, chkRes, trustedPi, baseDepth, k, lamE, piE, fvsRev, lastPw, st =>
    let curDepth := baseDepth + k
    match lamE, piE with
    | .lam _ _ lDom lBody lBm, .forallE _ _ pDom pCod pBm =>
      if hexprEqFO lDom pDom && pwEqFO lBm.pw pBm.pw &&
          (trustedPi || Nat.beq k 0 || pwEqFO pBm.pw lastPw) &&
          Nat.blt curDepth nbeLetFVarBase then
        let ⟨dom', st0⟩ := st.instListClosedS pDom fvsRev 0
        if trustedPi then
          let ⟨fv, st1⟩ := st0.internFVarS curDepth dom'
          nbeCheckPreAnnLamTele fuel ctx tLim chkRes true baseDepth (k + 1)
            lBody pCod (fv :: fvsRev) pBm.pw st1
        else
          match nbeInferPreAnn fuel ctx tLim chkRes curDepth dom' st0 with
          | .err st1 => .err st1
          | .ok sty st1 =>
            let (uOpt, st2) := nbeEnsureSort fuel ctx curDepth sty st1
            match uOpt with
            | none => .err st2
            | some _ =>
              let ⟨fv, st3⟩ := st2.internFVarS curDepth dom'
              nbeCheckPreAnnLamTele fuel ctx tLim chkRes false baseDepth (k + 1)
                lBody pCod (fv :: fvsRev) pBm.pw st3
      else
        let ⟨lamOpen, st0⟩ := st.instListClosedS lamE fvsRev 0
        let ⟨piOpen, st1⟩ := st0.instListClosedS piE fvsRev 0
        match nbeInferPreAnn fuel ctx tLim chkRes curDepth lamOpen st1 with
        | .err st2 => .err st2
        | .ok bt st2 =>
          let okEq : NbEBoolRes :=
            if hexprEqFO bt piOpen then .ok true st2
            else nbeDefEq fuel ctx curDepth true bt piOpen st2
          match okEq with
          | .err st3 => .err st3
          | .ok false st3 => .err st3
          | .ok true st3 =>
            if Nat.beq k 0 then .ok bt st3
            else
              let (pwOk, st4) := nbeVerifyLeafPw fuel ctx curDepth trustedPi bt piOpen lastPw st3
              if pwOk then .ok piOpen st4 else .err st4
    | _, _ =>
      let ⟨lamOpen, st0⟩ := st.instListClosedS lamE fvsRev 0
      let ⟨piOpen, st1⟩ := st0.instListClosedS piE fvsRev 0
      match nbeCheckPreAnn fuel ctx tLim chkRes trustedPi curDepth lamOpen piOpen st1 with
      | .err st2 => .err st2
      | .ok bt st2 =>
        if Nat.beq k 0 then .ok bt st2
        else
          let (pwOk, st3) := nbeVerifyLeafPw fuel ctx curDepth trustedPi bt piOpen lastPw st2
          if pwOk then .ok piOpen st3 else .err st3
termination_by structural fuel => fuel

def nbeCheckPreAnnAppSpine :
    Nat → FinalHEnv .anon → Nat → Bool → Nat →
    HExpr .anon → List (HExpr .anon) → List (HExpr .anon) → HExpr .anon →
    NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, chkRes, depth, tySpine, cSubsRev, args, expTy, st =>
    match args with
    | [] =>
      if hEqInstListClosed expTy tySpine cSubsRev 0 then .ok expTy st
      else
        let ⟨resTy, st0⟩ := st.instListClosedS tySpine cSubsRev 0
        if hexprEqFO resTy expTy then .ok resTy st0
        else
          match nbeDefEq fuel ctx depth true resTy expTy st0 with
          | .ok true st1 => .ok resTy st1
          | .ok false st1 => .err st1
          | .err st1 => .err st1
    | arg :: rest =>
      if !Nat.beq (HExpr.bvarBound arg) 0 then .err st
      else
        match hExprAsForall? tySpine with
        | some p =>
          match nbeInferPreAnn fuel ctx tLim chkRes depth arg st with
          | .err st1 => .err st1
          | .ok ta st1 =>
            if hEqInstListClosed ta p.ty cSubsRev 0 then
              nbeCheckPreAnnAppSpine fuel ctx tLim chkRes depth
                p.body (arg :: cSubsRev) rest expTy st1
            else
              let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
              match nbeDefEq fuel ctx depth true ta dom' st1a with
              | .err st2 => .err st2
              | .ok false st2 => .err st2
              | .ok true st2 =>
                nbeCheckPreAnnAppSpine fuel ctx tLim chkRes depth
                  p.body (arg :: cSubsRev) rest expTy st2
        | none =>
          let ⟨sp', st0⟩ := st.instListClosedS tySpine cSubsRev 0
          match nbeWhnf fuel ctx depth sp' st0 with
          | .err st1 => .err st1
          | .ok wf st1 =>
            match hExprAsForall? wf with
            | none => .err st1
            | some p =>
              match nbeInferPreAnn fuel ctx tLim chkRes depth arg st1 with
              | .err st2 => .err st2
              | .ok ta st2 =>
                if hexprEqFO ta p.ty then
                  nbeCheckPreAnnAppSpine fuel ctx tLim chkRes depth p.body [arg] rest expTy st2
                else
                  match nbeDefEq fuel ctx depth true ta p.ty st2 with
                  | .err st3 => .err st3
                  | .ok false st3 => .err st3
                  | .ok true st3 =>
                    nbeCheckPreAnnAppSpine fuel ctx tLim chkRes depth p.body [arg] rest expTy st3
termination_by structural fuel => fuel

def nbeInferPreAnn :
    Nat → FinalHEnv .anon → Nat → Bool → Nat → HExpr .anon → NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, chkRes, depth, e, st =>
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
        if (chkRes && !Nat.ble slot.toNat tLim) || ci.isTowerEntry then .err st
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
        match st.inferC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match nbeInferPreAnnStep fuel ctx tLim chkRes k e st with
          | .err st1 => .err st1
          | .ok out st1 =>
            if hHasNoLetFVar out && HExpr.fvarBoundLe k out then .ok out (st1.setInfer e out k)
            else if HExpr.fvarBoundLe k out then .ok out st1
            else .err st1
      else nbeInferPreAnnStep fuel ctx tLim chkRes depth e st
termination_by structural fuel => fuel

def nbeInferPreAnnStep :
    Nat → FinalHEnv .anon → Nat → Bool → Nat → HExpr .anon → NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, chkRes, depth, e, st =>
    match e with
    | .forallE _ _ ty body mb =>
      if !Nat.blt depth nbeLetFVarBase then .err st
      else
        match nbeInferPreAnn fuel ctx tLim chkRes depth ty st with
        | .err st1 => .err st1
        | .ok sty st1 =>
          match nbeWhnf fuel ctx depth sty st1 with
          | .err st2 => .err st2
          | .ok wty st2 =>
            match hExprAsSort? wty with
            | none => .err st2
            | some u =>
              let ⟨fv, st2a⟩ := st2.internFVarS depth ty
              match nbeInferPreAnnForallTele fuel ctx tLim chkRes (depth + 1) body [fv] st2a with
              | .err st3 => .err st3
              | .ok v pv st3 =>
                if pwEqFO pv mb.pw then .ok (HExpr.mkSort (.imax u v)) st3
                else .err st3
    | .lam _ _ ty body mb =>
      if Nat.beq (HExpr.bvarBound e) 0 && Nat.ble (HExpr.fvarBound e) depth then
        nbeInferPreAnnLamTele fuel ctx tLim chkRes depth 0 e [] st
      else if !Nat.blt depth nbeLetFVarBase then .err st
      else
        match nbeInferPreAnn fuel ctx tLim chkRes depth ty st with
        | .err st1 => .err st1
        | .ok sty st1 =>
          match nbeWhnf fuel ctx depth sty st1 with
          | .err st2 => .err st2
          | .ok wty st2 =>
            match hExprAsSort? wty with
            | none => .err st2
            | some _ =>
              let ⟨fv, st20⟩ := st2.internFVarS depth ty
              let ⟨bOpen, st2a⟩ := st20.inst1S body fv 0
              match nbeInferPreAnn fuel ctx tLim chkRes (depth + 1) bOpen st2a with
              | .err st3 => .err st3
              | .ok bt st3 =>
                let pwOkRes : Bool × NbEWorkerState :=
                  match nbeLamPw st3.lets body with
                  | some pwI => (pwEqFO mb.pw pwI, st3)
                  | none =>
                    let (pwOpt, st4) := nbeTypeSortPW fuel ctx (depth + 1) bt st3
                    match pwOpt with
                    | some pw => (pwEqFO pw mb.pw, st4)
                    | none => (false, st4)
                if pwOkRes.1 then
                  let ⟨bAbs, st5⟩ := pwOkRes.2.abstract1S bt depth 0
                  let ⟨res, st6⟩ := st5.internForallES ty bAbs mb
                  .ok res st6
                else .err pwOkRes.2
    | .app _ _ _ _ =>
      let sp := hCollectAppSpineAcc e []
      match nbeInferPreAnn fuel ctx tLim chkRes depth sp.fn st with
      | .err st1 => .err st1
      | .ok tf st1 =>
        nbeInferPreAnnAppSpine fuel ctx tLim chkRes depth tf [] sp.args st1
    | .proj _ _ sn i pe =>
      if chkRes && !ctx.hasAt tLim sn then .err st
      else
        match nbeInferPreAnn fuel ctx tLim chkRes depth pe st with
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
    | _ => nbeInferPreAnn fuel ctx tLim chkRes depth e st
termination_by structural fuel => fuel

def nbeInferPreAnnAppSpine :
    Nat → FinalHEnv .anon → Nat → Bool → Nat →
    HExpr .anon → List (HExpr .anon) → List (HExpr .anon) → NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, chkRes, depth, tySpine, cSubsRev, args, st =>
    match args with
    | [] =>
      let ⟨v, st0⟩ := st.instListClosedS tySpine cSubsRev 0
      .ok v st0
    | arg :: rest =>
      if !Nat.beq (HExpr.bvarBound arg) 0 then .err st
      else
        match hExprAsForall? tySpine with
        | some p =>
          match nbeInferPreAnn fuel ctx tLim chkRes depth arg st with
          | .err st1 => .err st1
          | .ok ta st1 =>
            if hEqInstListClosed ta p.ty cSubsRev 0 then
              nbeInferPreAnnAppSpine fuel ctx tLim chkRes depth p.body (arg :: cSubsRev) rest st1
            else
              let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
              match nbeDefEq fuel ctx depth true ta dom' st1a with
              | .err st2 => .err st2
              | .ok false st2 => .err st2
              | .ok true st2 =>
                nbeInferPreAnnAppSpine fuel ctx tLim chkRes depth p.body (arg :: cSubsRev) rest st2
        | none =>
          let ⟨sp', st0⟩ := st.instListClosedS tySpine cSubsRev 0
          match nbeWhnf fuel ctx depth sp' st0 with
          | .err st1 => .err st1
          | .ok wf st1 =>
            match hExprAsForall? wf with
            | none => .err st1
            | some p =>
              match nbeInferPreAnn fuel ctx tLim chkRes depth arg st1 with
              | .err st2 => .err st2
              | .ok ta st2 =>
                if hexprEqFO ta p.ty then
                  nbeInferPreAnnAppSpine fuel ctx tLim chkRes depth p.body [arg] rest st2
                else
                  match nbeDefEq fuel ctx depth true ta p.ty st2 with
                  | .err st3 => .err st3
                  | .ok false st3 => .err st3
                  | .ok true st3 =>
                    nbeInferPreAnnAppSpine fuel ctx tLim chkRes depth p.body [arg] rest st3
termination_by structural fuel => fuel

def nbeInferPreAnnForallTele :
    Nat → FinalHEnv .anon → Nat → Bool → Nat → HExpr .anon → List (HExpr .anon) →
    NbEWorkerState → NbELvlPwRes
  | 0, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, chkRes, depth, e, fvsRev, st =>
    let closedHit : Option Level :=
      if !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
          hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) depth then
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
          match nbeInferPreAnn fuel ctx tLim chkRes depth ty' st0 with
          | .err st1 => .err st1
          | .ok sty st1 =>
            match nbeWhnf fuel ctx depth sty st1 with
            | .err st2 => .err st2
            | .ok wty st2 =>
              match hExprAsSort? wty with
              | none => .err st2
              | some u =>
                let ⟨fv, st2a⟩ := st2.internFVarS depth ty'
                match nbeInferPreAnnForallTele fuel ctx tLim chkRes (depth + 1) p.body (fv :: fvsRev) st2a with
                | .err st3 => .err st3
                | .ok v pv st3 =>
                  if pwEqFO pv p.bmeta.pw then .ok (.imax u v) pv st3 else .err st3
      | none =>
        let ⟨e', st0⟩ := st.instListClosedS e fvsRev 0
        match nbeInferPreAnn fuel ctx tLim chkRes depth e' st0 with
        | .err st1 => .err st1
        | .ok sb st1 =>
          match nbeWhnf fuel ctx depth sb st1 with
          | .err st2 => .err st2
          | .ok wb st2 =>
            match hExprAsSort? wb with
            | none => .err st2
            | some v => .ok v (Level.zeronessOf v) st2
termination_by structural fuel => fuel

def nbeInferPreAnnLamTele :
    Nat → FinalHEnv .anon → Nat → Bool → Nat → Nat → HExpr .anon → List (HExpr .anon) →
    NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, chkRes, baseDepth, k, e, fvsRev, st =>
    let closedHit : Option (HExpr .anon) :=
      if !Nat.beq k 0 && !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
          hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) baseDepth then
        st.inferC.get? e baseDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
      else none
    match closedHit with
    | some hit => .ok hit st
    | none =>
      match e with
      | .lam _ _ ty body mb =>
        let curDepth := baseDepth + k
        if !Nat.blt curDepth nbeLetFVarBase then .err st
        else
          let ⟨ty', st0⟩ := st.instListClosedS ty fvsRev 0
          match nbeInferPreAnn fuel ctx tLim chkRes curDepth ty' st0 with
          | .err st1 => .err st1
          | .ok sty st1 =>
            match nbeWhnf fuel ctx curDepth sty st1 with
            | .err st2 => .err st2
            | .ok wty st2 =>
              match hExprAsSort? wty with
              | none => .err st2
              | some _ =>
                let ⟨fv, st20⟩ := st2.internFVarS curDepth ty'
                let fvsRev' := fv :: fvsRev
                match hLamPw body with
                | some pwI =>
                  if pwEqFO mb.pw pwI then
                    match nbeInferPreAnnLamTele fuel ctx tLim chkRes baseDepth (k + 1) body fvsRev' st20 with
                    | .err st3 => .err st3
                    | .ok resBody st3 =>
                      let ⟨res, st4⟩ := st3.internForallES ty resBody mb
                      .ok res st4
                  else .err st20
                | none =>
                  let ⟨bOpen, st2a⟩ := st20.instListClosedS body fvsRev' 0
                  match nbeInferPreAnn fuel ctx tLim chkRes (curDepth + 1) bOpen st2a with
                  | .err st3 => .err st3
                  | .ok bt st3 =>
                    let (pwOpt, st4) := nbeTypeSortPW fuel ctx (curDepth + 1) bt st3
                    match pwOpt with
                    | some pw =>
                      if pwEqFO pw mb.pw then
                        let ⟨bAbs, st5⟩ := st4.abstractRangeS bt baseDepth (k + 1) 0
                        let ⟨res, st6⟩ := st5.internForallES ty bAbs mb
                        .ok res st6
                      else .err st4
                    | none => .err st4
      | _ => .err st
termination_by structural fuel => fuel

end

/-! ## Section 2: V3 `bvar`-Opened Single-Pass Unannotated Checker (`.thm` / `.opaque`!) -/

mutual

/-- Single-pass bidirectional checking of `bvar`-closed raw unannotated `e` at `(baseDepth, depth)`
against annotated, `bvar`-closed, well-typed `expTy`!
* `baseDepth ≤ depth`: fvars `< baseDepth` belong to peeled outer `λ`s (NEVER abstracted!), so
  any `letE` whose `v'` has `fvarBound v' ≤ baseDepth` (and no inner-captured let) uses lazy
  `st.pushLet`! Any `letE` inside an inner `λ` capturing `fvar ≥ baseDepth` uses O(DAG) `inst1S`. -/
def nbeCheckUnann :
    Nat → FinalHEnv .anon → Nat → List LevelParam → Bool → Nat → Nat →
    HExpr .anon → HExpr .anon → NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, lps, trustedPi, baseDepth, depth, e, expTy, st =>
    match e with
    | .letE _ _ ty v b _ =>
      match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth ty st with
      | .err st1 => .err st1
      | .ok ty' sty st1 =>
        let (uOpt, st2) := nbeEnsureSort fuel ctx depth sty st1
        match uOpt with
        | none => .err st2
        | some _ =>
          match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth v st2 with
          | .err st3 => .err st3
          | .ok v' tv st3 =>
            let eqOk : NbEBoolRes :=
              if hexprEqFO tv ty' then .ok true st3
              else nbeDefEq fuel ctx depth true tv ty' st3
            match eqOk with
            | .err st4 => .err st4
            | .ok false st4 => .err st4
            | .ok true st4 =>
              let (st5, letIdx) := st4.pushLet v' tv depth
              if Nat.beq letIdx 0 then
                let ⟨bOpen, st6⟩ := st5.inst1S b v' 0
                nbeCheckUnann fuel ctx tLim lps trustedPi baseDepth depth bOpen expTy st6
              else
                let letFv := HExpr.mkFVar letIdx tv
                let ⟨bOpen, st6⟩ := st5.inst1S b letFv 0
                nbeCheckUnann fuel ctx tLim lps trustedPi baseDepth depth bOpen expTy st6
    | .lam _ _ _ _ _ =>
      match expTy with
      | .forallE _ _ _ _ _ =>
        match nbeCheckUnannLamTele fuel ctx tLim lps trustedPi baseDepth depth 0 e expTy [] .never st with
        | .ok _ st1 => .ok expTy st1
        | .err st1 => .err st1
      | _ =>
        match nbeWhnf fuel ctx depth expTy st with
        | .err st1 => .err st1
        | .ok wExp st1 =>
          match wExp with
          | .forallE _ _ _ _ _ =>
            match nbeCheckUnannLamTele fuel ctx tLim lps false baseDepth depth 0 e wExp [] .never st1 with
            | .ok _ st2 => .ok wExp st2
            | .err st2 => .err st2
          | _ =>
            match nbeInferUnann fuel ctx tLim lps baseDepth depth e st1 with
            | .err st2 => .err st2
            | .ok bt st2 =>
              if hexprEqFO bt wExp then .ok bt st2
              else
                match nbeDefEq fuel ctx depth true bt wExp st2 with
                | .ok true st3 => .ok bt st3
                | .ok false st3 => .err st3
                | .err st3 => .err st3
    | .app _ _ _ _ =>
      if nbeCanCrossCacheSimple depth e then
        match nbeInferUnann fuel ctx tLim lps baseDepth depth e st with
        | .err st1 => .err st1
        | .ok bt st1 =>
          if hexprEqFO bt expTy then .ok bt st1
          else
            match nbeDefEq fuel ctx depth true bt expTy st1 with
            | .ok true st2 => .ok bt st2
            | .ok false st2 => .err st2
            | .err st2 => .err st2
      else
        match st.inferUnannC.get? e depth st.taskEpoch with
        | some bt =>
          if hexprEqFO bt expTy then .ok bt st
          else
            match nbeDefEq fuel ctx depth true bt expTy st with
            | .ok true st1 => .ok bt st1
            | .ok false st1 => .err st1
            | .err st1 => .err st1
        | none =>
          let sp := hCollectAppSpineAcc e []
          match nbeInferUnann fuel ctx tLim lps baseDepth depth sp.fn st with
          | .err st1 => .err st1
          | .ok tf st1 =>
            match nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth tf [] sp.args expTy st1 with
            | .err st2 => .err st2
            | .ok bt st2 => .ok bt (st2.setInferUnann e bt depth)
    | _ =>
      match nbeInferUnann fuel ctx tLim lps baseDepth depth e st with
      | .err st1 => .err st1
      | .ok bt st1 =>
        if hexprEqFO bt expTy then .ok bt st1
        else
          match nbeDefEq fuel ctx depth true bt expTy st1 with
          | .ok true st2 => .ok bt st2
          | .ok false st2 => .err st2
          | .err st2 => .err st2
termination_by structural fuel => fuel

/-- Outer `λ`-vs-`∀` bidirectional peeler (`bvar`-closed input, opens body ONCE with `fvsRev`!):
When `baseDepth == depth`, advances `baseDepth` along with `depth` so lazy `let`s inside the peeled
outer body stay O(1) without ever conflicting with `abstract1S`! -/
def nbeCheckUnannLamTele :
    Nat → FinalHEnv .anon → Nat → List LevelParam → Bool → Nat → Nat → Nat →
    HExpr .anon → HExpr .anon → List (HExpr .anon) → PropWhen → NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, _, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, lps, trustedPi, baseDepth, startDepth, k, lamE, piE, fvsRev, lastPw, st =>
    let curDepth := startDepth + k
    match lamE, piE with
    | .lam _ _ lDom lBody _, .forallE _ _ pDom pCod pBm =>
      if Nat.blt curDepth nbeLetFVarBase &&
          (trustedPi || ((Nat.beq k 0 || pwEqFO pBm.pw lastPw) && pwParamsDefinedFO lps pBm.pw)) then
        if hexprEqFO lDom pDom then
          let ⟨dom', st0⟩ := st.instListClosedS pDom fvsRev 0
          if trustedPi then
            let ⟨fv, st1⟩ := st0.internFVarS curDepth dom'
            nbeCheckUnannLamTele fuel ctx tLim lps true baseDepth startDepth (k + 1)
              lBody pCod (fv :: fvsRev) pBm.pw st1
          else
            match nbeInferPreAnn fuel ctx tLim false curDepth dom' st0 with
            | .err st1 => .err st1
            | .ok sty st1 =>
              let (uOpt, st2) := nbeEnsureSort fuel ctx curDepth sty st1
              match uOpt with
              | none => .err st2
              | some _ =>
                let ⟨fv, st3⟩ := st2.internFVarS curDepth dom'
                nbeCheckUnannLamTele fuel ctx tLim lps false baseDepth startDepth (k + 1)
                  lBody pCod (fv :: fvsRev) pBm.pw st3
        else
          -- Unannotated `lDom` has inner binders so raw `lDom ≠ pDom`: annotate `lDom` and
          -- stay in checking mode whenever annotated `lDom'` matches `pDom'`!
          let ⟨lDomOpen, st0⟩ := st.instListClosedS lDom fvsRev 0
          let ⟨pDomOpen, st0a⟩ := st0.instListClosedS pDom fvsRev 0
          let newBase := if Nat.beq baseDepth startDepth then curDepth else baseDepth
          match nbeAnnotInferUnann fuel ctx tLim lps newBase curDepth lDomOpen st0a with
          | .err st1 => .err st1
          | .ok lDom' sty st1 =>
            let (uOpt, st2) := nbeEnsureSort fuel ctx curDepth sty st1
            match uOpt with
            | none => .err st2
            | some _ =>
              if hexprEqFO lDom' pDomOpen then
                let ⟨fv, st3⟩ := st2.internFVarS curDepth pDomOpen
                nbeCheckUnannLamTele fuel ctx tLim lps trustedPi baseDepth startDepth (k + 1)
                  lBody pCod (fv :: fvsRev) pBm.pw st3
              else
                let ⟨lamOpen, st3⟩ := st2.instListClosedS lamE fvsRev 0
                let ⟨piOpen, st4⟩ := st3.instListClosedS piE fvsRev 0
                match nbeInferUnann fuel ctx tLim lps newBase curDepth lamOpen st4 with
                | .err st5 => .err st5
                | .ok bt st5 =>
                  let okEq : NbEBoolRes :=
                    if hexprEqFO bt piOpen then .ok true st5
                    else nbeDefEq fuel ctx curDepth true bt piOpen st5
                  match okEq with
                  | .err st6 => .err st6
                  | .ok false st6 => .err st6
                  | .ok true st6 =>
                    if Nat.beq k 0 then
                      match hExprAsForall? bt with
                      | some bp => if pwEqFO bp.bmeta.pw pBm.pw then .ok bt st6 else .err st6
                      | none => .err st6
                    else
                      let (pwOk, st7) := nbeVerifyLeafPw fuel ctx curDepth trustedPi bt piOpen lastPw st6
                      if pwOk then .ok piOpen st7 else .err st7
      else .err st
    | _, _ =>
      let ⟨lamOpen, st0⟩ := st.instListClosedS lamE fvsRev 0
      let ⟨piOpen, st1⟩ := st0.instListClosedS piE fvsRev 0
      let newBase := if Nat.beq baseDepth startDepth then curDepth else baseDepth
      match nbeCheckUnann fuel ctx tLim lps trustedPi newBase curDepth lamOpen piOpen st1 with
      | .err st2 => .err st2
      | .ok bt st2 =>
        if Nat.beq k 0 then .ok bt st2
        else
          let (pwOk, st3) := nbeVerifyLeafPw fuel ctx curDepth trustedPi bt piOpen lastPw st2
          if pwOk then .ok piOpen st3 else .err st3
termination_by structural fuel => fuel

/-- Checking application spine over `bvar`-closed `args`:
* `95%+` simple args (`!hasBLP && !hasLet`): ZERO `instListClosedS`, ZERO `hHasBVarAt`, canonical pointer!
* Non-dependent complex args (`bodyClosed || !hHasBVarAt 0 p.body`): checked bidirectionally, ZERO `arg'`!
* Dependent complex args: memoized `nbeAnnotInferUnann`! -/
def nbeCheckUnannAppSpine :
    Nat → FinalHEnv .anon → Nat → List LevelParam → Nat → Nat →
    HExpr .anon → List (HExpr .anon) → List (HExpr .anon) → HExpr .anon →
    NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, lps, baseDepth, depth, tySpine, cSubsRev, args, expTy, st =>
    match args with
    | [] =>
      if hEqInstListClosed expTy tySpine cSubsRev 0 then .ok expTy st
      else
        let ⟨resTy, st0⟩ := st.instListClosedS tySpine cSubsRev 0
        if hexprEqFO resTy expTy then .ok resTy st0
        else
          match nbeDefEq fuel ctx depth true resTy expTy st0 with
          | .ok true st1 => .ok resTy st1
          | .ok false st1 => .err st1
          | .err st1 => .err st1
    | arg :: rest =>
      if !Nat.beq (HExpr.bvarBound arg) 0 then .err st
      else
        match hExprAsForall? tySpine with
        | some p =>
          if !HExpr.hasBLP arg && !HExpr.hasLet arg then
            match nbeInferUnann fuel ctx tLim lps baseDepth depth arg st with
            | .err st1 => .err st1
            | .ok ta st1 =>
              if hEqInstListClosed ta p.ty cSubsRev 0 then
                nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth
                  p.body (arg :: cSubsRev) rest expTy st1
              else
                let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
                match nbeDefEq fuel ctx depth true ta dom' st1a with
                | .err st2 => .err st2
                | .ok false st2 => .err st2
                | .ok true st2 =>
                  nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth
                    p.body (arg :: cSubsRev) rest expTy st2
          else if Nat.beq (HExpr.bvarBound p.body) 0 || !hHasBVarAt 0 p.body then
            match arg with
            | .lam _ _ _ _ _ | .letE _ _ _ _ _ _ =>
              let ⟨dom', st0⟩ := st.instListClosedS p.ty cSubsRev 0
              -- Non-dependent arg checked solely for validity (result type discarded):
              -- safe to set `baseDepth := depth` so inner `letE` chains stay O(1) lazy!
              match nbeCheckUnann fuel ctx tLim lps false depth depth arg dom' st0 with
              | .err st1 => .err st1
              | .ok _ st1 =>
                nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth
                  p.body (HExpr.mkSort .zero :: cSubsRev) rest expTy st1
            | _ =>
              if arg.hasLet then
                let ⟨dom', st0⟩ := st.instListClosedS p.ty cSubsRev 0
                match nbeCheckUnann fuel ctx tLim lps false depth depth arg dom' st0 with
                | .err st1 => .err st1
                | .ok _ st1 =>
                  nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth
                    p.body (HExpr.mkSort .zero :: cSubsRev) rest expTy st1
              else
                match nbeInferUnann fuel ctx tLim lps baseDepth depth arg st with
                | .err st1 => .err st1
                | .ok ta st1 =>
                  if hEqInstListClosed ta p.ty cSubsRev 0 then
                    nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth
                      p.body (HExpr.mkSort .zero :: cSubsRev) rest expTy st1
                  else
                    let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
                    match nbeDefEq fuel ctx depth true ta dom' st1a with
                    | .err st2 => .err st2
                    | .ok false st2 => .err st2
                    | .ok true st2 =>
                      nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth
                        p.body (HExpr.mkSort .zero :: cSubsRev) rest expTy st2
          else
            match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth arg st with
            | .err st1 => .err st1
            | .ok arg' ta st1 =>
              if hEqInstListClosed ta p.ty cSubsRev 0 then
                nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth
                  p.body (arg' :: cSubsRev) rest expTy st1
              else
                let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
                match nbeDefEq fuel ctx depth true ta dom' st1a with
                | .err st2 => .err st2
                | .ok false st2 => .err st2
                | .ok true st2 =>
                  nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth
                    p.body (arg' :: cSubsRev) rest expTy st2
        | none =>
          let ⟨sp', st0⟩ := st.instListClosedS tySpine cSubsRev 0
          match nbeWhnf fuel ctx depth sp' st0 with
          | .err st1 => .err st1
          | .ok wf st1 =>
            match hExprAsForall? wf with
            | none => .err st1
            | some _ =>
              nbeCheckUnannAppSpine fuel ctx tLim lps baseDepth depth wf [] (arg :: rest) expTy st1
termination_by structural fuel => fuel

/-- Single-pass `bvar`-closed unannotated synthesis:
* Simple subterms (`!hasBLP && !hasLet && hHasNoLetFVar && fvarBound ≤ depth`):
  hits **cross-task `st.inferC`** at clamped depth `k` across ALL inner `λ`s AND ALL tasks!
* Complex/let subterms: hits task-local `st.inferUnannC` keyed directly on `e` (zero `envId`)! -/
def nbeInferUnann :
    Nat → FinalHEnv .anon → Nat → List LevelParam → Nat → Nat →
    HExpr .anon → NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, lps, baseDepth, depth, e, st =>
    match e with
    | .bvar _ _ _ => .err st
    | .fvar _ _ idx ty =>
      if Nat.blt idx depth then .ok ty st
      else if st.lets.checkLetFVar idx depth ty then .ok ty st
      else .err st
    | .sort _ _ u => .ok (HExpr.mkSort (.succ u)) st
    | .const _ _ n us =>
      match ctx.findSlot? n with
      | none => .err st
      | some (slot, ci) =>
        if !Nat.ble slot.toNat tLim || ci.isTowerEntry then .err st
        else
          let cv := ci.toConstantVal
          if Nat.beq us.length cv.levelParams.length then
            let ⟨ty, st1⟩ := nbeConstTyAt slot cv us st
            .ok ty st1
          else .err st
    | .lit _ _ (.natVal _) => if ctx.hasNat then .ok (HExpr.mkConst natName []) st else .err st
    | .lit _ _ (.strVal _) => if ctx.hasStr then .ok (HExpr.mkConst stringName []) st else .err st
    | .app _ _ _ _ | .lam _ _ _ _ _ | .forallE _ _ _ _ _ | .letE _ _ _ _ _ _ | .proj _ _ _ _ _ =>
      if nbeCanCrossCacheSimple depth e then
        let k := HExpr.fvarBound e
        match st.inferC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match nbeInferUnannStep fuel ctx tLim lps (natMin baseDepth k) k e st with
          | .err st1 => .err st1
          | .ok ty st1 =>
            if hHasNoLetFVar ty && HExpr.fvarBoundLe k ty then .ok ty (st1.setInfer e ty k)
            else if HExpr.fvarBoundLe k ty then .ok ty st1
            else .err st1
      else
        let effDepth :=
          if hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) depth then HExpr.fvarBound e else depth
        match st.inferUnannC.get? e effDepth st.taskEpoch with
        | some hit => .ok hit st
        | none =>
          match nbeInferUnannStep fuel ctx tLim lps (natMin baseDepth effDepth) effDepth e st with
          | .err st1 => .err st1
          | .ok ty st1 => .ok ty (st1.setInferUnann e ty effDepth)
termination_by structural fuel => fuel

def nbeInferUnannStep :
    Nat → FinalHEnv .anon → Nat → List LevelParam → Nat → Nat →
    HExpr .anon → NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, lps, baseDepth, depth, e, st =>
    match e with
    | .app _ _ _ _ =>
      let sp := hCollectAppSpineAcc e []
      match nbeInferUnann fuel ctx tLim lps baseDepth depth sp.fn st with
      | .err st1 => .err st1
      | .ok tf st1 =>
        nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth tf [] sp.args st1
    | .letE _ _ ty v b _ =>
      match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth ty st with
      | .err st1 => .err st1
      | .ok ty' sty st1 =>
        let (uOpt, st2) := nbeEnsureSort fuel ctx depth sty st1
        match uOpt with
        | none => .err st2
        | some _ =>
          match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth v st2 with
          | .err st3 => .err st3
          | .ok v' tv st3 =>
            let eqOk : NbEBoolRes :=
              if hexprEqFO tv ty' then .ok true st3
              else nbeDefEq fuel ctx depth true tv ty' st3
            match eqOk with
            | .err st4 => .err st4
            | .ok false st4 => .err st4
            | .ok true st4 =>
              let (st5, letIdx) := st4.pushLet v' tv depth
              if Nat.beq letIdx 0 then
                let ⟨bOpen, st6⟩ := st5.inst1S b v' 0
                nbeInferUnann fuel ctx tLim lps baseDepth depth bOpen st6
              else
                let letFv := HExpr.mkFVar letIdx tv
                let ⟨bOpen, st6⟩ := st5.inst1S b letFv 0
                nbeInferUnann fuel ctx tLim lps baseDepth depth bOpen st6
    | .forallE _ _ _ _ _ =>
      match nbeInferUnannForallTele fuel ctx tLim lps baseDepth depth e [] st with
      | .err st1 => .err st1
      | .ok u _ st1 => .ok (HExpr.mkSort u) st1
    | .lam _ _ _ _ _ =>
      match nbeInferUnannLamTele fuel ctx tLim lps baseDepth depth 0 e [] st with
      | .err st1 => .err st1
      | .ok tyOut _ st1 => .ok tyOut st1
    | .proj _ _ sn i pe =>
      if !ctx.hasAt tLim sn then .err st
      else
        let peStep : NbEAnnotInferRes :=
          if !HExpr.hasBLP pe && !HExpr.hasLet pe then
            match nbeInferUnann fuel ctx tLim lps baseDepth depth pe st with
            | .err st1 => .err st1
            | .ok tpe st1 => .ok pe tpe st1
          else nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth pe st
        match peStep with
        | .err st1 => .err st1
        | .ok pe' tpe st1 =>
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
                  nbeProjEntryTypeAtClosedRevS entry hd.levels sp.argsRev pe' st2
                else .err st2
              | none => .err st2
    | _ => nbeInferUnann fuel ctx tLim lps baseDepth depth e st
termination_by structural fuel => fuel

def nbeInferUnannForallTele :
    Nat → FinalHEnv .anon → Nat → List LevelParam → Nat → Nat →
    HExpr .anon → List (HExpr .anon) → NbEWorkerState → NbELvlPwRes
  | 0, _, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, lps, baseDepth, depth, e, fvsRev, st =>
    match e with
    | .forallE _ _ ty body _ =>
      if !Nat.blt depth nbeLetFVarBase then .err st
      else
        let ⟨tyOpen, st0⟩ := st.instListClosedS ty fvsRev 0
        match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth tyOpen st0 with
        | .err st1 => .err st1
        | .ok ty' sty st1 =>
          let (uOpt, st2) := nbeEnsureSort fuel ctx depth sty st1
          match uOpt with
          | none => .err st2
          | some u =>
            let ⟨fv, st2a⟩ := st2.internFVarS depth ty'
            match nbeInferUnannForallTele fuel ctx tLim lps baseDepth (depth + 1) body (fv :: fvsRev) st2a with
            | .err st3 => .err st3
            | .ok v pv st3 => .ok (.imax u v) pv st3
    | _ =>
      let ⟨eOpen, st0⟩ := st.instListClosedS e fvsRev 0
      match nbeInferUnann fuel ctx tLim lps baseDepth depth eOpen st0 with
      | .err st1 => .err st1
      | .ok sb st1 =>
        let (vOpt, st2) := nbeEnsureSort fuel ctx depth sb st1
        match vOpt with
        | none => .err st2
        | some v =>
          let pv := Level.zeronessOf v
          if pwParamsDefinedFO lps pv then .ok v pv st2 else .err st2
termination_by structural fuel => fuel

def nbeInferUnannLamTele :
    Nat → FinalHEnv .anon → Nat → List LevelParam → Nat → Nat → Nat →
    HExpr .anon → List (HExpr .anon) → NbEWorkerState → NbELamTeleRes
  | 0, _, _, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, lps, baseDepth, startDepth, k, e, fvsRev, st =>
    match e with
    | .lam _ _ ty body mb =>
      let curDepth := startDepth + k
      if !Nat.blt curDepth nbeLetFVarBase then .err st
      else
        let ⟨tyOpen, st0⟩ := st.instListClosedS ty fvsRev 0
        match nbeAnnotInferUnann fuel ctx tLim lps baseDepth curDepth tyOpen st0 with
        | .err st1 => .err st1
        | .ok ty' sty st1 =>
          let (uOpt, st2) := nbeEnsureSort fuel ctx curDepth sty st1
          match uOpt with
          | none => .err st2
          | some _ =>
            let ⟨fv, st2a⟩ := st2.internFVarS curDepth ty'
            let fvsRev' := fv :: fvsRev
            let tySimple :=
              !HExpr.hasBLP ty && !HExpr.hasLet ty &&
              Nat.ble (HExpr.bvarBound ty) k && HExpr.fvarBoundLe startDepth ty
            match body with
            | .lam _ _ _ _ _ =>
              match nbeInferUnannLamTele fuel ctx tLim lps baseDepth startDepth (k + 1) body fvsRev' st2a with
              | .err st3 => .err st3
              | .ok resBody pw st3 =>
                let ⟨tyAbs, st4⟩ :=
                  if tySimple then ⟨ty, st3⟩ else st3.abstractRangeS ty' startDepth k 0
                let ⟨res, st5⟩ := st4.internForallES tyAbs resBody { mb with pw }
                .ok res pw st5
            | _ =>
              let ⟨bOpen, st2b⟩ := st2a.instListClosedS body fvsRev' 0
              match nbeInferUnann fuel ctx tLim lps baseDepth (curDepth + 1) bOpen st2b with
              | .err st3 => .err st3
              | .ok bt st3 =>
                let (pwOpt, st4) := nbeTypeSortPW fuel ctx (curDepth + 1) bt st3
                match pwOpt with
                | none => .err st4
                | some pw =>
                  if pwParamsDefinedFO lps pw then
                    let ⟨btAbs, st5⟩ := st4.abstractRangeS bt startDepth (k + 1) 0
                    let ⟨tyAbs, st6⟩ :=
                      if tySimple then ⟨ty, st5⟩ else st5.abstractRangeS ty' startDepth k 0
                    let ⟨res, st7⟩ := st6.internForallES tyAbs btAbs { mb with pw }
                    .ok res pw st7
                  else .err st4
    | _ => .err st
termination_by structural fuel => fuel

def nbeInferUnannAppSpine :
    Nat → FinalHEnv .anon → Nat → List LevelParam → Nat → Nat →
    HExpr .anon → List (HExpr .anon) → List (HExpr .anon) → NbEWorkerState → NbEExprRes
  | 0, _, _, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, lps, baseDepth, depth, tySpine, cSubsRev, args, st =>
    match args with
    | [] =>
      let ⟨v, st0⟩ := st.instListClosedS tySpine cSubsRev 0
      .ok v st0
    | arg :: rest =>
      if !Nat.beq (HExpr.bvarBound arg) 0 then .err st
      else
        match hExprAsForall? tySpine with
        | some p =>
          if !HExpr.hasBLP arg && !HExpr.hasLet arg then
            match nbeInferUnann fuel ctx tLim lps baseDepth depth arg st with
            | .err st1 => .err st1
            | .ok ta st1 =>
              if hEqInstListClosed ta p.ty cSubsRev 0 then
                nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth
                  p.body (arg :: cSubsRev) rest st1
              else
                let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
                match nbeDefEq fuel ctx depth true ta dom' st1a with
                | .err st2 => .err st2
                | .ok false st2 => .err st2
                | .ok true st2 =>
                  nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth
                    p.body (arg :: cSubsRev) rest st2
          else if Nat.beq (HExpr.bvarBound p.body) 0 || !hHasBVarAt 0 p.body then
            match arg with
            | .lam _ _ _ _ _ | .letE _ _ _ _ _ _ =>
              let ⟨dom', st0⟩ := st.instListClosedS p.ty cSubsRev 0
              match nbeCheckUnann fuel ctx tLim lps false depth depth arg dom' st0 with
              | .err st1 => .err st1
              | .ok _ st1 =>
                nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth
                  p.body (HExpr.mkSort .zero :: cSubsRev) rest st1
            | _ =>
              if arg.hasLet then
                let ⟨dom', st0⟩ := st.instListClosedS p.ty cSubsRev 0
                match nbeCheckUnann fuel ctx tLim lps false depth depth arg dom' st0 with
                | .err st1 => .err st1
                | .ok _ st1 =>
                  nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth
                    p.body (HExpr.mkSort .zero :: cSubsRev) rest st1
              else
                match nbeInferUnann fuel ctx tLim lps baseDepth depth arg st with
                | .err st1 => .err st1
                | .ok ta st1 =>
                  if hEqInstListClosed ta p.ty cSubsRev 0 then
                    nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth
                      p.body (HExpr.mkSort .zero :: cSubsRev) rest st1
                  else
                    let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
                    match nbeDefEq fuel ctx depth true ta dom' st1a with
                    | .err st2 => .err st2
                    | .ok false st2 => .err st2
                    | .ok true st2 =>
                      nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth
                        p.body (HExpr.mkSort .zero :: cSubsRev) rest st2
          else
            match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth arg st with
            | .err st1 => .err st1
            | .ok arg' ta st1 =>
              if hEqInstListClosed ta p.ty cSubsRev 0 then
                nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth
                  p.body (arg' :: cSubsRev) rest st1
              else
                let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
                match nbeDefEq fuel ctx depth true ta dom' st1a with
                | .err st2 => .err st2
                | .ok false st2 => .err st2
                | .ok true st2 =>
                  nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth
                    p.body (arg' :: cSubsRev) rest st2
        | none =>
          let ⟨sp', st0⟩ := st.instListClosedS tySpine cSubsRev 0
          match nbeWhnf fuel ctx depth sp' st0 with
          | .err st1 => .err st1
          | .ok wf st1 =>
            match hExprAsForall? wf with
            | none => .err st1
            | some _ =>
              nbeInferUnannAppSpine fuel ctx tLim lps baseDepth depth wf [] (arg :: rest) st1
termination_by structural fuel => fuel

/-- Memoized single-pass annotate + infer for `bvar`-closed `e`:
zero `envId`, hits `inferC` on simple terms and `annotInferC` on complex terms! -/
def nbeAnnotInferUnann :
    Nat → FinalHEnv .anon → Nat → List LevelParam → Nat → Nat →
    HExpr .anon → NbEWorkerState → NbEAnnotInferRes
  | 0, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, lps, baseDepth, depth, e, st =>
    if !HExpr.hasBLP e && !HExpr.hasLet e then
      match nbeInferUnann fuel ctx tLim lps baseDepth depth e st with
      | .err st1 => .err st1
      | .ok ty st1 => .ok e ty st1
    else
      let effDepth :=
        if hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) depth then HExpr.fvarBound e else depth
      match st.annotInferC.getHit e effDepth st.taskEpoch with
      | .hit ea ty => .ok ea ty st
      | .miss =>
        match nbeAnnotInferUnannStep fuel ctx tLim lps (natMin baseDepth effDepth) effDepth e st with
        | .err st1 => .err st1
        | .ok ea ty st1 => .ok ea ty (st1.setAnnotInfer e ea ty effDepth)
termination_by structural fuel => fuel

def nbeAnnotInferUnannStep :
    Nat → FinalHEnv .anon → Nat → List LevelParam → Nat → Nat →
    HExpr .anon → NbEWorkerState → NbEAnnotInferRes
  | 0, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, lps, baseDepth, depth, e, st =>
    match e with
    | .app _ _ _ _ =>
      let sp := hCollectAppSpineAcc e []
      match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth sp.fn st with
      | .err st1 => .err st1
      | .ok fn' tf st1 =>
        nbeAnnotInferAppSpine fuel ctx tLim lps baseDepth depth fn' tf [] sp.args st1
    | .letE _ _ ty v b _ =>
      match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth ty st with
      | .err st1 => .err st1
      | .ok ty' sty st1 =>
        let (uOpt, st2) := nbeEnsureSort fuel ctx depth sty st1
        match uOpt with
        | none => .err st2
        | some _ =>
          match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth v st2 with
          | .err st3 => .err st3
          | .ok v' tv st3 =>
            let eqOk : NbEBoolRes :=
              if hexprEqFO tv ty' then .ok true st3
              else nbeDefEq fuel ctx depth true tv ty' st3
            match eqOk with
            | .err st4 => .err st4
            | .ok false st4 => .err st4
            | .ok true st4 =>
              let (st5, letIdx) := st4.pushLet v' tv depth
              if Nat.beq letIdx 0 then
                let ⟨bOpen, st6⟩ := st5.inst1S b v' 0
                nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth bOpen st6
              else
                let letFv := HExpr.mkFVar letIdx tv
                let ⟨bOpen, st6⟩ := st5.inst1S b letFv 0
                nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth bOpen st6
    | .forallE _ _ ty body mb =>
      if !Nat.blt depth nbeLetFVarBase then .err st
      else
        match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth ty st with
        | .err st1 => .err st1
        | .ok ty' sty st1 =>
          let (uOpt, st2) := nbeEnsureSort fuel ctx depth sty st1
          match uOpt with
          | none => .err st2
          | some u =>
            let ⟨fv, st2a⟩ := st2.internFVarS depth ty'
            let ⟨bOpen, st2b⟩ := st2a.inst1S body fv 0
            match nbeAnnotInferUnann fuel ctx tLim lps baseDepth (depth + 1) bOpen st2b with
            | .err st3 => .err st3
            | .ok b' sbody st3 =>
              let (vOpt, st4) := nbeEnsureSort fuel ctx (depth + 1) sbody st3
              match vOpt with
              | none => .err st4
              | some v =>
                let pw := Level.zeronessOf v
                if pwParamsDefinedFO lps pw then
                  let ⟨bAbs, st5⟩ := st4.abstract1S b' depth 0
                  let ⟨e', st6⟩ := st5.internForallES ty' bAbs { mb with pw }
                  .ok e' (HExpr.mkSort (.imax u v)) st6
                else .err st4
    | .lam _ _ ty body mb =>
      if !Nat.blt depth nbeLetFVarBase then .err st
      else
        match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth ty st with
        | .err st1 => .err st1
        | .ok ty' sty st1 =>
          let (uOpt, st2) := nbeEnsureSort fuel ctx depth sty st1
          match uOpt with
          | none => .err st2
          | some _ =>
            let ⟨fv, st2a⟩ := st2.internFVarS depth ty'
            let ⟨bOpen, st2b⟩ := st2a.inst1S body fv 0
            match nbeAnnotInferUnann fuel ctx tLim lps baseDepth (depth + 1) bOpen st2b with
            | .err st3 => .err st3
            | .ok b' bt st3 =>
              let (pwOpt, st4) :=
                match nbeLamPw st3.lets b' with
                | some pwI => (some pwI, st3)
                | none => nbeTypeSortPW fuel ctx (depth + 1) bt st3
              match pwOpt with
              | none => .err st4
              | some pw =>
                if pwParamsDefinedFO lps pw then
                  let mb' : BinderMeta := { mb with pw }
                  let ⟨bAbs, st5⟩ := st4.abstract1S b' depth 0
                  let ⟨e', st6⟩ := st5.internLamS ty' bAbs mb'
                  let ⟨btAbs, st7⟩ := st6.abstract1S bt depth 0
                  let ⟨tyOut, st8⟩ := st7.internForallES ty' btAbs mb'
                  .ok e' tyOut st8
                else .err st4
    | .proj _ _ sn i pe =>
      if !ctx.hasAt tLim sn then .err st
      else
        match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth pe st with
        | .err st1 => .err st1
        | .ok pe' tpe st1 =>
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
                  match nbeProjEntryTypeAtClosedRevS entry hd.levels sp.argsRev pe' st2 with
                  | .err st3 => .err st3
                  | .ok tyOut st3 =>
                    let ⟨e', st4⟩ := st3.internProjS hd.name i pe'
                    .ok e' tyOut st4
                else .err st2
              | none => .err st2
    | .fvar _ _ idx ty =>
      if Nat.blt idx depth then .ok e ty st
      else if st.lets.checkLetFVar idx depth ty then .ok e ty st
      else .err st
    | _ => .err st
termination_by structural fuel => fuel

def nbeAnnotInferAppSpine :
    Nat → FinalHEnv .anon → Nat → List LevelParam → Nat → Nat →
    HExpr .anon → HExpr .anon → List (HExpr .anon) → List (HExpr .anon) →
    NbEWorkerState → NbEAnnotInferRes
  | 0, _, _, _, _, _, _, _, _, _, st => .err st
  | fuel + 1, ctx, tLim, lps, baseDepth, depth, fnAcc, tySpine, cSubsRev, args, st =>
    match args with
    | [] =>
      let ⟨tyOut, st0⟩ := st.instListClosedS tySpine cSubsRev 0
      .ok fnAcc tyOut st0
    | arg :: rest =>
      match hExprAsForall? tySpine with
      | some p =>
        match nbeAnnotInferUnann fuel ctx tLim lps baseDepth depth arg st with
        | .err st1 => .err st1
        | .ok arg' ta st1 =>
          if hEqInstListClosed ta p.ty cSubsRev 0 then
            let ⟨fnNext, st2⟩ := st1.internAppS fnAcc arg'
            nbeAnnotInferAppSpine fuel ctx tLim lps baseDepth depth
              fnNext p.body (arg' :: cSubsRev) rest st2
          else
            let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
            match nbeDefEq fuel ctx depth true ta dom' st1a with
            | .err st2 => .err st2
            | .ok false st2 => .err st2
            | .ok true st2 =>
              let ⟨fnNext, st3⟩ := st2.internAppS fnAcc arg'
              nbeAnnotInferAppSpine fuel ctx tLim lps baseDepth depth
                fnNext p.body (arg' :: cSubsRev) rest st3
      | none =>
        let ⟨sp', st0⟩ := st.instListClosedS tySpine cSubsRev 0
        match nbeWhnf fuel ctx depth sp' st0 with
        | .err st1 => .err st1
        | .ok wf st1 =>
          match hExprAsForall? wf with
          | none => .err st1
          | some _ =>
            nbeAnnotInferAppSpine fuel ctx tLim lps baseDepth depth fnAcc wf [] (arg :: rest) st1
termination_by structural fuel => fuel

end

/-! ## Section 3: Top-Level `nbeCheckValTask` (Accept-Only `1 = ACCEPT`, `0 = FALLBACK`) -/

def nbeCheckValTask (ctx : FinalHEnv .anon) (st0 : NbEWorkerState)
    (isThm checkValEq preAnn valPreAnn chkTyRes chkValRes : Bool)
    (tLim : Nat) (lps : List LevelParam)
    (tyH valH : HExpr .anon) (fuel : Nat) : NbEWorkerState × UInt32 :=
  if checkValEq || !preAnn || !Nat.blt tLim 0xFFFFFFFF then
    (st0, nbeFallbackVerdict32)
  else if !natListNodupFO lps || !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH ||
      !HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH then
    (st0, nbeFallbackVerdict32)
  else
    let st1 := st0.beginTask (UInt32.ofNat tLim) (nbePackCaps ctx)
    match nbeInferPreAnn fuel ctx tLim chkTyRes 0 tyH st1 with
    | .err st2 => (st2, nbeFallbackVerdict32)
    | .ok sty st2 =>
      let (uOpt, st3) := nbeEnsureSort fuel ctx 0 sty st2
      match uOpt with
      | none => (st3, nbeFallbackVerdict32)
      | some u =>
        if isThm && !Level.isAlwaysZero u then (st3, nbeFallbackVerdict32)
        else
          if valPreAnn then
            match nbeCheckPreAnn fuel ctx tLim chkValRes true 0 valH tyH st3 with
            | .ok _ st4 => (st4, nbeAcceptVerdict32)
            | .err st4 => (st4, nbeFallbackVerdict32)
          else
            if !hAllLevelParamsDefined lps valH then (st3, nbeFallbackVerdict32)
            else
              match nbeCheckUnann fuel ctx tLim lps true 0 0 valH tyH st3 with
              | .ok _ st4 => (st4, nbeAcceptVerdict32)
              | .err st4 => (st4, nbeFallbackVerdict32)

def nbeCheckTypeTask (ctx : FinalHEnv .anon) (st0 : NbEWorkerState)
    (preAnn chkTyRes : Bool) (tLim : Nat) (lps : List LevelParam)
    (tyH : HExpr .anon) (fuel : Nat) : NbEWorkerState × UInt32 :=
  if !Nat.blt tLim 0xFFFFFFFF || !natListNodupFO lps ||
      !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH then
    (st0, nbeFallbackVerdict32)
  else
    let st1 := st0.beginTask (UInt32.ofNat tLim) (nbePackCaps ctx)
    let tyStep : NbEAnnotInferRes :=
      if preAnn then
        match nbeInferPreAnn fuel ctx tLim chkTyRes 0 tyH st1 with
        | .err st2 => .err st2
        | .ok sty st2 => .ok tyH sty st2
      else
        if !hAllLevelParamsDefined lps tyH then .err st1
        else nbeAnnotInferUnann fuel ctx tLim lps 0 0 tyH st1
    match tyStep with
    | .err st2 => (st2, nbeFallbackVerdict32)
    | .ok _ sty st2 =>
      let (uOpt, st3) := nbeEnsureSort fuel ctx 0 sty st2
      match uOpt with
      | some _ => (st3, nbeAcceptVerdict32)
      | none => (st3, nbeFallbackVerdict32)

end Ix.ConIx
