module

public import IxCK.Kernel.Env.FinalEnv
public import IxCK.Kernel.Checker.CoreHelpers

@[expose] public section

/-!
# Shard-immutable limit-free fast checker (`CoreFinal`)

Limit-free twin of `IxCK/Kernel/Checker/CoreFast.lean` operating over a single
shard-immutable `ctx : FinalEnv md` (`FinalTrie` + 3 monotone capability flags).

Design highlights:
* **Zero `limit : Nat` parameter** on all 34 reduction/defeq/inferIO mutual
  functions, all 4 `inferFinal` mutual functions, `annotateFinal`,
  `ensureSortFinal`, and `isDefEqFinal`: `-1` column on every kernel chip and
  100% cross-declaration Formal Aiur trace memoization across a shard.
* **O(1) capability guards**: `ctx.hasNat`, `ctx.hasStr`, `ctx.hasPUnit` replace
  repeated `natLitSupportedIdx`/`strLitSupportedIdx`/`isUnitLikeTyIdx` trie walks.
* **Zero closures, 1-level `match`, shallow mutual AST**: preserves the exact
  constructor-splitting and value-depth profile of `CoreFast.lean`.

Soundness against `Ix.Kernel.Rules` (under `FinalEnvAgree ∧ EnvWF ∧
RecCtorsResolved ∧ NatOpGuardInv ∧ constsResolve`) and exact counter-`0`
equality with `CoreFast` are proved in `IxCK/Kernel/Verify/CoreFinal.lean`.
-/

namespace Ix.Kernel

/-! ## Limit-free head/plan helpers over `FinalEnv` -/

/-- Limit-free direct constant-head delta unfolding without `getAppFn`/`mkAppN`. -/
def unfoldConstHeadFinal (ctx : FinalEnv md) : Expr md → Option (Expr md)
  | .const n us =>
    match finalFind? ctx.trie n with
    | none => none
    | some ci =>
      match ci with
      | .defnInfo cv value _ =>
        if Nat.beq us.length cv.levelParams.length then
          some (exprInstLevelParamsFO cv.levelParams us value)
        else none
      | .axiomInfo _ => none | .thmInfo _ _ => none | .indInfo _ _ => none
      | .ctorInfo _ _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
  | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
  | .lit _ => none | .proj _ _ _ => none

/-- Limit-free saturated/over-applied recursor arity check. -/
def recArityFinal (ctx : FinalEnv md) (n : Key md) (us : List Level)
    (nArgs : Nat) : Option Nat :=
  match finalFind? ctx.trie n with
  | none => none
  | some ci =>
    match ciAsRecInfo? ci with
    | none => none
    | some rp =>
      let need := rp.majorIdx + 1
      if Nat.ble need nArgs && Nat.beq us.length rp.cv.levelParams.length then
        some need
      else none

/-- Limit-free classification of `majorToCtorFinal` rescue dispatch. -/
def rescuePlanFinal (ctx : FinalEnv md) (rules : List (RecRule md))
    (major : Expr md) : RescuePlan md :=
  if isCtorAppFinal ctx major then .none
  else
    match rules with
    | [] => .none
    | rl :: rest =>
      match rest with
      | _ :: _ => .none
      | [] =>
        match finalFind? ctx.trie rl.ctor with
        | none => .none
        | some cic =>
          match ciAsCtorInfo? cic with
          | none => .none
          | some cp =>
            match exprAsConst? (cp.cv.type.piResult).getAppFn with
            | none => .none
            | some hd =>
              match finalFind? ctx.trie hd.name with
              | none => .none
              | some ciT =>
                match ciAsIndInfo? ciT with
                | none => .none
                | some ip =>
                  if rl.k then .k rl cp.cv cp.nParams hd.name
                  else if rl.eta then .eta rl cp.cv hd.name ip.cv ip.caps
                  else if keyEqFO hd.name andName then .andR rl cp.cv cp.nParams
                  else .none

/-- Limit-free validated recursor-head lookup for `iotaRecFinal`. -/
def iotaRecHeadFinal (ctx : FinalEnv md) (e : Expr md) : Option (IotaRecHead md) :=
  let sp := collectAppSpineAcc e []
  match exprAsConst? sp.fn with
  | none => none
  | some hd =>
    match finalFind? ctx.trie hd.name with
    | none => none
    | some ci =>
      match ciAsRecInfo? ci with
      | none => none
      | some rp =>
        if Nat.beq sp.args.length (rp.majorIdx + 1) &&
            Nat.beq hd.levels.length rp.cv.levelParams.length then
          some ⟨hd.name, hd.levels, rp.cv, rp.majorIdx, rp.ruleParams, rp.rules, sp.args⟩
        else none

/-- Limit-free validated constructor-major rule match for `iotaRecFinal`. -/
def iotaMajorRuleFinal (ctx : FinalEnv md) (rules : List (RecRule md))
    (major : Expr md) : Option (IotaMajorRule md) :=
  let sp := collectAppSpineAcc major []
  match exprAsConst? sp.fn with
  | none => none
  | some hd =>
    match finalFind? ctx.trie hd.name with
    | none => none
    | some cicj =>
      match ciAsCtorInfo? cicj with
      | none => none
      | some cp =>
        match findRecRuleByCtor hd.name rules with
        | none => none
        | some rl =>
          if Nat.beq sp.args.length (rl.ctorParams + rl.nfields) then
            some ⟨hd.name, hd.levels, cp.cv, rl, sp.args⟩
          else none

/-- Limit-free validated header check for `structEtaCertWithFinal`. -/
def structEtaHeadFinal (ctx : FinalEnv md) (a wtb : Expr md) : Option (StructEtaHead md) :=
  let spA := collectAppSpineAcc a []
  match exprAsConst? spA.fn with
  | none => none
  | some hda =>
    match finalFind? ctx.trie hda.name with
    | none => none
    | some cic =>
      match ciAsCtorInfo? cic with
      | none => none
      | some cp =>
        if Nat.beq spA.args.length (cp.nParams + cp.nFields) then
          let spW := collectAppSpineAcc wtb []
          match exprAsConst? spW.fn with
          | none => none
          | some hdw =>
            match finalFind? ctx.trie hdw.name with
            | none => none
            | some ciT =>
              match ciAsIndInfo? ciT with
              | none => none
              | some ip =>
                if ip.caps.eta && optKeyEqFO ip.caps.etaCtor (some hda.name) &&
                    !keyListContainsFO reservedBasisNames hdw.name &&
                    !keyListContainsFO reservedBasisNames hda.name &&
                    Nat.beq spW.args.length ip.caps.etaParams &&
                    Nat.beq hdw.levels.length ip.cv.levelParams.length &&
                    natListEqFO cp.cv.levelParams ip.cv.levelParams &&
                    (towerSlotsAllFinal ctx hdw.name ip.caps.etaFields ||
                      recSlotsAllFinal ctx hdw.name ip.caps.etaFields) then
                  some ⟨hda.levels, spA.args, hdw.name, hdw.levels, ip.cv, ip.caps, spW.args⟩
                else none
        else none

/-- Limit-free validated header check for `structUnitHeadFinal`. -/
def structUnitHeadFinal (ctx : FinalEnv md) (wta : Expr md) : Option (StructUnitHead md) :=
  let sp := collectAppSpineRev wta
  match exprAsConst? sp.fn with
  | none => none
  | some hd =>
    match finalFind? ctx.trie hd.name with
    | none => none
    | some ciT =>
      match ciAsIndInfo? ciT with
      | none => none
      | some ip =>
        if ip.caps.unitlike && !keyListContainsFO reservedBasisNames hd.name &&
            Nat.beq sp.argsRev.length ip.caps.unitParams &&
            Nat.beq hd.levels.length ip.cv.levelParams.length then
          some ⟨hd.levels, ip.cv, listRevFast sp.argsRev⟩
        else none

/-- Limit-free, zero-fuel single `And` rescue slot guard (`j ∈ {0, 1}`). -/
def andRescueSlotOkFinal (ctx : FinalEnv md)
    (ctor : Key md) (nP : Nat) (ust : List Level) (j : Nat) : Bool :=
  match finalFindProj? ctx.trie andName j with
  | some e =>
    keyEqFO e.ctor ctor && Nat.beq e.numParams nP && Nat.beq e.numFields 2 &&
      e.fireOkPure ust
  | none => false

/-- Limit-free, zero-fuel `And` rescue slot guard (unrolled over `{0, 1}`). -/
def andRescueSlotsFinal (ctx : FinalEnv md)
    (ctor : Key md) (nP : Nat) (ust : List Level) : Bool :=
  andRescueSlotOkFinal ctx ctor nP ust 0 &&
  andRescueSlotOkFinal ctx ctor nP ust 1

/-- Limit-free single-lookup saturated/over-applied recursor head builder.
Accepts `argsRev` directly from 1-arg `collectAppSpineRev`, reversing only when
the head is a saturated recursor. -/
def recHeadFinal (ctx : FinalEnv md) (n : Key md) (us : List Level)
    (argsRev : List (Expr md)) : Option (IotaRecHead md) :=
  match finalFind? ctx.trie n with
  | none => none
  | some ci =>
    match ciAsRecInfo? ci with
    | none => none
    | some rp =>
      let need := rp.majorIdx + 1
      if Nat.ble need argsRev.length && Nat.beq us.length rp.cv.levelParams.length then
        let args := listRevFast argsRev
        let recArgs := if Nat.beq argsRev.length need then args else args.take need
        some ⟨n, us, rp.cv, rp.majorIdx, rp.ruleParams, rp.rules, recArgs⟩
      else none

/-- The application arm of head normalisation returns the input immediately at these
heads. The test preserves the rejecting arms for let and loose variable heads. -/
@[inline] def inertApplicationFinal (ctx : FinalEnv md) (e : Expr md) : Bool :=
  match e with
  | .app _ _ =>
    let sp := collectAppSpineRev e
    match sp.fn with
    | .const n us => (recHeadFinal ctx n us sp.argsRev).isNone
    | .fvar _ _ => true | .sort _ => true | .forallE _ _ _ => true | .lit _ => true
    | .app _ _ => true
    | .lam _ _ _ => false | .proj _ _ _ => false | .bvar _ => false | .letE _ _ _ _ => false
  | .const _ _ => false | .fvar _ _ => false | .sort _ => false | .forallE _ _ _ => false
  | .lit _ => false | .lam _ _ _ => false | .proj _ _ _ => false | .bvar _ => false | .letE _ _ _ _ => false

/-- Preserve the extra recursive call and bound check when normalisation
would rebase to a smaller depth. At zero fuel a neighbouring call always fails,
even when head normalisation is skipped. -/
@[inline] def needsWhnfCoreFinal (ctx : FinalEnv md) (depth : Nat) (e : Expr md) : Bool :=
  exprNeedsWhnfCoreFO e && (Nat.blt (clampDepthFO depth e) depth || !inertApplicationFinal ctx e)

/-- Limit-free twin of `closedCtorHeadIdx`. -/
def closedCtorHeadFinal (ctx : FinalEnv md) (e : Expr md) : Option (Key md) :=
  match e with
  | .const c us =>
    match ctorShortcutHeadFinal ctx c with
    | none => none
    | some info =>
      if Nat.beq 0 info.arity && Nat.beq us.length info.ctorLevelParamsLen &&
          Nat.beq us.length info.indLevelParams.length &&
          capsNeverZeroFO info.indLevelParams us info.caps then
        some c
      else none
  | .app _ _ =>
    let sp := collectAppSpineRev e
    match sp.fn with
    | .const c us =>
      match ctorShortcutHeadFinal ctx c with
      | none => none
      | some info =>
        if Nat.beq sp.argsRev.length info.arity && Nat.beq us.length info.ctorLevelParamsLen &&
            Nat.beq us.length info.indLevelParams.length &&
            capsNeverZeroFO info.indLevelParams us info.caps then
          some c
        else none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
    | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .lam _ _ _ => none
  | .forallE _ _ _ => none | .letE _ _ _ _ => none | .lit _ => none | .proj _ _ _ => none

/-- Limit-free twin of `classifyCtorPairIdx`. -/
def classifyCtorPairFinal (ctx : FinalEnv md) (a b : Expr md) : CtorPairAction md :=
  match closedCtorHeadFinal ctx a with
  | some cA =>
    match closedCtorHeadFinal ctx b with
    | some cB => if keyEqFO cA cB then .sameCtor else .diffCtor
    | none => .leftCtor cA
  | none =>
    match closedCtorHeadFinal ctx b with
    | some cB => .rightCtor cB
    | none => .neither

/-- Limit-free O(1) `Red.natAddSucc` major step (`Nat.add b (k+1) ↦ Nat.succ (b + k)`). -/
def natAddSuccStepFinal (ctx : FinalEnv md) (e : Expr md) : Option (Expr md) :=
  match matchNatAddSuccFO e with
  | .none => none
  | .step b k =>
    if ctx.hasNat && natAddTyOkFinal ctx then
      some (.app (.const natSuccName []) (natAddLitFO b k))
    else none

/-- Non-mutual string-literal expansion step for `iotaRecFinal` and `whnfCoreFinal`. -/
def strLitWhnfStepFinal (ctx : FinalEnv md) (s : String) : StrLitStep md :=
  if ctx.hasStr then
    let eStr := strLitToConstructorFO s
    match unfoldDefinitionFinal ctx eStr with
    | some eStr' => .cont eStr'
    | none => .done eStr
  else .done (.lit (.strVal s))

/-- Non-mutual left string-literal expansion step for `defeqStuckFinal`. -/
def strLitDefEqStepLFinal (ctx : FinalEnv md) (st : String) (b' : Expr md) :
    Option (ExprPair md) :=
  if ctx.hasStr then
    match unfoldDefinitionFinal ctx (strLitToConstructorFO st) with
    | some eStr' => some ⟨eStr', b'⟩
    | none =>
      match matchStringOfListFO b' with
      | some x => some ⟨strLitToConstructorListNatFO st, x⟩
      | none => none
  else none

/-- Non-mutual right string-literal expansion step for `defeqStuckFinal`. -/
def strLitDefEqStepRFinal (ctx : FinalEnv md) (a' : Expr md) (st : String) :
    Option (ExprPair md) :=
  if ctx.hasStr then
    match unfoldDefinitionFinal ctx (strLitToConstructorFO st) with
    | some eStr' => some ⟨a', eStr'⟩
    | none =>
      match matchStringOfListFO a' with
      | some x => some ⟨x, strLitToConstructorListNatFO st⟩
      | none => none
  else none

/-! ## Limit-free core reduction, definitional equality, and inference -/

set_option maxHeartbeats 6400000 in
mutual

/-- First-order `reduceNat` (and 19 non-`Nat` native ops) over `FinalEnv`. -/
def reduceNatFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Option (Expr md))
  | 0, _, _, _ => .error ()
  | fuel + 1, ctx, depth, e =>
    match classifyNatRedFO e with
    | .none => .ok none
    | .prim => reducePrimFinal fuel ctx depth e
    | .succ b =>
      if ctx.hasNat then
        match whnfFinal fuel ctx depth b with
        | .error _ => .error ()
        | .ok wa =>
          match rawNatLit?FO wa with
          | some n => .ok (some (.lit (.natVal (n + 1))))
          | none => .ok none
      else .ok none
    | .pred b =>
      if natOpStoredFinal ctx natPredName then
        match whnfFinal fuel ctx depth b with
        | .error _ => .error ()
        | .ok wa =>
          match rawNatLit?FO wa with
          | some n => .ok (some (.lit (.natVal (n - 1))))
          | none => .ok none
      else .ok none
    | .bin c a b =>
      if isNatBinOp c && natOpStoredFinal ctx c then
        match whnfFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok wa =>
          match rawNatLit?FO wa with
          | some n₁ =>
            match whnfFinal fuel ctx depth b with
            | .error _ => .error ()
            | .ok wb =>
              match rawNatLit?FO wb with
              | some n₂ => .ok (natOpResultFO c n₁ n₂)
              | none => .ok none
          | none =>
            if keyEqFO c natAddName && ctx.hasNat && natAddTyOkFinal ctx then
              match rawNatLit?FO b with
              | some n₂ => if Nat.beq n₂ 0 then .ok (some a) else .ok none
              | none => .ok none
            else .ok none
      else .ok none
termination_by structural fuel => fuel

/-- Limit-free `Nat` literal extraction directly or after `whnfFinal`. -/
def extractNatFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Option Nat)
  | 0, _, _, _ => .error ()
  | fuel + 1, ctx, depth, e =>
    match rawNatLit?FO e with
    | some n => .ok (some n)
    | none =>
      match whnfFinal fuel ctx depth e with
      | .error _ => .error ()
      | .ok w => .ok (rawNatLit?FO w)
termination_by structural fuel => fuel

/-- Limit-free signed integer literal extraction (`Int.ofNat n` / `Int.negSucc n`). -/
def extractIntFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Option SignedNat)
  | 0, _, _, _ => .error ()
  | fuel + 1, ctx, depth, e =>
    match matchIntCtorFO e with
    | .ofNat a =>
      match extractNatFinal fuel ctx depth a with
      | .error _ => .error ()
      | .ok optN =>
        match optN with
        | some n => .ok (some ⟨false, n⟩)
        | none => .ok none
    | .negSucc a =>
      match extractNatFinal fuel ctx depth a with
      | .error _ => .error ()
      | .ok optN =>
        match optN with
        | some n => .ok (some ⟨true, n + 1⟩)
        | none => .ok none
    | .none =>
      match whnfFinal fuel ctx depth e with
      | .error _ => .error ()
      | .ok w =>
        match matchIntCtorFO w with
        | .ofNat a =>
          match extractNatFinal fuel ctx depth a with
          | .error _ => .error ()
          | .ok optN =>
            match optN with
            | some n => .ok (some ⟨false, n⟩)
            | none => .ok none
        | .negSucc a =>
          match extractNatFinal fuel ctx depth a with
          | .error _ => .error ()
          | .ok optN =>
            match optN with
            | some n => .ok (some ⟨true, n + 1⟩)
            | none => .ok none
        | .none => .ok none
termination_by structural fuel => fuel

/-- Limit-free `BitVec.ofNat w n` extraction using non-delta `whnfCoreFinal`
plus guarded delta so `BitVec.ofNat` itself is never unfolded. -/
def extractBvOfNatFinal : Nat → FinalEnv md → Nat → Nat → Expr md → SilentM md (Option Nat)
  | 0, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, w, e =>
    match matchBvOfNatFO e with
    | some p =>
      match extractNatFinal fuel ctx depth p.width with
      | .error _ => .error ()
      | .ok optW =>
        match optW with
        | some vw =>
          if Nat.beq vw w then extractNatFinal fuel ctx depth p.val
          else .ok none
        | none => .ok none
    | none =>
      match whnfCoreFinal fuel ctx depth false e with
      | .error _ => .error ()
      | .ok w1 =>
        match matchBvOfNatFO w1 with
        | some p =>
          match extractNatFinal fuel ctx depth p.width with
          | .error _ => .error ()
          | .ok optW =>
            match optW with
            | some vw =>
              if Nat.beq vw w then extractNatFinal fuel ctx depth p.val
              else .ok none
            | none => .ok none
        | none =>
          match unfoldDefinitionFinal ctx w1 with
          | some w2 => extractBvOfNatFinal fuel ctx depth w w2
          | none => .ok none
termination_by structural fuel => fuel

/-- Limit-free `Char.ofNat n` extraction using non-delta `whnfCoreFinal` plus
guarded prim/delta so `Char.ofNat` itself is never unfolded. -/
def extractCharFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Option Nat)
  | 0, _, _, _ => .error ()
  | fuel + 1, ctx, depth, e =>
    match matchCharOfNatFO e with
    | some a =>
      match extractNatFinal fuel ctx depth a with
      | .error _ => .error ()
      | .ok optCp =>
        match optCp with
        | some cp => if isValidCharScalarFO cp then .ok (some cp) else .ok none
        | none => .ok none
    | none =>
      match whnfCoreFinal fuel ctx depth false e with
      | .error _ => .error ()
      | .ok w1 =>
        match matchCharOfNatFO w1 with
        | some a =>
          match extractNatFinal fuel ctx depth a with
          | .error _ => .error ()
          | .ok optCp =>
            match optCp with
            | some cp => if isValidCharScalarFO cp then .ok (some cp) else .ok none
            | none => .ok none
        | none =>
          if ctx.prim.any && isPrimRedCandidate ctx.prim w1 then
            match reducePrimFinal fuel ctx depth w1 with
            | .error _ => .error ()
            | .ok optR =>
              match optR with
              | some w2 => extractCharFinal fuel ctx depth w2
              | none =>
                match unfoldDefinitionFinal ctx w1 with
                | some w2 => extractCharFinal fuel ctx depth w2
                | none => .ok none
          else
            match unfoldDefinitionFinal ctx w1 with
            | some w2 => extractCharFinal fuel ctx depth w2
            | none => .ok none
termination_by structural fuel => fuel

/-- Limit-free `List Char` folding into a proof-carrying valid UTF-8 byte buffer
(`Utf8Buf`) for `String.ofList` folding. -/
def foldCharListFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Option Utf8Buf)
  | 0, _, _, _ => .error ()
  | fuel + 1, ctx, depth, e =>
    let step : SilentM md (CharListStep md) :=
      match matchCharListHeadFO e with
      | .nil tyE => .ok (.nil tyE)
      | .cons tyE chE tlE => .ok (.cons tyE chE tlE)
      | .none =>
        match whnfFinal fuel ctx depth e with
        | .error _ => .error ()
        | .ok w => .ok (matchCharListHeadFO w)
    match step with
    | .error _ => .error ()
    | .ok st =>
      match st with
      | .none => .ok none
      | .nil tyE =>
        let tyOk : SilentM md Bool :=
          if isCharConstFO tyE then .ok true
          else
            match whnfFinal fuel ctx depth tyE with
            | .error _ => .error ()
            | .ok wTy => .ok (isCharConstFO wTy)
        match tyOk with
        | .error _ => .error ()
        | .ok ok =>
          match ok with
          | true => .ok (some Utf8Buf.empty)
          | false => .ok none
      | .cons tyE chE tlE =>
        let tyOk : SilentM md Bool :=
          if isCharConstFO tyE then .ok true
          else
            match whnfFinal fuel ctx depth tyE with
            | .error _ => .error ()
            | .ok wTy => .ok (isCharConstFO wTy)
        match tyOk with
        | .error _ => .error ()
        | .ok ok =>
          match ok with
          | false => .ok none
          | true =>
            match extractCharFinal fuel ctx depth chE with
            | .error _ => .error ()
            | .ok optCp =>
              match optCp with
              | none => .ok none
              | some cp =>
                match hcp : isValidCharScalarFO cp with
                | false => .ok none
                | true =>
                  match foldCharListFinal fuel ctx depth tlE with
                  | .error _ => .error ()
                  | .ok optTl =>
                    match optTl with
                    | none => .ok none
                    | some tlBuf => .ok (some (Utf8Buf.prependChar cp hcp tlBuf))
termination_by structural fuel => fuel

/-- Limit-free arity-1 non-`Nat` primitive reduction. -/
def reducePrimUn1Final : Nat → FinalEnv md → Nat → Role → Expr md → SilentM md (Option (Expr md))
  | 0, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, r, a =>
    if roleEqFO r .stringOfList then
      if ctx.hasStr then
        match foldCharListFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok optBuf =>
          match optBuf with
          | some buf => .ok (some (.lit (.strVal buf.toString)))
          | none => .ok none
      else .ok none
    else if isIntUn1Role r then
      if intUn1CapOk ctx.hasIntCtors ctx.hasNat r then
        match extractIntFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok optA =>
          match optA with
          | some sa => .ok (some (evalIntUn1Prim r sa))
          | none => .ok none
      else .ok none
    else if roleEqFO r .charUtf8Size then
      if ctx.hasNat then
        match extractCharFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok optCp =>
          match optCp with
          | some cp => .ok (some (.lit (.natVal (primCharUtf8Size cp))))
          | none => .ok none
      else .ok none
    else if isStrLitUn1Role r then
      if strLitUn1CapOk ctx.hasNat ctx.hasStr ctx.hasStrToBA r then
        match whnfFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok wa =>
          match exprAsStrLit? wa with
          | some s => .ok (evalStrLitUn1Prim r s)
          | none => .ok none
      else .ok none
    else .ok none
termination_by structural fuel => fuel

/-- Limit-free arity-2 non-`Nat` primitive reduction. -/
def reducePrimBin2Final : Nat → FinalEnv md → Nat → Role → Expr md → Expr md →
    SilentM md (Option (Expr md))
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, r, a, b =>
    if isIntBin2Role r then
      if ctx.hasIntCtors then
        match extractIntFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok optA =>
          match optA with
          | none => .ok none
          | some sa =>
            match extractIntFinal fuel ctx depth b with
            | .error _ => .error ()
            | .ok optB =>
              match optB with
              | none => .ok none
              | some sb => .ok (some (evalIntBin2Prim r sa sb))
      else .ok none
    else if isIntNatRole r then
      if ctx.hasIntCtors then
        match extractIntFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok optA =>
          match optA with
          | none => .ok none
          | some sa =>
            match extractNatFinal fuel ctx depth b with
            | .error _ => .error ()
            | .ok optN =>
              match optN with
              | none => .ok none
              | some n => .ok (evalIntNatPrim r sa n)
      else .ok none
    else if roleEqFO r .bitVecToNat then
      if ctx.hasNat then
        match extractNatFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok optW =>
          match optW with
          | none => .ok none
          | some w =>
            if Nat.ble w primCapMax then
              match extractBvOfNatFinal fuel ctx depth w b with
              | .error _ => .error ()
              | .ok optN =>
                match optN with
                | none => .ok none
                | some n => .ok (some (.lit (.natVal (primBitVecToNat w n))))
            else .ok none
      else .ok none
    else if isStrLitBin2Role r then
      if strLitBin2CapOk ctx.hasStr ctx.hasStrDecEq r then
        match whnfFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok wa =>
          match exprAsStrLit? wa with
          | none => .ok none
          | some s₁ =>
            match whnfFinal fuel ctx depth b with
            | .error _ => .error ()
            | .ok wb =>
              match exprAsStrLit? wb with
              | none => .ok none
              | some s₂ => .ok (evalStrLitBin2Prim r s₁ s₂)
      else .ok none
    else .ok none
termination_by structural fuel => fuel

/-- Limit-free arity-3 non-`Nat` primitive reduction (`BitVec.ult`). -/
def reducePrimTri3Final : Nat → FinalEnv md → Nat → Role → Expr md → Expr md → Expr md →
    SilentM md (Option (Expr md))
  | 0, _, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, r, a, b, c =>
    if roleEqFO r .bitVecUlt then
      if ctx.hasNat && ctx.hasBoolCtors then
        match extractNatFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok optW =>
          match optW with
          | none => .ok none
          | some w =>
            if Nat.ble w primCapMax then
              match extractBvOfNatFinal fuel ctx depth w b with
              | .error _ => .error ()
              | .ok optL =>
                match optL with
                | none => .ok none
                | some l =>
                  match extractBvOfNatFinal fuel ctx depth w c with
                  | .error _ => .error ()
                  | .ok optR =>
                    match optR with
                    | none => .ok none
                    | some rVal =>
                      .ok (some (.const (if primBitVecUlt w l rVal then boolTrueName else boolFalseName) []))
            else .ok none
      else .ok none
    else .ok none
termination_by structural fuel => fuel

/-- Limit-free top-level non-`Nat` primitive reduction dispatcher across all 19 ops
(zero `finalFind?` trie lookups). -/
def reducePrimFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Option (Expr md))
  | 0, _, _, _ => .error ()
  | fuel + 1, ctx, depth, e =>
    match classifyPrimRedFO ctx.prim e with
    | .none => .ok none
    | .un1 r a => reducePrimUn1Final fuel ctx depth r a
    | .bin2 r a b => reducePrimBin2Final fuel ctx depth r a b
    | .tri3 r a b c => reducePrimTri3Final fuel ctx depth r a b c
termination_by structural fuel => fuel

/-- First-order `iotaRec` (at `.verified`, taking pre-validated `IotaRecHead`,
direct K-major without `whnf`, `slotsNeverFO` O(1) cert skip, single `ctorTyInst`,
and direct `.never`-λ peeling via `iotaApplyRhsFO`). -/
def iotaRecFinal : Nat → FinalEnv md → Nat → IotaRecHead md → SilentM md (Option (Expr md))
  | 0, _, _, _ => .error ()
  | fuel + 1, ctx, depth, h =>
    let rawMajor := h.args.getD h.majorIdx (.bvar 0)
    let prepHit : SilentM md (Option (IotaMajorHit md)) :=
      if recRuleKFO h.rules then
        match iotaMajorRuleFinal ctx h.rules rawMajor with
        | some mr => .ok (some ⟨rawMajor, mr⟩)
        | none =>
          match majorToCtorFinal fuel ctx depth h.rules rawMajor with
          | .error _ => .error ()
          | .ok majorK =>
            if exprEqFO majorK rawMajor then .ok none
            else
              match iotaMajorRuleFinal ctx h.rules majorK with
              | some mr => .ok (some ⟨majorK, mr⟩)
              | none => .ok none
      else
        match natAddSuccStepFinal ctx rawMajor with
        | some majorS =>
          match iotaMajorRuleFinal ctx h.rules majorS with
          | some mr => .ok (some ⟨majorS, mr⟩)
          | none => .ok none
        | none =>
          match whnfFinal fuel ctx depth rawMajor with
          | .error _ => .error ()
          | .ok major₀ =>
            match natAddSuccStepFinal ctx major₀ with
            | some majorS =>
              match iotaMajorRuleFinal ctx h.rules majorS with
              | some mr => .ok (some ⟨majorS, mr⟩)
              | none => .ok none
            | none =>
              let litStep : SilentM md (Expr md) :=
                match classifyLitFO major₀ with
                | .strExpand s =>
                  match strLitWhnfStepFinal ctx s with
                  | .cont eStr' => whnfFinal fuel ctx depth eStr'
                  | .done eStr => .ok eStr
                | .natCtor n => .ok (litToCtorIfNatFinal ctx (.lit (.natVal n)))
                | .keep => .ok major₀
              match litStep with
              | .error _ => .error ()
              | .ok major₁ =>
                match iotaMajorRuleFinal ctx h.rules major₁ with
                | some mr => .ok (some ⟨major₁, mr⟩)
                | none =>
                  match majorToCtorFinal fuel ctx depth h.rules major₁ with
                  | .error _ => .error ()
                  | .ok major =>
                    if exprEqFO major major₁ then .ok none
                    else
                      match iotaMajorRuleFinal ctx h.rules major with
                      | some mr => .ok (some ⟨major, mr⟩)
                      | none => .ok none
    match prepHit with
    | .error _ => .error ()
    | .ok hitOpt =>
      match hitOpt with
      | none => .ok none
      | some hit =>
        let major := hit.major
        let mr := hit.mr
        if recRuleFireIsInertFO mr.rule.fire then .error ()
        else
          let comps := recFireComparandsFO mr.rule h.cv.levelParams h.us
            mr.cvj.levelParams h.args h.ruleParams
          match liftOptSilent (md := md) (Level.isEquivListPure fuel mr.usj comps.1) with
          | .error _ => .error ()
          | .ok oklev =>
            match oklev with
            | false => .ok none
            | true =>
              let paramOk : SilentM md Bool :=
                if mr.rule.compareParams then
                  defEqListFinal fuel ctx depth
                    (mr.margs.take mr.rule.ctorParams) comps.2
                else .ok true
              match paramOk with
              | .error _ => .error ()
              | .ok okp =>
                match okp with
                | false => .ok none
                | true =>
                  let recArity := h.majorIdx + 1
                  let ok1Step : SilentM md Bool :=
                    if slotsNeverFO h.cv.type recArity then .ok true
                    else
                      let recTyInst := exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type
                      if slotsNeverFO recTyInst recArity then .ok true
                      else
                        iotaCertsSpineFinal fuel ctx depth true recTyInst []
                          (h.args.take h.majorIdx ++ [major])
                  match ok1Step with
                  | .error _ => .error ()
                  | .ok ok1 =>
                    match ok1 with
                    | false => .ok none
                    | true =>
                      let ctorArity := mr.rule.ctorParams + mr.rule.nfields
                      let needIdx := !Nat.beq h.majorIdx h.ruleParams
                      let ok2AndIdx : SilentM md Bool :=
                        if slotsNeverFO mr.cvj.type ctorArity && !needIdx then .ok true
                        else
                          let ctorTyInst :=
                            exprInstLevelParamsFO mr.cvj.levelParams mr.usj mr.cvj.type
                          let ok2Step : SilentM md Bool :=
                            if slotsNeverFO mr.cvj.type ctorArity ||
                                slotsNeverFO ctorTyInst ctorArity then .ok true
                            else
                              iotaCertsSpineFinal fuel ctx depth true ctorTyInst [] mr.margs
                          match ok2Step with
                          | .error _ => .error ()
                          | .ok ok2 =>
                            match ok2 with
                            | false => .ok false
                            | true =>
                              if !needIdx then .ok true
                              else
                                match piResidualFO ctorTyInst mr.margs with
                                | some residual =>
                                  defEqListFinal fuel ctx depth
                                    (residual.getAppArgsFast.drop mr.rule.ctorParams)
                                    ((h.args.take h.majorIdx).drop h.ruleParams)
                                | none => .ok false
                      match ok2AndIdx with
                      | .error _ => .error ()
                      | .ok ok2i =>
                        match ok2i with
                        | false => .ok none
                        | true =>
                          .ok (some (iotaApplyRhsFO
                            (exprInstLevelParamsFO h.cv.levelParams h.us mr.rule.rhs)
                            (h.args.take h.ruleParams ++ mr.margs.drop mr.rule.ctorParams)))
termination_by structural fuel => fuel

/-- First-order `majorToCtor` (K rescue, structure-η rescue, `And` rescue) with
shared `inferIOFinal`/`whnfFinal`/`collectAppSpineAcc` header to stay shallow. -/
def majorToCtorFinal : Nat → FinalEnv md → Nat → List (RecRule md) → Expr md →
    SilentM md (Expr md)
  | 0, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, rules, major =>
    let plan := rescuePlanFinal ctx rules major
    match plan with
    | .none => .ok major
    | .k rl cvj cnP T =>
      match inferIOFinal fuel ctx depth major with
      | .error _ => .error ()
      | .ok tm =>
        match whnfFinal fuel ctx depth tm with
        | .error _ => .error ()
        | .ok tmaj =>
          let sp := collectAppSpineAcc tmaj []
          match exprAsConst? sp.fn with
          | none => .ok major
          | some hd =>
            if keyEqFO hd.name T && Nat.beq cvj.levelParams.length hd.levels.length &&
                Nat.ble cnP sp.args.length then
              let kArgs := sp.args.take cnP
              let fab := Expr.mkAppN (.const rl.ctor hd.levels) kArgs
              if exprListWscopedFO depth kArgs && looseBVarsBoundedFO 0 fab &&
                  exprListFvarLeavesSubFO major kArgs then
                match iotaCertsSpineFinal fuel ctx depth false
                    (exprInstLevelParamsFO cvj.levelParams hd.levels cvj.type) []
                    kArgs with
                | .error _ => .error ()
                | .ok okic =>
                  match okic with
                  | false => .ok major
                  | true =>
                    match inferIOFinal fuel ctx depth fab with
                    | .error _ => .error ()
                    | .ok tf =>
                      match defeqFinal fuel ctx depth true tmaj tf with
                      | .error _ => .error ()
                      | .ok okde =>
                        match okde with
                        | false => .ok major
                        | true =>
                          match proofIrrelFinal fuel ctx depth fab major with
                          | .error _ => .error ()
                          | .ok okpi =>
                            match okpi with
                            | true => .ok fab
                            | false => .ok major
              else .ok major
            else .ok major
    | .eta rl cvj T cvT caps =>
      match inferIOFinal fuel ctx depth major with
      | .error _ => .error ()
      | .ok tm =>
        match whnfFinal fuel ctx depth tm with
        | .error _ => .error ()
        | .ok tmaj =>
          let sp := collectAppSpineAcc tmaj []
          match exprAsConst? sp.fn with
          | none => .ok major
          | some hd =>
            if keyEqFO hd.name T && Nat.beq sp.args.length caps.etaParams &&
                Nat.beq hd.levels.length cvT.levelParams.length &&
                capsNeverZeroFO cvT.levelParams hd.levels caps &&
                (towerSlotsAllFinal ctx T caps.etaFields ||
                  recSlotsAllFinal ctx T caps.etaFields) then
              let fabArgs := etaFabArgsEFinal ctx T hd.levels sp.args major caps.etaFields
              let fab := Expr.mkAppN (.const rl.ctor hd.levels) fabArgs
              if (Nat.beq caps.etaFields 0 || wscopedFO depth major) &&
                  exprListWscopedFO depth sp.args && looseBVarsBoundedFO 0 fab &&
                  exprListFvarLeavesSubFO major sp.args then
                match iotaCertsSpineFinal fuel ctx depth false
                    (exprInstLevelParamsFO cvj.levelParams hd.levels cvj.type) [] fabArgs with
                | .error _ => .error ()
                | .ok okic =>
                  match okic with
                  | false => .ok major
                  | true =>
                    match structEtaCertWithFinal fuel ctx depth fab major tmaj with
                    | .error _ => .error ()
                    | .ok okse =>
                      match okse with
                      | true => .ok fab
                      | false =>
                        if Nat.beq caps.etaFields 0 then
                          match proofIrrelFinal fuel ctx depth fab major with
                          | .error _ => .error ()
                          | .ok okpi =>
                            match okpi with
                            | true => .ok fab
                            | false => .ok major
                        else .ok major
              else .ok major
            else .ok major
    | .andR rl cvj cnP =>
      match inferIOFinal fuel ctx depth major with
      | .error _ => .error ()
      | .ok tm =>
        match whnfFinal fuel ctx depth tm with
        | .error _ => .error ()
        | .ok tmaj =>
          let sp := collectAppSpineAcc tmaj []
          match exprAsConst? sp.fn with
          | none => .ok major
          | some hd =>
            if keyEqFO hd.name andName && Nat.beq sp.args.length cnP &&
                Nat.beq cvj.levelParams.length hd.levels.length &&
                andRescueSlotsFinal ctx rl.ctor cnP hd.levels then
              let fabArgs := sp.args ++ [.proj andName 0 major, .proj andName 1 major]
              let fab := Expr.mkAppN (.const rl.ctor hd.levels) fabArgs
              if wscopedFO depth major && exprListWscopedFO depth sp.args &&
                  looseBVarsBoundedFO 0 fab && exprListFvarLeavesSubFO major sp.args then
                match iotaCertsSpineFinal fuel ctx depth false
                    (exprInstLevelParamsFO cvj.levelParams hd.levels cvj.type) [] fabArgs with
                | .error _ => .error ()
                | .ok okic =>
                  match okic with
                  | false => .ok major
                  | true =>
                    match inferIOFinal fuel ctx depth fab with
                    | .error _ => .error ()
                    | .ok tf =>
                      match defeqFinal fuel ctx depth true tmaj tf with
                      | .error _ => .error ()
                      | .ok okde =>
                        match okde with
                        | false => .ok major
                        | true =>
                          match proofIrrelFinal fuel ctx depth fab major with
                          | .error _ => .error ()
                          | .ok okpi =>
                            match okpi with
                            | true => .ok fab
                            | false => .ok major
              else .ok major
            else .ok major
termination_by structural fuel => fuel

/-- First-order `structEtaCertWith` (at `.verified`, where `ttChecks = false`). -/
def structEtaCertWithFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → Expr md →
    SilentM md Bool
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, a, b, wtb =>
    match structEtaHeadFinal ctx a wtb with
    | none => .ok false
    | some h =>
      match liftOptSilent (md := md) (Level.isEquivListPure fuel h.us h.us') with
      | .error _ => .error ()
      | .ok okLev =>
        match okLev with
        | false => .ok false
        | true =>
          match iotaCertsSpineFinal fuel ctx depth false
              (exprInstLevelParamsFO h.cvT.levelParams h.us' h.cvT.type) [] h.wArgs with
          | .error _ => .error ()
          | .ok okic =>
            match okic with
            | false => .ok false
            | true =>
              let projOk : SilentM md Bool :=
                if towerSlotsAllFinal ctx h.T h.caps.etaFields then .ok true
                else structEtaProjCertsFinal fuel ctx depth h.T h.us' h.wArgs b
                  h.cvT.levelParams (List.range h.caps.etaFields)
              match projOk with
              | .error _ => .error ()
              | .ok okp =>
                match okp with
                | false => .ok false
                | true =>
                  match defEqListFinal fuel ctx depth
                      (h.aArgs.take h.caps.etaParams) h.wArgs with
                  | .error _ => .error ()
                  | .ok okd =>
                    match okd with
                    | false => .ok false
                    | true =>
                      defEqListFinal fuel ctx depth
                        (h.aArgs.drop h.caps.etaParams)
                        (etaProjsFinal ctx h.T h.us' h.wArgs b h.caps.etaFields)
termination_by structural fuel => fuel

/-- First-order definitional equality core operating on ALREADY-`whnfCoreFinal`'d
`a'` and `b'`, using merged single-lookup `unfoldInfoFinal` + deferred `applyUnfoldInfo`.

Lean's `is_def_eq_core` after its entry (`type_checker.cpp`, `lazy_delta_reduction_step`
and the tail): an unfolded side is head-normalised in the cheap mode
after each unfolding; with one side unfoldable, a projection-headed other side is
first put through the full head normalisation (`try_unfold_proj_app`); when
neither side unfolds, two projections at the same slot are compared through
their scrutinees (`lazyDeltaProjFinal`), then a projection-headed side is
head-normalised in the full mode and, if that changed either side, the
comparison restarts.  Proof irrelevance was decided at entry for these types,
so the restart skips it. -/
def defeqCoreFinal : Nat → FinalEnv md → Nat → Bool → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, pi, a', b' =>
    if exprEqFO a' b' then .ok true
    else
      let k := clampDepthPairFO depth a' b'
      if Nat.blt k depth then
        defeqCoreFinal fuel ctx k pi a' b'
      else if pi && !exprQuickPairFO a' b' &&
          proofFastIsYesFO (proofFastPairFinal ctx a' b') then
        .ok true
      else
        let propStep : SilentM md Bool :=
          if pi && !exprQuickPairFO a' b' then
            propIrrelFinal fuel ctx depth a' b'
          else .ok false
        match propStep with
        | .error _ => .error ()
        | .ok bpr =>
          match bpr with
          | true => .ok true
          | false =>
            let redL : SilentM md (Option (Expr md)) :=
              if isNativeRedCandidate a' && Nat.beq (fvarBoundFO a') 0 then
                reduceNatFinal fuel ctx 0 a'
              else .ok none
            match redL with
            | .error _ => .error ()
            | .ok resL =>
              match resL with
              | some a₂ =>
                if exprIsLitFO a₂ then defeqCoreFinal fuel ctx depth true a₂ b'
                else
                  match whnfCoreFinal fuel ctx depth true a₂ with
                  | .error _ => .error ()
                  | .ok a₂' => defeqCoreFinal fuel ctx depth true a₂' b'
              | none =>
                let redR : SilentM md (Option (Expr md)) :=
                  if isNativeRedCandidate b' && Nat.beq (fvarBoundFO b') 0 then
                    reduceNatFinal fuel ctx 0 b'
                  else .ok none
                match redR with
                | .error _ => .error ()
                | .ok resR =>
                  match resR with
                  | some b₂ =>
                    if exprIsLitFO b₂ then defeqCoreFinal fuel ctx depth true a' b₂
                    else
                      match whnfCoreFinal fuel ctx depth true b₂ with
                      | .error _ => .error ()
                      | .ok b₂' => defeqCoreFinal fuel ctx depth true a' b₂'
                  | none =>
                    let offStep : SilentM md Bool :=
                      match matchNatOffsetPairFO a' b' with
                      | .none => .ok false
                      | .eq ba bb needsAdd =>
                        if ctx.hasNat && (!needsAdd || natAddTyOkFinal ctx) then
                          defeqFinal fuel ctx depth true ba bb
                        else .ok false
                      | .zeroL ba =>
                        if ctx.hasNat && natAddTyOkFinal ctx then
                          defeqFinal fuel ctx depth true ba b'
                        else .ok false
                      | .zeroR bb =>
                        if ctx.hasNat && natAddTyOkFinal ctx then
                          defeqFinal fuel ctx depth true a' bb
                        else .ok false
                    match offStep with
                    | .error _ => .error ()
                    | .ok boff =>
                      match boff with
                      | true => .ok true
                      | false =>
                        match unfoldInfoFinal ctx a' with
                        | some infoA =>
                          match unfoldInfoFinal ctx b' with
                          | some infoB =>
                            if reducibilityHintLtFO infoB.hint infoA.hint then
                              match whnfCoreFinal fuel ctx depth true
                                  (applyUnfoldInfo infoA a') with
                              | .error _ => .error ()
                              | .ok a₂' => defeqCoreFinal fuel ctx depth false a₂' b'
                            else if reducibilityHintLtFO infoA.hint infoB.hint then
                              match whnfCoreFinal fuel ctx depth true
                                  (applyUnfoldInfo infoB b') with
                              | .error _ => .error ()
                              | .ok b₂' => defeqCoreFinal fuel ctx depth false a' b₂'
                            else if reducibilityHintSameRegularFO infoA.hint infoB.hint then
                              let sameHeadStep : SilentM md Bool :=
                                match sameHeadMatchFO a' b' with
                                | .constEq us us' as bs =>
                                  match Level.isEquivListPure fuel us us' with
                                  | some blv =>
                                    match blv with
                                    | true => defEqListFinal fuel ctx depth as bs
                                    | false => .ok false
                                  | none => .ok false
                                | .fvarEq _ _ => .ok false
                                | .none => .ok false
                              match sameHeadStep with
                              | .error _ => .error ()
                              | .ok bsh =>
                                match bsh with
                                | true => .ok true
                                | false =>
                                  defeqFinal fuel ctx depth false
                                    (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b')
                            else
                              defeqFinal fuel ctx depth false
                                (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b')
                          | none =>
                            if projHeadFO b' then
                              match whnfCoreFinal fuel ctx depth false b' with
                              | .error _ => .error ()
                              | .ok b₂ =>
                                if exprEqFO b₂ b' then
                                  match whnfCoreFinal fuel ctx depth true
                                      (applyUnfoldInfo infoA a') with
                                  | .error _ => .error ()
                                  | .ok a₂' => defeqCoreFinal fuel ctx depth false a₂' b'
                                else defeqCoreFinal fuel ctx depth false a' b₂
                            else
                              match whnfCoreFinal fuel ctx depth true
                                  (applyUnfoldInfo infoA a') with
                              | .error _ => .error ()
                              | .ok a₂' => defeqCoreFinal fuel ctx depth false a₂' b'
                        | none =>
                          match unfoldInfoFinal ctx b' with
                          | some infoB =>
                            if projHeadFO a' then
                              match whnfCoreFinal fuel ctx depth false a' with
                              | .error _ => .error ()
                              | .ok a₂ =>
                                if exprEqFO a₂ a' then
                                  match whnfCoreFinal fuel ctx depth true
                                      (applyUnfoldInfo infoB b') with
                                  | .error _ => .error ()
                                  | .ok b₂' => defeqCoreFinal fuel ctx depth false a' b₂'
                                else defeqCoreFinal fuel ctx depth false a₂ b'
                            else
                              match whnfCoreFinal fuel ctx depth true
                                  (applyUnfoldInfo infoB b') with
                              | .error _ => .error ()
                              | .ok b₂' => defeqCoreFinal fuel ctx depth false a' b₂'
                          | none =>
                            let projStep : SilentM md Bool :=
                              match exprAsProj? a' with
                              | some pa =>
                                match exprAsProj? b' with
                                | some pb =>
                                  if keyEqFO pa.structName pb.structName && Nat.beq pa.idx pb.idx then
                                    lazyDeltaProjFinal fuel ctx depth pa.structName pa.idx
                                      pa.sub pb.sub
                                  else .ok false
                                | none => .ok false
                              | none => .ok false
                            match projStep with
                            | .error _ => .error ()
                            | .ok bpj =>
                              match bpj with
                              | true => .ok true
                              | false =>
                                if projHeadFO a' || projHeadFO b' then
                                  let fullA : SilentM md (Expr md) :=
                                    if projHeadFO a' then whnfCoreFinal fuel ctx depth false a'
                                    else .ok a'
                                  match fullA with
                                  | .error _ => .error ()
                                  | .ok a₂ =>
                                    let fullB : SilentM md (Expr md) :=
                                      if projHeadFO b' then whnfCoreFinal fuel ctx depth false b'
                                      else .ok b'
                                    match fullB with
                                    | .error _ => .error ()
                                    | .ok b₂ =>
                                      if exprEqFO a₂ a' && exprEqFO b₂ b' then
                                        defeqStuckFinal fuel ctx depth a' b'
                                      else defeqFinal fuel ctx depth false a₂ b₂
                                else defeqStuckFinal fuel ctx depth a' b'
termination_by structural fuel => fuel

/-- Spine-based `whnfCoreFinal`: decomposes application spines once via
`collectAppSpineAcc`, batches multi-λ β-reduction via `whnfBetaSpineFinal`,
dispatches saturated/over-applied recursors in one `recArityFinal` check, and
returns stuck applications verbatim with zero re-allocation.

`cheap` is Lean's `cheap_proj` (`whnf_core(e, cheap_rec = false, cheap_proj)`):
a projection's scrutinee is reduced by this head normalisation instead of by
`whnfFinal`, and the flag is passed to every recursive head normalisation.  A
projection that does not fire returns its input, as Lean's `whnf_core` does,
so that `a.i =?= b.i` can still compare `a` and `b` by their heads. -/
def whnfCoreFinal : Nat → FinalEnv md → Nat → Bool → Expr md → SilentM md (Expr md)
  | 0, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, cheap, e =>
    match e with
    | .sort _ => .ok e
    | .fvar _ _ => .ok e
    | .forallE _ _ _ => .ok e
    | .lam _ _ _ => .ok e
    | .const _ _ => .ok e
    | .lit _ => .ok e
    | .letE _ _ _ _ => .error ()
    | .bvar _ => .error ()
    | .app _ _ =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match whnfCoreFinal fuel ctx k cheap e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        let sp := collectAppSpineRev e
        match sp.fn with
        | .lam _ _ _ =>
          let args := listRevFast sp.argsRev
          if Nat.beq (bvarBoundFO e) 0 then
            match runBetaPeelNeverFO sp.fn args with
            | .done e' => .ok e'
            | .cont e' =>
              if exprNeedsWhnfCoreFO e' then whnfCoreFinal fuel ctx depth cheap e' else .ok e'
            | .cert lamFn subsRev rest => whnfBetaSpineFinal fuel ctx depth cheap lamFn subsRev rest
          else whnfBetaSpineFinal fuel ctx depth cheap sp.fn [] args
        | .const n us =>
          match recHeadFinal ctx n us sp.argsRev with
          | none => .ok e
          | some h =>
            match iotaRecFinal fuel ctx depth h with
            | .error _ => .error ()
            | .ok opt =>
              match opt with
              | none => .ok e
              | some r =>
                let need := h.majorIdx + 1
                if Nat.beq sp.argsRev.length need then
                  if needsWhnfCoreFinal ctx depth r then whnfCoreFinal fuel ctx depth cheap r else .ok r
                else
                  whnfCoreFinal fuel ctx depth cheap (Expr.mkAppN r ((listRevFast sp.argsRev).drop need))
        | .proj _ _ _ =>
          match whnfCoreFinal fuel ctx depth cheap sp.fn with
          | .error _ => .error ()
          | .ok fn' =>
            match classifyProjHeadFO fn' sp.argsRev with
            | .beta lamFn bArgs =>
              if Nat.beq (bvarBoundFO e) 0 then
                match runBetaPeelNeverFO lamFn bArgs with
                | .done e' => .ok e'
                | .cont e' =>
                  if exprNeedsWhnfCoreFO e' then whnfCoreFinal fuel ctx depth cheap e' else .ok e'
                | .cert lamFn' subsRev rest =>
                  whnfBetaSpineFinal fuel ctx depth cheap lamFn' subsRev rest
              else whnfBetaSpineFinal fuel ctx depth cheap lamFn [] bArgs
            | .constSpine n us cArgsRev =>
              match recHeadFinal ctx n us cArgsRev with
              | none => .ok (Expr.mkAppN fn' (listRevFast sp.argsRev))
              | some h =>
                match iotaRecFinal fuel ctx depth h with
                | .error _ => .error ()
                | .ok opt =>
                  match opt with
                  | none => .ok (Expr.mkAppN fn' (listRevFast sp.argsRev))
                  | some r =>
                    let need := h.majorIdx + 1
                    if Nat.beq cArgsRev.length need then
                      if needsWhnfCoreFinal ctx depth r then whnfCoreFinal fuel ctx depth cheap r else .ok r
                    else
                      whnfCoreFinal fuel ctx depth cheap (Expr.mkAppN r ((listRevFast cArgsRev).drop need))
            | .stuck => .ok (Expr.mkAppN fn' (listRevFast sp.argsRev))
        | .fvar _ _ => .ok e
        | .sort _ => .ok e
        | .forallE _ _ _ => .ok e
        | .lit _ => .ok e
        | .app _ _ => .ok e
        | .letE _ _ _ _ => .error ()
        | .bvar _ => .error ()
    | .proj sn i pe =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match whnfCoreFinal fuel ctx k cheap e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        let scrut : SilentM md (Expr md) :=
          if cheap then
            if needsWhnfCoreFinal ctx depth pe then whnfCoreFinal fuel ctx depth true pe
            else .ok pe
          else whnfFinal fuel ctx depth pe
        match scrut with
        | .error _ => .error ()
        | .ok c =>
          match reduceProjCoreFinal fuel ctx depth sn i c with
          | .error _ => .error ()
          | .ok res =>
            match res with
            | none => .ok e
            | some projOut =>
              if needsWhnfCoreFinal ctx depth projOut then
                whnfCoreFinal fuel ctx depth cheap projOut
              else .ok projOut
termination_by structural fuel => fuel

/-- Lean's `reduce_proj_core`: the projection rule on an already reduced
scrutinee `c` (a string literal first expands to its constructor form, reduced
by `whnfFinal`), driven by the projection table, with the constructor's slot
certificates (`iotaCertsSpineFinal`) unless `slotsNeverFO` clears its binders.  `none`
when it does not fire. -/
def reduceProjCoreFinal : Nat → FinalEnv md → Nat → Key md → Nat → Expr md →
    SilentM md (Option (Expr md))
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, sn, i, c =>
    let litStep : SilentM md (Expr md) :=
      match exprAsStrLit? c with
      | some s =>
        match strLitWhnfStepFinal ctx s with
        | .cont eStr' => whnfFinal fuel ctx depth eStr'
        | .done eStr => .ok eStr
      | none => .ok c
    match litStep with
    | .error _ => .error ()
    | .ok e' =>
      match finalFindProj? ctx.trie sn i with
      | none => .ok none
      | some entry =>
        let sp := collectAppSpineRev e'
        match exprAsConst? sp.fn with
        | none => .ok none
        | some hd =>
          if keyEqFO hd.name entry.ctor && i < entry.numFields &&
              Nat.beq sp.argsRev.length (entry.numParams + entry.numFields) &&
              Nat.beq hd.levels.length entry.levelParams.length &&
              entry.fireOkPure hd.levels then
            match finalFind? ctx.trie hd.name with
            | none => .ok none
            | some ci =>
              match ciAsCtorInfo? ci with
              | none => .ok none
              | some cp =>
                let ctorArity := entry.numParams + entry.numFields
                let okicStep : SilentM md Bool :=
                  if slotsNeverFO cp.cv.type ctorArity then .ok true
                  else
                    let ctorTyInst :=
                      exprInstLevelParamsFO cp.cv.levelParams hd.levels cp.cv.type
                    if slotsNeverFO ctorTyInst ctorArity then .ok true
                    else
                      iotaCertsSpineFinal fuel ctx depth true ctorTyInst []
                        (listRevFast sp.argsRev)
                match okicStep with
                | .error _ => .error ()
                | .ok okic =>
                  match okic with
                  | true => .ok (some (sp.argsRev.getD (entry.numFields - 1 - i) (.bvar 0)))
                  | false => .ok none
          else .ok none
termination_by structural fuel => fuel

/-- First-order io-grade type inference (`inferBodyIO` at `.verified`) with
spine-batched `.app`, telescope-batched `.forallE`/`.lam`, guarded `SubstFast`,
and closed-subterm `depth := 0` rebasing. -/
def inferIOFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Expr md)
  | 0, _, _, _ => .error ()
  | fuel + 1, ctx, depth, e =>
    match e with
    | .sort u => .ok (.sort (.succ u))
    | .fvar idx ty => if idx < depth then .ok ty else .error ()
    | .const n us =>
      match finalFind? ctx.trie n with
      | none => .error ()
      | some ci =>
        if ci.isTowerEntry then .error ()
        else
          let cv := ci.toConstantVal
          if Nat.beq us.length cv.levelParams.length then
            .ok (exprInstLevelParamsFO cv.levelParams us cv.type)
          else .error ()
    | .lit l =>
      match l with
      | .natVal _ =>
        if ctx.hasNat then .ok (.const natName []) else .error ()
      | .strVal _ =>
        if ctx.hasStr then .ok (.const stringName []) else .error ()
    | .letE _ _ _ _ => .error ()
    | .bvar _ => .error ()
    | .forallE ty body mb =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferIOFinal fuel ctx k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match inferIOFinal fuel ctx depth ty with
        | .error _ => .error ()
        | .ok sty =>
          match whnfFinal fuel ctx depth sty with
          | .error _ => .error ()
          | .ok wty =>
            match exprAsSort? wty with
            | none => .error ()
            | some u =>
              match inferIOForallTeleFinal fuel ctx (depth + 1) body [.fvar depth ty] with
              | .error _ => .error ()
              | .ok v =>
                if pwEqFO (Level.zeronessOf v) mb.pw then .ok (.sort (.imax u v))
                else .error ()
    | .lam ty body mb =>
      let me := exprMetaFO e
      let k := clampDepthWithFO depth me.fvarBound e
      if Nat.blt k depth then
        match inferIOFinal fuel ctx k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else if Nat.beq me.bvarBound 0 && Nat.ble me.fvarBound depth then
        inferIOLamTeleFinal fuel ctx depth 0 e []
      else
        match inferIOFinal fuel ctx (depth + 1) (instantiate1FO body (.fvar depth ty) 0) with
        | .error _ => .error ()
        | .ok bt =>
          match body.lamPw with
          | some pwI =>
            if pwEqFO mb.pw pwI then .ok (.forallE ty (abstract1FO bt depth 0) mb)
            else .error ()
          | none =>
            match typeSortPWFinal ctx bt with
            | some pw =>
              if pwEqFO pw mb.pw then .ok (.forallE ty (abstract1FO bt depth 0) mb)
              else .error ()
            | none =>
              match inferIOFinal fuel ctx (depth + 1) bt with
              | .error _ => .error ()
              | .ok btt =>
                match whnfFinal fuel ctx (depth + 1) btt with
                | .error _ => .error ()
                | .ok wb =>
                  match exprAsSort? wb with
                  | none => .error ()
                  | some vb =>
                    if pwEqFO (Level.zeronessOf vb) mb.pw then
                      .ok (.forallE ty (abstract1FO bt depth 0) mb)
                    else .error ()
    | .app _ _ =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferIOFinal fuel ctx k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        let sp := collectAppSpineRev e
        match inferIOFinal fuel ctx depth sp.fn with
        | .error _ => .error ()
        | .ok tf => inferIOAppSpineFinal fuel ctx depth tf [] (listRevFast sp.argsRev)
    | .proj sn i pe =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferIOFinal fuel ctx k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match inferIOFinal fuel ctx depth pe with
        | .error _ => .error ()
        | .ok tpe =>
          match whnfFinal fuel ctx depth tpe with
          | .error _ => .error ()
          | .ok te =>
            let sp := collectAppSpineRev te
            match exprAsConst? sp.fn with
            | none => .error ()
            | some hd =>
              match finalFindProj? ctx.trie hd.name i with
              | some entry =>
                if keyEqFO hd.name sn && Nat.beq sp.argsRev.length entry.numParams &&
                    Nat.beq hd.levels.length entry.levelParams.length &&
                    entry.fireOkPure hd.levels then
                  liftOptSilent (md := md) (projEntryTypeAtClosedRevFO? entry hd.levels sp.argsRev pe)
                else .error ()
              | none => .error ()
termination_by structural fuel => fuel

/-- First-order `structUnitCert`. -/
def structUnitCertFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, a, b =>
    match inferIOFinal fuel ctx depth a with
    | .error _ => .error ()
    | .ok ta =>
      match whnfFinal fuel ctx depth ta with
      | .error _ => .error ()
      | .ok wta =>
        match structUnitHeadFinal ctx wta with
        | none => .ok false
        | some h =>
          match inferIOFinal fuel ctx depth b with
          | .error _ => .error ()
          | .ok tb =>
            match whnfFinal fuel ctx depth tb with
            | .error _ => .error ()
            | .ok wtb =>
              match defeqFinal fuel ctx depth true wta wtb with
              | .error _ => .error ()
              | .ok okd =>
                match okd with
                | false => .ok false
                | true =>
                  iotaCertsSpineFinal fuel ctx depth false
                    (exprInstLevelParamsFO h.cvT.levelParams h.us' h.cvT.type) [] h.wArgs
termination_by structural fuel => fuel

/-- First-order `proofIrrel` (unit-like + `Prop`). -/
def proofIrrelFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, a, b =>
    match inferIOFinal fuel ctx depth a with
    | .error _ => .error ()
    | .ok ta =>
      match whnfFinal fuel ctx depth ta with
      | .error _ => .error ()
      | .ok wta =>
        if isUnitLikeTyFinal ctx wta then
          match inferIOFinal fuel ctx depth b with
          | .error _ => .error ()
          | .ok tb =>
            match whnfFinal fuel ctx depth tb with
            | .error _ => .error ()
            | .ok wtb => .ok (isUnitLikeTyFinal ctx wtb)
        else
          match inferIOFinal fuel ctx depth ta with
          | .error _ => .error ()
          | .ok tta =>
            match whnfFinal fuel ctx depth tta with
            | .error _ => .error ()
            | .ok wa =>
              match exprAsSort? wa with
              | none => .ok false
              | some uT =>
                if Level.isAlwaysZero uT then
                  match inferIOFinal fuel ctx depth b with
                  | .error _ => .error ()
                  | .ok tb =>
                    match inferIOFinal fuel ctx depth tb with
                    | .error _ => .error ()
                    | .ok ttb =>
                      match whnfFinal fuel ctx depth ttb with
                      | .error _ => .error ()
                      | .ok wb =>
                        match exprAsSort? wb with
                        | none => .ok false
                        | some vT => .ok (Level.isAlwaysZero vT)
                else .ok false
termination_by structural fuel => fuel

/-- First-order hoisted `propIrrel` with 1-pass `proofFastPairFinal`. -/
def propIrrelFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, a, b =>
    match proofFastPairFinal ctx a b with
    | .no => .ok false
    | .yes => .ok true
    | .slow =>
      match inferIOFinal fuel ctx depth a with
      | .error _ => .error ()
      | .ok ta =>
        match inferIOFinal fuel ctx depth ta with
        | .error _ => .error ()
        | .ok tta =>
          match whnfFinal fuel ctx depth tta with
          | .error _ => .error ()
          | .ok wa =>
            match exprAsSort? wa with
            | none => .ok false
            | some uT =>
              if Level.isAlwaysZero uT then
                match inferIOFinal fuel ctx depth b with
                | .error _ => .error ()
                | .ok tb =>
                  match inferIOFinal fuel ctx depth tb with
                  | .error _ => .error ()
                  | .ok ttb =>
                    match whnfFinal fuel ctx depth ttb with
                    | .error _ => .error ()
                    | .ok wb =>
                      match exprAsSort? wb with
                      | none => .ok false
                      | some vT => .ok (Level.isAlwaysZero vT)
              else .ok false
termination_by structural fuel => fuel

/-- First-order `stuckIrrel` (structEta both ways, structUnit, proofIrrel). -/
def stuckIrrelFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, a, b =>
    let tryEtaL : SilentM md Bool :=
      if etaCtorShapeFinal ctx a then
        match inferIOFinal fuel ctx depth b with
        | .error _ => .error ()
        | .ok tb =>
          match whnfFinal fuel ctx depth tb with
          | .error _ => .error ()
          | .ok wtb => structEtaCertWithFinal fuel ctx depth a b wtb
      else .ok false
    match tryEtaL with
    | .error _ => .error ()
    | .ok okL =>
      match okL with
      | true => .ok true
      | false =>
        let tryEtaR : SilentM md Bool :=
          if etaCtorShapeFinal ctx b then
            match inferIOFinal fuel ctx depth a with
            | .error _ => .error ()
            | .ok ta =>
              match whnfFinal fuel ctx depth ta with
              | .error _ => .error ()
              | .ok wta => structEtaCertWithFinal fuel ctx depth b a wta
          else .ok false
        match tryEtaR with
        | .error _ => .error ()
        | .ok okR =>
          match okR with
          | true => .ok true
          | false =>
            match structUnitCertFinal fuel ctx depth a b with
            | .error _ => .error ()
            | .ok okU =>
              match okU with
              | true => .ok true
              | false => proofIrrelFinal fuel ctx depth a b
termination_by structural fuel => fuel

/-- First-order structural / stuck definitional equality step via non-mutual
`classifyStuckFO` and telescope-batched `defeqTeleFinal`. -/
def defeqStuckFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, a', b' =>
    match classifyStuckFO a' b' with
    | .okTrue => .ok true
    | .okFalse => .ok false
    | .eqLevel u v => liftOptSilent (md := md) (Level.isEquivPure fuel u v)
    | .eqConst us us' =>
      match liftOptSilent (md := md) (Level.isEquivListPure fuel us us') with
      | .error _ => .error ()
      | .ok bl =>
        match bl with
        | true => .ok true
        | false => stuckIrrelFinal fuel ctx depth a' b'
    | .defeqPair x y => defeqFinal fuel ctx depth true x y
    | .strLitL st =>
      match strLitDefEqStepLFinal ctx st b' with
      | some p => defeqFinal fuel ctx depth true p.lhs p.rhs
      | none => stuckIrrelFinal fuel ctx depth a' b'
    | .strLitR st =>
      match strLitDefEqStepRFinal ctx a' st with
      | some p => defeqFinal fuel ctx depth true p.lhs p.rhs
      | none => stuckIrrelFinal fuel ctx depth a' b'
    | .binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
      match defeqFinal fuel ctx depth true ty₁ ty₂ with
      | .error _ => .error ()
      | .ok b1 =>
        match b1 with
        | false => .ok false
        | true =>
          match defeqTeleFinal fuel ctx (depth + 1) isForall
              body₁ body₂ [.fvar depth ty₂] with
          | .error _ => .error ()
          | .ok b2 =>
            match b2 with
            | false => .ok false
            | true => if pwEqFO m₁.pw m₂.pw then .ok true else .error ()
    | .appApp fn₁ fn₂ as₁ as₂ =>
      match defeqFinal fuel ctx depth true fn₁ fn₂ with
      | .error _ => .error ()
      | .ok bfn =>
        match bfn with
        | false => stuckIrrelFinal fuel ctx depth a' b'
        | true =>
          match defEqListFinal fuel ctx depth as₁ as₂ with
          | .error _ => .error ()
          | .ok bargs =>
            match bargs with
            | true => .ok true
            | false => stuckIrrelFinal fuel ctx depth a' b'
    | .projSub e₁ e₂ =>
      match defeqFinal fuel ctx depth true e₁ e₂ with
      | .error _ => .error ()
      | .ok be1 =>
        match be1 with
        | true => .ok true
        | false => stuckIrrelFinal fuel ctx depth a' b'
    | .etaL ty₁ body₁ m₁ =>
      match etaCertFinal fuel ctx depth ty₁ body₁ m₁ b' with
      | .error _ => .error ()
      | .ok be =>
        match be with
        | true => .ok true
        | false => stuckIrrelFinal fuel ctx depth a' b'
    | .etaR ty₂ body₂ m₂ =>
      match etaCertFinal fuel ctx depth ty₂ body₂ m₂ a' with
      | .error _ => .error ()
      | .ok be =>
        match be with
        | true => .ok true
        | false => stuckIrrelFinal fuel ctx depth a' b'
    | .irrel => stuckIrrelFinal fuel ctx depth a' b'
termination_by structural fuel => fuel

/-- First-order `whnf` loop with direct `.constHead` unfolding via
`unfoldConstHeadFinal`, `isNatRedCandidate` filtering, and closed-subterm
`depth := 0` rebasing. -/
def whnfFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Expr md)
  | 0, _, _, _ => .error ()
  | fuel + 1, ctx, depth, e =>
    match classifyWhnfKind e with
    | .val => .ok e
    | .err => .error ()
    | .constHead =>
      if !Nat.beq depth 0 then
        match whnfFinal fuel ctx 0 e with
        | .ok out => if !hasFvarFO out then .ok out else .error ()
        | .error _ => .error ()
      else
        match unfoldConstHeadFinal ctx e with
        | some e₂ => whnfFinal fuel ctx 0 e₂
        | none => .ok e
    | .redex =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match whnfFinal fuel ctx k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match whnfCoreFinal fuel ctx depth false e with
        | .error _ => .error ()
        | .ok e₁ =>
          let natStep : SilentM md (Option (Expr md)) :=
            if isNativeRedCandidate e₁ then
              reduceNatFinal fuel ctx depth e₁
            else .ok none
          match natStep with
          | .error _ => .error ()
          | .ok res =>
            match res with
            | some e₂ => if exprIsLitFO e₂ then .ok e₂ else whnfFinal fuel ctx depth e₂
            | none =>
              match unfoldDefinitionFinal ctx e₁ with
              | some e₂ => whnfFinal fuel ctx depth e₂
              | none => .ok e₁
termination_by structural fuel => fuel

/-- Delayed-substitution first-order telescope spine certification (`iotaCerts`):
skips all `instantiate1` work on `.never` slots when `lic = true`. -/
def iotaCertsSpineFinal : Nat → FinalEnv md → Nat → Bool → Expr md →
    List (Expr md) → List (Expr md) → SilentM md Bool
  | 0, _, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, lic, tySpine, subsRev, args =>
    match args with
    | [] => .ok true
    | arg :: rest =>
      match exprAsForall? tySpine with
      | none => .ok false
      | some p =>
        if Nat.beq (bvarBoundFO arg) 0 then
          if lic && p.bmeta.pw.isNever then
            iotaCertsSpineFinal fuel ctx depth lic p.body (arg :: subsRev) rest
          else
            match inferIOFinal fuel ctx depth arg with
            | .error _ => .error ()
            | .ok ta =>
              match defeqFinal fuel ctx depth true ta
                  (instantiateListClosedFO p.ty subsRev 0) with
              | .error _ => .error ()
              | .ok ok1 =>
                match ok1 with
                | true =>
                  iotaCertsSpineFinal fuel ctx depth lic p.body (arg :: subsRev) rest
                | false => .ok false
        else .ok false
termination_by structural fuel => fuel

/-- First-order `structEtaProjCerts`. -/
def structEtaProjCertsFinal : Nat → FinalEnv md → Nat → Key md → List Level →
    List (Expr md) → Expr md → List LevelParam → List Nat → SilentM md Bool
  | 0, _, _, _, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, T, us', targs, b, lpsT, idxs =>
    match idxs with
    | [] => .ok true
    | i :: rest =>
      match finalFind? ctx.trie (projFnName T i) with
      | none => .ok false
      | some ci =>
        match ciAsRecInfo? ci with
        | none => .ok false
        | some rp =>
          if natListEqFO rp.cv.levelParams lpsT &&
              (stripPisFO (targs.length + 1) rp.cv.type).isSome then
            match iotaCertsSpineFinal fuel ctx depth false
                (exprInstLevelParamsFO rp.cv.levelParams us' rp.cv.type) [] (targs ++ [b]) with
            | .error _ => .error ()
            | .ok ok1 =>
              match ok1 with
              | true => structEtaProjCertsFinal fuel ctx depth T us' targs b lpsT rest
              | false => .ok false
          else .ok false
termination_by structural fuel => fuel

/-- First-order `etaCert` (at `.verified`, validating `pwEqFO m₁.pw m₂.pw`). -/
def etaCertFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → BinderMeta →
    Expr md → SilentM md Bool
  | 0, _, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, ty₁, body₁, m₁, b =>
    match inferIOFinal fuel ctx depth b with
    | .error _ => .error ()
    | .ok tb =>
      match whnfFinal fuel ctx depth tb with
      | .error _ => .error ()
      | .ok wtb =>
        match exprAsForall? wtb with
        | none => .ok false
        | some p =>
          match defeqFinal fuel ctx depth true p.ty ty₁ with
          | .error _ => .error ()
          | .ok ok1 =>
            match ok1 with
            | false => .ok false
            | true =>
              match defeqFinal fuel ctx (depth + 1) true
                  (instantiate1FO body₁ (.fvar depth ty₁) 0) (.app b (.fvar depth ty₁)) with
              | .error _ => .error ()
              | .ok ok2 =>
                match ok2 with
                | false => .ok false
                | true =>
                  if pwEqFO m₁.pw p.bmeta.pw then .ok true else .error ()
termination_by structural fuel => fuel

/-- First-order pairwise definitional equality on expression lists (`defEqList`). -/
def defEqListFinal : Nat → FinalEnv md → Nat → List (Expr md) → List (Expr md) → SilentM md Bool
  | 0, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, as, bs =>
    match as with
    | [] =>
      match bs with
      | [] => .ok true
      | _ :: _ => .ok false
    | a :: as' =>
      match bs with
      | [] => .ok false
      | b :: bs' =>
        match (if exprEqFO a b then .ok true else defeqFinal fuel ctx depth true a b) with
        | .error _ => .error ()
        | .ok ok1 =>
          match ok1 with
          | true => defEqListFinal fuel ctx depth as' bs'
          | false => .ok false
termination_by structural fuel => fuel

/-- First-order definitional equality (`defeqBody` at `.verified`) with
closed-subterm `depth := 0` rebasing, pre-`whnfCore` 1-pass `proofFastPairFinal`,
generalized closed-ctor shortcut, and value `whnfCore` skip.  Both sides are
head-normalised in Lean's cheap-projection mode before
`defeqCoreFinal`, Lean's `whnf_core(t, false, true)` at `is_def_eq_core`'s
entry. -/
def defeqFinal : Nat → FinalEnv md → Nat → Bool → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, pi, a, b =>
    if exprEqFO a b then .ok true
    else
      let k := clampDepthPairFO depth a b
      if Nat.blt k depth then
        defeqFinal fuel ctx k pi a b
      else
        let piRes : ProofFastResult :=
          if pi && !exprQuickPairFO a b then proofFastPairFinal ctx a b
          else .slow
        if proofFastIsYesFO piRes then .ok true
        else
          let pi' : Bool := if proofFastIsNoFO piRes then false else pi
          let ctorAct : CtorPairAction md :=
            if Nat.beq depth 0 then classifyCtorPairFinal ctx a b else .neither
          match ctorAct with
          | .diffCtor => .ok false
          | .sameCtor => defeqCoreFinal fuel ctx depth pi' a b
          | .rightCtor cB =>
            match whnfFinal fuel ctx 0 a with
            | .error _ => .error ()
            | .ok w =>
              if exprEqFO w b then .ok true
              else
                match closedCtorHeadFinal ctx w with
                | some cW =>
                  if keyEqFO cW cB then defeqCoreFinal fuel ctx 0 pi' w b
                  else .ok false
                | none => defeqCoreFinal fuel ctx 0 pi' w b
          | .leftCtor cA =>
            match whnfFinal fuel ctx 0 b with
            | .error _ => .error ()
            | .ok w =>
              if exprEqFO a w then .ok true
              else
                match closedCtorHeadFinal ctx w with
                | some cW =>
                  if keyEqFO cA cW then defeqCoreFinal fuel ctx 0 pi' a w
                  else .ok false
                | none => defeqCoreFinal fuel ctx 0 pi' a w
          | .neither =>
            let stepA : SilentM md (Expr md) :=
              if needsWhnfCoreFinal ctx depth a then whnfCoreFinal fuel ctx depth true a
              else .ok a
            match stepA with
            | .error _ => .error ()
            | .ok a' =>
              let stepB : SilentM md (Expr md) :=
                if needsWhnfCoreFinal ctx depth b then whnfCoreFinal fuel ctx depth true b
                else .ok b
              match stepB with
              | .error _ => .error ()
              | .ok b' => defeqCoreFinal fuel ctx depth pi' a' b'
termination_by structural fuel => fuel

/-- Lean's `lazy_delta_proj_reduction` for `a.i =?= b.i` at structure `sn`: lazy
δ-steps on the scrutinees `a` and `b` (the hint order and same-head shortcut of
`defeqCoreFinal`, each unfolded side head-normalised in the cheap mode, a
projection-headed side reduced first when only the other side unfolds); when
neither side unfolds, the projection is taken on both (`reduceProjCoreFinal`) and
the fields compared, and failing that the scrutinees themselves. -/
def lazyDeltaProjFinal : Nat → FinalEnv md → Nat → Key md → Nat → Expr md →
    Expr md → SilentM md Bool
  | 0, _, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, sn, i, a, b =>
    if exprEqFO a b then .ok true
    else
      match unfoldInfoFinal ctx a with
      | some infoA =>
        match unfoldInfoFinal ctx b with
        | some infoB =>
          if reducibilityHintLtFO infoB.hint infoA.hint then
            match whnfCoreFinal fuel ctx depth true
                (applyUnfoldInfo infoA a) with
            | .error _ => .error ()
            | .ok a₂ => lazyDeltaProjFinal fuel ctx depth sn i a₂ b
          else if reducibilityHintLtFO infoA.hint infoB.hint then
            match whnfCoreFinal fuel ctx depth true
                (applyUnfoldInfo infoB b) with
            | .error _ => .error ()
            | .ok b₂ => lazyDeltaProjFinal fuel ctx depth sn i a b₂
          else
            let sameHeadStep : SilentM md Bool :=
              if reducibilityHintSameRegularFO infoA.hint infoB.hint then
                match sameHeadMatchFO a b with
                | .constEq us us' as bs =>
                  match Level.isEquivListPure fuel us us' with
                  | some blv =>
                    match blv with
                    | true => defEqListFinal fuel ctx depth as bs
                    | false => .ok false
                  | none => .ok false
                | .fvarEq _ _ => .ok false
                | .none => .ok false
              else .ok false
            match sameHeadStep with
            | .error _ => .error ()
            | .ok bsh =>
              match bsh with
              | true => .ok true
              | false =>
                match whnfCoreFinal fuel ctx depth true
                    (applyUnfoldInfo infoA a) with
                | .error _ => .error ()
                | .ok a₂ =>
                  match whnfCoreFinal fuel ctx depth true
                      (applyUnfoldInfo infoB b) with
                  | .error _ => .error ()
                  | .ok b₂ => lazyDeltaProjFinal fuel ctx depth sn i a₂ b₂
        | none =>
          if projHeadFO b then
            match whnfCoreFinal fuel ctx depth false b with
            | .error _ => .error ()
            | .ok b₂ =>
              if exprEqFO b₂ b then
                match whnfCoreFinal fuel ctx depth true
                    (applyUnfoldInfo infoA a) with
                | .error _ => .error ()
                | .ok a₂ => lazyDeltaProjFinal fuel ctx depth sn i a₂ b
              else lazyDeltaProjFinal fuel ctx depth sn i a b₂
          else
            match whnfCoreFinal fuel ctx depth true
                (applyUnfoldInfo infoA a) with
            | .error _ => .error ()
            | .ok a₂ => lazyDeltaProjFinal fuel ctx depth sn i a₂ b
      | none =>
        match unfoldInfoFinal ctx b with
        | some infoB =>
          if projHeadFO a then
            match whnfCoreFinal fuel ctx depth false a with
            | .error _ => .error ()
            | .ok a₂ =>
              if exprEqFO a₂ a then
                match whnfCoreFinal fuel ctx depth true
                    (applyUnfoldInfo infoB b) with
                | .error _ => .error ()
                | .ok b₂ => lazyDeltaProjFinal fuel ctx depth sn i a b₂
              else lazyDeltaProjFinal fuel ctx depth sn i a₂ b
          else
            match whnfCoreFinal fuel ctx depth true
                (applyUnfoldInfo infoB b) with
            | .error _ => .error ()
            | .ok b₂ => lazyDeltaProjFinal fuel ctx depth sn i a b₂
        | none =>
          match reduceProjCoreFinal fuel ctx depth sn i a with
          | .error _ => .error ()
          | .ok ra =>
            match ra with
            | some x =>
              match reduceProjCoreFinal fuel ctx depth sn i b with
              | .error _ => .error ()
              | .ok rb =>
                match rb with
                | some y => defeqFinal fuel ctx depth true x y
                | none => defeqFinal fuel ctx depth true a b
            | none => defeqFinal fuel ctx depth true a b
termination_by structural fuel => fuel

/-- Batched multi-λ β-reduction over a spine: accumulates closed arguments into
`subsRev` and performs a single `instantiateListClosedFO` once the λ-prefix ends;
`cheap` is `whnfCoreFinal`'s mode, passed on. -/
def whnfBetaSpineFinal : Nat → FinalEnv md → Nat → Bool → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md)
  | 0, _, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, cheap, e, subsRev, args =>
    match args with
    | [] =>
      let e' := instantiateListClosedFO e subsRev 0
      match exprAsLam? e' with
      | some _ => .ok e'
      | none => whnfCoreFinal fuel ctx depth cheap e'
    | arg :: rest =>
      match exprAsLam? e with
      | none =>
        whnfCoreFinal fuel ctx depth cheap
          (Expr.mkAppN (instantiateListClosedFO e subsRev 0) (arg :: rest))
      | some p =>
        if Nat.beq (bvarBoundFO arg) 0 then
          if p.bmeta.pw.isNever then
            whnfBetaSpineFinal fuel ctx depth cheap p.body (arg :: subsRev) rest
          else
            match inferIOFinal fuel ctx depth arg with
            | .error _ => .error ()
            | .ok ta =>
              match defeqFinal fuel ctx depth true ta
                  (instantiateListClosedFO p.ty subsRev 0) with
              | .error _ => .error ()
              | .ok okd =>
                match okd with
                | true =>
                  whnfBetaSpineFinal fuel ctx depth cheap p.body (arg :: subsRev) rest
                | false =>
                  .ok (Expr.mkAppN (instantiateListClosedFO e subsRev 0) (arg :: rest))
        else
          .ok (Expr.mkAppN (instantiateListClosedFO e subsRev 0) (arg :: rest))
termination_by structural fuel => fuel

/-- Delayed-substitution io-grade application spine inference: skips `.never`
binders with zero intermediate `instantiate1` or argument checks. -/
def inferIOAppSpineFinal : Nat → FinalEnv md → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md)
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, tySpine, subsRev, args =>
    match args with
    | [] => .ok (instantiateListClosedFO tySpine subsRev 0)
    | arg :: rest =>
      if Nat.beq (bvarBoundFO arg) 0 then
        match exprAsForall? tySpine with
        | some p =>
          if p.bmeta.pw.isNever then
            inferIOAppSpineFinal fuel ctx depth p.body (arg :: subsRev) rest
          else
            match inferIOFinal fuel ctx depth arg with
            | .error _ => .error ()
            | .ok ta =>
              match defeqFinal fuel ctx depth true ta
                  (instantiateListClosedFO p.ty subsRev 0) with
              | .error _ => .error ()
              | .ok okd =>
                match okd with
                | true =>
                  inferIOAppSpineFinal fuel ctx depth p.body (arg :: subsRev) rest
                | false => .error ()
        | none =>
          match whnfFinal fuel ctx depth (instantiateListClosedFO tySpine subsRev 0) with
          | .error _ => .error ()
          | .ok wf =>
            match exprAsForall? wf with
            | none => .error ()
            | some p =>
              if p.bmeta.pw.isNever then
                inferIOAppSpineFinal fuel ctx depth p.body [arg] rest
              else
                match inferIOFinal fuel ctx depth arg with
                | .error _ => .error ()
                | .ok ta =>
                  match defeqFinal fuel ctx depth true ta p.ty with
                  | .error _ => .error ()
                  | .ok okd =>
                    match okd with
                    | true =>
                      inferIOAppSpineFinal fuel ctx depth p.body [arg] rest
                    | false => .error ()
      else .error ()
termination_by structural fuel => fuel

/-- Telescope-batched io-grade `∀` sort inference (zero intermediate `instantiate1`). -/
def inferIOForallTeleFinal : Nat → FinalEnv md → Nat → Expr md → List (Expr md) →
    SilentM md Level
  | 0, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, e, fvsRev =>
    match exprAsForall? e with
    | some p =>
      let ty' := instantiateListClosedFO p.ty fvsRev 0
      match inferIOFinal fuel ctx depth ty' with
      | .error _ => .error ()
      | .ok sty =>
        match whnfFinal fuel ctx depth sty with
        | .error _ => .error ()
        | .ok wty =>
          match exprAsSort? wty with
          | none => .error ()
          | some u =>
            match inferIOForallTeleFinal fuel ctx (depth + 1) p.body
                (.fvar depth ty' :: fvsRev) with
            | .error _ => .error ()
            | .ok v =>
              if pwEqFO (Level.zeronessOf v) p.bmeta.pw then .ok (.imax u v)
              else .error ()
    | none =>
      match inferIOFinal fuel ctx depth (instantiateListClosedFO e fvsRev 0) with
      | .error _ => .error ()
      | .ok sb =>
        match whnfFinal fuel ctx depth sb with
        | .error _ => .error ()
        | .ok wb =>
          match exprAsSort? wb with
          | none => .error ()
          | some v => .ok v
termination_by structural fuel => fuel

/-- Telescope-batched io-grade `λ` inference: zero domain `abstract1` calls and
one bulk `abstractRangeFO` on the leaf body type. -/
def inferIOLamTeleFinal : Nat → FinalEnv md → Nat → Nat → Expr md → List (Expr md) →
    SilentM md (Expr md)
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, baseDepth, k, e, fvsRev =>
    match exprAsLam? e with
    | none => .error ()
    | some p =>
      let curDepth := baseDepth + k
      let ty' := instantiateListClosedFO p.ty fvsRev 0
      let fvsRev' := Expr.fvar curDepth ty' :: fvsRev
      match p.body.lamPw with
      | some pwI =>
        if pwEqFO p.bmeta.pw pwI then
          match inferIOLamTeleFinal fuel ctx baseDepth (k + 1) p.body fvsRev' with
          | .error _ => .error ()
          | .ok resBody => .ok (.forallE p.ty resBody p.bmeta)
        else .error ()
      | none =>
        match inferIOFinal fuel ctx (curDepth + 1)
            (instantiateListClosedFO p.body fvsRev' 0) with
        | .error _ => .error ()
        | .ok bt =>
          match typeSortPWFinal ctx bt with
          | some pw =>
            if pwEqFO pw p.bmeta.pw then
              .ok (.forallE p.ty (abstractRangeFO bt baseDepth (k + 1) 0) p.bmeta)
            else .error ()
          | none =>
            match inferIOFinal fuel ctx (curDepth + 1) bt with
            | .error _ => .error ()
            | .ok btt =>
              match whnfFinal fuel ctx (curDepth + 1) btt with
              | .error _ => .error ()
              | .ok wb =>
                match exprAsSort? wb with
                | none => .error ()
                | some vb =>
                  if pwEqFO (Level.zeronessOf vb) p.bmeta.pw then
                    .ok (.forallE p.ty (abstractRangeFO bt baseDepth (k + 1) 0) p.bmeta)
                  else .error ()
termination_by structural fuel => fuel

/-- Telescope-batched definitional equality for consecutive `∀` or `λ` binders
(one bulk `instantiateListClosedFO` per domain and body). -/
def defeqTeleFinal : Nat → FinalEnv md → Nat → Bool → Expr md → Expr md →
    List (Expr md) → SilentM md Bool
  | 0, _, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, isForall, a, b, fvsRev =>
    if exprEqFO a b then .ok true
    else
      match extractBinderPair isForall a b with
    | some bp =>
      let ty₂' := instantiateListClosedFO bp.ty₂ fvsRev 0
      let domStep : SilentM md Bool :=
        if exprEqFO bp.ty₁ bp.ty₂ then .ok true
        else defeqFinal fuel ctx depth true (instantiateListClosedFO bp.ty₁ fvsRev 0) ty₂'
      match domStep with
      | .error _ => .error ()
      | .ok b1 =>
        match b1 with
        | false => .ok false
        | true =>
          match defeqTeleFinal fuel ctx (depth + 1) isForall
              bp.body₁ bp.body₂ (.fvar depth ty₂' :: fvsRev) with
          | .error _ => .error ()
          | .ok b2 =>
            match b2 with
            | false => .ok false
            | true => if pwEqFO bp.m₁.pw bp.m₂.pw then .ok true else .error ()
    | none =>
      defeqFinal fuel ctx depth true
        (instantiateListClosedFO a fvsRev 0)
        (instantiateListClosedFO b fvsRev 0)
termination_by structural fuel => fuel

end

/-- `.pass` wrapper preserving `iotaCertsFinal` signature over `iotaCertsSpineFinal`. -/
def iotaCertsFinal (fuel : Nat) (ctx : FinalEnv md) (depth : Nat) (lic : Bool)
    (tySpine : Expr md) (args : List (Expr md)) : SilentM md Bool :=
  iotaCertsSpineFinal fuel ctx depth lic tySpine [] args

/-- First-order left-lambda η / stuck-irrelevance helper (kept outside
`reduceNatFinal._mutual`). -/
def defeqEtaLFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → BinderMeta →
    Expr md → SilentM md Bool
  | 0, _, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, ty₁, body₁, m₁, b =>
    match etaCertFinal fuel ctx depth ty₁ body₁ m₁ b with
    | .error _ => .error ()
    | .ok be =>
      match be with
      | true => .ok true
      | false => stuckIrrelFinal fuel ctx depth (.lam ty₁ body₁ m₁) b

/-- First-order right-lambda η / stuck-irrelevance helper (kept outside
`reduceNatFinal._mutual`). -/
def defeqEtaRFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → Expr md →
    BinderMeta → SilentM md Bool
  | 0, _, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, a, ty₂, body₂, m₂ =>
    match etaCertFinal fuel ctx depth ty₂ body₂ m₂ a with
    | .error _ => .error ()
    | .ok be =>
      match be with
      | true => .ok true
      | false => stuckIrrelFinal fuel ctx depth a (.lam ty₂ body₂ m₂)

set_option maxHeartbeats 3200000 in
mutual

/-- First-order full-grade type inference (`inferBody` at `.verified`) with
spine-batched `.app`, telescope-batched `.forallE`/`.lam`, guarded `SubstFast`,
and closed-subterm `depth := 0` rebasing. Lives in its own compact 4-function
`mutual` block outside `reduceNatFinal._mutual`. -/
def inferFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Expr md)
  | 0, _, _, _ => .error ()
  | fuel + 1, ctx, depth, e =>
    match e with
    | .sort u => .ok (.sort (.succ u))
    | .fvar idx ty => if idx < depth then .ok ty else .error ()
    | .const n us =>
      match finalFind? ctx.trie n with
      | none => .error ()
      | some ci =>
        if ci.isTowerEntry then .error ()
        else
          let cv := ci.toConstantVal
          if Nat.beq us.length cv.levelParams.length then
            .ok (exprInstLevelParamsFO cv.levelParams us cv.type)
          else .error ()
    | .lit l =>
      match l with
      | .natVal _ =>
        if ctx.hasNat then .ok (.const natName []) else .error ()
      | .strVal _ =>
        if ctx.hasStr then .ok (.const stringName []) else .error ()
    | .letE _ _ _ _ => .error ()
    | .bvar _ => .error ()
    | .forallE ty body mb =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferFinal fuel ctx k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match inferFinal fuel ctx depth ty with
        | .error _ => .error ()
        | .ok sty =>
          match whnfFinal fuel ctx depth sty with
          | .error _ => .error ()
          | .ok wty =>
            match exprAsSort? wty with
            | none => .error ()
            | some u =>
              match inferForallTeleFinal fuel ctx (depth + 1) body [.fvar depth ty] with
              | .error _ => .error ()
              | .ok v =>
                if pwEqFO (Level.zeronessOf v) mb.pw then .ok (.sort (.imax u v))
                else .error ()
    | .lam ty body mb =>
      let me := exprMetaFO e
      let k := clampDepthWithFO depth me.fvarBound e
      if Nat.blt k depth then
        match inferFinal fuel ctx k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else if Nat.beq me.bvarBound 0 && Nat.ble me.fvarBound depth then
        inferLamTeleFinal fuel ctx depth 0 e []
      else
        match inferFinal fuel ctx depth ty with
        | .error _ => .error ()
        | .ok sty =>
          match whnfFinal fuel ctx depth sty with
          | .error _ => .error ()
          | .ok wty =>
            match exprAsSort? wty with
            | none => .error ()
            | some _ =>
              match inferFinal fuel ctx (depth + 1) (instantiate1FO body (.fvar depth ty) 0) with
              | .error _ => .error ()
              | .ok bt =>
                match body.lamPw with
                | some pwI =>
                  if pwEqFO mb.pw pwI then .ok (.forallE ty (abstract1FO bt depth 0) mb)
                  else .error ()
                | none =>
                  match typeSortPWFinal ctx bt with
                  | some pw =>
                    if pwEqFO pw mb.pw then .ok (.forallE ty (abstract1FO bt depth 0) mb)
                    else .error ()
                  | none =>
                    match inferIOFinal fuel ctx (depth + 1) bt with
                    | .error _ => .error ()
                    | .ok btt =>
                      match whnfFinal fuel ctx (depth + 1) btt with
                      | .error _ => .error ()
                      | .ok wb =>
                        match exprAsSort? wb with
                        | none => .error ()
                        | some vb =>
                          if pwEqFO (Level.zeronessOf vb) mb.pw then
                            .ok (.forallE ty (abstract1FO bt depth 0) mb)
                          else .error ()
    | .app _ _ =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferFinal fuel ctx k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        let sp := collectAppSpineRev e
        match inferFinal fuel ctx depth sp.fn with
        | .error _ => .error ()
        | .ok tf => inferAppSpineFinal fuel ctx depth tf [] (listRevFast sp.argsRev)
    | .proj sn i pe =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferFinal fuel ctx k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match inferFinal fuel ctx depth pe with
        | .error _ => .error ()
        | .ok tpe =>
          match whnfFinal fuel ctx depth tpe with
          | .error _ => .error ()
          | .ok te =>
            let sp := collectAppSpineRev te
            match exprAsConst? sp.fn with
            | none => .error ()
            | some hd =>
              match finalFindProj? ctx.trie hd.name i with
              | some entry =>
                if keyEqFO hd.name sn && Nat.beq sp.argsRev.length entry.numParams &&
                    Nat.beq hd.levels.length entry.levelParams.length &&
                    entry.fireOkPure hd.levels then
                  liftOptSilent (md := md) (projEntryTypeAtClosedRevFO? entry hd.levels sp.argsRev pe)
                else .error ()
              | none => .error ()
termination_by structural fuel => fuel

/-- Delayed-substitution full-grade application spine inference. -/
def inferAppSpineFinal : Nat → FinalEnv md → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md)
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, tySpine, subsRev, args =>
    match args with
    | [] => .ok (instantiateListClosedFO tySpine subsRev 0)
    | arg :: rest =>
      if Nat.beq (bvarBoundFO arg) 0 then
        match exprAsForall? tySpine with
        | some p =>
          match inferFinal fuel ctx depth arg with
          | .error _ => .error ()
          | .ok ta =>
            let dom := instantiateListClosedFO p.ty subsRev 0
            match (if exprEqFO ta dom then .ok true else defeqFinal fuel ctx depth true ta dom) with
            | .error _ => .error ()
            | .ok okd =>
              match okd with
              | true =>
                if rest.isEmpty then .ok (instantiateListClosedFO p.body (arg :: subsRev) 0)
                else inferAppSpineFinal fuel ctx depth p.body (arg :: subsRev) rest
              | false => .error ()
        | none =>
          match whnfFinal fuel ctx depth (instantiateListClosedFO tySpine subsRev 0) with
          | .error _ => .error ()
          | .ok wf =>
            match exprAsForall? wf with
            | none => .error ()
            | some p =>
              match inferFinal fuel ctx depth arg with
              | .error _ => .error ()
              | .ok ta =>
                match (if exprEqFO ta p.ty then .ok true else defeqFinal fuel ctx depth true ta p.ty) with
                | .error _ => .error ()
                | .ok okd =>
                  match okd with
                  | true =>
                    if rest.isEmpty then .ok (instantiateListClosedFO p.body [arg] 0)
                    else inferAppSpineFinal fuel ctx depth p.body [arg] rest
                  | false => .error ()
      else .error ()
termination_by structural fuel => fuel

/-- Telescope-batched full-grade `∀` sort inference. -/
def inferForallTeleFinal : Nat → FinalEnv md → Nat → Expr md → List (Expr md) →
    SilentM md Level
  | 0, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, e, fvsRev =>
    match exprAsForall? e with
    | some p =>
      let ty' := instantiateListClosedFO p.ty fvsRev 0
      match inferFinal fuel ctx depth ty' with
      | .error _ => .error ()
      | .ok sty =>
        match whnfFinal fuel ctx depth sty with
        | .error _ => .error ()
        | .ok wty =>
          match exprAsSort? wty with
          | none => .error ()
          | some u =>
            match inferForallTeleFinal fuel ctx (depth + 1) p.body
                (.fvar depth ty' :: fvsRev) with
            | .error _ => .error ()
            | .ok v =>
              if pwEqFO (Level.zeronessOf v) p.bmeta.pw then .ok (.imax u v)
              else .error ()
    | none =>
      match inferFinal fuel ctx depth (instantiateListClosedFO e fvsRev 0) with
      | .error _ => .error ()
      | .ok sb =>
        match whnfFinal fuel ctx depth sb with
        | .error _ => .error ()
        | .ok wb =>
          match exprAsSort? wb with
          | none => .error ()
          | some v => .ok v
termination_by structural fuel => fuel

/-- Telescope-batched full-grade `λ` inference: validates every domain sort,
performs zero domain `abstract1` calls, and runs one bulk `abstractRangeFO` on
the leaf body type. -/
def inferLamTeleFinal : Nat → FinalEnv md → Nat → Nat → Expr md → List (Expr md) →
    SilentM md (Expr md)
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, baseDepth, k, e, fvsRev =>
    match exprAsLam? e with
    | none => .error ()
    | some p =>
      let curDepth := baseDepth + k
      let ty' := instantiateListClosedFO p.ty fvsRev 0
      match inferFinal fuel ctx curDepth ty' with
      | .error _ => .error ()
      | .ok sty =>
        match whnfFinal fuel ctx curDepth sty with
        | .error _ => .error ()
        | .ok wty =>
          match exprAsSort? wty with
          | none => .error ()
          | some _ =>
            let fvsRev' := Expr.fvar curDepth ty' :: fvsRev
            match p.body.lamPw with
            | some pwI =>
              if pwEqFO p.bmeta.pw pwI then
                match inferLamTeleFinal fuel ctx baseDepth (k + 1) p.body fvsRev' with
                | .error _ => .error ()
                | .ok resBody => .ok (.forallE p.ty resBody p.bmeta)
              else .error ()
            | none =>
              match inferFinal fuel ctx (curDepth + 1)
                  (instantiateListClosedFO p.body fvsRev' 0) with
              | .error _ => .error ()
              | .ok bt =>
                match typeSortPWFinal ctx bt with
                | some pw =>
                  if pwEqFO pw p.bmeta.pw then
                    .ok (.forallE p.ty (abstractRangeFO bt baseDepth (k + 1) 0) p.bmeta)
                  else .error ()
                | none =>
                  match inferIOFinal fuel ctx (curDepth + 1) bt with
                  | .error _ => .error ()
                  | .ok btt =>
                    match whnfFinal fuel ctx (curDepth + 1) btt with
                    | .error _ => .error ()
                    | .ok wb =>
                      match exprAsSort? wb with
                      | none => .error ()
                      | some vb =>
                        if pwEqFO (Level.zeronessOf vb) p.bmeta.pw then
                          .ok (.forallE p.ty (abstractRangeFO bt baseDepth (k + 1) 0) p.bmeta)
                        else .error ()
termination_by structural fuel => fuel

end

/-- First-order annotation pass with O(1) pre-annotated let-free zero-walk
skip, guarded `SubstFast`, and closed-subterm `depth := 0` rebasing. Standalone
`.peel` recursion outside `reduceNatFinal._mutual`. -/
def annotateFinal : Nat → FinalEnv md → Bool → Nat → Expr md → SilentM md (Expr md)
  | 0, _, _, _, _ => .error ()
  | fuel + 1, ctx, preAnnotated, depth, e =>
    match e with
    | .bvar _ => .ok e
    | .sort _ => .ok e
    | .const _ _ => .ok e
    | .fvar idx _ => if idx < depth then .ok e else .error ()
    | .lit l =>
      match l with
      | .natVal _ =>
        if ctx.hasNat then .ok e else .error ()
      | .strVal _ =>
        if ctx.hasStr then .ok e else .error ()
    | .app f a =>
      let me := exprMetaFO e
      if preAnnotated && !me.hasLet && Nat.beq me.bvarBound 0 &&
          Nat.ble me.fvarBound depth then
        .ok e
      else
        let k := clampDepthWithFO depth me.fvarBound e
        if Nat.blt k depth then
          match annotateFinal fuel ctx preAnnotated k e with
          | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
          | .error _ => .error ()
        else
          match annotateFinal fuel ctx preAnnotated depth f with
          | .error _ => .error ()
          | .ok f' =>
            match annotateFinal fuel ctx preAnnotated depth a with
            | .error _ => .error ()
            | .ok a' => .ok (.app f' a')
    | .forallE ty body mb =>
      let me := exprMetaFO e
      if preAnnotated && !me.hasLet && Nat.beq me.bvarBound 0 &&
          Nat.ble me.fvarBound depth then
        .ok e
      else
        let k := clampDepthWithFO depth me.fvarBound e
        if Nat.blt k depth then
          match annotateFinal fuel ctx preAnnotated k e with
          | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
          | .error _ => .error ()
        else
          match annotateFinal fuel ctx preAnnotated depth ty with
          | .error _ => .error ()
          | .ok ty' =>
            match annotateFinal fuel ctx preAnnotated (depth + 1)
                (instantiate1FO body (.fvar depth ty') 0) with
            | .error _ => .error ()
            | .ok body' =>
              let pwM : SilentM md PropWhen :=
                if preAnnotated || pwWritten mb.pw then .ok mb.pw
                else
                  match typeSortPWFinal ctx body' with
                  | some pw => .ok pw
                  | none =>
                    match inferIOFinal fuel ctx (depth + 1) body' with
                    | .error _ => .error ()
                    | .ok sb =>
                      match whnfFinal fuel ctx (depth + 1) sb with
                      | .error _ => .error ()
                      | .ok wb =>
                        match exprAsSort? wb with
                        | none => .error ()
                        | some v => .ok (Level.zeronessOf v)
              match pwM with
              | .error _ => .error ()
              | .ok pw => .ok (.forallE ty' (abstract1FO body' depth 0) { mb with pw })
    | .lam ty body mb =>
      let me := exprMetaFO e
      if preAnnotated && !me.hasLet && Nat.beq me.bvarBound 0 &&
          Nat.ble me.fvarBound depth then
        .ok e
      else
        let k := clampDepthWithFO depth me.fvarBound e
        if Nat.blt k depth then
          match annotateFinal fuel ctx preAnnotated k e with
          | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
          | .error _ => .error ()
        else
          match annotateFinal fuel ctx preAnnotated depth ty with
          | .error _ => .error ()
          | .ok ty' =>
            match annotateFinal fuel ctx preAnnotated (depth + 1)
                (instantiate1FO body (.fvar depth ty') 0) with
            | .error _ => .error ()
            | .ok body' =>
              let pwM : SilentM md PropWhen :=
                if preAnnotated || pwWritten mb.pw then .ok mb.pw
                else
                  match proofPWFinal ctx body' with
                  | some pw => .ok pw
                  | none =>
                    match inferIOFinal fuel ctx (depth + 1) body' with
                    | .error _ => .error ()
                    | .ok bt =>
                      match inferIOFinal fuel ctx (depth + 1) bt with
                      | .error _ => .error ()
                      | .ok btt =>
                        match whnfFinal fuel ctx (depth + 1) btt with
                        | .error _ => .error ()
                        | .ok wb =>
                          match exprAsSort? wb with
                          | none => .error ()
                          | some vb => .ok (Level.zeronessOf vb)
              match pwM with
              | .error _ => .error ()
              | .ok pw => .ok (.lam ty' (abstract1FO body' depth 0) { mb with pw })
    | .letE ty v b _ =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match annotateFinal fuel ctx preAnnotated k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match annotateFinal fuel ctx preAnnotated depth ty with
        | .error _ => .error ()
        | .ok ty' =>
          match inferFinal fuel ctx depth ty' with
          | .error _ => .error ()
          | .ok sty =>
            match whnfFinal fuel ctx depth sty with
            | .error _ => .error ()
            | .ok w =>
              match exprAsSort? w with
              | none => .error ()
              | some _ =>
                match annotateFinal fuel ctx preAnnotated depth v with
                | .error _ => .error ()
                | .ok v' =>
                  match inferFinal fuel ctx depth v' with
                  | .error _ => .error ()
                  | .ok tv =>
                    match defeqFinal fuel ctx depth true tv ty' with
                    | .error _ => .error ()
                    | .ok bde =>
                      match bde with
                      | true =>
                        annotateFinal fuel ctx preAnnotated depth (instantiate1FO b v' 0)
                      | false => .error ()
    | .proj sn i pe =>
      let me := exprMetaFO e
      if preAnnotated && !me.hasLet && Nat.beq me.bvarBound 0 &&
          Nat.ble me.fvarBound depth then
        .ok e
      else
        let k := clampDepthWithFO depth me.fvarBound e
        if Nat.blt k depth then
          match annotateFinal fuel ctx preAnnotated k e with
          | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
          | .error _ => .error ()
        else
          match annotateFinal fuel ctx preAnnotated depth pe with
          | .error _ => .error ()
          | .ok pe' =>
            match inferIOFinal fuel ctx depth pe' with
            | .error _ => .error ()
            | .ok tpe =>
              match whnfFinal fuel ctx depth tpe with
              | .error _ => .error ()
              | .ok te =>
                let sp := collectAppSpineAcc te []
                match exprAsConst? sp.fn with
                | none => .error ()
                | some hd =>
                  match finalFindProj? ctx.trie hd.name i with
                  | some entry =>
                    if keyEqFO hd.name sn && Nat.beq sp.args.length entry.numParams then
                      .ok (.proj hd.name i pe')
                    else .error ()
                  | none => .error ()

/-- `.pass` wrapper: ensure `e` head-normalizes to a sort. -/
def ensureSortFinal (fuel : Nat) (ctx : FinalEnv md) (depth : Nat)
    (e : Expr md) : SilentM md Level :=
  match whnfFinal fuel ctx depth e with
  | .error _ => .error ()
  | .ok w =>
    match exprAsSort? w with
    | some u => .ok u
    | none => .error ()

/-- `.pass` wrapper: top-level definitional equality (`pi := true`). -/
def isDefEqFinal (fuel : Nat) (ctx : FinalEnv md) (depth : Nat)
    (a b : Expr md) : SilentM md Bool :=
  defeqFinal fuel ctx depth true a b

end Ix.Kernel
