module

public import IxCK.Kernel.Env.FinalEnv
public import IxCK.Kernel.Checker.CoreFast

@[expose] public section

/-!
# Shard-immutable limit-free fast checker (`CoreFinal`)

Limit-free twin of `IxCK/Kernel/Checker/CoreFast.lean` operating over a single
shard-immutable `ctx : FinalEnv md` (`FinalTrie` + 3 monotone capability flags).

Design highlights:
* **Zero `limit : Nat` parameter** on all 23 reduction/defeq/inferIO mutual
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
  let sp := collectAppSpineAcc wta []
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
            Nat.beq sp.args.length ip.caps.unitParams &&
            Nat.beq hd.levels.length ip.cv.levelParams.length then
          some ⟨hd.levels, ip.cv, sp.args⟩
        else none

/-- Limit-free single `And` rescue slot guard (`j ∈ {0, 1}`). -/
def andRescueSlotOkFinal (fuel : Nat) (ctx : FinalEnv md)
    (ctor : Key md) (nP : Nat) (ust : List Level) (j : Nat) : Bool :=
  match finalFindProj? ctx.trie andName j with
  | some e =>
    keyEqFO e.ctor ctor && Nat.beq e.numParams nP && Nat.beq e.numFields 2 &&
      e.fireOkPure fuel ust
  | none => false

/-- Limit-free `And` rescue slot guard (unrolled over `{0, 1}`). -/
def andRescueSlotsFinal (fuel : Nat) (ctx : FinalEnv md)
    (ctor : Key md) (nP : Nat) (ust : List Level) : Bool :=
  andRescueSlotOkFinal fuel ctx ctor nP ust 0 &&
  andRescueSlotOkFinal fuel ctx ctor nP ust 1

/-! ## Limit-free core reduction, definitional equality, and inference -/

set_option maxHeartbeats 6400000 in
mutual

/-- First-order `reduceNat` over `(final, limit)`. -/
def reduceNatFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Option (Expr md))
  | 0, _, _, _ => .error ()
  | fuel + 1, ctx, depth, e =>
    match classifyNatRedFO e with
    | .none => .ok none
    | .succ b =>
      if ctx.hasNat then
        match whnfFinal fuel ctx depth b with
        | .error _ => .error ()
        | .ok wa =>
          match rawNatLit?FO wa with
          | some n => .ok (some (.lit (.natVal (n + 1))))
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
          | none => .ok none
      else if keyListContainsFO natOpWfNames c && ctx.hasNat then
        match whnfFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok wa =>
          match rawNatLit?FO wa with
          | some _ =>
            match whnfFinal fuel ctx depth b with
            | .error _ => .error ()
            | .ok wb =>
              match rawNatLit?FO wb with
              | some _ => .error ()
              | none => .ok none
          | none => .ok none
      else .ok none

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
      match whnfCoreFinal fuel ctx depth e with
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
      match whnfCoreFinal fuel ctx depth e with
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
    else if roleEqFO r .intNeg then
      if ctx.hasIntCtors then
        match extractIntFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok optA =>
          match optA with
          | some sa => .ok (some (mkIntExpr (primIntNeg sa)))
          | none => .ok none
      else .ok none
    else if roleEqFO r .intNatAbs then
      if ctx.hasNat then
        match extractIntFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok optA =>
          match optA with
          | some sa => .ok (some (.lit (.natVal (primIntNatAbs sa))))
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
    else if roleEqFO r .stringUtf8ByteSize then
      if ctx.hasNat then
        match whnfFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok wa =>
          match exprAsStrLit? wa with
          | some s => .ok (some (.lit (.natVal (primBytesLen s.toByteArray.data.toList))))
          | none => .ok none
      else .ok none
    else if roleEqFO r .stringBack then
      if ctx.hasStr then
        match whnfFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok wa =>
          match exprAsStrLit? wa with
          | some s =>
            .ok (some (.app (.const charOfNatName [])
              (.lit (.natVal (primUtf8LastChar s.toByteArray.data.toList)))))
          | none => .ok none
      else .ok none
    else if roleEqFO r .stringToByteArray then
      if ctx.hasStrToBA then
        match whnfFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok wa =>
          match exprAsStrLit? wa with
          | some s =>
            if primBytesIsEmpty s.toByteArray.data.toList then
              .ok (some (.const byteArrayEmptyName []))
            else .ok none
          | none => .ok none
      else .ok none
    else .ok none

/-- Limit-free arity-2 non-`Nat` primitive reduction. -/
def reducePrimBin2Final : Nat → FinalEnv md → Nat → Role → Expr md → Expr md →
    SilentM md (Option (Expr md))
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, r, a, b =>
    if roleEqFO r .intAdd || roleEqFO r .intSub || roleEqFO r .intMul ||
        roleEqFO r .intEdiv || roleEqFO r .intEmod then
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
              | some sb =>
                if roleEqFO r .intAdd then .ok (some (mkIntExpr (primIntAdd sa sb)))
                else if roleEqFO r .intSub then .ok (some (mkIntExpr (primIntSub sa sb)))
                else if roleEqFO r .intMul then .ok (some (mkIntExpr (primIntMul sa sb)))
                else if roleEqFO r .intEdiv then .ok (some (mkIntExpr (primIntEdiv sa sb)))
                else .ok (some (mkIntExpr (primIntEmod sa sb)))
      else .ok none
    else if roleEqFO r .intPow || roleEqFO r .intBmod || roleEqFO r .intBdiv then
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
              | some n =>
                if roleEqFO r .intPow then
                  if Nat.ble n primCapMax then .ok (some (mkIntExpr (primIntPow sa n)))
                  else .ok none
                else if roleEqFO r .intBmod then .ok (some (mkIntExpr (primIntBmod sa n)))
                else .ok (some (mkIntExpr (primIntBdiv sa n)))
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
    else if roleEqFO r .stringDecEq then
      if ctx.hasStrDecEq then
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
              | some s₂ =>
                if primBytesEq s₁.toByteArray.data.toList s₂.toByteArray.data.toList then
                  .ok (some (mkStrDecEqReflExpr s₁))
                else .ok none
      else .ok none
    else if roleEqFO r .stringAppend then
      if ctx.hasStr then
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
              | some s₂ => .ok (some (.lit (.strVal (primStringAppend s₁ s₂))))
      else .ok none
    else .ok none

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

/-- First-order `iotaRec` (at `.verified`, licensed delayed-subst `iotaCertsSpineFinal`). -/
def iotaRecFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Option (Expr md))
  | 0, _, _, _ => .error ()
  | fuel + 1, ctx, depth, e =>
    match iotaRecHeadFinal ctx e with
    | none => .ok none
    | some h =>
      let rawMajor := h.args.getD h.majorIdx (.bvar 0)
      let prepMajor : SilentM md (Expr md) :=
        if recRuleKFO h.rules then
          match majorToCtorFinal fuel ctx depth h.rules rawMajor with
          | .error _ => .error ()
          | .ok majorK =>
            match whnfFinal fuel ctx depth majorK with
            | .error _ => .error ()
            | .ok major₀ =>
              match classifyLitFO major₀ with
              | .strExpand s =>
                if ctx.hasStr then
                  whnfFinal fuel ctx depth (strLitToConstructorFO s)
                else .ok major₀
              | .natCtor n => .ok (litToCtorIfNatFinal ctx (.lit (.natVal n)))
              | .keep => .ok major₀
        else
          match whnfFinal fuel ctx depth rawMajor with
          | .error _ => .error ()
          | .ok major₀ =>
            let litStep : SilentM md (Expr md) :=
              match classifyLitFO major₀ with
              | .strExpand s =>
                if ctx.hasStr then
                  whnfFinal fuel ctx depth (strLitToConstructorFO s)
                else .ok major₀
              | .natCtor n => .ok (litToCtorIfNatFinal ctx (.lit (.natVal n)))
              | .keep => .ok major₀
            match litStep with
            | .error _ => .error ()
            | .ok major₁ => majorToCtorFinal fuel ctx depth h.rules major₁
      match prepMajor with
      | .error _ => .error ()
      | .ok major =>
        match iotaMajorRuleFinal ctx h.rules major with
        | none => .ok none
        | some mr =>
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
                    match iotaCertsSpineFinal fuel ctx depth true
                        (exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type) []
                        (h.args.take h.majorIdx ++ [major]) with
                    | .error _ => .error ()
                    | .ok ok1 =>
                      match ok1 with
                      | false => .ok none
                      | true =>
                        match iotaCertsSpineFinal fuel ctx depth true
                            (exprInstLevelParamsFO mr.cvj.levelParams mr.usj mr.cvj.type) []
                            mr.margs with
                        | .error _ => .error ()
                        | .ok ok2 =>
                          match ok2 with
                          | false => .ok none
                          | true =>
                            let idxOk : SilentM md Bool :=
                              if Nat.beq h.majorIdx h.ruleParams then .ok true
                              else
                                match piResidualFO
                                    (exprInstLevelParamsFO mr.cvj.levelParams mr.usj mr.cvj.type)
                                    mr.margs with
                                | some residual =>
                                  defEqListFinal fuel ctx depth
                                    (residual.getAppArgsFast.drop mr.rule.ctorParams)
                                    ((h.args.take h.majorIdx).drop h.ruleParams)
                                | none => .ok false
                            match idxOk with
                            | .error _ => .error ()
                            | .ok oki =>
                              match oki with
                              | false => .ok none
                              | true =>
                                .ok (some (Expr.mkAppN
                                  (exprInstLevelParamsFO h.cv.levelParams h.us mr.rule.rhs)
                                  (h.args.take h.ruleParams ++ mr.margs.drop mr.rule.ctorParams)))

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
                andRescueSlotsFinal fuel ctx rl.ctor cnP hd.levels then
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

/-- First-order definitional equality core operating on ALREADY-`whnfCoreFinal`'d
`a'` and `b'`, using merged single-lookup `unfoldInfoFinal` + deferred `applyUnfoldInfo`. -/
def defeqCoreFinal : Nat → FinalEnv md → Nat → Bool → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, pi, a', b' =>
    if exprEqFO a' b' then .ok true
    else
      let k := clampDepthPairFO depth a' b'
      if Nat.blt k depth then
        defeqCoreFinal fuel ctx k pi a' b'
      else
      let sameHeadStep : SilentM md Bool :=
        match sameHeadMatchFO a' b' with
        | .constEq us us' as bs =>
          match Level.isEquivListPure fuel us us' with
          | some blv =>
            match blv with
            | true => defEqListFinal fuel ctx depth as bs
            | false => .ok false
          | none => .ok false
        | .fvarEq as bs => defEqListFinal fuel ctx depth as bs
        | .none => .ok false
      match sameHeadStep with
      | .error _ => .error ()
      | .ok bsh =>
        match bsh with
        | true => .ok true
        | false =>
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
                if Nat.beq depth 0 then
                  if ctx.prim.any && isPrimRedCandidate ctx.prim a' then
                    reducePrimFinal fuel ctx depth a'
                  else if isNatRedCandidate a' then
                    reduceNatFinal fuel ctx depth a'
                  else .ok none
                else .ok none
              match redL with
              | .error _ => .error ()
              | .ok resL =>
                match resL with
                | some a₂ =>
                  match whnfCoreFinal fuel ctx depth a₂ with
                  | .error _ => .error ()
                  | .ok a₂' => defeqCoreFinal fuel ctx depth true a₂' b'
                | none =>
                  let redR : SilentM md (Option (Expr md)) :=
                    if Nat.beq depth 0 then
                      if ctx.prim.any && isPrimRedCandidate ctx.prim b' then
                        reducePrimFinal fuel ctx depth b'
                      else if isNatRedCandidate b' then
                        reduceNatFinal fuel ctx depth b'
                      else .ok none
                    else .ok none
                  match redR with
                  | .error _ => .error ()
                  | .ok resR =>
                    match resR with
                    | some b₂ =>
                      match whnfCoreFinal fuel ctx depth b₂ with
                      | .error _ => .error ()
                      | .ok b₂' => defeqCoreFinal fuel ctx depth true a' b₂'
                    | none =>
                      match unfoldInfoFinal ctx a' with
                      | some infoA =>
                        match unfoldInfoFinal ctx b' with
                        | some infoB =>
                          if reducibilityHintLtFO infoB.hint infoA.hint then
                            match whnfCoreFinal fuel ctx depth (applyUnfoldInfo infoA a') with
                            | .error _ => .error ()
                            | .ok a₂' => defeqCoreFinal fuel ctx depth false a₂' b'
                          else if reducibilityHintLtFO infoA.hint infoB.hint then
                            match whnfCoreFinal fuel ctx depth (applyUnfoldInfo infoB b') with
                            | .error _ => .error ()
                            | .ok b₂' => defeqCoreFinal fuel ctx depth false a' b₂'
                          else
                            defeqFinal fuel ctx depth false
                              (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b')
                        | none =>
                          match whnfCoreFinal fuel ctx depth (applyUnfoldInfo infoA a') with
                          | .error _ => .error ()
                          | .ok a₂' => defeqCoreFinal fuel ctx depth false a₂' b'
                      | none =>
                        match unfoldInfoFinal ctx b' with
                        | some infoB =>
                          match whnfCoreFinal fuel ctx depth (applyUnfoldInfo infoB b') with
                          | .error _ => .error ()
                          | .ok b₂' => defeqCoreFinal fuel ctx depth false a' b₂'
                        | none =>
                          defeqStuckFinal fuel ctx depth a' b'

/-- Spine-based `whnfCoreFinal`: decomposes application spines once via
`collectAppSpineAcc`, batches multi-λ β-reduction via `whnfBetaSpineFinal`,
dispatches saturated/over-applied recursors in one `recArityFinal` check, and
returns stuck applications verbatim with zero re-allocation. -/
def whnfCoreFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Expr md)
  | 0, _, _, _ => .error ()
  | fuel + 1, ctx, depth, e =>
    match e with
    | .sort _ => .ok e
    | .fvar _ _ => .ok e
    | .forallE _ _ _ => .ok e
    | .lam _ _ _ => .ok e
    | .const _ _ => .ok e
    | .lit _ => .ok e
    | .letE _ _ _ _ => .error ()
    | .bvar _ => .error ()
    | .app f a =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match whnfCoreFinal fuel ctx k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        let sp := collectAppSpineAcc f [a]
        match sp.fn with
        | .lam _ _ _ => whnfBetaSpineFinal fuel ctx depth sp.fn [] sp.args
        | .const n us =>
          match recArityFinal ctx n us sp.args.length with
          | none => .ok e
          | some need =>
            let recApp :=
              if Nat.beq sp.args.length need then e else Expr.mkAppN sp.fn (sp.args.take need)
            match iotaRecFinal fuel ctx depth recApp with
            | .error _ => .error ()
            | .ok opt =>
              match opt with
              | none => .ok e
              | some r =>
                if Nat.beq sp.args.length need then
                  whnfCoreFinal fuel ctx depth r
                else
                  whnfCoreFinal fuel ctx depth (Expr.mkAppN r (sp.args.drop need))
        | .proj _ _ _ =>
          match whnfCoreFinal fuel ctx depth sp.fn with
          | .error _ => .error ()
          | .ok fn' =>
            match classifyProjHeadFO fn' sp.args with
            | .beta lamFn bArgs => whnfBetaSpineFinal fuel ctx depth lamFn [] bArgs
            | .constSpine n us cArgs =>
              match recArityFinal ctx n us cArgs.length with
              | none => .ok (Expr.mkAppN fn' sp.args)
              | some need =>
                match iotaRecFinal fuel ctx depth
                    (Expr.mkAppN (.const n us) (cArgs.take need)) with
                | .error _ => .error ()
                | .ok opt =>
                  match opt with
                  | none => .ok (Expr.mkAppN fn' sp.args)
                  | some r =>
                    whnfCoreFinal fuel ctx depth (Expr.mkAppN r (cArgs.drop need))
            | .stuck => .ok (Expr.mkAppN fn' sp.args)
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
        match whnfCoreFinal fuel ctx k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match whnfFinal fuel ctx depth pe with
        | .error _ => .error ()
        | .ok e₀ =>
          let litStep : SilentM md (Expr md) :=
            match exprAsStrLit? e₀ with
            | some s =>
              if ctx.hasStr then
                whnfFinal fuel ctx depth (strLitToConstructorFO s)
              else .ok e₀
            | none => .ok e₀
          match litStep with
          | .error _ => .error ()
          | .ok e' =>
            match finalFindProj? ctx.trie sn i with
            | none => .ok (.proj sn i e₀)
            | some entry =>
              let sp := collectAppSpineAcc e' []
              match exprAsConst? sp.fn with
              | none => .ok (.proj sn i e₀)
              | some hd =>
                if keyEqFO hd.name entry.ctor && i < entry.numFields &&
                    Nat.beq sp.args.length (entry.numParams + entry.numFields) &&
                    Nat.beq hd.levels.length entry.levelParams.length &&
                    entry.fireOkPure fuel hd.levels then
                  match finalFind? ctx.trie hd.name with
                  | none => .ok (.proj sn i e₀)
                  | some ci =>
                    match ciAsCtorInfo? ci with
                    | none => .ok (.proj sn i e₀)
                    | some cp =>
                      match iotaCertsSpineFinal fuel ctx depth true
                          (exprInstLevelParamsFO cp.cv.levelParams hd.levels cp.cv.type) []
                          sp.args with
                      | .error _ => .error ()
                      | .ok okic =>
                        match okic with
                        | true =>
                          whnfCoreFinal fuel ctx depth
                            (sp.args.getD (entry.numParams + i) (.bvar 0))
                        | false => .ok (.proj sn i e₀)
                else .ok (.proj sn i e₀)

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
    | .app f a =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferIOFinal fuel ctx k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        let sp := collectAppSpineAcc f [a]
        match inferIOFinal fuel ctx depth sp.fn with
        | .error _ => .error ()
        | .ok tf => inferIOAppSpineFinal fuel ctx depth tf [] sp.args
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
            let sp := collectAppSpineAcc te []
            match exprAsConst? sp.fn with
            | none => .error ()
            | some hd =>
              match finalFindProj? ctx.trie hd.name i with
              | some entry =>
                if keyEqFO hd.name sn && Nat.beq sp.args.length entry.numParams &&
                    Nat.beq hd.levels.length entry.levelParams.length &&
                    entry.fireOkPure fuel hd.levels then
                  liftOptSilent (md := md) (projEntryTypeAtClosedFO? entry hd.levels sp.args pe)
                else .error ()
              | none => .error ()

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
                match liftOptSilent (md := md) (Level.isEquivPure fuel uT .zero) with
                | .error _ => .error ()
                | .ok okA =>
                  match okA with
                  | false => .ok false
                  | true =>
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
                          | some vT =>
                            liftOptSilent (md := md) (Level.isEquivPure fuel vT .zero)

/-- First-order hoisted `propIrrel` with `notProofIdx` / `isProofIdx` fast arms. -/
def propIrrelFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, a, b =>
    if notProofFinal ctx a || notProofFinal ctx b then
      .ok false
    else if isProofFinal ctx a && isProofFinal ctx b then
      .ok true
    else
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
              match liftOptSilent (md := md) (Level.isEquivPure fuel uT .zero) with
              | .error _ => .error ()
              | .ok okA =>
                match okA with
                | false => .ok false
                | true =>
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
                        | some vT =>
                          liftOptSilent (md := md) (Level.isEquivPure fuel vT .zero)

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
      if ctx.hasStr then
        defeqFinal fuel ctx depth true (strLitToConstructorFO st) b'
      else stuckIrrelFinal fuel ctx depth a' b'
    | .strLitR st =>
      if ctx.hasStr then
        defeqFinal fuel ctx depth true a' (strLitToConstructorFO st)
      else stuckIrrelFinal fuel ctx depth a' b'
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
        match whnfCoreFinal fuel ctx depth e with
        | .error _ => .error ()
        | .ok e₁ =>
          let natStep : SilentM md (Option (Expr md)) :=
            if ctx.prim.any && isPrimRedCandidate ctx.prim e₁ then
              reducePrimFinal fuel ctx depth e₁
            else if isNatRedCandidate e₁ then
              reduceNatFinal fuel ctx depth e₁
            else .ok none
          match natStep with
          | .error _ => .error ()
          | .ok res =>
            match res with
            | some e₂ => whnfFinal fuel ctx depth e₂
            | none =>
              match unfoldDefinitionFinal ctx e₁ with
              | some e₂ => whnfFinal fuel ctx depth e₂
              | none => .ok e₁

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
        match defeqFinal fuel ctx depth true a b with
        | .error _ => .error ()
        | .ok ok1 =>
          match ok1 with
          | true => defEqListFinal fuel ctx depth as' bs'
          | false => .ok false

/-- First-order definitional equality (`defeqBody` at `.verified`) with
closed-subterm `depth := 0` rebasing, delegating to `defeqCoreFinal` after
head-normalizing both sides once. -/
def defeqFinal : Nat → FinalEnv md → Nat → Bool → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, pi, a, b =>
    if exprEqFO a b then .ok true
    else
      let k := clampDepthPairFO depth a b
      if Nat.blt k depth then
        defeqFinal fuel ctx k pi a b
      else if pi && exprIsBoolTrueFO b && Nat.beq depth 0 then
        match whnfFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok w =>
          if exprIsBoolTrueFO w then .ok true
          else defeqCoreFinal fuel ctx depth pi w b
      else
        match whnfCoreFinal fuel ctx depth a with
        | .error _ => .error ()
        | .ok a' =>
          match whnfCoreFinal fuel ctx depth b with
          | .error _ => .error ()
          | .ok b' => defeqCoreFinal fuel ctx depth pi a' b'

/-- Batched multi-λ β-reduction over a spine: accumulates closed arguments into
`subsRev` and performs a single `instantiateListClosedFO` once the λ-prefix ends. -/
def whnfBetaSpineFinal : Nat → FinalEnv md → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md)
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, ctx, depth, e, subsRev, args =>
    match args with
    | [] =>
      let e' := instantiateListClosedFO e subsRev 0
      match exprAsLam? e' with
      | some _ => .ok e'
      | none => whnfCoreFinal fuel ctx depth e'
    | arg :: rest =>
      match exprAsLam? e with
      | none =>
        whnfCoreFinal fuel ctx depth
          (Expr.mkAppN (instantiateListClosedFO e subsRev 0) (arg :: rest))
      | some p =>
        if Nat.beq (bvarBoundFO arg) 0 then
          if p.bmeta.pw.isNever then
            whnfBetaSpineFinal fuel ctx depth p.body (arg :: subsRev) rest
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
                  whnfBetaSpineFinal fuel ctx depth p.body (arg :: subsRev) rest
                | false =>
                  .ok (Expr.mkAppN (instantiateListClosedFO e subsRev 0) (arg :: rest))
        else
          .ok (Expr.mkAppN (instantiateListClosedFO e subsRev 0) (arg :: rest))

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
      let ty₁' := instantiateListClosedFO bp.ty₁ fvsRev 0
      let ty₂' := instantiateListClosedFO bp.ty₂ fvsRev 0
      match defeqFinal fuel ctx depth true ty₁' ty₂' with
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
    | .app f a =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferFinal fuel ctx k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        let sp := collectAppSpineAcc f [a]
        match inferFinal fuel ctx depth sp.fn with
        | .error _ => .error ()
        | .ok tf => inferAppSpineFinal fuel ctx depth tf [] sp.args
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
            let sp := collectAppSpineAcc te []
            match exprAsConst? sp.fn with
            | none => .error ()
            | some hd =>
              match finalFindProj? ctx.trie hd.name i with
              | some entry =>
                if keyEqFO hd.name sn && Nat.beq sp.args.length entry.numParams &&
                    Nat.beq hd.levels.length entry.levelParams.length &&
                    entry.fireOkPure fuel hd.levels then
                  liftOptSilent (md := md) (projEntryTypeAtClosedFO? entry hd.levels sp.args pe)
                else .error ()
              | none => .error ()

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
            match defeqFinal fuel ctx depth true ta
                (instantiateListClosedFO p.ty subsRev 0) with
            | .error _ => .error ()
            | .ok okd =>
              match okd with
              | true => inferAppSpineFinal fuel ctx depth p.body (arg :: subsRev) rest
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
                match defeqFinal fuel ctx depth true ta p.ty with
                | .error _ => .error ()
                | .ok okd =>
                  match okd with
                  | true => inferAppSpineFinal fuel ctx depth p.body [arg] rest
                  | false => .error ()
      else .error ()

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

end

/-- First-order annotation pass with O(1) pre-annotated let/proj-free zero-walk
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
      if preAnnotated && !me.hasLetProj && Nat.beq me.bvarBound 0 &&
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
      if preAnnotated && !me.hasLetProj && Nat.beq me.bvarBound 0 &&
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
      if preAnnotated && !me.hasLetProj && Nat.beq me.bvarBound 0 &&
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
                        annotateFinal fuel ctx preAnnotated depth (instantiate1FO b v 0)
                      | false => .error ()
    | .proj sn i pe =>
      let k := clampDepthFO depth e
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
