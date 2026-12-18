module

public import IxCK.Kernel.Checker.CoreHelpers

@[expose] public section

/-!
# Direct first-order, fuel-erasure-ready indexed kernel core (`CoreFast`)

Implements the certified `.verified`-mode kernel core directly over
`(final : FinalTrie md) (limit : Nat)` and `SilentM md`. Shared non-mutual
first-order helpers live in `IxCK/Kernel/Checker/CoreHelpers.lean`.

Soundness into `Rules.{Red,Infer,DefEq,Annot}` (under `EnvAgree final limit env`,
`StoreClosed env`, and `PrimEnableValid prim env`) is proved in
`IxCK/Kernel/Verify/CoreFast.lean`.
-/

namespace Ix.Kernel

/-- Non-mutual string-literal expansion step for `iotaRecFastP` and `whnfCoreFastP`. -/
def strLitWhnfStepIdx (final : FinalTrie md) (limit : Nat) (s : String) : StrLitStep md :=
  if strLitSupportedIdx final limit then
    let eStr := strLitToConstructorFO s
    match unfoldDefinitionIdx final limit eStr with
    | some eStr' => .cont eStr'
    | none => .done eStr
  else .done (.lit (.strVal s))

/-- Non-mutual left string-literal expansion step for `defeqStuckFastP`. -/
def strLitDefEqStepLIdx (final : FinalTrie md) (limit : Nat) (st : String) (b' : Expr md) :
    Option (ExprPair md) :=
  if strLitSupportedIdx final limit then
    match unfoldDefinitionIdx final limit (strLitToConstructorFO st) with
    | some eStr' => some ⟨eStr', b'⟩
    | none =>
      match matchStringOfListFO b' with
      | some x => some ⟨strLitToConstructorListNatFO st, x⟩
      | none => none
  else none

/-- Non-mutual right string-literal expansion step for `defeqStuckFastP`. -/
def strLitDefEqStepRIdx (final : FinalTrie md) (limit : Nat) (a' : Expr md) (st : String) :
    Option (ExprPair md) :=
  if strLitSupportedIdx final limit then
    match unfoldDefinitionIdx final limit (strLitToConstructorFO st) with
    | some eStr' => some ⟨a', eStr'⟩
    | none =>
      match matchStringOfListFO a' with
      | some x => some ⟨x, strLitToConstructorListNatFO st⟩
      | none => none
  else none

set_option maxHeartbeats 6400000 in
mutual

/-- First-order `reduceNat` (and 19 non-`Nat` native ops) over `(final, limit)`. -/
def reduceNatFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Option (Expr md))
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match classifyNatRedFO e with
    | .none => .ok none
    | .prim => reducePrimFastP prim fuel final limit depth e
    | .succ b =>
      if natLitSupportedIdx final limit then
        match whnfFastP prim fuel final limit depth b with
        | .error _ => .error ()
        | .ok wa =>
          match rawNatLit?FO wa with
          | some n => .ok (some (.lit (.natVal (n + 1))))
          | none => .ok none
      else .ok none
    | .pred b =>
      if prim.natOps && natOpStoredIdx final limit natPredName then
        match whnfFastP prim fuel final limit depth b with
        | .error _ => .error ()
        | .ok wa =>
          match rawNatLit?FO wa with
          | some n => .ok (some (.lit (.natVal (n - 1))))
          | none => .ok none
      else .ok none
    | .bin c a b =>
      if prim.natOps && isNatBinOp c && natOpStoredIdx final limit c then
        match whnfFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok wa =>
          match rawNatLit?FO wa with
          | some n₁ =>
            match whnfFastP prim fuel final limit depth b with
            | .error _ => .error ()
            | .ok wb =>
              match rawNatLit?FO wb with
              | some n₂ => .ok (natOpResultFO c n₁ n₂)
              | none => .ok none
          | none =>
            if keyEqFO c natAddName && natLitSupportedIdx final limit &&
                prim.natOps && natAddTyOkIdx final limit then
              match rawNatLit?FO b with
              | some n₂ => if Nat.beq n₂ 0 then .ok (some a) else .ok none
              | none => .ok none
            else .ok none
      else .ok none
termination_by structural _ fuel => fuel

/-- Extract a `Nat` literal (or `Nat.zero`) directly or after `whnfFastP`. -/
def extractNatFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md →
    SilentM md (Option Nat)
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match rawNatLit?FO e with
    | some n => .ok (some n)
    | none =>
      match whnfFastP prim fuel final limit depth e with
      | .error _ => .error ()
      | .ok w => .ok (rawNatLit?FO w)
termination_by structural _ fuel => fuel

/-- Extract a signed integer literal (`Int.ofNat n` or `Int.negSucc n`) directly
or after `whnfFastP`, reducing the inner `Nat` via `extractNatFastP`. -/
def extractIntFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md →
    SilentM md (Option SignedNat)
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match matchIntCtorFO e with
    | .ofNat a =>
      match extractNatFastP prim fuel final limit depth a with
      | .error _ => .error ()
      | .ok optN =>
        match optN with
        | some n => .ok (some ⟨false, n⟩)
        | none => .ok none
    | .negSucc a =>
      match extractNatFastP prim fuel final limit depth a with
      | .error _ => .error ()
      | .ok optN =>
        match optN with
        | some n => .ok (some ⟨true, n + 1⟩)
        | none => .ok none
    | .none =>
      match whnfFastP prim fuel final limit depth e with
      | .error _ => .error ()
      | .ok w =>
        match matchIntCtorFO w with
        | .ofNat a =>
          match extractNatFastP prim fuel final limit depth a with
          | .error _ => .error ()
          | .ok optN =>
            match optN with
            | some n => .ok (some ⟨false, n⟩)
            | none => .ok none
        | .negSucc a =>
          match extractNatFastP prim fuel final limit depth a with
          | .error _ => .error ()
          | .ok optN =>
            match optN with
            | some n => .ok (some ⟨true, n + 1⟩)
            | none => .ok none
        | .none => .ok none
termination_by structural _ fuel => fuel

/-- Extract the underlying `Nat` value from a `BitVec.ofNat w n` expression
(matching width `w`), using non-delta `whnfCoreFastP` plus guarded delta so
`BitVec.ofNat` itself is never unfolded. -/
def extractBvOfNatFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Nat → Expr md →
    SilentM md (Option Nat)
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, w, e =>
    match matchBvOfNatFO e with
    | some p =>
      match extractNatFastP prim fuel final limit depth p.width with
      | .error _ => .error ()
      | .ok optW =>
        match optW with
        | some vw =>
          if Nat.beq vw w then extractNatFastP prim fuel final limit depth p.val
          else .ok none
        | none => .ok none
    | none =>
      match whnfCoreFastP prim fuel final limit depth false e with
      | .error _ => .error ()
      | .ok w1 =>
        match matchBvOfNatFO w1 with
        | some p =>
          match extractNatFastP prim fuel final limit depth p.width with
          | .error _ => .error ()
          | .ok optW =>
            match optW with
            | some vw =>
              if Nat.beq vw w then extractNatFastP prim fuel final limit depth p.val
              else .ok none
            | none => .ok none
        | none =>
          match unfoldDefinitionIdx final limit w1 with
          | some w2 => extractBvOfNatFastP prim fuel final limit depth w w2
          | none => .ok none
termination_by structural _ fuel => fuel

/-- Extract a validated Unicode scalar codepoint from a `Char.ofNat n` expression,
using non-delta `whnfCoreFastP` plus guarded prim/delta so `Char.ofNat` itself is
never unfolded. -/
def extractCharFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md →
    SilentM md (Option Nat)
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match matchCharOfNatFO e with
    | some a =>
      match extractNatFastP prim fuel final limit depth a with
      | .error _ => .error ()
      | .ok optCp =>
        match optCp with
        | some cp => if isValidCharScalarFO cp then .ok (some cp) else .ok none
        | none => .ok none
    | none =>
      match whnfCoreFastP prim fuel final limit depth false e with
      | .error _ => .error ()
      | .ok w1 =>
        match matchCharOfNatFO w1 with
        | some a =>
          match extractNatFastP prim fuel final limit depth a with
          | .error _ => .error ()
          | .ok optCp =>
            match optCp with
            | some cp => if isValidCharScalarFO cp then .ok (some cp) else .ok none
            | none => .ok none
        | none =>
          if prim.any && isPrimRedCandidate prim w1 then
            match reducePrimFastP prim fuel final limit depth w1 with
            | .error _ => .error ()
            | .ok optR =>
              match optR with
              | some w2 => extractCharFastP prim fuel final limit depth w2
              | none =>
                match unfoldDefinitionIdx final limit w1 with
                | some w2 => extractCharFastP prim fuel final limit depth w2
                | none => .ok none
          else
            match unfoldDefinitionIdx final limit w1 with
            | some w2 => extractCharFastP prim fuel final limit depth w2
            | none => .ok none
termination_by structural _ fuel => fuel

/-- Fold a `List Char` expression of `Char.ofNat` literals into a proof-carrying
valid UTF-8 byte buffer (`Utf8Buf`) for `String.ofList` folding. -/
def foldCharListFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md →
    SilentM md (Option Utf8Buf)
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    let step : SilentM md (CharListStep md) :=
      match matchCharListHeadFO e with
      | .nil tyE => .ok (.nil tyE)
      | .cons tyE chE tlE => .ok (.cons tyE chE tlE)
      | .none =>
        match whnfFastP prim fuel final limit depth e with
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
            match whnfFastP prim fuel final limit depth tyE with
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
            match whnfFastP prim fuel final limit depth tyE with
            | .error _ => .error ()
            | .ok wTy => .ok (isCharConstFO wTy)
        match tyOk with
        | .error _ => .error ()
        | .ok ok =>
          match ok with
          | false => .ok none
          | true =>
            match extractCharFastP prim fuel final limit depth chE with
            | .error _ => .error ()
            | .ok optCp =>
              match optCp with
              | none => .ok none
              | some cp =>
                match hcp : isValidCharScalarFO cp with
                | false => .ok none
                | true =>
                  match foldCharListFastP prim fuel final limit depth tlE with
                  | .error _ => .error ()
                  | .ok optTl =>
                    match optTl with
                    | none => .ok none
                    | some tlBuf => .ok (some (Utf8Buf.prependChar cp hcp tlBuf))
termination_by structural _ fuel => fuel

/-- Arity-1 non-`Nat` primitive reduction (`String.ofList`, `Int.{neg,natAbs}`,
`Char.utf8Size`, `String.{utf8ByteSize,back,toByteArray}`). -/
def reducePrimUn1FastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Role → Expr md →
    SilentM md (Option (Expr md))
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, r, a =>
    if roleEqFO r .stringOfList then
      if strLitSupportedIdx final limit then
        match foldCharListFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok optBuf =>
          match optBuf with
          | some buf => .ok (some (.lit (.strVal buf.toString)))
          | none => .ok none
      else .ok none
    else if isIntUn1Role r then
      if intUn1CapOk (intCtorsSupportedIdx final limit) (natLitSupportedIdx final limit) r then
        match extractIntFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok optA =>
          match optA with
          | some sa => .ok (some (evalIntUn1Prim r sa))
          | none => .ok none
      else .ok none
    else if roleEqFO r .charUtf8Size then
      if natLitSupportedIdx final limit then
        match extractCharFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok optCp =>
          match optCp with
          | some cp => .ok (some (.lit (.natVal (primCharUtf8Size cp))))
          | none => .ok none
      else .ok none
    else if isStrLitUn1Role r then
      if strLitUn1CapOk (natLitSupportedIdx final limit) (strLitSupportedIdx final limit)
          (strToBASupportedIdx final limit) r then
        match whnfFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok wa =>
          match exprAsStrLit? wa with
          | some s => .ok (evalStrLitUn1Prim r s)
          | none => .ok none
      else .ok none
    else .ok none
termination_by structural _ fuel => fuel

/-- Arity-2 non-`Nat` primitive reduction (`Int.{add,sub,mul,ediv,emod,pow,bmod,bdiv}`,
`BitVec.toNat`, `String.{decEq,append}`). -/
def reducePrimBin2FastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Role →
    Expr md → Expr md → SilentM md (Option (Expr md))
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, r, a, b =>
    if isIntBin2Role r then
      if intCtorsSupportedIdx final limit then
        match extractIntFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok optA =>
          match optA with
          | none => .ok none
          | some sa =>
            match extractIntFastP prim fuel final limit depth b with
            | .error _ => .error ()
            | .ok optB =>
              match optB with
              | none => .ok none
              | some sb => .ok (some (evalIntBin2Prim r sa sb))
      else .ok none
    else if isIntNatRole r then
      if intCtorsSupportedIdx final limit then
        match extractIntFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok optA =>
          match optA with
          | none => .ok none
          | some sa =>
            match extractNatFastP prim fuel final limit depth b with
            | .error _ => .error ()
            | .ok optN =>
              match optN with
              | none => .ok none
              | some n => .ok (evalIntNatPrim r sa n)
      else .ok none
    else if roleEqFO r .bitVecToNat then
      if natLitSupportedIdx final limit then
        match extractNatFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok optW =>
          match optW with
          | none => .ok none
          | some w =>
            if Nat.ble w primCapMax then
              match extractBvOfNatFastP prim fuel final limit depth w b with
              | .error _ => .error ()
              | .ok optN =>
                match optN with
                | none => .ok none
                | some n => .ok (some (.lit (.natVal (primBitVecToNat w n))))
            else .ok none
      else .ok none
    else if isStrLitBin2Role r then
      if strLitBin2CapOk (strLitSupportedIdx final limit) (strDecEqSupportedIdx final limit) r then
        match whnfFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok wa =>
          match exprAsStrLit? wa with
          | none => .ok none
          | some s₁ =>
            match whnfFastP prim fuel final limit depth b with
            | .error _ => .error ()
            | .ok wb =>
              match exprAsStrLit? wb with
              | none => .ok none
              | some s₂ => .ok (evalStrLitBin2Prim r s₁ s₂)
      else .ok none
    else .ok none
termination_by structural _ fuel => fuel

/-- Arity-3 non-`Nat` primitive reduction (`BitVec.ult`). -/
def reducePrimTri3FastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Role →
    Expr md → Expr md → Expr md → SilentM md (Option (Expr md))
  | _, 0, _, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, r, a, b, c =>
    if roleEqFO r .bitVecUlt then
      if natLitSupportedIdx final limit && boolCtorsSupportedIdx final limit then
        match extractNatFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok optW =>
          match optW with
          | none => .ok none
          | some w =>
            if Nat.ble w primCapMax then
              match extractBvOfNatFastP prim fuel final limit depth w b with
              | .error _ => .error ()
              | .ok optL =>
                match optL with
                | none => .ok none
                | some l =>
                  match extractBvOfNatFastP prim fuel final limit depth w c with
                  | .error _ => .error ()
                  | .ok optR =>
                    match optR with
                    | none => .ok none
                    | some rVal =>
                      .ok (some (.const (if primBitVecUlt w l rVal then boolTrueName else boolFalseName) []))
            else .ok none
      else .ok none
    else .ok none
termination_by structural _ fuel => fuel

/-- Top-level non-`Nat` primitive reduction dispatcher across all 19 ops. -/
def reducePrimFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md →
    SilentM md (Option (Expr md))
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match classifyPrimRedFO prim e with
    | .none => .ok none
    | .un1 r a =>
      if (indexedFind? final limit (.role r)).isSome then
        reducePrimUn1FastP prim fuel final limit depth r a
      else .ok none
    | .bin2 r a b =>
      if (indexedFind? final limit (.role r)).isSome then
        reducePrimBin2FastP prim fuel final limit depth r a b
      else .ok none
    | .tri3 r a b c =>
      if (indexedFind? final limit (.role r)).isSome then
        reducePrimTri3FastP prim fuel final limit depth r a b c
      else .ok none
termination_by structural _ fuel => fuel

/-- First-order `iotaRec` (at `.verified`, taking pre-validated `IotaRecHead`,
direct K-major without `whnf`, `slotsNeverFO` O(1) cert skip, single `ctorTyInst`,
and direct `.never`-λ peeling via `iotaApplyRhsFO`). -/
def iotaRecFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → IotaRecHead md → SilentM md (Option (Expr md))
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, h =>
    let rawMajor := h.args.getD h.majorIdx (.bvar 0)
    let prepHit : SilentM md (Option (IotaMajorHit md)) :=
      if recRuleKFO h.rules then
        match iotaMajorRuleIdx final limit h.rules rawMajor with
        | some mr => .ok (some ⟨rawMajor, mr⟩)
        | none =>
          match majorToCtorFastP prim fuel final limit depth h.rules rawMajor with
          | .error _ => .error ()
          | .ok majorK =>
            if exprEqFO majorK rawMajor then .ok none
            else
              match iotaMajorRuleIdx final limit h.rules majorK with
              | some mr => .ok (some ⟨majorK, mr⟩)
              | none => .ok none
      else
        match (if prim.natOps then natAddSuccStepIdx final limit rawMajor else none) with
        | some majorS =>
          match iotaMajorRuleIdx final limit h.rules majorS with
          | some mr => .ok (some ⟨majorS, mr⟩)
          | none => .ok none
        | none =>
          match whnfFastP prim fuel final limit depth rawMajor with
          | .error _ => .error ()
          | .ok major₀ =>
            match (if prim.natOps then natAddSuccStepIdx final limit major₀ else none) with
            | some majorS =>
              match iotaMajorRuleIdx final limit h.rules majorS with
              | some mr => .ok (some ⟨majorS, mr⟩)
              | none => .ok none
            | none =>
              let litStep : SilentM md (Expr md) :=
                match classifyLitFO major₀ with
                | .strExpand s =>
                  match strLitWhnfStepIdx final limit s with
                  | .cont eStr' => whnfFastP prim fuel final limit depth eStr'
                  | .done eStr => .ok eStr
                | .natCtor n => .ok (litToCtorIfNatIdx final limit (.lit (.natVal n)))
                | .keep => .ok major₀
              match litStep with
              | .error _ => .error ()
              | .ok major₁ =>
                match iotaMajorRuleIdx final limit h.rules major₁ with
                | some mr => .ok (some ⟨major₁, mr⟩)
                | none =>
                  match majorToCtorFastP prim fuel final limit depth h.rules major₁ with
                  | .error _ => .error ()
                  | .ok major =>
                    if exprEqFO major major₁ then .ok none
                    else
                      match iotaMajorRuleIdx final limit h.rules major with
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
                  defEqListFastP prim fuel final limit depth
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
                        iotaCertsSpineFastP prim fuel final limit depth true recTyInst []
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
                              iotaCertsSpineFastP prim fuel final limit depth true ctorTyInst [] mr.margs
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
                                  defEqListFastP prim fuel final limit depth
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
termination_by structural _ fuel => fuel

/-- First-order `majorToCtor` (K rescue, structure-η rescue, `And` rescue) with
shared `inferIOFast`/`whnfFast`/`collectAppSpineAcc` header to stay shallow. -/
def majorToCtorFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → List (RecRule md) → Expr md →
    SilentM md (Expr md)
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, rules, major =>
    let plan := rescuePlanIdx final limit rules major
    match plan with
    | .none => .ok major
    | .k rl cvj cnP T =>
      match inferIOFastP prim fuel final limit depth major with
      | .error _ => .error ()
      | .ok tm =>
        match whnfFastP prim fuel final limit depth tm with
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
                match iotaCertsSpineFastP prim fuel final limit depth false
                    (exprInstLevelParamsFO cvj.levelParams hd.levels cvj.type) []
                    kArgs with
                | .error _ => .error ()
                | .ok okic =>
                  match okic with
                  | false => .ok major
                  | true =>
                    match inferIOFastP prim fuel final limit depth fab with
                    | .error _ => .error ()
                    | .ok tf =>
                      match defeqFastP prim fuel final limit depth true tmaj tf with
                      | .error _ => .error ()
                      | .ok okde =>
                        match okde with
                        | false => .ok major
                        | true =>
                          match proofIrrelFastP prim fuel final limit depth fab major with
                          | .error _ => .error ()
                          | .ok okpi =>
                            match okpi with
                            | true => .ok fab
                            | false => .ok major
              else .ok major
            else .ok major
    | .eta rl cvj T cvT caps =>
      match inferIOFastP prim fuel final limit depth major with
      | .error _ => .error ()
      | .ok tm =>
        match whnfFastP prim fuel final limit depth tm with
        | .error _ => .error ()
        | .ok tmaj =>
          let sp := collectAppSpineAcc tmaj []
          match exprAsConst? sp.fn with
          | none => .ok major
          | some hd =>
            if keyEqFO hd.name T && Nat.beq sp.args.length caps.etaParams &&
                Nat.beq hd.levels.length cvT.levelParams.length &&
                capsNeverZeroFO cvT.levelParams hd.levels caps &&
                (towerSlotsAllIdx final limit T caps.etaFields ||
                  recSlotsAllIdx final limit T caps.etaFields) then
              let fabArgs := etaFabArgsEIdx final limit T hd.levels sp.args major caps.etaFields
              let fab := Expr.mkAppN (.const rl.ctor hd.levels) fabArgs
              if (Nat.beq caps.etaFields 0 || wscopedFO depth major) &&
                  exprListWscopedFO depth sp.args && looseBVarsBoundedFO 0 fab &&
                  exprListFvarLeavesSubFO major sp.args then
                match iotaCertsSpineFastP prim fuel final limit depth false
                    (exprInstLevelParamsFO cvj.levelParams hd.levels cvj.type) [] fabArgs with
                | .error _ => .error ()
                | .ok okic =>
                  match okic with
                  | false => .ok major
                  | true =>
                    match structEtaCertWithFastP prim fuel final limit depth fab major tmaj with
                    | .error _ => .error ()
                    | .ok okse =>
                      match okse with
                      | true => .ok fab
                      | false =>
                        if Nat.beq caps.etaFields 0 then
                          match proofIrrelFastP prim fuel final limit depth fab major with
                          | .error _ => .error ()
                          | .ok okpi =>
                            match okpi with
                            | true => .ok fab
                            | false => .ok major
                        else .ok major
              else .ok major
            else .ok major
    | .andR rl cvj cnP =>
      match inferIOFastP prim fuel final limit depth major with
      | .error _ => .error ()
      | .ok tm =>
        match whnfFastP prim fuel final limit depth tm with
        | .error _ => .error ()
        | .ok tmaj =>
          let sp := collectAppSpineAcc tmaj []
          match exprAsConst? sp.fn with
          | none => .ok major
          | some hd =>
            if keyEqFO hd.name andName && Nat.beq sp.args.length cnP &&
                Nat.beq cvj.levelParams.length hd.levels.length &&
                andRescueSlotsPure final limit rl.ctor cnP hd.levels then
              let fabArgs := sp.args ++ [.proj andName 0 major, .proj andName 1 major]
              let fab := Expr.mkAppN (.const rl.ctor hd.levels) fabArgs
              if wscopedFO depth major && exprListWscopedFO depth sp.args &&
                  looseBVarsBoundedFO 0 fab && exprListFvarLeavesSubFO major sp.args then
                match iotaCertsSpineFastP prim fuel final limit depth false
                    (exprInstLevelParamsFO cvj.levelParams hd.levels cvj.type) [] fabArgs with
                | .error _ => .error ()
                | .ok okic =>
                  match okic with
                  | false => .ok major
                  | true =>
                    match inferIOFastP prim fuel final limit depth fab with
                    | .error _ => .error ()
                    | .ok tf =>
                      match defeqFastP prim fuel final limit depth true tmaj tf with
                      | .error _ => .error ()
                      | .ok okde =>
                        match okde with
                        | false => .ok major
                        | true =>
                          match proofIrrelFastP prim fuel final limit depth fab major with
                          | .error _ => .error ()
                          | .ok okpi =>
                            match okpi with
                            | true => .ok fab
                            | false => .ok major
              else .ok major
            else .ok major
termination_by structural _ fuel => fuel

/-- First-order `structEtaCertWith` (at `.verified`, where `ttChecks = false`). -/
def structEtaCertWithFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → Expr md →
    SilentM md Bool
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, a, b, wtb =>
    match structEtaHeadIdx final limit a wtb with
    | none => .ok false
    | some h =>
      match liftOptSilent (md := md) (Level.isEquivListPure fuel h.us h.us') with
      | .error _ => .error ()
      | .ok okLev =>
        match okLev with
        | false => .ok false
        | true =>
          match iotaCertsSpineFastP prim fuel final limit depth false
              (exprInstLevelParamsFO h.cvT.levelParams h.us' h.cvT.type) [] h.wArgs with
          | .error _ => .error ()
          | .ok okic =>
            match okic with
            | false => .ok false
            | true =>
              let projOk : SilentM md Bool :=
                if towerSlotsAllIdx final limit h.T h.caps.etaFields then .ok true
                else structEtaProjCertsFastP prim fuel final limit depth h.T h.us' h.wArgs b
                  h.cvT.levelParams (List.range h.caps.etaFields)
              match projOk with
              | .error _ => .error ()
              | .ok okp =>
                match okp with
                | false => .ok false
                | true =>
                  match defEqListFastP prim fuel final limit depth
                      (h.aArgs.take h.caps.etaParams) h.wArgs with
                  | .error _ => .error ()
                  | .ok okd =>
                    match okd with
                    | false => .ok false
                    | true =>
                      defEqListFastP prim fuel final limit depth
                        (h.aArgs.drop h.caps.etaParams)
                        (etaProjsIdx final limit h.T h.us' h.wArgs b h.caps.etaFields)
termination_by structural _ fuel => fuel

/-- First-order definitional equality core operating on ALREADY-`whnfCoreFast`'d
`a'` and `b'`, using merged single-lookup `unfoldInfoIdx` + deferred `applyUnfoldInfo`.

Lean's `is_def_eq_core` after its entry (`type_checker.cpp`, `lazy_delta_reduction_step`
and the tail): an unfolded side is head-normalised in the cheap mode
(`unfoldCheapFO`); with one side unfoldable, a projection-headed other side is
first put through the full head normalisation (`try_unfold_proj_app`); when
neither side unfolds, two projections at the same slot are compared through
their scrutinees (`lazyDeltaProjFastP`), then a projection-headed side is
head-normalised in the full mode and, if that changed either side, the
comparison restarts.  Proof irrelevance was decided at entry for these types,
so the restart skips it. -/
def defeqCoreFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Bool → Expr md → Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, pi, a', b' =>
    if exprEqFO a' b' then .ok true
    else
      let k := clampDepthPairFO depth a' b'
      if Nat.blt k depth then
        defeqCoreFastP prim fuel final limit k pi a' b'
      else if pi && !exprQuickPairFO a' b' &&
          proofFastIsYesFO (proofFastPairIdx final limit a' b') then
        .ok true
      else
        let propStep : SilentM md Bool :=
          if pi && !exprQuickPairFO a' b' then
            propIrrelFastP prim fuel final limit depth a' b'
          else .ok false
        match propStep with
        | .error _ => .error ()
        | .ok bpr =>
          match bpr with
          | true => .ok true
          | false =>
            let redL : SilentM md (Option (Expr md)) :=
              if isNativeRedCandidate a' && Nat.beq (fvarBoundFO a') 0 then
                reduceNatFastP prim fuel final limit 0 a'
              else .ok none
            match redL with
            | .error _ => .error ()
            | .ok resL =>
              match resL with
              | some a₂ =>
                if exprIsLitFO a₂ then defeqCoreFastP prim fuel final limit depth true a₂ b'
                else
                  match whnfCoreFastP prim fuel final limit depth (defeqCheapFO a₂) a₂ with
                  | .error _ => .error ()
                  | .ok a₂' => defeqCoreFastP prim fuel final limit depth true a₂' b'
              | none =>
                let redR : SilentM md (Option (Expr md)) :=
                  if isNativeRedCandidate b' && Nat.beq (fvarBoundFO b') 0 then
                    reduceNatFastP prim fuel final limit 0 b'
                  else .ok none
                match redR with
                | .error _ => .error ()
                | .ok resR =>
                  match resR with
                  | some b₂ =>
                    if exprIsLitFO b₂ then defeqCoreFastP prim fuel final limit depth true a' b₂
                    else
                      match whnfCoreFastP prim fuel final limit depth (defeqCheapFO b₂) b₂ with
                      | .error _ => .error ()
                      | .ok b₂' => defeqCoreFastP prim fuel final limit depth true a' b₂'
                  | none =>
                    let offStep : SilentM md Bool :=
                      match matchNatOffsetPairFO a' b' with
                      | .none => .ok false
                      | .eq ba bb needsAdd =>
                        if natLitSupportedIdx final limit &&
                            (!needsAdd || (prim.natOps && natAddTyOkIdx final limit)) then
                          defeqFastP prim fuel final limit depth true ba bb
                        else .ok false
                      | .zeroL ba =>
                        if natLitSupportedIdx final limit && prim.natOps &&
                            natAddTyOkIdx final limit then
                          defeqFastP prim fuel final limit depth true ba b'
                        else .ok false
                      | .zeroR bb =>
                        if natLitSupportedIdx final limit && prim.natOps &&
                            natAddTyOkIdx final limit then
                          defeqFastP prim fuel final limit depth true a' bb
                        else .ok false
                    match offStep with
                    | .error _ => .error ()
                    | .ok boff =>
                      match boff with
                      | true => .ok true
                      | false =>
                        match unfoldInfoIdx final limit a' with
                        | some infoA =>
                          match unfoldInfoIdx final limit b' with
                          | some infoB =>
                            if reducibilityHintLtFO infoB.hint infoA.hint then
                              match whnfCoreFastP prim fuel final limit depth (unfoldCheapFO infoA a')
                                  (applyUnfoldInfo infoA a') with
                              | .error _ => .error ()
                              | .ok a₂' => defeqCoreFastP prim fuel final limit depth false a₂' b'
                            else if reducibilityHintLtFO infoA.hint infoB.hint then
                              match whnfCoreFastP prim fuel final limit depth (unfoldCheapFO infoB b')
                                  (applyUnfoldInfo infoB b') with
                              | .error _ => .error ()
                              | .ok b₂' => defeqCoreFastP prim fuel final limit depth false a' b₂'
                            else if reducibilityHintSameRegularFO infoA.hint infoB.hint then
                              let sameHeadStep : SilentM md Bool :=
                                match sameHeadMatchFO a' b' with
                                | .constEq us us' as bs =>
                                  match Level.isEquivListPure fuel us us' with
                                  | some blv =>
                                    match blv with
                                    | true => defEqListFastP prim fuel final limit depth as bs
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
                                  defeqFastP prim fuel final limit depth false
                                    (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b')
                            else
                              defeqFastP prim fuel final limit depth false
                                (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b')
                          | none =>
                            if projHeadFO b' then
                              match whnfCoreFastP prim fuel final limit depth false b' with
                              | .error _ => .error ()
                              | .ok b₂ =>
                                if exprEqFO b₂ b' then
                                  match whnfCoreFastP prim fuel final limit depth (unfoldCheapFO infoA a')
                                      (applyUnfoldInfo infoA a') with
                                  | .error _ => .error ()
                                  | .ok a₂' => defeqCoreFastP prim fuel final limit depth false a₂' b'
                                else defeqCoreFastP prim fuel final limit depth false a' b₂
                            else
                              match whnfCoreFastP prim fuel final limit depth (unfoldCheapFO infoA a')
                                  (applyUnfoldInfo infoA a') with
                              | .error _ => .error ()
                              | .ok a₂' => defeqCoreFastP prim fuel final limit depth false a₂' b'
                        | none =>
                          match unfoldInfoIdx final limit b' with
                          | some infoB =>
                            if projHeadFO a' then
                              match whnfCoreFastP prim fuel final limit depth false a' with
                              | .error _ => .error ()
                              | .ok a₂ =>
                                if exprEqFO a₂ a' then
                                  match whnfCoreFastP prim fuel final limit depth (unfoldCheapFO infoB b')
                                      (applyUnfoldInfo infoB b') with
                                  | .error _ => .error ()
                                  | .ok b₂' => defeqCoreFastP prim fuel final limit depth false a' b₂'
                                else defeqCoreFastP prim fuel final limit depth false a₂ b'
                            else
                              match whnfCoreFastP prim fuel final limit depth (unfoldCheapFO infoB b')
                                  (applyUnfoldInfo infoB b') with
                              | .error _ => .error ()
                              | .ok b₂' => defeqCoreFastP prim fuel final limit depth false a' b₂'
                          | none =>
                            let projStep : SilentM md Bool :=
                              match exprAsProj? a' with
                              | some pa =>
                                match exprAsProj? b' with
                                | some pb =>
                                  if keyEqFO pa.structName pb.structName && Nat.beq pa.idx pb.idx then
                                    lazyDeltaProjFastP prim fuel final limit depth pa.structName pa.idx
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
                                    if projHeadFO a' then whnfCoreFastP prim fuel final limit depth false a'
                                    else .ok a'
                                  match fullA with
                                  | .error _ => .error ()
                                  | .ok a₂ =>
                                    let fullB : SilentM md (Expr md) :=
                                      if projHeadFO b' then whnfCoreFastP prim fuel final limit depth false b'
                                      else .ok b'
                                    match fullB with
                                    | .error _ => .error ()
                                    | .ok b₂ =>
                                      if exprEqFO a₂ a' && exprEqFO b₂ b' then
                                        defeqStuckFastP prim fuel final limit depth a' b'
                                      else defeqFastP prim fuel final limit depth false a₂ b₂
                                else defeqStuckFastP prim fuel final limit depth a' b'
termination_by structural _ fuel => fuel

/-- Spine-based `whnfCoreFast`: decomposes application spines once via
`collectAppSpineAcc`, batches multi-λ β-reduction via `whnfBetaSpineFast`,
dispatches saturated/over-applied recursors in one `recArityIdx` check, and
returns stuck applications verbatim with zero re-allocation.

`cheap` is Lean's `cheap_proj` (`whnf_core(e, cheap_rec = false, cheap_proj)`):
a projection's scrutinee is reduced by this head normalisation instead of by
`whnfFast`, and the flag is passed to every recursive head normalisation.  A
projection that does not fire returns its input, as Lean's `whnf_core` does,
so that `a.i =?= b.i` can still compare `a` and `b` by their heads. -/
def whnfCoreFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Bool → Expr md → SilentM md (Expr md)
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, cheap, e =>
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
        match whnfCoreFastP prim fuel final limit k cheap e with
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
              if exprNeedsWhnfCoreFO e' then whnfCoreFastP prim fuel final limit depth cheap e' else .ok e'
            | .cert lamFn subsRev rest => whnfBetaSpineFastP prim fuel final limit depth cheap lamFn subsRev rest
          else whnfBetaSpineFastP prim fuel final limit depth cheap sp.fn [] args
        | .const n us =>
          match recHeadIdx final limit n us sp.argsRev with
          | none => .ok e
          | some h =>
            match iotaRecFastP prim fuel final limit depth h with
            | .error _ => .error ()
            | .ok opt =>
              match opt with
              | none => .ok e
              | some r =>
                let need := h.majorIdx + 1
                if Nat.beq sp.argsRev.length need then
                  if exprNeedsWhnfCoreFO r then whnfCoreFastP prim fuel final limit depth cheap r else .ok r
                else
                  whnfCoreFastP prim fuel final limit depth cheap (Expr.mkAppN r ((listRevFast sp.argsRev).drop need))
        | .proj _ _ _ =>
          match whnfCoreFastP prim fuel final limit depth cheap sp.fn with
          | .error _ => .error ()
          | .ok fn' =>
            match classifyProjHeadFO fn' sp.argsRev with
            | .beta lamFn bArgs =>
              if Nat.beq (bvarBoundFO e) 0 then
                match runBetaPeelNeverFO lamFn bArgs with
                | .done e' => .ok e'
                | .cont e' =>
                  if exprNeedsWhnfCoreFO e' then whnfCoreFastP prim fuel final limit depth cheap e' else .ok e'
                | .cert lamFn' subsRev rest =>
                  whnfBetaSpineFastP prim fuel final limit depth cheap lamFn' subsRev rest
              else whnfBetaSpineFastP prim fuel final limit depth cheap lamFn [] bArgs
            | .constSpine n us cArgsRev =>
              match recHeadIdx final limit n us cArgsRev with
              | none => .ok (Expr.mkAppN fn' (listRevFast sp.argsRev))
              | some h =>
                match iotaRecFastP prim fuel final limit depth h with
                | .error _ => .error ()
                | .ok opt =>
                  match opt with
                  | none => .ok (Expr.mkAppN fn' (listRevFast sp.argsRev))
                  | some r =>
                    let need := h.majorIdx + 1
                    if Nat.beq cArgsRev.length need then
                      if exprNeedsWhnfCoreFO r then whnfCoreFastP prim fuel final limit depth cheap r else .ok r
                    else
                      whnfCoreFastP prim fuel final limit depth cheap (Expr.mkAppN r ((listRevFast cArgsRev).drop need))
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
        match whnfCoreFastP prim fuel final limit k cheap e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        let scrut : SilentM md (Expr md) :=
          if cheap then
            if exprNeedsWhnfCoreFO pe then whnfCoreFastP prim fuel final limit depth true pe
            else .ok pe
          else whnfFastP prim fuel final limit depth pe
        match scrut with
        | .error _ => .error ()
        | .ok c =>
          match reduceProjCoreFastP prim fuel final limit depth sn i c with
          | .error _ => .error ()
          | .ok res =>
            match res with
            | none => .ok e
            | some projOut =>
              if exprNeedsWhnfCoreFO projOut then
                whnfCoreFastP prim fuel final limit depth cheap projOut
              else .ok projOut
termination_by structural _ fuel => fuel

/-- Lean's `reduce_proj_core`: the projection rule on an already reduced
scrutinee `c` (a string literal first expands to its constructor form, reduced
by `whnfFast`), driven by the projection table, with the constructor's slot
certificates (`iotaCertsSpineFastP`) unless `slotsNeverFO` clears its binders.  `none`
when it does not fire. -/
def reduceProjCoreFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Key md → Nat → Expr md →
    SilentM md (Option (Expr md))
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, sn, i, c =>
    let litStep : SilentM md (Expr md) :=
      match exprAsStrLit? c with
      | some s =>
        match strLitWhnfStepIdx final limit s with
        | .cont eStr' => whnfFastP prim fuel final limit depth eStr'
        | .done eStr => .ok eStr
      | none => .ok c
    match litStep with
    | .error _ => .error ()
    | .ok e' =>
      match indexedFindProj? final limit sn i with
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
            match indexedFind? final limit hd.name with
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
                      iotaCertsSpineFastP prim fuel final limit depth true ctorTyInst []
                        (listRevFast sp.argsRev)
                match okicStep with
                | .error _ => .error ()
                | .ok okic =>
                  match okic with
                  | true => .ok (some (sp.argsRev.getD (entry.numFields - 1 - i) (.bvar 0)))
                  | false => .ok none
          else .ok none
termination_by structural _ fuel => fuel

/-- First-order io-grade type inference (`inferBodyIO` at `.verified`) with
spine-batched `.app`, telescope-batched `.forallE`/`.lam`, guarded `SubstFast`,
and closed-subterm `depth := 0` rebasing. -/
def inferIOFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md)
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match e with
    | .sort u => .ok (.sort (.succ u))
    | .fvar idx ty => if idx < depth then .ok ty else .error ()
    | .const n us =>
      match indexedFind? final limit n with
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
        if natLitSupportedIdx final limit then .ok (.const natName []) else .error ()
      | .strVal _ =>
        if strLitSupportedIdx final limit then .ok (.const stringName []) else .error ()
    | .letE _ _ _ _ => .error ()
    | .bvar _ => .error ()
    | .forallE ty body mb =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferIOFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match inferIOFastP prim fuel final limit depth ty with
        | .error _ => .error ()
        | .ok sty =>
          match whnfFastP prim fuel final limit depth sty with
          | .error _ => .error ()
          | .ok wty =>
            match exprAsSort? wty with
            | none => .error ()
            | some u =>
              match inferIOForallTeleFastP prim fuel final limit (depth + 1) body [.fvar depth ty] with
              | .error _ => .error ()
              | .ok v =>
                if pwEqFO (Level.zeronessOf v) mb.pw then .ok (.sort (.imax u v))
                else .error ()
    | .lam ty body mb =>
      let me := exprMetaFO e
      let k := clampDepthWithFO depth me.fvarBound e
      if Nat.blt k depth then
        match inferIOFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else if Nat.beq me.bvarBound 0 && Nat.ble me.fvarBound depth then
        inferIOLamTeleFastP prim fuel final limit depth 0 e []
      else
        match inferIOFastP prim fuel final limit (depth + 1) (instantiate1FO body (.fvar depth ty) 0) with
        | .error _ => .error ()
        | .ok bt =>
          match body.lamPw with
          | some pwI =>
            if pwEqFO mb.pw pwI then .ok (.forallE ty (abstract1FO bt depth 0) mb)
            else .error ()
          | none =>
            match typeSortPWIdx final limit bt with
            | some pw =>
              if pwEqFO pw mb.pw then .ok (.forallE ty (abstract1FO bt depth 0) mb)
              else .error ()
            | none =>
              match inferIOFastP prim fuel final limit (depth + 1) bt with
              | .error _ => .error ()
              | .ok btt =>
                match whnfFastP prim fuel final limit (depth + 1) btt with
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
        match inferIOFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        let sp := collectAppSpineRev e
        match inferIOFastP prim fuel final limit depth sp.fn with
        | .error _ => .error ()
        | .ok tf => inferIOAppSpineFastP prim fuel final limit depth tf [] (listRevFast sp.argsRev)
    | .proj sn i pe =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferIOFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match inferIOFastP prim fuel final limit depth pe with
        | .error _ => .error ()
        | .ok tpe =>
          match whnfFastP prim fuel final limit depth tpe with
          | .error _ => .error ()
          | .ok te =>
            let sp := collectAppSpineRev te
            match exprAsConst? sp.fn with
            | none => .error ()
            | some hd =>
              match indexedFindProj? final limit hd.name i with
              | some entry =>
                if keyEqFO hd.name sn && Nat.beq sp.argsRev.length entry.numParams &&
                    Nat.beq hd.levels.length entry.levelParams.length &&
                    entry.fireOkPure hd.levels then
                  liftOptSilent (md := md) (projEntryTypeAtClosedRevFO? entry hd.levels sp.argsRev pe)
                else .error ()
              | none => .error ()
termination_by structural _ fuel => fuel

/-- First-order `structUnitCert`. -/
def structUnitCertFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, a, b =>
    match inferIOFastP prim fuel final limit depth a with
    | .error _ => .error ()
    | .ok ta =>
      match whnfFastP prim fuel final limit depth ta with
      | .error _ => .error ()
      | .ok wta =>
        match structUnitHeadIdx final limit wta with
        | none => .ok false
        | some h =>
          match inferIOFastP prim fuel final limit depth b with
          | .error _ => .error ()
          | .ok tb =>
            match whnfFastP prim fuel final limit depth tb with
            | .error _ => .error ()
            | .ok wtb =>
              match defeqFastP prim fuel final limit depth true wta wtb with
              | .error _ => .error ()
              | .ok okd =>
                match okd with
                | false => .ok false
                | true =>
                  iotaCertsSpineFastP prim fuel final limit depth false
                    (exprInstLevelParamsFO h.cvT.levelParams h.us' h.cvT.type) [] h.wArgs
termination_by structural _ fuel => fuel

/-- First-order `proofIrrel` (unit-like + `Prop`). -/
def proofIrrelFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, a, b =>
    match inferIOFastP prim fuel final limit depth a with
    | .error _ => .error ()
    | .ok ta =>
      match whnfFastP prim fuel final limit depth ta with
      | .error _ => .error ()
      | .ok wta =>
        if isUnitLikeTyIdx final limit wta then
          match inferIOFastP prim fuel final limit depth b with
          | .error _ => .error ()
          | .ok tb =>
            match whnfFastP prim fuel final limit depth tb with
            | .error _ => .error ()
            | .ok wtb => .ok (isUnitLikeTyIdx final limit wtb)
        else
          match inferIOFastP prim fuel final limit depth ta with
          | .error _ => .error ()
          | .ok tta =>
            match whnfFastP prim fuel final limit depth tta with
            | .error _ => .error ()
            | .ok wa =>
              match exprAsSort? wa with
              | none => .ok false
              | some uT =>
                if Level.isAlwaysZero uT then
                  match inferIOFastP prim fuel final limit depth b with
                  | .error _ => .error ()
                  | .ok tb =>
                    match inferIOFastP prim fuel final limit depth tb with
                    | .error _ => .error ()
                    | .ok ttb =>
                      match whnfFastP prim fuel final limit depth ttb with
                      | .error _ => .error ()
                      | .ok wb =>
                        match exprAsSort? wb with
                        | none => .ok false
                        | some vT => .ok (Level.isAlwaysZero vT)
                else .ok false
termination_by structural _ fuel => fuel

/-- First-order hoisted `propIrrel` with 1-pass `proofFastPairIdx`. -/
def propIrrelFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, a, b =>
    match proofFastPairIdx final limit a b with
    | .no => .ok false
    | .yes => .ok true
    | .slow =>
      match inferIOFastP prim fuel final limit depth a with
      | .error _ => .error ()
      | .ok ta =>
        match inferIOFastP prim fuel final limit depth ta with
        | .error _ => .error ()
        | .ok tta =>
          match whnfFastP prim fuel final limit depth tta with
          | .error _ => .error ()
          | .ok wa =>
            match exprAsSort? wa with
            | none => .ok false
            | some uT =>
              if Level.isAlwaysZero uT then
                match inferIOFastP prim fuel final limit depth b with
                | .error _ => .error ()
                | .ok tb =>
                  match inferIOFastP prim fuel final limit depth tb with
                  | .error _ => .error ()
                  | .ok ttb =>
                    match whnfFastP prim fuel final limit depth ttb with
                    | .error _ => .error ()
                    | .ok wb =>
                      match exprAsSort? wb with
                      | none => .ok false
                      | some vT => .ok (Level.isAlwaysZero vT)
              else .ok false
termination_by structural _ fuel => fuel

/-- First-order `stuckIrrel` (structEta both ways, structUnit, proofIrrel). -/
def stuckIrrelFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, a, b =>
    let tryEtaL : SilentM md Bool :=
      if etaCtorShapeIdx final limit a then
        match inferIOFastP prim fuel final limit depth b with
        | .error _ => .error ()
        | .ok tb =>
          match whnfFastP prim fuel final limit depth tb with
          | .error _ => .error ()
          | .ok wtb => structEtaCertWithFastP prim fuel final limit depth a b wtb
      else .ok false
    match tryEtaL with
    | .error _ => .error ()
    | .ok okL =>
      match okL with
      | true => .ok true
      | false =>
        let tryEtaR : SilentM md Bool :=
          if etaCtorShapeIdx final limit b then
            match inferIOFastP prim fuel final limit depth a with
            | .error _ => .error ()
            | .ok ta =>
              match whnfFastP prim fuel final limit depth ta with
              | .error _ => .error ()
              | .ok wta => structEtaCertWithFastP prim fuel final limit depth b a wta
          else .ok false
        match tryEtaR with
        | .error _ => .error ()
        | .ok okR =>
          match okR with
          | true => .ok true
          | false =>
            match structUnitCertFastP prim fuel final limit depth a b with
            | .error _ => .error ()
            | .ok okU =>
              match okU with
              | true => .ok true
              | false => proofIrrelFastP prim fuel final limit depth a b
termination_by structural _ fuel => fuel

/-- First-order structural / stuck definitional equality step via non-mutual
`classifyStuckFO` and telescope-batched `defeqTeleFast`. -/
def defeqStuckFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, a', b' =>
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
        | false => stuckIrrelFastP prim fuel final limit depth a' b'
    | .defeqPair x y => defeqFastP prim fuel final limit depth true x y
    | .strLitL st =>
      match strLitDefEqStepLIdx final limit st b' with
      | some p => defeqFastP prim fuel final limit depth true p.lhs p.rhs
      | none => stuckIrrelFastP prim fuel final limit depth a' b'
    | .strLitR st =>
      match strLitDefEqStepRIdx final limit a' st with
      | some p => defeqFastP prim fuel final limit depth true p.lhs p.rhs
      | none => stuckIrrelFastP prim fuel final limit depth a' b'
    | .binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
      match defeqFastP prim fuel final limit depth true ty₁ ty₂ with
      | .error _ => .error ()
      | .ok b1 =>
        match b1 with
        | false => .ok false
        | true =>
          match defeqTeleFastP prim fuel final limit (depth + 1) isForall
              body₁ body₂ [.fvar depth ty₂] with
          | .error _ => .error ()
          | .ok b2 =>
            match b2 with
            | false => .ok false
            | true => if pwEqFO m₁.pw m₂.pw then .ok true else .error ()
    | .appApp fn₁ fn₂ as₁ as₂ =>
      match defeqFastP prim fuel final limit depth true fn₁ fn₂ with
      | .error _ => .error ()
      | .ok bfn =>
        match bfn with
        | false => stuckIrrelFastP prim fuel final limit depth a' b'
        | true =>
          match defEqListFastP prim fuel final limit depth as₁ as₂ with
          | .error _ => .error ()
          | .ok bargs =>
            match bargs with
            | true => .ok true
            | false => stuckIrrelFastP prim fuel final limit depth a' b'
    | .projSub e₁ e₂ =>
      match defeqFastP prim fuel final limit depth true e₁ e₂ with
      | .error _ => .error ()
      | .ok be1 =>
        match be1 with
        | true => .ok true
        | false => stuckIrrelFastP prim fuel final limit depth a' b'
    | .etaL ty₁ body₁ m₁ =>
      match etaCertFastP prim fuel final limit depth ty₁ body₁ m₁ b' with
      | .error _ => .error ()
      | .ok be =>
        match be with
        | true => .ok true
        | false => stuckIrrelFastP prim fuel final limit depth a' b'
    | .etaR ty₂ body₂ m₂ =>
      match etaCertFastP prim fuel final limit depth ty₂ body₂ m₂ a' with
      | .error _ => .error ()
      | .ok be =>
        match be with
        | true => .ok true
        | false => stuckIrrelFastP prim fuel final limit depth a' b'
    | .irrel => stuckIrrelFastP prim fuel final limit depth a' b'
termination_by structural _ fuel => fuel

/-- First-order `whnf` loop with direct `.constHead` unfolding via
`unfoldConstHeadIdx`, `isNatRedCandidate` filtering, and closed-subterm
`depth := 0` rebasing. -/
def whnfFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md)
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match classifyWhnfKind e with
    | .val => .ok e
    | .err => .error ()
    | .constHead =>
      if !Nat.beq depth 0 then
        match whnfFastP prim fuel final limit 0 e with
        | .ok out => if !hasFvarFO out then .ok out else .error ()
        | .error _ => .error ()
      else
        match unfoldConstHeadIdx final limit e with
        | some e₂ => whnfFastP prim fuel final limit 0 e₂
        | none => .ok e
    | .redex =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match whnfFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match whnfCoreFastP prim fuel final limit depth false e with
        | .error _ => .error ()
        | .ok e₁ =>
          let natStep : SilentM md (Option (Expr md)) :=
            if isNativeRedCandidate e₁ then
              reduceNatFastP prim fuel final limit depth e₁
            else .ok none
          match natStep with
          | .error _ => .error ()
          | .ok res =>
            match res with
            | some e₂ => if exprIsLitFO e₂ then .ok e₂ else whnfFastP prim fuel final limit depth e₂
            | none =>
              match unfoldDefinitionIdx final limit e₁ with
              | some e₂ => whnfFastP prim fuel final limit depth e₂
              | none => .ok e₁
termination_by structural _ fuel => fuel

/-- Delayed-substitution first-order telescope spine certification (`iotaCerts`):
skips all `instantiate1` work on `.never` slots when `lic = true`. -/
def iotaCertsSpineFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Bool → Expr md →
    List (Expr md) → List (Expr md) → SilentM md Bool
  | _, 0, _, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, lic, tySpine, subsRev, args =>
    match args with
    | [] => .ok true
    | arg :: rest =>
      match exprAsForall? tySpine with
      | none => .ok false
      | some p =>
        if Nat.beq (bvarBoundFO arg) 0 then
          if lic && p.bmeta.pw.isNever then
            iotaCertsSpineFastP prim fuel final limit depth lic p.body (arg :: subsRev) rest
          else
            match inferIOFastP prim fuel final limit depth arg with
            | .error _ => .error ()
            | .ok ta =>
              match defeqFastP prim fuel final limit depth true ta
                  (instantiateListClosedFO p.ty subsRev 0) with
              | .error _ => .error ()
              | .ok ok1 =>
                match ok1 with
                | true =>
                  iotaCertsSpineFastP prim fuel final limit depth lic p.body (arg :: subsRev) rest
                | false => .ok false
        else .ok false
termination_by structural _ fuel => fuel

/-- First-order `structEtaProjCerts`. -/
def structEtaProjCertsFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Key md → List Level →
    List (Expr md) → Expr md → List LevelParam → List Nat → SilentM md Bool
  | _, 0, _, _, _, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, T, us', targs, b, lpsT, idxs =>
    match idxs with
    | [] => .ok true
    | i :: rest =>
      match indexedFind? final limit (projFnName T i) with
      | none => .ok false
      | some ci =>
        match ciAsRecInfo? ci with
        | none => .ok false
        | some rp =>
          if natListEqFO rp.cv.levelParams lpsT &&
              (stripPisFO (targs.length + 1) rp.cv.type).isSome then
            match iotaCertsSpineFastP prim fuel final limit depth false
                (exprInstLevelParamsFO rp.cv.levelParams us' rp.cv.type) [] (targs ++ [b]) with
            | .error _ => .error ()
            | .ok ok1 =>
              match ok1 with
              | true => structEtaProjCertsFastP prim fuel final limit depth T us' targs b lpsT rest
              | false => .ok false
          else .ok false
termination_by structural _ fuel => fuel

/-- First-order `etaCert` (at `.verified`, validating `pwEqFO m₁.pw m₂.pw`). -/
def etaCertFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → BinderMeta →
    Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, ty₁, body₁, m₁, b =>
    match inferIOFastP prim fuel final limit depth b with
    | .error _ => .error ()
    | .ok tb =>
      match whnfFastP prim fuel final limit depth tb with
      | .error _ => .error ()
      | .ok wtb =>
        match exprAsForall? wtb with
        | none => .ok false
        | some p =>
          match defeqFastP prim fuel final limit depth true p.ty ty₁ with
          | .error _ => .error ()
          | .ok ok1 =>
            match ok1 with
            | false => .ok false
            | true =>
              match defeqFastP prim fuel final limit (depth + 1) true
                  (instantiate1FO body₁ (.fvar depth ty₁) 0) (.app b (.fvar depth ty₁)) with
              | .error _ => .error ()
              | .ok ok2 =>
                match ok2 with
                | false => .ok false
                | true =>
                  if pwEqFO m₁.pw p.bmeta.pw then .ok true else .error ()
termination_by structural _ fuel => fuel

/-- First-order pairwise definitional equality on expression lists (`defEqList`). -/
def defEqListFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → List (Expr md) → List (Expr md) → SilentM md Bool
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, as, bs =>
    match as with
    | [] =>
      match bs with
      | [] => .ok true
      | _ :: _ => .ok false
    | a :: as' =>
      match bs with
      | [] => .ok false
      | b :: bs' =>
        match defeqFastP prim fuel final limit depth true a b with
        | .error _ => .error ()
        | .ok ok1 =>
          match ok1 with
          | true => defEqListFastP prim fuel final limit depth as' bs'
          | false => .ok false
termination_by structural _ fuel => fuel

/-- First-order definitional equality (`defeqBody` at `.verified`) with
closed-subterm `depth := 0` rebasing, pre-`whnfCore` 1-pass `proofFastPairIdx`,
generalized closed-ctor shortcut, and value `whnfCore` skip.  Both sides are
head-normalised in Lean's cheap-projection mode (`defeqCheapFO`) before
`defeqCoreFastP`, Lean's `whnf_core(t, false, true)` at `is_def_eq_core`'s
entry. -/
def defeqFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Bool → Expr md → Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, pi, a, b =>
    if exprEqFO a b then .ok true
    else
      let k := clampDepthPairFO depth a b
      if Nat.blt k depth then
        defeqFastP prim fuel final limit k pi a b
      else
        let piRes : ProofFastResult :=
          if pi && !exprQuickPairFO a b then proofFastPairIdx final limit a b
          else .slow
        if proofFastIsYesFO piRes then .ok true
        else
          let pi' : Bool := if proofFastIsNoFO piRes then false else pi
          let ctorAct : CtorPairAction md :=
            if Nat.beq depth 0 then classifyCtorPairIdx final limit a b else .neither
          match ctorAct with
          | .diffCtor => .ok false
          | .sameCtor => defeqCoreFastP prim fuel final limit depth pi' a b
          | .rightCtor cB =>
            match whnfFastP prim fuel final limit 0 a with
            | .error _ => .error ()
            | .ok w =>
              if exprEqFO w b then .ok true
              else
                match closedCtorHeadIdx final limit w with
                | some cW =>
                  if keyEqFO cW cB then defeqCoreFastP prim fuel final limit 0 pi' w b
                  else .ok false
                | none => defeqCoreFastP prim fuel final limit 0 pi' w b
          | .leftCtor cA =>
            match whnfFastP prim fuel final limit 0 b with
            | .error _ => .error ()
            | .ok w =>
              if exprEqFO a w then .ok true
              else
                match closedCtorHeadIdx final limit w with
                | some cW =>
                  if keyEqFO cA cW then defeqCoreFastP prim fuel final limit 0 pi' a w
                  else .ok false
                | none => defeqCoreFastP prim fuel final limit 0 pi' a w
          | .neither =>
            let stepA : SilentM md (Expr md) :=
              if exprNeedsWhnfCoreFO a then whnfCoreFastP prim fuel final limit depth (defeqCheapFO a) a
              else .ok a
            match stepA with
            | .error _ => .error ()
            | .ok a' =>
              let stepB : SilentM md (Expr md) :=
                if exprNeedsWhnfCoreFO b then whnfCoreFastP prim fuel final limit depth (defeqCheapFO b) b
                else .ok b
              match stepB with
              | .error _ => .error ()
              | .ok b' => defeqCoreFastP prim fuel final limit depth pi' a' b'
termination_by structural _ fuel => fuel

/-- Lean's `lazy_delta_proj_reduction` for `a.i =?= b.i` at structure `sn`: lazy
δ-steps on the scrutinees `a` and `b` (the hint order and same-head shortcut of
`defeqCoreFastP`, each unfolded side head-normalised in the cheap mode, a
projection-headed side reduced first when only the other side unfolds); when
neither side unfolds, the projection is taken on both (`reduceProjCoreFastP`) and
the fields compared, and failing that the scrutinees themselves. -/
def lazyDeltaProjFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Key md → Nat → Expr md →
    Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, sn, i, a, b =>
    if exprEqFO a b then .ok true
    else
      match unfoldInfoIdx final limit a with
      | some infoA =>
        match unfoldInfoIdx final limit b with
        | some infoB =>
          if reducibilityHintLtFO infoB.hint infoA.hint then
            match whnfCoreFastP prim fuel final limit depth (unfoldCheapFO infoA a)
                (applyUnfoldInfo infoA a) with
            | .error _ => .error ()
            | .ok a₂ => lazyDeltaProjFastP prim fuel final limit depth sn i a₂ b
          else if reducibilityHintLtFO infoA.hint infoB.hint then
            match whnfCoreFastP prim fuel final limit depth (unfoldCheapFO infoB b)
                (applyUnfoldInfo infoB b) with
            | .error _ => .error ()
            | .ok b₂ => lazyDeltaProjFastP prim fuel final limit depth sn i a b₂
          else
            let sameHeadStep : SilentM md Bool :=
              if reducibilityHintSameRegularFO infoA.hint infoB.hint then
                match sameHeadMatchFO a b with
                | .constEq us us' as bs =>
                  match Level.isEquivListPure fuel us us' with
                  | some blv =>
                    match blv with
                    | true => defEqListFastP prim fuel final limit depth as bs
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
                match whnfCoreFastP prim fuel final limit depth (unfoldCheapFO infoA a)
                    (applyUnfoldInfo infoA a) with
                | .error _ => .error ()
                | .ok a₂ =>
                  match whnfCoreFastP prim fuel final limit depth (unfoldCheapFO infoB b)
                      (applyUnfoldInfo infoB b) with
                  | .error _ => .error ()
                  | .ok b₂ => lazyDeltaProjFastP prim fuel final limit depth sn i a₂ b₂
        | none =>
          if projHeadFO b then
            match whnfCoreFastP prim fuel final limit depth false b with
            | .error _ => .error ()
            | .ok b₂ =>
              if exprEqFO b₂ b then
                match whnfCoreFastP prim fuel final limit depth (unfoldCheapFO infoA a)
                    (applyUnfoldInfo infoA a) with
                | .error _ => .error ()
                | .ok a₂ => lazyDeltaProjFastP prim fuel final limit depth sn i a₂ b
              else lazyDeltaProjFastP prim fuel final limit depth sn i a b₂
          else
            match whnfCoreFastP prim fuel final limit depth (unfoldCheapFO infoA a)
                (applyUnfoldInfo infoA a) with
            | .error _ => .error ()
            | .ok a₂ => lazyDeltaProjFastP prim fuel final limit depth sn i a₂ b
      | none =>
        match unfoldInfoIdx final limit b with
        | some infoB =>
          if projHeadFO a then
            match whnfCoreFastP prim fuel final limit depth false a with
            | .error _ => .error ()
            | .ok a₂ =>
              if exprEqFO a₂ a then
                match whnfCoreFastP prim fuel final limit depth (unfoldCheapFO infoB b)
                    (applyUnfoldInfo infoB b) with
                | .error _ => .error ()
                | .ok b₂ => lazyDeltaProjFastP prim fuel final limit depth sn i a b₂
              else lazyDeltaProjFastP prim fuel final limit depth sn i a₂ b
          else
            match whnfCoreFastP prim fuel final limit depth (unfoldCheapFO infoB b)
                (applyUnfoldInfo infoB b) with
            | .error _ => .error ()
            | .ok b₂ => lazyDeltaProjFastP prim fuel final limit depth sn i a b₂
        | none =>
          match reduceProjCoreFastP prim fuel final limit depth sn i a with
          | .error _ => .error ()
          | .ok ra =>
            match ra with
            | some x =>
              match reduceProjCoreFastP prim fuel final limit depth sn i b with
              | .error _ => .error ()
              | .ok rb =>
                match rb with
                | some y => defeqFastP prim fuel final limit depth true x y
                | none => defeqFastP prim fuel final limit depth true a b
            | none => defeqFastP prim fuel final limit depth true a b
termination_by structural _ fuel => fuel

/-- Batched multi-λ β-reduction over a spine: accumulates closed arguments into
`subsRev` and performs a single `instantiateListClosedFO` once the λ-prefix ends;
`cheap` is `whnfCoreFastP`'s mode, passed on. -/
def whnfBetaSpineFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Bool → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md)
  | _, 0, _, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, cheap, e, subsRev, args =>
    match args with
    | [] =>
      let e' := instantiateListClosedFO e subsRev 0
      match exprAsLam? e' with
      | some _ => .ok e'
      | none => whnfCoreFastP prim fuel final limit depth cheap e'
    | arg :: rest =>
      match exprAsLam? e with
      | none =>
        whnfCoreFastP prim fuel final limit depth cheap
          (Expr.mkAppN (instantiateListClosedFO e subsRev 0) (arg :: rest))
      | some p =>
        if Nat.beq (bvarBoundFO arg) 0 then
          if p.bmeta.pw.isNever then
            whnfBetaSpineFastP prim fuel final limit depth cheap p.body (arg :: subsRev) rest
          else
            match inferIOFastP prim fuel final limit depth arg with
            | .error _ => .error ()
            | .ok ta =>
              match defeqFastP prim fuel final limit depth true ta
                  (instantiateListClosedFO p.ty subsRev 0) with
              | .error _ => .error ()
              | .ok okd =>
                match okd with
                | true =>
                  whnfBetaSpineFastP prim fuel final limit depth cheap p.body (arg :: subsRev) rest
                | false =>
                  .ok (Expr.mkAppN (instantiateListClosedFO e subsRev 0) (arg :: rest))
        else
          .ok (Expr.mkAppN (instantiateListClosedFO e subsRev 0) (arg :: rest))
termination_by structural _ fuel => fuel

/-- Delayed-substitution io-grade application spine inference: skips `.never`
binders with zero intermediate `instantiate1` or argument checks. -/
def inferIOAppSpineFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md)
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, tySpine, subsRev, args =>
    match args with
    | [] => .ok (instantiateListClosedFO tySpine subsRev 0)
    | arg :: rest =>
      if Nat.beq (bvarBoundFO arg) 0 then
        match exprAsForall? tySpine with
        | some p =>
          if p.bmeta.pw.isNever then
            inferIOAppSpineFastP prim fuel final limit depth p.body (arg :: subsRev) rest
          else
            match inferIOFastP prim fuel final limit depth arg with
            | .error _ => .error ()
            | .ok ta =>
              match defeqFastP prim fuel final limit depth true ta
                  (instantiateListClosedFO p.ty subsRev 0) with
              | .error _ => .error ()
              | .ok okd =>
                match okd with
                | true =>
                  inferIOAppSpineFastP prim fuel final limit depth p.body (arg :: subsRev) rest
                | false => .error ()
        | none =>
          match whnfFastP prim fuel final limit depth (instantiateListClosedFO tySpine subsRev 0) with
          | .error _ => .error ()
          | .ok wf =>
            match exprAsForall? wf with
            | none => .error ()
            | some p =>
              if p.bmeta.pw.isNever then
                inferIOAppSpineFastP prim fuel final limit depth p.body [arg] rest
              else
                match inferIOFastP prim fuel final limit depth arg with
                | .error _ => .error ()
                | .ok ta =>
                  match defeqFastP prim fuel final limit depth true ta p.ty with
                  | .error _ => .error ()
                  | .ok okd =>
                    match okd with
                    | true =>
                      inferIOAppSpineFastP prim fuel final limit depth p.body [arg] rest
                    | false => .error ()
      else .error ()
termination_by structural _ fuel => fuel

/-- Telescope-batched io-grade `∀` sort inference (zero intermediate `instantiate1`). -/
def inferIOForallTeleFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    SilentM md Level
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e, fvsRev =>
    match exprAsForall? e with
    | some p =>
      let ty' := instantiateListClosedFO p.ty fvsRev 0
      match inferIOFastP prim fuel final limit depth ty' with
      | .error _ => .error ()
      | .ok sty =>
        match whnfFastP prim fuel final limit depth sty with
        | .error _ => .error ()
        | .ok wty =>
          match exprAsSort? wty with
          | none => .error ()
          | some u =>
            match inferIOForallTeleFastP prim fuel final limit (depth + 1) p.body
                (.fvar depth ty' :: fvsRev) with
            | .error _ => .error ()
            | .ok v =>
              if pwEqFO (Level.zeronessOf v) p.bmeta.pw then .ok (.imax u v)
              else .error ()
    | none =>
      match inferIOFastP prim fuel final limit depth (instantiateListClosedFO e fvsRev 0) with
      | .error _ => .error ()
      | .ok sb =>
        match whnfFastP prim fuel final limit depth sb with
        | .error _ => .error ()
        | .ok wb =>
          match exprAsSort? wb with
          | none => .error ()
          | some v => .ok v
termination_by structural _ fuel => fuel

/-- Telescope-batched io-grade `λ` inference: zero domain `abstract1` calls and
one bulk `abstractRangeFO` on the leaf body type. -/
def inferIOLamTeleFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Nat → Expr md → List (Expr md) →
    SilentM md (Expr md)
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, baseDepth, k, e, fvsRev =>
    match exprAsLam? e with
    | none => .error ()
    | some p =>
      let curDepth := baseDepth + k
      let ty' := instantiateListClosedFO p.ty fvsRev 0
      let fvsRev' := Expr.fvar curDepth ty' :: fvsRev
      match p.body.lamPw with
      | some pwI =>
        if pwEqFO p.bmeta.pw pwI then
          match inferIOLamTeleFastP prim fuel final limit baseDepth (k + 1) p.body fvsRev' with
          | .error _ => .error ()
          | .ok resBody => .ok (.forallE p.ty resBody p.bmeta)
        else .error ()
      | none =>
        match inferIOFastP prim fuel final limit (curDepth + 1)
            (instantiateListClosedFO p.body fvsRev' 0) with
        | .error _ => .error ()
        | .ok bt =>
          match typeSortPWIdx final limit bt with
          | some pw =>
            if pwEqFO pw p.bmeta.pw then
              .ok (.forallE p.ty (abstractRangeFO bt baseDepth (k + 1) 0) p.bmeta)
            else .error ()
          | none =>
            match inferIOFastP prim fuel final limit (curDepth + 1) bt with
            | .error _ => .error ()
            | .ok btt =>
              match whnfFastP prim fuel final limit (curDepth + 1) btt with
              | .error _ => .error ()
              | .ok wb =>
                match exprAsSort? wb with
                | none => .error ()
                | some vb =>
                  if pwEqFO (Level.zeronessOf vb) p.bmeta.pw then
                    .ok (.forallE p.ty (abstractRangeFO bt baseDepth (k + 1) 0) p.bmeta)
                  else .error ()
termination_by structural _ fuel => fuel

/-- Telescope-batched definitional equality for consecutive `∀` or `λ` binders
(one bulk `instantiateListClosedFO` per domain and body). -/
def defeqTeleFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Bool → Expr md → Expr md →
    List (Expr md) → SilentM md Bool
  | _, 0, _, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, isForall, a, b, fvsRev =>
    if exprEqFO a b then .ok true
    else
      match extractBinderPair isForall a b with
    | some bp =>
      let ty₂' := instantiateListClosedFO bp.ty₂ fvsRev 0
      let domStep : SilentM md Bool :=
        if exprEqFO bp.ty₁ bp.ty₂ then .ok true
        else defeqFastP prim fuel final limit depth true (instantiateListClosedFO bp.ty₁ fvsRev 0) ty₂'
      match domStep with
      | .error _ => .error ()
      | .ok b1 =>
        match b1 with
        | false => .ok false
        | true =>
          match defeqTeleFastP prim fuel final limit (depth + 1) isForall
              bp.body₁ bp.body₂ (.fvar depth ty₂' :: fvsRev) with
          | .error _ => .error ()
          | .ok b2 =>
            match b2 with
            | false => .ok false
            | true => if pwEqFO bp.m₁.pw bp.m₂.pw then .ok true else .error ()
    | none =>
      defeqFastP prim fuel final limit depth true
        (instantiateListClosedFO a fvsRev 0)
        (instantiateListClosedFO b fvsRev 0)
termination_by structural _ fuel => fuel

end

/-- `.pass` wrapper preserving `iotaCertsFast` signature over `iotaCertsSpineFast`. -/
def iotaCertsFastP (prim : PrimEnable) (fuel : Nat) (final : FinalTrie md) (limit depth : Nat) (lic : Bool)
    (tySpine : Expr md) (args : List (Expr md)) : SilentM md Bool :=
  iotaCertsSpineFastP prim fuel final limit depth lic tySpine [] args

/-- First-order left-lambda η / stuck-irrelevance helper (kept outside
`reduceNatFast._mutual`). -/
def defeqEtaLFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → BinderMeta →
    Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, ty₁, body₁, m₁, b =>
    match etaCertFastP prim fuel final limit depth ty₁ body₁ m₁ b with
    | .error _ => .error ()
    | .ok be =>
      match be with
      | true => .ok true
      | false => stuckIrrelFastP prim fuel final limit depth (.lam ty₁ body₁ m₁) b

/-- First-order right-lambda η / stuck-irrelevance helper (kept outside
`reduceNatFast._mutual`). -/
def defeqEtaRFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → Expr md →
    BinderMeta → SilentM md Bool
  | _, 0, _, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, a, ty₂, body₂, m₂ =>
    match etaCertFastP prim fuel final limit depth ty₂ body₂ m₂ a with
    | .error _ => .error ()
    | .ok be =>
      match be with
      | true => .ok true
      | false => stuckIrrelFastP prim fuel final limit depth a (.lam ty₂ body₂ m₂)

set_option maxHeartbeats 3200000 in
mutual

/-- First-order full-grade type inference (`inferBody` at `.verified`) with
spine-batched `.app`, telescope-batched `.forallE`/`.lam`, guarded `SubstFast`,
and closed-subterm `depth := 0` rebasing. Lives in its own compact 4-function
`mutual` block outside `reduceNatFast._mutual`. -/
def inferFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md)
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match e with
    | .sort u => .ok (.sort (.succ u))
    | .fvar idx ty => if idx < depth then .ok ty else .error ()
    | .const n us =>
      match indexedFind? final limit n with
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
        if natLitSupportedIdx final limit then .ok (.const natName []) else .error ()
      | .strVal _ =>
        if strLitSupportedIdx final limit then .ok (.const stringName []) else .error ()
    | .letE _ _ _ _ => .error ()
    | .bvar _ => .error ()
    | .forallE ty body mb =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match inferFastP prim fuel final limit depth ty with
        | .error _ => .error ()
        | .ok sty =>
          match whnfFastP prim fuel final limit depth sty with
          | .error _ => .error ()
          | .ok wty =>
            match exprAsSort? wty with
            | none => .error ()
            | some u =>
              match inferForallTeleFastP prim fuel final limit (depth + 1) body [.fvar depth ty] with
              | .error _ => .error ()
              | .ok v =>
                if pwEqFO (Level.zeronessOf v) mb.pw then .ok (.sort (.imax u v))
                else .error ()
    | .lam ty body mb =>
      let me := exprMetaFO e
      let k := clampDepthWithFO depth me.fvarBound e
      if Nat.blt k depth then
        match inferFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else if Nat.beq me.bvarBound 0 && Nat.ble me.fvarBound depth then
        inferLamTeleFastP prim fuel final limit depth 0 e []
      else
        match inferFastP prim fuel final limit depth ty with
        | .error _ => .error ()
        | .ok sty =>
          match whnfFastP prim fuel final limit depth sty with
          | .error _ => .error ()
          | .ok wty =>
            match exprAsSort? wty with
            | none => .error ()
            | some _ =>
              match inferFastP prim fuel final limit (depth + 1) (instantiate1FO body (.fvar depth ty) 0) with
              | .error _ => .error ()
              | .ok bt =>
                match body.lamPw with
                | some pwI =>
                  if pwEqFO mb.pw pwI then .ok (.forallE ty (abstract1FO bt depth 0) mb)
                  else .error ()
                | none =>
                  match typeSortPWIdx final limit bt with
                  | some pw =>
                    if pwEqFO pw mb.pw then .ok (.forallE ty (abstract1FO bt depth 0) mb)
                    else .error ()
                  | none =>
                    match inferIOFastP prim fuel final limit (depth + 1) bt with
                    | .error _ => .error ()
                    | .ok btt =>
                      match whnfFastP prim fuel final limit (depth + 1) btt with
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
        match inferFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        let sp := collectAppSpineRev e
        match inferFastP prim fuel final limit depth sp.fn with
        | .error _ => .error ()
        | .ok tf => inferAppSpineFastP prim fuel final limit depth tf [] (listRevFast sp.argsRev)
    | .proj sn i pe =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match inferFastP prim fuel final limit depth pe with
        | .error _ => .error ()
        | .ok tpe =>
          match whnfFastP prim fuel final limit depth tpe with
          | .error _ => .error ()
          | .ok te =>
            let sp := collectAppSpineRev te
            match exprAsConst? sp.fn with
            | none => .error ()
            | some hd =>
              match indexedFindProj? final limit hd.name i with
              | some entry =>
                if keyEqFO hd.name sn && Nat.beq sp.argsRev.length entry.numParams &&
                    Nat.beq hd.levels.length entry.levelParams.length &&
                    entry.fireOkPure hd.levels then
                  liftOptSilent (md := md) (projEntryTypeAtClosedRevFO? entry hd.levels sp.argsRev pe)
                else .error ()
              | none => .error ()
termination_by structural _ fuel => fuel

/-- Delayed-substitution full-grade application spine inference. -/
def inferAppSpineFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md)
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, tySpine, subsRev, args =>
    match args with
    | [] => .ok (instantiateListClosedFO tySpine subsRev 0)
    | arg :: rest =>
      if Nat.beq (bvarBoundFO arg) 0 then
        match exprAsForall? tySpine with
        | some p =>
          match inferFastP prim fuel final limit depth arg with
          | .error _ => .error ()
          | .ok ta =>
            match defeqFastP prim fuel final limit depth true ta
                (instantiateListClosedFO p.ty subsRev 0) with
            | .error _ => .error ()
            | .ok okd =>
              match okd with
              | true => inferAppSpineFastP prim fuel final limit depth p.body (arg :: subsRev) rest
              | false => .error ()
        | none =>
          match whnfFastP prim fuel final limit depth (instantiateListClosedFO tySpine subsRev 0) with
          | .error _ => .error ()
          | .ok wf =>
            match exprAsForall? wf with
            | none => .error ()
            | some p =>
              match inferFastP prim fuel final limit depth arg with
              | .error _ => .error ()
              | .ok ta =>
                match defeqFastP prim fuel final limit depth true ta p.ty with
                | .error _ => .error ()
                | .ok okd =>
                  match okd with
                  | true => inferAppSpineFastP prim fuel final limit depth p.body [arg] rest
                  | false => .error ()
      else .error ()
termination_by structural _ fuel => fuel

/-- Telescope-batched full-grade `∀` sort inference. -/
def inferForallTeleFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    SilentM md Level
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e, fvsRev =>
    match exprAsForall? e with
    | some p =>
      let ty' := instantiateListClosedFO p.ty fvsRev 0
      match inferFastP prim fuel final limit depth ty' with
      | .error _ => .error ()
      | .ok sty =>
        match whnfFastP prim fuel final limit depth sty with
        | .error _ => .error ()
        | .ok wty =>
          match exprAsSort? wty with
          | none => .error ()
          | some u =>
            match inferForallTeleFastP prim fuel final limit (depth + 1) p.body
                (.fvar depth ty' :: fvsRev) with
            | .error _ => .error ()
            | .ok v =>
              if pwEqFO (Level.zeronessOf v) p.bmeta.pw then .ok (.imax u v)
              else .error ()
    | none =>
      match inferFastP prim fuel final limit depth (instantiateListClosedFO e fvsRev 0) with
      | .error _ => .error ()
      | .ok sb =>
        match whnfFastP prim fuel final limit depth sb with
        | .error _ => .error ()
        | .ok wb =>
          match exprAsSort? wb with
          | none => .error ()
          | some v => .ok v
termination_by structural _ fuel => fuel

/-- Telescope-batched full-grade `λ` inference: validates every domain sort,
performs zero domain `abstract1` calls, and runs one bulk `abstractRangeFO` on
the leaf body type. -/
def inferLamTeleFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Nat → Expr md → List (Expr md) →
    SilentM md (Expr md)
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, baseDepth, k, e, fvsRev =>
    match exprAsLam? e with
    | none => .error ()
    | some p =>
      let curDepth := baseDepth + k
      let ty' := instantiateListClosedFO p.ty fvsRev 0
      match inferFastP prim fuel final limit curDepth ty' with
      | .error _ => .error ()
      | .ok sty =>
        match whnfFastP prim fuel final limit curDepth sty with
        | .error _ => .error ()
        | .ok wty =>
          match exprAsSort? wty with
          | none => .error ()
          | some _ =>
            let fvsRev' := Expr.fvar curDepth ty' :: fvsRev
            match p.body.lamPw with
            | some pwI =>
              if pwEqFO p.bmeta.pw pwI then
                match inferLamTeleFastP prim fuel final limit baseDepth (k + 1) p.body fvsRev' with
                | .error _ => .error ()
                | .ok resBody => .ok (.forallE p.ty resBody p.bmeta)
              else .error ()
            | none =>
              match inferFastP prim fuel final limit (curDepth + 1)
                  (instantiateListClosedFO p.body fvsRev' 0) with
              | .error _ => .error ()
              | .ok bt =>
                match typeSortPWIdx final limit bt with
                | some pw =>
                  if pwEqFO pw p.bmeta.pw then
                    .ok (.forallE p.ty (abstractRangeFO bt baseDepth (k + 1) 0) p.bmeta)
                  else .error ()
                | none =>
                  match inferIOFastP prim fuel final limit (curDepth + 1) bt with
                  | .error _ => .error ()
                  | .ok btt =>
                    match whnfFastP prim fuel final limit (curDepth + 1) btt with
                    | .error _ => .error ()
                    | .ok wb =>
                      match exprAsSort? wb with
                      | none => .error ()
                      | some vb =>
                        if pwEqFO (Level.zeronessOf vb) p.bmeta.pw then
                          .ok (.forallE p.ty (abstractRangeFO bt baseDepth (k + 1) 0) p.bmeta)
                        else .error ()
termination_by structural _ fuel => fuel

end

/-- First-order annotation pass with O(1) pre-annotated let-free zero-walk
skip, guarded `SubstFast`, and closed-subterm `depth := 0` rebasing. Standalone
`.peel` recursion outside `reduceNatFast._mutual`. -/
def annotateFastP : PrimEnable → Nat → FinalTrie md → Nat → Bool → Nat → Expr md → SilentM md (Expr md)
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, preAnnotated, depth, e =>
    match e with
    | .bvar _ => .ok e
    | .sort _ => .ok e
    | .const _ _ => .ok e
    | .fvar idx _ => if idx < depth then .ok e else .error ()
    | .lit l =>
      match l with
      | .natVal _ =>
        if natLitSupportedIdx final limit then .ok e else .error ()
      | .strVal _ =>
        if strLitSupportedIdx final limit then .ok e else .error ()
    | .app f a =>
      let me := exprMetaFO e
      if preAnnotated && !me.hasLet && Nat.beq me.bvarBound 0 &&
          Nat.ble me.fvarBound depth then
        .ok e
      else
        let k := clampDepthWithFO depth me.fvarBound e
        if Nat.blt k depth then
          match annotateFastP prim fuel final limit preAnnotated k e with
          | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
          | .error _ => .error ()
        else
          match annotateFastP prim fuel final limit preAnnotated depth f with
          | .error _ => .error ()
          | .ok f' =>
            match annotateFastP prim fuel final limit preAnnotated depth a with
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
          match annotateFastP prim fuel final limit preAnnotated k e with
          | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
          | .error _ => .error ()
        else
          match annotateFastP prim fuel final limit preAnnotated depth ty with
          | .error _ => .error ()
          | .ok ty' =>
            match annotateFastP prim fuel final limit preAnnotated (depth + 1)
                (instantiate1FO body (.fvar depth ty') 0) with
            | .error _ => .error ()
            | .ok body' =>
              let pwM : SilentM md PropWhen :=
                if preAnnotated || pwWritten mb.pw then .ok mb.pw
                else
                  match typeSortPWIdx final limit body' with
                  | some pw => .ok pw
                  | none =>
                    match inferIOFastP prim fuel final limit (depth + 1) body' with
                    | .error _ => .error ()
                    | .ok sb =>
                      match whnfFastP prim fuel final limit (depth + 1) sb with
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
          match annotateFastP prim fuel final limit preAnnotated k e with
          | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
          | .error _ => .error ()
        else
          match annotateFastP prim fuel final limit preAnnotated depth ty with
          | .error _ => .error ()
          | .ok ty' =>
            match annotateFastP prim fuel final limit preAnnotated (depth + 1)
                (instantiate1FO body (.fvar depth ty') 0) with
            | .error _ => .error ()
            | .ok body' =>
              let pwM : SilentM md PropWhen :=
                if preAnnotated || pwWritten mb.pw then .ok mb.pw
                else
                  match proofPWIdx final limit body' with
                  | some pw => .ok pw
                  | none =>
                    match inferIOFastP prim fuel final limit (depth + 1) body' with
                    | .error _ => .error ()
                    | .ok bt =>
                      match inferIOFastP prim fuel final limit (depth + 1) bt with
                      | .error _ => .error ()
                      | .ok btt =>
                        match whnfFastP prim fuel final limit (depth + 1) btt with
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
        match annotateFastP prim fuel final limit preAnnotated k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match annotateFastP prim fuel final limit preAnnotated depth ty with
        | .error _ => .error ()
        | .ok ty' =>
          match inferFastP prim fuel final limit depth ty' with
          | .error _ => .error ()
          | .ok sty =>
            match whnfFastP prim fuel final limit depth sty with
            | .error _ => .error ()
            | .ok w =>
              match exprAsSort? w with
              | none => .error ()
              | some _ =>
                match annotateFastP prim fuel final limit preAnnotated depth v with
                | .error _ => .error ()
                | .ok v' =>
                  match inferFastP prim fuel final limit depth v' with
                  | .error _ => .error ()
                  | .ok tv =>
                    match defeqFastP prim fuel final limit depth true tv ty' with
                    | .error _ => .error ()
                    | .ok bde =>
                      match bde with
                      | true =>
                        annotateFastP prim fuel final limit preAnnotated depth (instantiate1FO b v' 0)
                      | false => .error ()
    | .proj sn i pe =>
      let me := exprMetaFO e
      if preAnnotated && !me.hasLet && Nat.beq me.bvarBound 0 &&
          Nat.ble me.fvarBound depth then
        .ok e
      else
        let k := clampDepthWithFO depth me.fvarBound e
        if Nat.blt k depth then
          match annotateFastP prim fuel final limit preAnnotated k e with
          | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
          | .error _ => .error ()
        else
          match annotateFastP prim fuel final limit preAnnotated depth pe with
          | .error _ => .error ()
          | .ok pe' =>
            match inferIOFastP prim fuel final limit depth pe' with
            | .error _ => .error ()
            | .ok tpe =>
              match whnfFastP prim fuel final limit depth tpe with
              | .error _ => .error ()
              | .ok te =>
                let sp := collectAppSpineAcc te []
                match exprAsConst? sp.fn with
                | none => .error ()
                | some hd =>
                  match indexedFindProj? final limit hd.name i with
                  | some entry =>
                    if keyEqFO hd.name sn && Nat.beq sp.args.length entry.numParams then
                      .ok (.proj hd.name i pe')
                    else .error ()
                  | none => .error ()

/-- `.pass` wrapper: ensure `e` head-normalizes to a sort. -/
def ensureSortFastP (prim : PrimEnable) (fuel : Nat) (final : FinalTrie md) (limit depth : Nat)
    (e : Expr md) : SilentM md Level :=
  match whnfFastP prim fuel final limit depth e with
  | .error _ => .error ()
  | .ok w =>
    match exprAsSort? w with
    | some u => .ok u
    | none => .error ()

/-- `.pass` wrapper: top-level definitional equality (`pi := true`). -/
def isDefEqFastP (prim : PrimEnable) (fuel : Nat) (final : FinalTrie md) (limit depth : Nat)
    (a b : Expr md) : SilentM md Bool :=
  defeqFastP prim fuel final limit depth true a b

/-! ## Unparameterized (`PrimEnable.none`) aliases preserving all existing entrypoints -/

abbrev reduceNatFast : Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Option (Expr md)) :=
  reduceNatFastP PrimEnable.none
abbrev iotaRecFast : Nat → FinalTrie md → Nat → Nat → IotaRecHead md → SilentM md (Option (Expr md)) :=
  iotaRecFastP PrimEnable.none
abbrev majorToCtorFast : Nat → FinalTrie md → Nat → Nat → List (RecRule md) → Expr md → SilentM md (Expr md) :=
  majorToCtorFastP PrimEnable.none
abbrev structEtaCertWithFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → Expr md → SilentM md Bool :=
  structEtaCertWithFastP PrimEnable.none
abbrev defeqCoreFast : Nat → FinalTrie md → Nat → Nat → Bool → Expr md → Expr md → SilentM md Bool :=
  defeqCoreFastP PrimEnable.none
abbrev whnfCoreFast : Nat → FinalTrie md → Nat → Nat → Bool → Expr md → SilentM md (Expr md) :=
  whnfCoreFastP PrimEnable.none
abbrev reduceProjCoreFast : Nat → FinalTrie md → Nat → Nat → Key md → Nat → Expr md →
    SilentM md (Option (Expr md)) :=
  reduceProjCoreFastP PrimEnable.none
abbrev inferIOFast : Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md) :=
  inferIOFastP PrimEnable.none
abbrev structUnitCertFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool :=
  structUnitCertFastP PrimEnable.none
abbrev proofIrrelFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool :=
  proofIrrelFastP PrimEnable.none
abbrev propIrrelFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool :=
  propIrrelFastP PrimEnable.none
abbrev stuckIrrelFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool :=
  stuckIrrelFastP PrimEnable.none
abbrev defeqStuckFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool :=
  defeqStuckFastP PrimEnable.none
abbrev whnfFast : Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md) :=
  whnfFastP PrimEnable.none
abbrev iotaCertsSpineFast : Nat → FinalTrie md → Nat → Nat → Bool → Expr md →
    List (Expr md) → List (Expr md) → SilentM md Bool :=
  iotaCertsSpineFastP PrimEnable.none
abbrev structEtaProjCertsFast : Nat → FinalTrie md → Nat → Nat → Key md → List Level →
    List (Expr md) → Expr md → List LevelParam → List Nat → SilentM md Bool :=
  structEtaProjCertsFastP PrimEnable.none
abbrev etaCertFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → BinderMeta →
    Expr md → SilentM md Bool :=
  etaCertFastP PrimEnable.none
abbrev defEqListFast : Nat → FinalTrie md → Nat → Nat → List (Expr md) → List (Expr md) → SilentM md Bool :=
  defEqListFastP PrimEnable.none
abbrev defeqFast : Nat → FinalTrie md → Nat → Nat → Bool → Expr md → Expr md → SilentM md Bool :=
  defeqFastP PrimEnable.none
abbrev lazyDeltaProjFast : Nat → FinalTrie md → Nat → Nat → Key md → Nat → Expr md → Expr md →
    SilentM md Bool :=
  lazyDeltaProjFastP PrimEnable.none
abbrev whnfBetaSpineFast : Nat → FinalTrie md → Nat → Nat → Bool → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md) :=
  whnfBetaSpineFastP PrimEnable.none
abbrev inferIOAppSpineFast : Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md) :=
  inferIOAppSpineFastP PrimEnable.none
abbrev inferIOForallTeleFast : Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) → SilentM md Level :=
  inferIOForallTeleFastP PrimEnable.none
abbrev inferIOLamTeleFast : Nat → FinalTrie md → Nat → Nat → Nat → Expr md → List (Expr md) → SilentM md (Expr md) :=
  inferIOLamTeleFastP PrimEnable.none
abbrev defeqTeleFast : Nat → FinalTrie md → Nat → Nat → Bool → Expr md → Expr md →
    List (Expr md) → SilentM md Bool :=
  defeqTeleFastP PrimEnable.none
abbrev iotaCertsFast (fuel : Nat) (final : FinalTrie md) (limit depth : Nat) (lic : Bool)
    (tySpine : Expr md) (args : List (Expr md)) : SilentM md Bool :=
  iotaCertsFastP PrimEnable.none fuel final limit depth lic tySpine args
abbrev defeqEtaLFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → BinderMeta →
    Expr md → SilentM md Bool :=
  defeqEtaLFastP PrimEnable.none
abbrev defeqEtaRFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → Expr md →
    BinderMeta → SilentM md Bool :=
  defeqEtaRFastP PrimEnable.none
abbrev inferFast : Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md) :=
  inferFastP PrimEnable.none
abbrev inferAppSpineFast : Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md) :=
  inferAppSpineFastP PrimEnable.none
abbrev inferForallTeleFast : Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) → SilentM md Level :=
  inferForallTeleFastP PrimEnable.none
abbrev inferLamTeleFast : Nat → FinalTrie md → Nat → Nat → Nat → Expr md → List (Expr md) → SilentM md (Expr md) :=
  inferLamTeleFastP PrimEnable.none
abbrev annotateFast : Nat → FinalTrie md → Nat → Bool → Nat → Expr md → SilentM md (Expr md) :=
  annotateFastP PrimEnable.none
abbrev ensureSortFast (fuel : Nat) (final : FinalTrie md) (limit depth : Nat)
    (e : Expr md) : SilentM md Level :=
  ensureSortFastP PrimEnable.none fuel final limit depth e
abbrev isDefEqFast (fuel : Nat) (final : FinalTrie md) (limit depth : Nat)
    (a b : Expr md) : SilentM md Bool :=
  isDefEqFastP PrimEnable.none fuel final limit depth a b

end Ix.Kernel
