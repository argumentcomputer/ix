import Ix.Claim
import Ix.AssumptionTree
import Ix.IxVM_A.V05.Codec

/-! # Legacy v0.5 32-byte `Claim` and `AssumptionTree` decoders

Exact legacy v0.5 (`IxVM_A`) wire decoders for `Ix.Claim` and `Ix.AssumptionTree`,
reading 32-byte addresses via `IxVM.V05.Ixon.getAddress` instead of the Ix 0.6/1.0
64-byte `Ixon.Serialize.get`. Produces ordinary `Ix.Claim` and `Ix.AssumptionTree`
values whose embedded addresses carry width 32.
-/

namespace IxVM.V05

open _root_.Ixon (GetM getU8 getTagN runGetExact)
open Ix (Claim ClaimContext CompileClaim CompilePolicy AssumptionTree
  RevealConstantInfo RevealMutConstInfo RevealConstructorInfo RevealRecursorRule)
open IxVM.V05.Ixon (getAddress)

namespace Claim

private def getBoolField : GetM Bool := do
  let v ← getU8
  if v == 0 then return false
  else if v == 1 then return true
  else throw s!"getBoolField: invalid {v}"

private def getDefKind : GetM Ix.DefKind := do
  match (← getU8) with
  | 0 => return .defn | 1 => return .opaq | 2 => return .thm
  | v => throw s!"getDefKind: invalid {v}"

private def getDefSafety : GetM Ix.DefinitionSafety := do
  match (← getU8) with
  | 0 => return .unsaf | 1 => return .safe | 2 => return .part
  | v => throw s!"getDefSafety: invalid {v}"

private def getQuotKind : GetM Ix.QuotKind := do
  match (← getU8) with
  | 0 => return .type | 1 => return .ctor | 2 => return .lift | 3 => return .ind
  | v => throw s!"getQuotKind: invalid {v}"

private def getDefAsserts : GetM _root_.Ixon.DefAsserts := do
  let v ← getU8
  let ext ← _root_.Ixon.getDefAssertsExt v
  match _root_.Ixon.DefAsserts.ofCodes? v ext with
  | some a => return a
  | none => throw s!"getDefAsserts: invalid {v} {ext}"

private def getTagN0Value : GetM UInt64 := return (← getTagN 0).value

private def getRevealFieldModes : GetM (Array _root_.Ixon.FieldMode) := do
  let count ← getTagN0Value
  let st ← get
  if count.toNat > st.bytes.size - st.idx then
    throw "getRevealFieldModes: count exceeds remaining bytes"
  let mut modes := #[]
  for _ in [:count.toNat] do
    let b ← getU8
    match _root_.Ixon.FieldMode.ofCode? b with
    | some m => modes := modes.push m
    | none => throw s!"getRevealFieldModes: invalid field mode {b}"
  return modes

private def getOpt (mask : UInt64) (bit : UInt64) (read : GetM α) : GetM (Option α) :=
  if mask &&& bit != 0 then some <$> read else pure none

private def requireMask (mask : UInt64) (width : Nat) : GetM Unit :=
  unless mask.toNat < 2 ^ width do
    throw s!"claim: reveal mask {mask} sets bits beyond its {width} fields"

def getCompileClaim : GetM CompileClaim := do
  let env ← getAddress
  let roleTable ← match ← getU8 with
    | 0 => pure none
    | 1 => some <$> getAddress
    | t => throw s!"CompileClaim.get: invalid role table tag {t}"
  let target ← getAddress
  let policy ← CompilePolicy.get
  let abiArity ← getTagN0Value
  let elfHash ← getAddress
  return { env, roleTable, target, policy, abiArity, elfHash }

def getRevealConstructorInfo : GetM RevealConstructorInfo := do
  let mask := (← getTagN 0).value
  requireMask mask 7
  let isUnsafe ← getOpt mask 1 getBoolField
  let lvls ← getOpt mask 2 getTagN0Value
  let cidx ← getOpt mask 4 getTagN0Value
  let params ← getOpt mask 8 getTagN0Value
  let fields ← getOpt mask 16 getTagN0Value
  let typ ← getOpt mask 32 getAddress
  let fieldModes ← getOpt mask 64 getRevealFieldModes
  return ⟨isUnsafe, lvls, cidx, params, fields, typ, fieldModes⟩

def getRevealRecursorRule : GetM RevealRecursorRule := do
  let ruleIdx ← getTagN0Value
  let fields ← getTagN0Value
  let rhs ← getAddress
  return ⟨ruleIdx, fields, rhs⟩

private def getRules : GetM (Array RevealRecursorRule) := do
  let count ← getTagN0Value
  let mut rules := #[]
  for _ in [:count.toNat] do rules := rules.push (← getRevealRecursorRule)
  return rules

private def getCtors : GetM (Array (UInt64 × RevealConstructorInfo)) := do
  let count ← getTagN0Value
  let mut ctors := #[]
  for _ in [:count.toNat] do
    let idx ← getTagN0Value
    let info ← getRevealConstructorInfo
    ctors := ctors.push (idx, info)
  return ctors

def getRevealMutConstInfo : GetM RevealMutConstInfo := do
  let variant ← getU8
  let mask ← getTagN0Value
  requireMask mask (match variant with | 0 => 6 | 1 => 6 | 2 => 9 | _ => 64)
  match variant with
  | 0 => do
    let kind ← getOpt mask 1 getDefKind
    let safety ← getOpt mask 2 getDefSafety
    let lvls ← getOpt mask 4 getTagN0Value
    let typ ← getOpt mask 8 getAddress
    let value ← getOpt mask 16 getAddress
    let asserts ← getOpt mask 32 getDefAsserts
    return .defn kind safety lvls typ value asserts
  | 1 => do
    let isUnsafe ← getOpt mask 1 getBoolField
    let lvls ← getOpt mask 2 getTagN0Value
    let params ← getOpt mask 4 getTagN0Value
    let indices ← getOpt mask 8 getTagN0Value
    let typ ← getOpt mask 16 getAddress
    let ctors ← getOpt mask 32 getCtors
    return .indc isUnsafe lvls params indices typ ctors
  | 2 => do
    let k ← getOpt mask 1 getBoolField
    let isUnsafe ← getOpt mask 2 getBoolField
    let lvls ← getOpt mask 4 getTagN0Value
    let params ← getOpt mask 8 getTagN0Value
    let indices ← getOpt mask 16 getTagN0Value
    let motives ← getOpt mask 32 getTagN0Value
    let minors ← getOpt mask 64 getTagN0Value
    let typ ← getOpt mask 128 getAddress
    let rules ← getOpt mask 256 getRules
    return .recr k isUnsafe lvls params indices motives minors typ rules
  | v => throw s!"RevealMutConstInfo.get: invalid variant {v}"

def getRevealConstantInfo : GetM RevealConstantInfo := do
  let variant ← getU8
  let mask ← getTagN0Value
  requireMask mask (match variant with
    | 0 => 6 | 1 => 9 | 2 | 3 | 4 => 3 | 5 | 6 | 7 => 2 | 8 => 1 | _ => 64)
  match variant with
  | 0 => do
    let kind ← getOpt mask 1 getDefKind
    let safety ← getOpt mask 2 getDefSafety
    let lvls ← getOpt mask 4 getTagN0Value
    let typ ← getOpt mask 8 getAddress
    let value ← getOpt mask 16 getAddress
    let asserts ← getOpt mask 32 getDefAsserts
    return .defn kind safety lvls typ value asserts
  | 1 => do
    let k ← getOpt mask 1 getBoolField
    let isUnsafe ← getOpt mask 2 getBoolField
    let lvls ← getOpt mask 4 getTagN0Value
    let params ← getOpt mask 8 getTagN0Value
    let indices ← getOpt mask 16 getTagN0Value
    let motives ← getOpt mask 32 getTagN0Value
    let minors ← getOpt mask 64 getTagN0Value
    let typ ← getOpt mask 128 getAddress
    let rules ← getOpt mask 256 getRules
    return .recr k isUnsafe lvls params indices motives minors typ rules
  | 2 => do
    let isUnsafe ← getOpt mask 1 getBoolField
    let lvls ← getOpt mask 2 getTagN0Value
    let typ ← getOpt mask 4 getAddress
    return .axio isUnsafe lvls typ
  | 3 => do
    let kind ← getOpt mask 1 getQuotKind
    let lvls ← getOpt mask 2 getTagN0Value
    let typ ← getOpt mask 4 getAddress
    return .quot kind lvls typ
  | 4 => do
    let idx ← getOpt mask 1 getTagN0Value
    let cidx ← getOpt mask 2 getTagN0Value
    let block ← getOpt mask 4 getAddress
    return .cPrj idx cidx block
  | 5 => do
    let idx ← getOpt mask 1 getTagN0Value
    let block ← getOpt mask 2 getAddress
    return .rPrj idx block
  | 6 => do
    let idx ← getOpt mask 1 getTagN0Value
    let block ← getOpt mask 2 getAddress
    return .iPrj idx block
  | 7 => do
    let idx ← getOpt mask 1 getTagN0Value
    let block ← getOpt mask 2 getAddress
    return .dPrj idx block
  | 8 => do
    let components ← if mask &&& 1 != 0 then do
      let count ← getTagN0Value
      if count == 0 then throw "RevealConstantInfo.get: empty Muts requires mask 0"
      let mut comps : Array (UInt64 × RevealMutConstInfo) := #[]
      for _ in [:count.toNat] do
        let idx ← getTagN0Value
        let info ← getRevealMutConstInfo
        comps := comps.push (idx, info)
      pure comps
    else pure #[]
    return .muts components
  | v => throw s!"RevealConstantInfo.get: invalid variant {v}"

def getOptAddr : GetM (Option Address) := do
  let b ← getU8
  if b == 0x00 then return none
  else if b == 0x01 then return some (← getAddress)
  else throw s!"getOptAddr: invalid tag {b}"

def getContext : GetM ClaimContext := do
  let spec ← getAddress
  let binding ← getAddress
  let axioms ← getOptAddr
  return { spec, binding, axioms }

def getFlagOptAddr (present : Bool) : GetM (Option Address) :=
  if present then some <$> getAddress else pure none

def getElabPayload : GetM _root_.Ixon.ElabClaim := do
  let kindByte ← getU8
  let some kind := _root_.Ixon.ElabOutputKind.ofU8? kindByte
    | throw s!"ElabClaim.get: invalid output kind {kindByte}"
  let flags ← getU8
  if (flags &&& 0xE0) != 0 then
    throw s!"ElabClaim.get: reserved flag bits set in {flags}"
  let fullCompiler := (flags &&& _root_.Ixon.ElabClaim.FLAG_FULL_COMPILER) != 0
  if fullCompiler && (kind == .parseOnly || kind == .alphaEnv) then
    throw s!"ElabClaim.get: FLAG_FULL_COMPILER (0x10) is invalid for kind {repr kind}"
  let sourceAddr ← getAddress
  let outputAddr ← getAddress
  let importsAddr ← getFlagOptAddr ((flags &&& _root_.Ixon.ElabClaim.FLAG_HAS_IMPORTS) != 0)
  let syntaxAddr ← getFlagOptAddr ((flags &&& _root_.Ixon.ElabClaim.FLAG_HAS_SYNTAX) != 0)
  let exportsAddr ← getFlagOptAddr ((flags &&& _root_.Ixon.ElabClaim.FLAG_HAS_EXPORTS) != 0)
  return {
    kind
    seedPrelude := (flags &&& _root_.Ixon.ElabClaim.FLAG_SEED_PRELUDE) != 0
    fullCompiler
    sourceAddr
    outputAddr
    importsAddr
    syntaxAddr
    exportsAddr
  }

def getPayload (variant : UInt64) (validator : UInt8) : GetM Claim := do
  let assumed := validator == Ix.Claim.VALIDATOR_ERASED_LEAN_ASSUMED
  if variant == Ix.Claim.VARIANT_EVAL_CLAIM then
    let ctx ← getContext
    let input ← getAddress
    let output ← getAddress
    let asm ← getOptAddr
    return .eval ctx input output asm
  else if variant == Ix.Claim.VARIANT_CHECK_CLAIM then
    let ctx ← getContext
    let const ← getAddress
    let asm ← getOptAddr
    return .check { ctx with bindingAssumed := assumed } const asm
  else if variant == Ix.Claim.VARIANT_CHECK_ENV_CLAIM then
    let ctx ← getContext
    let root ← getAddress
    let asm ← getOptAddr
    let literalClass := validator == Ix.Claim.VALIDATOR_ERASED_LEAN_CLASS
    return .checkEnv { ctx with bindingAssumed := assumed, literalClass } root asm
  else if variant == Ix.Claim.VARIANT_REVEAL_CLAIM then
    return .reveal (← getAddress) (← getRevealConstantInfo) (← getOptAddr)
  else if variant == Ix.Claim.VARIANT_CONTAINS_CLAIM then
    return .contains (← getAddress) (← getAddress)
  else if variant == Ix.Claim.VARIANT_CATALOG_CLAIM then
    return .catalog (← getAddress)
  else if variant == Ix.Claim.VARIANT_BINDING_CLAIM then
    return .binding (← getAddress) (← getAddress)
  else if variant == Ix.Claim.VARIANT_COMPILE_CLAIM then
    return .compile (← getCompileClaim)
  else if variant == Ix.Claim.VARIANT_ELAB_CLAIM then
    return .elab (← getElabPayload)
  else
    throw s!"Claim.get: invalid claim variant {variant}"

def get : GetM Claim := do
  let tag ← getTagN 4
  if tag.flag != Ix.Claim.FLAG_CLAIM then
    throw s!"Claim.get: expected flag 0xE, got {tag.flag}"
  if tag.value == Ix.Claim.VARIANT_RESOURCE_CLAIM_RETIRED then
    throw s!"claim: variant {tag.value} (the resource claim) is retired"
  let validator ← Ix.Claim.getScope tag.value
  getPayload tag.value validator

/-- Exact legacy v0.5 32-byte claim decoder (`IxVM_A`). -/
def de (bytes : ByteArray) : Except String Claim := runGetExact get bytes

end Claim

namespace AssumptionTree

def getBody : Nat → GetM AssumptionTree
  | 0 => do
    let tag : UInt8 ← getU8
    if tag == Ix.AssumptionTree.BODY_LEAF then return .leaf (← getAddress)
    else if tag == Ix.AssumptionTree.BODY_PADDING then return .padding
    else if tag == Ix.AssumptionTree.BODY_NODE then
      throw s!"AssumptionTree.getBody: deeper than {Ix.AssumptionTree.maxDepth} levels"
    else throw s!"AssumptionTree.getBody: invalid body tag {tag.toNat}"
  | depth + 1 => do
    let tag : UInt8 ← getU8
    if tag == Ix.AssumptionTree.BODY_LEAF then return .leaf (← getAddress)
    else if tag == Ix.AssumptionTree.BODY_PADDING then return .padding
    else if tag == Ix.AssumptionTree.BODY_NODE then
      let l ← getBody depth
      let r ← getBody depth
      return .node l r
    else throw s!"AssumptionTree.getBody: invalid body tag {tag.toNat}"

def get : GetM AssumptionTree := do
  let tag ← getTagN 4
  if tag.flag != Ix.AssumptionTree.FLAG || tag.value != Ix.AssumptionTree.VARIANT then
    throw s!"AssumptionTree.get: expected header 0xE/2, got {tag.flag.toNat}/{tag.value}"
  getBody Ix.AssumptionTree.maxDepth

/-- Exact legacy v0.5 32-byte assumption tree decoder (`IxVM_A`). -/
def de (bytes : ByteArray) : Except String AssumptionTree := runGetExact get bytes

end AssumptionTree

end IxVM.V05
