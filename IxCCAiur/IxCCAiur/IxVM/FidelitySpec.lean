import IxCCAiur.IxVM.ConvRefs
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.VerifySemantics
import IxCCAiur.IxVM.ConditionalSound
import IxCCAiur.IxVM.PartitionGlue
import IxCK.Kernel.Key
import IxCK.Kernel.Env
import IxCK.Kernel.Units
import IxCK.Kernel.BasisA
import IxCK.Kernel.Rules.Annot
import IxCK.Kernel.Model.PartitionCoherence
import IxCK.Kernel.Model.Restrict

/-! # Standalone Advice-Free Plain Decoder & Draft Fidelity Specification

Defines the advice-free plain constant decoder, the leaf-level and aggregate-level fidelity
predicates, and the draft capstone statement definitions (`Prop`, with zero `sorry`) for
`IxCCAiur.IxVM.verify`.

## Contents
1. **Key classification and hint canonicalization:** `isModelAux` classifies derived
   `Key .anon` shapes (`auxKey` beyond top-level `.projFn` / `.projTable`), `eraseHint`
   normalizes definition reducibility hints to `.regular 0`, and `canonNoHint` / `CoherentEq`
   compare `ConstantInfo .anon` entries via `ConstantInfo.canonCoherent ∘ eraseHint`.
2. **Advice-free plain decoder (`plainConstsOf`):** Takes only the authenticated role table
   `rt : WRoleTable`, the constant trie `consts : ConstTrie`, the blob trie `blobs : BlobTrie`,
   and an address `a : DigestWords` — never `modelKeys`, `remapLarge`, `hints`, or `advice`.
   - `declToPlainConsts` drops the pre-annotation bit, normalizes definition hints to
     `.regular 0`, maps `.opaqueDecl` to `.axiomInfo` (matching kernel value erasure), and maps
     `.quotDecl` to `BasisKind.quotK.declsA`.
   - `plainSingleton` delegates to `wSingletonToDeclPre` (with `.regular 0`), plus a type-only
     `wSingletonToDeclPre` decode for `.thm` and non-unsafe `.opaq` records when the full value
     slot cannot be decoded (for example, `parseWConstantAssumedWithRefs`'s `value := .sort 0`
     placeholder when `c.univs = []`).
   - `plainIndMembers` decodes inductive type formers, constructors, and inline `.recr` members,
     resolving major-premise constructor keys fail-closed (`none` on missing/malformed entries,
     never `fallbackCtors`).
   - `plainStandaloneRec` and `plainRecFamily` decode standalone recursor records and
     pure-recursor `.muts` families fail-closed (never `fallbackCtors`).
   - `plainDefnMembers` decodes `.muts` definition blocks with hint `.regular 0`.
3. **Non-auxiliary key invariant (`plainConstsOf_refsNonAux`):** Proves every constant emitted
   by `plainConstsOf` (and by each helper) has non-auxiliary names and references (reusing
   `ConvRefs.wSingletonToDeclPre_refsNonAux` for singletons), hence references no model keys.
4. **Executed leaf run and anti-padding hashed pool (`LeafRun`, `leafRun?`, `leafHashedBytes`,
   `Blake3CollisionWitness`):** Packages the executed verifier run (calling the shipped
   `prepareCheckStore`, `prepareCheckEnvStore`, `prepareEvalStore`, the prefix of
   `verifyBindingStore`, `runCertifiedKernelTrie`, and `planInterleavedLoop` + `runSteps`) and
   enumerates only the byte arrays that `verify` actually hashes (`p.claim`, the authenticated
   role table, loaded `r.st.consts` records and their `.muts` projection encodings, loaded
   `r.st.blobs`, and Merkle nodes of the claim's authenticated `AssumptionTree`s).
5. **Fidelity predicates:** `Installs`, `PublicFidelity`, `LoadedEnvAuth`, `ClaimMatches`,
   `LeafBase`, `EnvExtCoherentNonModel`, `EvalMeaning`, and `BindingMeaning`.
6. **Draft capstone statements:** `VerifyLeafFidelityStmt` and `AggregateFidelityStmt`, encoded
   as `Prop` definitions with explicit universe parameters and no section `variable`s.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.FidelitySpec

open Ix.Kernel
open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify
open IxCCAiur.IxVM.WireLift
open IxCCAiur.IxVM.VerifySemantics
open IxCCAiur.IxVM.PartitionGlue

/-! ## Section 1: Key Classification & Hint Canonicalization -/

/-- True iff `k` is a model-family auxiliary key.

`Key .anon` has three constructors: `.id`, `.role`, and `.aux base d`. Of the 22 `Derived`
shapes (`IxCK/Kernel/Key.lean`), only `.projFn i` and `.projTable` directly attached to a
non-auxiliary base (`.id _` or `.role _`) belong to the checker's public structure-projection
interface. Every other derived key — `.model`, `.iota j`, `.projModel i`, `.projIota`, `.eta`,
`.unitlike`, `.impl`, `.tag`, `.auxFamily`, `.member k`, `.ctor j`, `.recursor`, `.pack j`,
`.unpack j`, `.unpackPack j`, `.packUnpack j`, `.congrPack j`, `.unpackAll`,
`.packUnpackAll`, `.implRec`, and any projection derived from an auxiliary base — is
classified as a model-family auxiliary key. -/
def isModelAux : Key .anon → Bool
  | .id _ | .role _ => false
  | .aux (.id _) (.projFn _) | .aux (.role _) (.projFn _) => false
  | .aux (.id _) .projTable | .aux (.role _) .projTable => false
  | .aux _ _ => true

theorem isModelAux_false_of_isAux_false {k : Key .anon} (h : k.isAux = false) :
    isModelAux k = false := by
  cases k with
  | id _ | role _ => rfl
  | aux _ _ => exact nomatch h

theorem isAux_of_isModelAux_true {k : Key .anon} (h : isModelAux k = true) :
    k.isAux = true := by
  cases k with
  | id _ | role _ => exact nomatch h
  | aux _ _ => rfl

@[simp] theorem isModelAux_model (k : Key .anon) :
    isModelAux (auxKey k .model) = true := by
  cases k <;> rfl

@[simp] theorem isModelAux_iota (k : Key .anon) (j : Nat) :
    isModelAux (auxKey (auxKey k .model) (.iota j)) = true := rfl

@[simp] theorem isModelAux_projModel (k : Key .anon) (i : Nat) :
    isModelAux (projModelName k i) = true := rfl

@[simp] theorem isModelAux_projIota (k : Key .anon) (i : Nat) :
    isModelAux (auxKey (projModelName k i) .projIota) = true := rfl

theorem isModelAux_projFn_of_nonAux {k : Key .anon} (h : k.isAux = false) (i : Nat) :
    isModelAux (projFnName k i) = false := by
  cases k with
  | id _ | role _ => rfl
  | aux _ _ => exact nomatch h

theorem isModelAux_projTable_of_nonAux {k : Key .anon} (h : k.isAux = false) :
    isModelAux (projTableName k) = false := by
  cases k with
  | id _ | role _ => rfl
  | aux _ _ => exact nomatch h

/-- Normalize definition reducibility hints (unauthenticated channel-3 advice) to the canonical
hint `.regular 0`. All other `ConstantInfo` constructors are unchanged. -/
def eraseHint : ConstantInfo .anon → ConstantInfo .anon
  | .defnInfo cv v _ => .defnInfo cv v (.regular 0)
  | ci => ci

@[simp] theorem eraseHint_name (ci : ConstantInfo .anon) :
    (eraseHint ci).name = ci.name := by
  cases ci <;> rfl

@[simp] theorem eraseHint_idemp (ci : ConstantInfo .anon) :
    eraseHint (eraseHint ci) = eraseHint ci := by
  cases ci <;> rfl

@[simp] theorem eraseHint_canonCoherent_comm (ci : ConstantInfo .anon) :
    eraseHint ci.canonCoherent = (eraseHint ci).canonCoherent := by
  cases ci <;> rfl

/-- Canonicalize a `ConstantInfo .anon` via `ConstantInfo.canonCoherent ∘ eraseHint`: normalizes
definition hints to `.regular 0`, erases theorem proof values to `.bvar 0`, and strips
semantically vacuous `guards` on non-`Prop` projection tables. -/
def canonNoHint : ConstantInfo .anon → ConstantInfo .anon :=
  ConstantInfo.canonCoherent ∘ eraseHint

@[simp] theorem canonNoHint_name (ci : ConstantInfo .anon) :
    (canonNoHint ci).name = ci.name := by
  simp [canonNoHint]

@[simp] theorem canonNoHint_idemp (ci : ConstantInfo .anon) :
    canonNoHint (canonNoHint ci) = canonNoHint ci := by
  simp [canonNoHint]

/-- Equality of two `ConstantInfo .anon` entries up to `ConstantInfo.canonCoherent ∘ eraseHint`. -/
def CoherentEq (c₁ c₂ : ConstantInfo .anon) : Prop :=
  canonNoHint c₁ = canonNoHint c₂

theorem coherentEq_refl (c : ConstantInfo .anon) : CoherentEq c c := rfl

theorem coherentEq_symm {c₁ c₂ : ConstantInfo .anon} (h : CoherentEq c₁ c₂) :
    CoherentEq c₂ c₁ := h.symm

theorem coherentEq_trans {c₁ c₂ c₃ : ConstantInfo .anon}
    (h₁ : CoherentEq c₁ c₂) (h₂ : CoherentEq c₂ c₃) : CoherentEq c₁ c₃ :=
  h₁.trans h₂

theorem coherentEq_of_eq {c₁ c₂ : ConstantInfo .anon} (h : c₁ = c₂) : CoherentEq c₁ c₂ :=
  congrArg canonNoHint h

/-! ## Section 2: Advice-Free Plain Decoder -/

/-- Lower a kernel `Declaration .anon` to the list of `ConstantInfo .anon` entries it declares:
- `.defnDecl` gets canonical hint `.regular 0`;
- `.opaqueDecl` drops its realizability witness and lowers to `.axiomInfo` (matching IxCK's
  kernel installation, `IxCK/Kernel/Env.lean`);
- `.quotDecl` maps to the pinned quotient basis package `BasisKind.quotK.declsA`;
- `.basisDecl` maps to `kind.declsA`;
- `.indDecl` emits its block members. -/
def declToPlainConsts : Declaration .anon → List (ConstantInfo .anon)
  | .axiomDecl cv => [.axiomInfo cv]
  | .defnDecl cv v _ => [.defnInfo cv v (.regular 0)]
  | .thmDecl cv v => [.thmInfo cv v]
  | .opaqueDecl cv _ => [.axiomInfo cv]
  | .basisDecl kind => kind.declsA
  | .indDecl block _ => block
  | .quotDecl _ _ => BasisKind.quotK.declsA

/-- Decode a singleton record (`.defn`, `.axio`, `.quot`) plainly via `wSingletonToDeclPre`
with canonical hint `.regular 0` and zero model-key overrides, dropping the `pre` flag.

When `c` is a `.thm` or non-unsafe `.opaq` parsed by `parseWConstantAssumedWithRefs`, the
unparsed value slot holds the placeholder `.sort 0`, which fails `wSingletonToDeclPre` when
`c.univs = []` (or when an unparsed proof body references an unloaded literal blob). Because
`Installs` ignores theorem values and `.opaqueDecl` lowers to `.axiomInfo`, those two kinds
decode the type slot alone via `wSingletonToDeclPre` on `.axio` if full decoding returns
`none`. -/
def plainSingleton (rt : WRoleTable) (blobs : BlobTrie) (a : DigestWords)
    (c : WConstant) : List (ConstantInfo .anon) :=
  match wSingletonToDeclPre rt a c (.regular 0) blobs with
  | some (d, _) => declToPlainConsts d
  | none =>
    match c.info with
    | .defn d =>
      let typOnly := { c with info := .axio { isUnsafe := false, lvls := d.lvls, typ := d.typ } }
      match d.kind with
      | .thm =>
        match wSingletonToDeclPre rt a typOnly (.regular 0) blobs with
        | some (.axiomDecl cv, _) => [.thmInfo cv (.bvar 0)]
        | _ => []
      | .opaq =>
        match d.safety with
        | .unsaf => []
        | .safe | .part =>
          match wSingletonToDeclPre rt a typOnly (.regular 0) blobs with
          | some (.axiomDecl cv, _) => [.axiomInfo cv]
          | _ => []
      | .defn => []
    | _ => []

/-- Resolve a recursor `r`'s major-premise inductive `(indLvls, ctorKeys)` strictly from
`consts`. Fails closed (`none`) whenever the major-premise head is absent, is not a loaded
`.iPrj`, does not point at a loaded `.muts` block, or indexes out of range / a non-`.indc`
member. Never substitutes `fallbackCtors`. -/
def majorIndLvlsAndCtors? (rt : WRoleTable) (consts : ConstTrie)
    (recC : WConstant) (r : WRec) : Option (Nat × List (Key .anon)) :=
  match wRecMajorIndAddr? recC r with
  | none => none
  | some majorIPrjAddr =>
    match constTrieLookup consts majorIPrjAddr with
    | none => none
    | some iPrjLC =>
      match iPrjLC.c.info with
      | .iPrj mPos mBlock =>
        match constTrieLookup consts mBlock with
        | none => none
        | some blkLC =>
          match blkLC.c.info with
          | .muts mMs =>
            match nthMutIndc? mPos mMs with
            | none => none
            | some mInd => some (mInd.lvls, wCtorKeys rt blake3PureWords mBlock mPos mInd.ctors)
          | _ => none
      | _ => none

/-- Fail-closed constructor keys of `r`'s major inductive (replaces all three `fallbackCtors`
branches of `ClaimVerify.ctorKeysOfRecMajor` with `none`). -/
def ctorKeysOfRecMajor? (rt : WRoleTable) (consts : ConstTrie)
    (recC : WConstant) (r : WRec) : Option (List (Key .anon)) :=
  match majorIndLvlsAndCtors? rt consts recC r with
  | none => none
  | some (_, cKeys) => some cKeys

/-- Fail-closed constructor keys for an inline `.recr` member inside a `.muts` inductive block:
if the major-premise head is a sibling `.recur mPos _`, resolves `mPos` inside `ms`; otherwise
delegates to fail-closed `ctorKeysOfRecMajor?`. Never substitutes `fallbackCtors`. -/
def ctorKeysOfInlineRecMajor? (rt : WRoleTable) (consts : ConstTrie)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) (r : WRec) :
    Option (List (Key .anon)) :=
  let majorIdx := r.params + r.motives + r.minors + r.indices
  let uf := c.sharing.length + 1
  match wStripAllFuel c.sharing uf majorIdx r.typ with
  | none => none
  | some stripped =>
    match stripped with
    | .all dom _ =>
      match wAppHeadFuel c.sharing (64 + uf) dom with
      | .recur mPos _ =>
        match nthMutIndc? mPos ms with
        | none => none
        | some mInd => some (wCtorKeys rt blake3PureWords blockAddr mPos mInd.ctors)
      | _ => ctorKeysOfRecMajor? rt consts c r
    | _ => none

private def plainIndCollect (rt : WRoleTable) (blockAddr : DigestWords)
    (shareTree : IdxExprTree) (ctx : ConvCtx) :
    Nat → List WMutConst →
      Option (List (ConstantInfo .anon) × List (ConstantInfo .anon) × Nat)
  | _, [] => some ([], [], 0)
  | idx, .indc ind :: rest =>
    let iAddr := mutMemberProjAddr blake3PureWords blockAddr idx (.indc ind)
    let iKey := keyOfAddr rt iAddr
    match wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ind.typ with
    | none => none
    | some kty =>
      match convertWCtors rt blake3PureWords blockAddr idx shareTree ctx ind.ctors with
      | none => none
      | some ctorInfos =>
        match plainIndCollect rt blockAddr shareTree ctx (Nat.succ idx) rest with
        | none => none
        | some (restInds, restCtors, _) =>
          some (.indInfo ⟨iKey, levelParamsRange ind.lvls, kty⟩ {} :: restInds,
            ctorInfos ++ restCtors, ind.lvls)
  | idx, .recr _ :: rest => plainIndCollect rt blockAddr shareTree ctx (Nat.succ idx) rest
  | _, .defn _ :: _ => none

private def plainIndCollectRecs (rt : WRoleTable) (consts : ConstTrie) (blobs : BlobTrie)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) (indLvls : Nat)
    (refsTree : IdxDigestTree) (refKeysTree recurKeysTree : IdxKeyTree) :
    Nat → List WMutConst → Option (List (ConstantInfo .anon))
  | _, [] => some []
  | idx, .recr r :: rest =>
    let rAddr := mutMemberProjAddr blake3PureWords blockAddr idx (.recr r)
    let rKey := keyOfAddr rt rAddr
    match ctorKeysOfInlineRecMajor? rt consts blockAddr c ms r with
    | none => none
    | some cKeys =>
      match convertWRec rKey indLvls cKeys r c.sharing refsTree refKeysTree recurKeysTree
              c.univs blobs,
            plainIndCollectRecs rt consts blobs blockAddr c ms indLvls refsTree refKeysTree
              recurKeysTree (Nat.succ idx) rest with
      | some rInfo, some restRs => some (rInfo :: restRs)
      | _, _ => none
  | idx, .indc _ :: rest =>
    plainIndCollectRecs rt consts blobs blockAddr c ms indLvls refsTree refKeysTree
      recurKeysTree (Nat.succ idx) rest
  | _, .defn _ :: _ => none

/-- Plainly decode a `.muts` inductive block (type formers, constructors, and inline `.recr`
members, cut from `ClaimVerify.convertMutsIndBlock` with zero `modelKeys` and zero advice).
Fails closed (`[]`) if any `.defn` appears or if any inline `.recr` fails
`ctorKeysOfInlineRecMajor?` (never uses `fallbackCtors`). -/
def plainIndMembers (rt : WRoleTable) (consts : ConstTrie) (blobs : BlobTrie)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) :
    List (ConstantInfo .anon) :=
  match wMutConstsNoDefn ms with
  | false => []
  | true =>
    let refsTree := buildIdxDigestTree c.refs
    let refKeysTree := buildRefKeysTree rt c.refs
    let recurKeysTree := buildIdxKeyTree (mutRecurKeys rt blake3PureWords blockAddr 0 ms)
    let univsTree := buildIdxLevelTree (mapWUnivs c.univs)
    let ctx : ConvCtx := { refsTree, refKeysTree, recurKeysTree, univsTree, blobs }
    let shareTree : IdxExprTree :=
      match c.sharing with
      | [] => .empty
      | _ :: _ => buildSharingTreeAux ctx 0 .empty c.sharing
    match plainIndCollect rt blockAddr shareTree ctx 0 ms with
    | none => []
    | some (indInfos, ctorInfos, indLvls) =>
      match plainIndCollectRecs rt consts blobs blockAddr c ms indLvls refsTree refKeysTree
              recurKeysTree 0 ms with
      | none => []
      | some blockRecs => indInfos ++ ctorInfos ++ blockRecs

/-- Plainly decode a standalone `.recr` record (cut from `ClaimVerify.convertModelRecBlock`
with zero `modelKeys` and zero advice). Fails closed (`[]`) whenever `majorIndLvlsAndCtors?`
returns `none` (never uses `fallbackCtors`). -/
def plainStandaloneRec (rt : WRoleTable) (consts : ConstTrie) (blobs : BlobTrie)
    (a : DigestWords) (c : WConstant) (r : WRec) : List (ConstantInfo .anon) :=
  let rKey := keyOfAddr rt a
  let refsTree := buildIdxDigestTree c.refs
  let refKeysTree := buildRefKeysTree rt c.refs
  let recurKeysTree := idxKeyInsert .empty 0 rKey
  match majorIndLvlsAndCtors? rt consts c r with
  | none => []
  | some (indLvls, cKeys) =>
    match convertWRec rKey indLvls cKeys r c.sharing refsTree refKeysTree recurKeysTree
            c.univs blobs with
    | none => []
    | some rInfo => [rInfo]

private def firstMutsRecIndLvls? (rt : WRoleTable) (consts : ConstTrie) (c : WConstant) :
    List WMutConst → Option Nat
  | [] => none
  | .recr r :: rest =>
    match majorIndLvlsAndCtors? rt consts c r with
    | some (indLvls, _) => some indLvls
    | none => firstMutsRecIndLvls? rt consts c rest
  | _ :: rest => firstMutsRecIndLvls? rt consts c rest

private def plainRecFamilyGo (rt : WRoleTable) (consts : ConstTrie) (blobs : BlobTrie)
    (recBlock : DigestWords) (c : WConstant) (indLvls : Nat)
    (refsTree : IdxDigestTree) (refKeysTree recurKeysTree : IdxKeyTree) :
    Nat → List WMutConst → Option (List (ConstantInfo .anon))
  | _, [] => some []
  | j, .recr r :: rest =>
    let rAddr := mutMemberProjAddr blake3PureWords recBlock j (.recr r)
    let rKey := keyOfAddr rt rAddr
    match ctorKeysOfRecMajor? rt consts c r with
    | none => none
    | some cKeys =>
      match convertWRec rKey indLvls cKeys r c.sharing refsTree refKeysTree recurKeysTree
              c.univs blobs,
            plainRecFamilyGo rt consts blobs recBlock c indLvls refsTree refKeysTree
              recurKeysTree (Nat.succ j) rest with
      | some rInfo, some restRs => some (rInfo :: restRs)
      | _, _ => none
  | _, _ :: _ => none

/-- Plainly decode a pure-recursor `.muts` family record (cut from
`ClaimVerify.convertModelRecBlock` with zero `modelKeys` and zero advice). Reads the family's
shared `indLvls` from the first member whose major resolves in `consts` (matching
`ClaimVerify.buildAssumedMutsRecsCis` so nested auxiliary recursors inherit the primary block's
level count rather than a container's) and resolves each member's constructor keys fail-closed
via `ctorKeysOfRecMajor?` (never `fallbackCtors`). -/
def plainRecFamily (rt : WRoleTable) (consts : ConstTrie) (blobs : BlobTrie)
    (recBlock : DigestWords) (c : WConstant) (rms : List WMutConst) :
    List (ConstantInfo .anon) :=
  match firstMutsRecIndLvls? rt consts c rms with
  | none => []
  | some indLvls =>
    let refsTree := buildIdxDigestTree c.refs
    let refKeysTree := buildRefKeysTree rt c.refs
    let recurKeysTree := buildIdxKeyTree (mutRecurKeys rt blake3PureWords recBlock 0 rms)
    match plainRecFamilyGo rt consts blobs recBlock c indLvls refsTree refKeysTree
            recurKeysTree 0 rms with
    | none => []
    | some rs => rs

private def plainDefnMembersGo (rt : WRoleTable) (blockAddr : DigestWords)
    (rctx : RootConvCtx) : Nat → Nat → List WMutConst → Option (List (ConstantInfo .anon))
  | _, _, [] => some []
  | idx, rootOff, .defn d :: rest =>
    let mAddr := mutMemberProjAddr blake3PureWords blockAddr idx (.defn d)
    let mKey := keyOfAddr rt mAddr
    let rTyp := convertRootSlotCtx rctx rootOff d.typ
    let rVal := convertRootSlotCtx rctx (Nat.succ rootOff) d.value
    let cOpt : Option (List (ConstantInfo .anon)) :=
      match rTyp.toExpr? with
      | none => none
      | some tyE =>
        match rVal.toExpr? with
        | none => none
        | some valE =>
          match d.kind with
          | .defn =>
            match d.safety with
            | .safe => some (declToPlainConsts (.defnDecl ⟨mKey, levelParamsRange d.lvls, tyE⟩ valE (.regular 0)))
            | .unsaf | .part => none
          | .thm => some (declToPlainConsts (.thmDecl ⟨mKey, levelParamsRange d.lvls, tyE⟩ valE))
          | .opaq =>
            match d.safety with
            | .unsaf => none
            | .safe | .part => some (declToPlainConsts (.opaqueDecl ⟨mKey, levelParamsRange d.lvls, tyE⟩ valE))
    match cOpt with
    | none => none
    | some cs =>
      match plainDefnMembersGo rt blockAddr rctx (Nat.succ idx) (Nat.add rootOff 2) rest with
      | none => none
      | some restCs => some (cs ++ restCs)
  | _, _, _ :: _ => none

/-- Plainly decode a `.muts` definition block (cut from `ClaimVerify.convertMutsDefnBlock`
with zero `modelKeys`, canonical hint `.regular 0`, and the `pre` bit dropped). -/
def plainDefnMembers (rt : WRoleTable) (blobs : BlobTrie) (blockAddr : DigestWords)
    (c : WConstant) (ms : List WMutConst) : List (ConstantInfo .anon) :=
  let conv : ConvCtx :=
    { refsTree := buildIdxDigestTree c.refs
      refKeysTree := buildRefKeysTree rt c.refs
      recurKeysTree := buildIdxKeyTree (mutRecurKeys rt blake3PureWords blockAddr 0 ms)
      univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      blobs }
  let rctx := mkRootConvCtx conv c.binders false 0 c.sharing
  match plainDefnMembersGo rt blockAddr rctx 0 0 ms with
  | none => []
  | some cs => cs

/-- Every public constant defined by the record at `a` in `(consts, blobs)` under role table `rt`,
computed without `modelKeys`, `remapLarge`, `hints`, or `advice`. Uses `blake3PureWords` for
all `.muts` member and constructor projection addresses. -/
def plainConstsOf (rt : WRoleTable) (consts : ConstTrie) (blobs : BlobTrie)
    (a : DigestWords) : List (ConstantInfo .anon) :=
  match constTrieLookup consts a with
  | none => []
  | some lc =>
    match lc.c.info with
    | .defn _ | .axio _ | .quot _ => plainSingleton rt blobs a lc.c
    | .recr r => plainStandaloneRec rt consts blobs a lc.c r
    | .muts ms =>
      match mutsHasIndc ms, mutsAllRecr ms with
      | true, _ => plainIndMembers rt consts blobs a lc.c ms
      | false, true => plainRecFamily rt consts blobs a lc.c ms
      | false, false => plainDefnMembers rt blobs a lc.c ms
    | .iPrj .. | .cPrj .. | .rPrj .. | .dPrj .. => []

/-! ## Section 3: Non-Auxiliary & Non-Model Key Invariants -/

/-- Every constant key mentioned by a `ConstantInfo .anon` (its own name and every constant key
in its type, value, `etaCtor`, recursor rule constructors and right-hand sides, or projection
table) satisfies `K`, extending `Ix.Kernel.Expr.RefsIn` and `ConvRefs.DeclRefsIn`. -/
def ConstInfoRefsIn (K : Key .anon → Prop) : ConstantInfo .anon → Prop
  | .axiomInfo cv => K cv.name ∧ cv.type.RefsIn K
  | .defnInfo cv v _ => K cv.name ∧ cv.type.RefsIn K ∧ v.RefsIn K
  | .thmInfo cv v => K cv.name ∧ cv.type.RefsIn K ∧ v.RefsIn K
  | .indInfo cv caps =>
      K cv.name ∧ cv.type.RefsIn K ∧ ∀ ck, caps.etaCtor = some ck → K ck
  | .ctorInfo cv _ _ => K cv.name ∧ cv.type.RefsIn K
  | .recInfo cv _ _ rules =>
      K cv.name ∧ cv.type.RefsIn K ∧ ∀ r ∈ rules, K r.ctor ∧ r.rhs.RefsIn K
  | .projInfo tbl =>
      K (projTableName tbl.structName) ∧ K tbl.structName ∧ K tbl.ctor ∧
      ∀ b ∈ tbl.bodies.toList, b.RefsIn K

private theorem exprRefsIn_mono {K₁ K₂ : Key .anon → Prop} (himp : ∀ k, K₁ k → K₂ k) :
    ∀ {e : Expr .anon}, e.RefsIn K₁ → e.RefsIn K₂ := by
  intro e
  induction e with
  | bvar _ | fvar _ _ | sort _ | lit _ => intro h; exact h
  | const _ _ => intro h; exact himp _ h
  | app _ _ ihf iha => rintro ⟨hf, ha⟩; exact ⟨ihf hf, iha ha⟩
  | lam _ _ _ iht ihb => rintro ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | forallE _ _ _ iht ihb => rintro ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | letE _ _ _ _ iht ihv ihb => rintro ⟨ht, hv, hb⟩; exact ⟨iht ht, ihv hv, ihb hb⟩
  | proj _ _ _ ihe => intro h; exact ihe h

theorem constInfoRefsIn_mono {K₁ K₂ : Key .anon → Prop} (himp : ∀ k, K₁ k → K₂ k) :
    ∀ {ci : ConstantInfo .anon}, ConstInfoRefsIn K₁ ci → ConstInfoRefsIn K₂ ci
  | .axiomInfo _, ⟨hn, ht⟩ => ⟨himp _ hn, exprRefsIn_mono himp ht⟩
  | .defnInfo _ _ _, ⟨hn, ht, hv⟩ =>
      ⟨himp _ hn, exprRefsIn_mono himp ht, exprRefsIn_mono himp hv⟩
  | .thmInfo _ _, ⟨hn, ht, hv⟩ =>
      ⟨himp _ hn, exprRefsIn_mono himp ht, exprRefsIn_mono himp hv⟩
  | .indInfo _ _, ⟨hn, ht, he⟩ =>
      ⟨himp _ hn, exprRefsIn_mono himp ht, fun ck hck => himp ck (he ck hck)⟩
  | .ctorInfo _ _ _, ⟨hn, ht⟩ => ⟨himp _ hn, exprRefsIn_mono himp ht⟩
  | .recInfo _ _ _ _, ⟨hn, ht, hr⟩ =>
      ⟨himp _ hn, exprRefsIn_mono himp ht, fun r hrm =>
        let ⟨hc, hre⟩ := hr r hrm; ⟨himp _ hc, exprRefsIn_mono himp hre⟩⟩
  | .projInfo _, ⟨hp, hs, hc, hb⟩ =>
      ⟨himp _ hp, himp _ hs, himp _ hc, fun b hbm => exprRefsIn_mono himp (hb b hbm)⟩

theorem constInfoRefsIn_name {K : Key .anon → Prop} {ci : ConstantInfo .anon}
    (h : ConstInfoRefsIn K ci) : K ci.name := by
  cases ci <;> exact h.1

private theorem keyOfAddr_isAux_false (rt : WRoleTable) (a : DigestWords) :
    (keyOfAddr rt a).isAux = false := by
  unfold keyOfAddr; cases lookupRoleByAddr rt a <;> rfl

private theorem keyTreeAll_buildRefKeysTree {K : Key .anon → Prop} (rt : WRoleTable)
    (refs : List DigestWords) (hr : ∀ r ∈ refs, K (keyOfAddr rt r)) :
    ConvRefs.KeyTreeAll K (buildRefKeysTree rt refs) :=
  ConvRefs.keyTreeAll_buildRefKeysTreeAux rt 0 refs trivial hr

private theorem keyTreeAll_buildIdxKeyTreeAux {K : Key .anon → Prop} :
    ∀ (q : Nat) {acc : IdxKeyTree} (ks : List (Key .anon)),
      ConvRefs.KeyTreeAll K acc → (∀ k ∈ ks, K k) →
      ConvRefs.KeyTreeAll K (buildIdxKeyTreeAux q acc ks)
  | _, _, [], hacc, _ => hacc
  | q, _, [k0], hacc, hk => by
    simp only [buildIdxKeyTreeAux]
    exact ConvRefs.keyTreeAll_blockInsert 17 q hacc
      (ConvRefs.key4All_mk (fun _ h => by cases h; exact hk k0 (by simp))
        (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h))
  | q, _, [k0, k1], hacc, hk => by
    simp only [buildIdxKeyTreeAux]
    exact ConvRefs.keyTreeAll_blockInsert 17 q hacc
      (ConvRefs.key4All_mk (fun _ h => by cases h; exact hk k0 (by simp))
        (fun _ h => by cases h; exact hk k1 (by simp))
        (fun _ h => nomatch h) (fun _ h => nomatch h))
  | q, _, [k0, k1, k2], hacc, hk => by
    simp only [buildIdxKeyTreeAux]
    exact ConvRefs.keyTreeAll_blockInsert 17 q hacc
      (ConvRefs.key4All_mk (fun _ h => by cases h; exact hk k0 (by simp))
        (fun _ h => by cases h; exact hk k1 (by simp))
        (fun _ h => by cases h; exact hk k2 (by simp))
        (fun _ h => nomatch h))
  | q, _, k0 :: k1 :: k2 :: k3 :: rest, hacc, hk => by
    simp only [buildIdxKeyTreeAux]
    exact keyTreeAll_buildIdxKeyTreeAux (Nat.succ q) rest
      (ConvRefs.keyTreeAll_blockInsert 17 q hacc
        (ConvRefs.key4All_mk (fun _ h => by cases h; exact hk k0 (by simp))
          (fun _ h => by cases h; exact hk k1 (by simp))
          (fun _ h => by cases h; exact hk k2 (by simp))
          (fun _ h => by cases h; exact hk k3 (by simp))))
      (fun k hkm => hk k (by simp [hkm]))

private theorem keyTreeAll_buildIdxKeyTree {K : Key .anon → Prop} (ks : List (Key .anon))
    (hk : ∀ k ∈ ks, K k) : ConvRefs.KeyTreeAll K (buildIdxKeyTree ks) :=
  keyTreeAll_buildIdxKeyTreeAux 0 ks trivial hk

private theorem mutRecurKeys_nonAux (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) :
    ∀ (idx : Nat) (ms : List WMutConst) (k : Key .anon),
      k ∈ mutRecurKeys rt hashWordsFn blockAddr idx ms → k.isAux = false
  | _, [], _, h => nomatch h
  | idx, m :: ms, k, h => by
    simp only [mutRecurKeys, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact keyOfAddr_isAux_false rt _
    · exact mutRecurKeys_nonAux rt hashWordsFn blockAddr (Nat.succ idx) ms k hrest

private theorem wCtorKeys_nonAux (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (mBlock : DigestWords) (mPos : Nat) :
    ∀ (ctors : List WCtor) (k : Key .anon),
      k ∈ wCtorKeys rt hashWordsFn mBlock mPos ctors → k.isAux = false
  | [], _, h => nomatch h
  | ct :: rest, k, h => by
    simp only [wCtorKeys, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact keyOfAddr_isAux_false rt _
    · exact wCtorKeys_nonAux rt hashWordsFn mBlock mPos rest k hrest

private theorem majorIndLvlsAndCtors?_nonAux {rt : WRoleTable} {consts : ConstTrie}
    {recC : WConstant} {r : WRec} {indLvls : Nat} {cKeys : List (Key .anon)}
    (h : majorIndLvlsAndCtors? rt consts recC r = some (indLvls, cKeys)) :
    ∀ k ∈ cKeys, k.isAux = false := by
  unfold majorIndLvlsAndCtors? at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact wCtorKeys_nonAux rt blake3PureWords _ _ _)

private theorem ctorKeysOfRecMajor?_nonAux {rt : WRoleTable} {consts : ConstTrie}
    {recC : WConstant} {r : WRec} {cKeys : List (Key .anon)}
    (h : ctorKeysOfRecMajor? rt consts recC r = some cKeys) :
    ∀ k ∈ cKeys, k.isAux = false := by
  unfold ctorKeysOfRecMajor? at h
  cases hm : majorIndLvlsAndCtors? rt consts recC r with
  | none => rw [hm] at h; exact nomatch h
  | some pr =>
    rw [hm] at h; cases h
    exact majorIndLvlsAndCtors?_nonAux hm

private theorem ctorKeysOfInlineRecMajor?_nonAux {rt : WRoleTable} {consts : ConstTrie}
    {blockAddr : DigestWords} {c : WConstant} {ms : List WMutConst} {r : WRec}
    {cKeys : List (Key .anon)}
    (h : ctorKeysOfInlineRecMajor? rt consts blockAddr c ms r = some cKeys) :
    ∀ k ∈ cKeys, k.isAux = false := by
  unfold ctorKeysOfInlineRecMajor? at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact ctorKeysOfRecMajor?_nonAux h
    | (cases h; exact wCtorKeys_nonAux rt blake3PureWords blockAddr _ _)

private def exprRefsNonAuxB : Expr .anon → Bool
  | .bvar _ | .fvar _ _ | .sort _ | .lit _ => true
  | .const n _ => !n.isAux
  | .app f a => exprRefsNonAuxB f && exprRefsNonAuxB a
  | .lam t b _ | .forallE t b _ => exprRefsNonAuxB t && exprRefsNonAuxB b
  | .letE t v b _ => exprRefsNonAuxB t && exprRefsNonAuxB v && exprRefsNonAuxB b
  | .proj _ _ e => exprRefsNonAuxB e

private theorem exprRefsIn_of_nonAuxB : ∀ {e : Expr .anon},
    exprRefsNonAuxB e = true → e.RefsIn (fun k => k.isAux = false) := by
  intro e
  induction e with
  | bvar _ | fvar _ _ | sort _ | lit _ => intro _; trivial
  | const _ _ => intro h; simpa [exprRefsNonAuxB, Expr.RefsIn] using h
  | app _ _ ihf iha =>
    intro h; simp only [exprRefsNonAuxB, Bool.and_eq_true] at h
    exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ _ iht ihb =>
    intro h; simp only [exprRefsNonAuxB, Bool.and_eq_true] at h
    exact ⟨iht h.1, ihb h.2⟩
  | forallE _ _ _ iht ihb =>
    intro h; simp only [exprRefsNonAuxB, Bool.and_eq_true] at h
    exact ⟨iht h.1, ihb h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [exprRefsNonAuxB, Bool.and_eq_true] at h
    exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | proj _ _ _ ihe => intro h; exact ihe h

private def constInfoRefsNonAuxB : ConstantInfo .anon → Bool
  | .axiomInfo cv => !cv.name.isAux && exprRefsNonAuxB cv.type
  | .defnInfo cv v _ => !cv.name.isAux && exprRefsNonAuxB cv.type && exprRefsNonAuxB v
  | .thmInfo cv v => !cv.name.isAux && exprRefsNonAuxB cv.type && exprRefsNonAuxB v
  | .indInfo cv caps =>
      !cv.name.isAux && exprRefsNonAuxB cv.type &&
      (match caps.etaCtor with | none => true | some ck => !ck.isAux)
  | .ctorInfo cv _ _ => !cv.name.isAux && exprRefsNonAuxB cv.type
  | .recInfo cv _ _ rules =>
      !cv.name.isAux && exprRefsNonAuxB cv.type &&
      rules.all (fun r => !r.ctor.isAux && exprRefsNonAuxB r.rhs)
  | .projInfo tbl =>
      !(projTableName tbl.structName).isAux && !tbl.structName.isAux && !tbl.ctor.isAux &&
      tbl.bodies.toList.all exprRefsNonAuxB

private theorem constInfoRefsIn_of_nonAuxB {ci : ConstantInfo .anon}
    (h : constInfoRefsNonAuxB ci = true) :
    ConstInfoRefsIn (fun k => k.isAux = false) ci := by
  cases ci with
  | axiomInfo cv =>
    simp only [constInfoRefsNonAuxB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1, exprRefsIn_of_nonAuxB h.2⟩
  | defnInfo cv v _ =>
    simp only [constInfoRefsNonAuxB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1.1, exprRefsIn_of_nonAuxB h.1.2, exprRefsIn_of_nonAuxB h.2⟩
  | thmInfo cv v =>
    simp only [constInfoRefsNonAuxB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1.1, exprRefsIn_of_nonAuxB h.1.2, exprRefsIn_of_nonAuxB h.2⟩
  | indInfo cv caps =>
    simp only [constInfoRefsNonAuxB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1.1, exprRefsIn_of_nonAuxB h.1.2, fun ck hck => ?_⟩
    rw [hck] at h
    exact Bool.eq_false_of_not_eq_true (by simpa using h.2)
  | ctorInfo cv _ _ =>
    simp only [constInfoRefsNonAuxB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1, exprRefsIn_of_nonAuxB h.2⟩
  | recInfo cv _ _ rules =>
    simp only [constInfoRefsNonAuxB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    refine ⟨h.1.1, exprRefsIn_of_nonAuxB h.1.2, fun r hrm => ?_⟩
    have hr := h.2 r hrm
    exact ⟨hr.1, exprRefsIn_of_nonAuxB hr.2⟩
  | projInfo tbl =>
    simp only [constInfoRefsNonAuxB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun b hbm => exprRefsIn_of_nonAuxB (h.2 b hbm)⟩

theorem basisKind_declsA_refsNonAux (kind : BasisKind) :
    ∀ ci ∈ (kind.declsA (md := .anon)), ConstInfoRefsIn (fun k => k.isAux = false) ci := by
  have hall : ∀ k : BasisKind, (k.declsA (md := .anon)).all constInfoRefsNonAuxB = true := by
    intro k; cases k <;> decide
  intro ci hmem
  exact constInfoRefsIn_of_nonAuxB (List.all_eq_true.mp (hall kind) ci hmem)

private theorem wSingletonToDeclPre_ne_indDecl {rt : WRoleTable} {a : DigestWords}
    {c : WConstant} {hint : ReducibilityHint} {blobs : BlobTrie} {d : Declaration .anon}
    {pre : Bool} (h : wSingletonToDeclPre rt a c hint blobs = some (d, pre)) :
    ∀ block nP, d ≠ .indDecl block nP := by
  unfold wSingletonToDeclPre wSingletonToDeclPreWith at h
  dsimp only [addrModelLookup] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; intro _ _; nofun)

private theorem declToPlainConsts_refsNonAux {d : Declaration .anon}
    (hRef : ConvRefs.DeclRefsIn (fun k => k.isAux = false) d)
    (hNoInd : ∀ block nP, d ≠ .indDecl block nP) :
    ∀ ci ∈ declToPlainConsts d, ConstInfoRefsIn (fun k => k.isAux = false) ci := by
  cases d with
  | axiomDecl cv =>
    intro ci hci; simp only [declToPlainConsts, List.mem_singleton] at hci; subst hci
    exact hRef
  | defnDecl cv v _ =>
    intro ci hci; simp only [declToPlainConsts, List.mem_singleton] at hci; subst hci
    exact hRef
  | thmDecl cv v =>
    intro ci hci; simp only [declToPlainConsts, List.mem_singleton] at hci; subst hci
    exact hRef
  | opaqueDecl cv _ =>
    intro ci hci; simp only [declToPlainConsts, List.mem_singleton] at hci; subst hci
    exact ⟨hRef.1, hRef.2.1⟩
  | basisDecl kind => exact basisKind_declsA_refsNonAux kind
  | quotDecl _ _ => exact basisKind_declsA_refsNonAux .quotK
  | indDecl block nP => exact absurd rfl (hNoInd block nP)

/-- Every constant emitted by `plainSingleton` contains no auxiliary key (reusing
`ConvRefs.wSingletonToDeclPre_refsNonAux`). -/
theorem plainSingleton_refsNonAux {rt : WRoleTable} {blobs : BlobTrie} {a : DigestWords}
    {c : WConstant} {ci : ConstantInfo .anon} (h : ci ∈ plainSingleton rt blobs a c) :
    ConstInfoRefsIn (fun k => k.isAux = false) ci := by
  unfold plainSingleton at h
  cases hw : wSingletonToDeclPre rt a c (.regular 0) blobs with
  | some pr =>
    obtain ⟨d, pre⟩ := pr
    rw [hw] at h
    exact declToPlainConsts_refsNonAux (ConvRefs.wSingletonToDeclPre_refsNonAux hw)
      (wSingletonToDeclPre_ne_indDecl hw) ci h
  | none =>
    rw [hw] at h
    cases hc : c.info with
    | defn wd =>
      rw [hc] at h
      dsimp only at h
      set typOnly : WConstant :=
        { c with info := .axio { isUnsafe := false, lvls := wd.lvls, typ := wd.typ } }
      cases hwk : wd.kind with
      | thm =>
        rw [hwk] at h
        cases ht : wSingletonToDeclPre rt a typOnly (.regular 0) blobs with
        | some pr =>
          obtain ⟨d, pre⟩ := pr
          rw [ht] at h
          cases d with
          | axiomDecl cv =>
            simp only [List.mem_singleton] at h; subst h
            have hr := ConvRefs.wSingletonToDeclPre_refsNonAux ht
            exact ⟨hr.1, hr.2, trivial⟩
          | _ => exact nomatch h
        | none => rw [ht] at h; exact nomatch h
      | opaq =>
        rw [hwk] at h
        cases hws : wd.safety with
        | unsaf => rw [hws] at h; exact nomatch h
        | safe | part =>
          rw [hws] at h
          cases ht : wSingletonToDeclPre rt a typOnly (.regular 0) blobs with
          | some pr =>
            obtain ⟨d, pre⟩ := pr
            rw [ht] at h
            cases d with
            | axiomDecl cv =>
              simp only [List.mem_singleton] at h; subst h
              exact ConvRefs.wSingletonToDeclPre_refsNonAux ht
            | _ => exact nomatch h
          | none => rw [ht] at h; exact nomatch h
      | defn => rw [hwk] at h; exact nomatch h
    | _ => rw [hc] at h; exact nomatch h

private theorem convertWCtors_refsIn {K : Key .anon → Prop} {rt : WRoleTable}
    {hashWordsFn : ByteList → DigestWords} {blockAddr : DigestWords} {indIdx : Nat}
    {shareTree : IdxExprTree} {ctx : ConvCtx}
    (hAddr : ∀ a, K (keyOfAddr rt a))
    (hC : ConvRefs.CtxKeysIn K ctx)
    (hS : ConvRefs.ExprTreeAll (Expr.RefsIn K) shareTree) :
    ∀ {ctors : List WCtor} {pos : Nat} {cis : List (ConstantInfo .anon)},
      convertWCtors rt hashWordsFn blockAddr indIdx shareTree ctx ctors pos = some cis →
      ∀ ci ∈ cis, ConstInfoRefsIn K ci
  | [], _, _, h => by cases h; intro _ hm; exact nomatch hm
  | ct :: rest, pos, _, h => by
    unfold convertWCtors at h
    cases hbeq : Nat.beq ct.cidx pos with
    | false => rw [hbeq] at h; exact nomatch h
    | true =>
      rw [hbeq] at h; dsimp only at h
      cases hty : wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ct.typ with
      | none => rw [hty] at h; exact nomatch h
      | some kty =>
        rw [hty] at h; dsimp only at h
        cases hrest : convertWCtors rt hashWordsFn blockAddr indIdx shareTree ctx rest (Nat.succ pos) with
        | none => rw [hrest] at h; exact nomatch h
        | some restInfos =>
          rw [hrest] at h; cases h
          intro ci hci
          rcases List.mem_cons.mp hci with rfl | hmem
          · exact ⟨hAddr _, ConvRefs.wExprToKernelExprTreeFuel_refsIn hC hS _ _ _ hty⟩
          · exact convertWCtors_refsIn hAddr hC hS hrest ci hmem

private theorem convertWRecRules_refsIn {K : Key .anon → Prop} {shareTree : IdxExprTree}
    {ctx : ConvCtx}
    (hC : ConvRefs.CtxKeysIn K ctx)
    (hS : ConvRefs.ExprTreeAll (Expr.RefsIn K) shareTree) :
    ∀ {cKeys : List (Key .anon)} {rules : List WRecRule} {kRules : List (RecRule .anon)},
      (∀ ck ∈ cKeys, K ck) →
      convertWRecRules shareTree ctx cKeys rules = some kRules →
      ∀ rr ∈ kRules, K rr.ctor ∧ rr.rhs.RefsIn K
  | [], [], _, _, h => by cases h; intro _ hm; exact nomatch hm
  | [], _ :: _, _, _, h => by exact nomatch h
  | _ :: _, [], _, _, h => by exact nomatch h
  | ck :: cks, rr :: rrs, _, hck, h => by
    unfold convertWRecRules at h
    dsimp only at h
    cases hrhs : wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel rr.rhs with
    | none => rw [hrhs] at h; exact nomatch h
    | some krhs =>
      rw [hrhs] at h; dsimp only at h
      cases hrest : convertWRecRules shareTree ctx cks rrs with
      | none => rw [hrest] at h; exact nomatch h
      | some rest =>
        rw [hrest] at h; cases h
        intro r0 hr0
        rcases List.mem_cons.mp hr0 with rfl | hmem
        · exact ⟨hck ck List.mem_cons_self,
            ConvRefs.wExprToKernelExprTreeFuel_refsIn hC hS _ _ _ hrhs⟩
        · exact convertWRecRules_refsIn hC hS
            (fun k hk => hck k (List.mem_cons_of_mem ck hk)) hrest r0 hmem

private theorem convertWRec_refsIn {K : Key .anon → Prop} {recKey : Key .anon} {indLvls : Nat}
    {ctorKeys : List (Key .anon)} {r : WRec} {sharing : List WExpr}
    {refsTree : IdxDigestTree} {refKeysTree recurKeysTree : IdxKeyTree}
    {rawUnivs : List WUniv} {blobs : BlobTrie} {rInfo : ConstantInfo .anon}
    (hRec : K recKey) (hCtors : ∀ ck ∈ ctorKeys, K ck)
    (hRef : ConvRefs.KeyTreeAll K refKeysTree)
    (hRecur : ConvRefs.KeyTreeAll K recurKeysTree)
    (h : convertWRec recKey indLvls ctorKeys r sharing refsTree refKeysTree recurKeysTree
           rawUnivs blobs = some rInfo) :
    ConstInfoRefsIn K rInfo := by
  unfold convertWRec at h
  dsimp only at h
  let large := Nat.beq r.lvls (Nat.succ indLvls)
  let univsTree := buildIdxLevelTree (mapWUnivsRec large indLvls rawUnivs)
  let ctx : ConvCtx := { refsTree, refKeysTree, recurKeysTree, univsTree, blobs }
  have hC : ConvRefs.CtxKeysIn K ctx := ⟨hRef, hRecur⟩
  have hfinish : ∀ (st : IdxExprTree), ConvRefs.ExprTreeAll (Expr.RefsIn K) st →
      (match wExprToKernelExprTreeFuel st ctx wExprDepthFuel r.typ with
       | none => none
       | some kty =>
         match convertWRecRules st ctx ctorKeys r.rules with
         | none => none
         | some kRules =>
           some (.recInfo ⟨recKey, recLevelParams indLvls r.lvls, kty⟩
             (r.params + r.motives + r.minors + r.indices)
             (r.params + r.motives + r.minors) kRules)) = some rInfo →
      ConstInfoRefsIn K rInfo := by
    intro st hS hh
    cases hty : wExprToKernelExprTreeFuel st ctx wExprDepthFuel r.typ with
    | none => rw [hty] at hh; exact nomatch hh
    | some kty =>
      rw [hty] at hh; dsimp only at hh
      cases hrules : convertWRecRules st ctx ctorKeys r.rules with
      | none => rw [hrules] at hh; exact nomatch hh
      | some kRules =>
        rw [hrules] at hh; cases hh
        exact ⟨hRec, ConvRefs.wExprToKernelExprTreeFuel_refsIn hC hS _ _ _ hty,
          convertWRecRules_refsIn hC hS hCtors hrules⟩
  cases sharing with
  | nil => exact hfinish .empty trivial h
  | cons se rest =>
    exact hfinish (buildSharingTreeAux ctx 0 .empty (se :: rest))
      (ConvRefs.exprTreeAll_buildSharingTreeAux hC 0 _ trivial) h

private theorem plainIndCollect_refsNonAux {rt : WRoleTable} {blockAddr : DigestWords}
    {shareTree : IdxExprTree} {ctx : ConvCtx}
    (hC : ConvRefs.CtxKeysIn (fun k => k.isAux = false) ctx)
    (hS : ConvRefs.ExprTreeAll (Expr.RefsIn (fun k => k.isAux = false)) shareTree) :
    ∀ {idx : Nat} {ms : List WMutConst} {inds ctors : List (ConstantInfo .anon)} {lvls : Nat},
      plainIndCollect rt blockAddr shareTree ctx idx ms = some (inds, ctors, lvls) →
      (∀ ci ∈ inds, ConstInfoRefsIn (fun k => k.isAux = false) ci) ∧
      (∀ ci ∈ ctors, ConstInfoRefsIn (fun k => k.isAux = false) ci) := by
  intro idx ms
  induction ms generalizing idx with
  | nil =>
    intro inds ctors lvls h; cases h
    exact ⟨fun _ hm => (List.not_mem_nil hm).elim, fun _ hm => (List.not_mem_nil hm).elim⟩
  | cons m rest ih =>
    intro inds ctors lvls h
    cases m with
    | indc ind =>
      simp only [plainIndCollect] at h
      cases hty : wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ind.typ with
      | none => rw [hty] at h; exact nomatch h
      | some kty =>
        rw [hty] at h; dsimp only at h
        cases hct : convertWCtors rt blake3PureWords blockAddr idx shareTree ctx ind.ctors with
        | none => rw [hct] at h; exact nomatch h
        | some ctorInfos =>
          rw [hct] at h; dsimp only at h
          cases hr : plainIndCollect rt blockAddr shareTree ctx (Nat.succ idx) rest with
          | none => rw [hr] at h; exact nomatch h
          | some pr =>
            obtain ⟨restInds, restCtors, _⟩ := pr
            rw [hr] at h; cases h
            obtain ⟨ihI, ihC⟩ := ih hr
            refine ⟨fun ci hci => ?_, fun ci hci => ?_⟩
            · rcases List.mem_cons.mp hci with rfl | hmem
              · exact ⟨keyOfAddr_isAux_false rt _,
                  ConvRefs.wExprToKernelExprTreeFuel_refsIn hC hS _ _ _ hty,
                  fun _ hck => nomatch hck⟩
              · exact ihI ci hmem
            · rcases List.mem_append.mp hci with hmem | hmem
              · exact convertWCtors_refsIn (keyOfAddr_isAux_false rt) hC hS hct ci hmem
              · exact ihC ci hmem
    | recr _ => exact ih h
    | defn _ => exact nomatch h

private theorem plainIndCollectRecs_refsNonAux {rt : WRoleTable} {consts : ConstTrie}
    {blobs : BlobTrie} {blockAddr : DigestWords} {c : WConstant} {ms : List WMutConst}
    {indLvls : Nat} {refsTree : IdxDigestTree} {refKeysTree recurKeysTree : IdxKeyTree}
    (hRef : ConvRefs.KeyTreeAll (fun k => k.isAux = false) refKeysTree)
    (hRecur : ConvRefs.KeyTreeAll (fun k => k.isAux = false) recurKeysTree) :
    ∀ {idx : Nat} {cur : List WMutConst} {recs : List (ConstantInfo .anon)},
      plainIndCollectRecs rt consts blobs blockAddr c ms indLvls refsTree refKeysTree
        recurKeysTree idx cur = some recs →
      ∀ ci ∈ recs, ConstInfoRefsIn (fun k => k.isAux = false) ci := by
  intro idx cur
  induction cur generalizing idx with
  | nil => intro recs h; cases h; intro _ hm; exact nomatch hm
  | cons m rest ih =>
    intro recs h
    cases m with
    | recr r =>
      simp only [plainIndCollectRecs] at h
      cases hck : ctorKeysOfInlineRecMajor? rt consts blockAddr c ms r with
      | none => rw [hck] at h; exact nomatch h
      | some cKeys =>
        rw [hck] at h; dsimp only at h
        cases hwr : convertWRec (keyOfAddr rt (mutMemberProjAddr blake3PureWords blockAddr idx (.recr r)))
            indLvls cKeys r c.sharing refsTree refKeysTree recurKeysTree c.univs blobs with
        | none => rw [hwr] at h; exact nomatch h
        | some rInfo =>
          cases hr : plainIndCollectRecs rt consts blobs blockAddr c ms indLvls refsTree refKeysTree
              recurKeysTree (Nat.succ idx) rest with
          | none => rw [hwr, hr] at h; exact nomatch h
          | some restRs =>
            rw [hwr, hr] at h; cases h
            intro ci hci
            rcases List.mem_cons.mp hci with rfl | hmem
            · exact convertWRec_refsIn (keyOfAddr_isAux_false rt _)
                (ctorKeysOfInlineRecMajor?_nonAux hck) hRef hRecur hwr
            · exact ih hr ci hmem
    | indc _ => exact ih h
    | defn _ => exact nomatch h

/-- Every constant emitted by `plainIndMembers` (including inline `.recr` members) contains no
auxiliary key. -/
theorem plainIndMembers_refsNonAux {rt : WRoleTable} {consts : ConstTrie} {blobs : BlobTrie}
    {blockAddr : DigestWords} {c : WConstant} {ms : List WMutConst} {ci : ConstantInfo .anon}
    (h : ci ∈ plainIndMembers rt consts blobs blockAddr c ms) :
    ConstInfoRefsIn (fun k => k.isAux = false) ci := by
  unfold plainIndMembers at h
  cases hnd : wMutConstsNoDefn ms with
  | false => rw [hnd] at h; exact nomatch h
  | true =>
    rw [hnd] at h; dsimp only at h
    have hRef : ConvRefs.KeyTreeAll (fun k => k.isAux = false) (buildRefKeysTree rt c.refs) :=
      keyTreeAll_buildRefKeysTree rt c.refs (fun r _ => keyOfAddr_isAux_false rt r)
    have hRecur : ConvRefs.KeyTreeAll (fun k => k.isAux = false)
        (buildIdxKeyTree (mutRecurKeys rt blake3PureWords blockAddr 0 ms)) :=
      keyTreeAll_buildIdxKeyTree _ (mutRecurKeys_nonAux rt blake3PureWords blockAddr 0 ms)
    let ctx : ConvCtx :=
      { refsTree := buildIdxDigestTree c.refs
        refKeysTree := buildRefKeysTree rt c.refs
        recurKeysTree := buildIdxKeyTree (mutRecurKeys rt blake3PureWords blockAddr 0 ms)
        univsTree := buildIdxLevelTree (mapWUnivs c.univs)
        blobs }
    have hC : ConvRefs.CtxKeysIn (fun k => k.isAux = false) ctx := ⟨hRef, hRecur⟩
    have hS : ConvRefs.ExprTreeAll (Expr.RefsIn (fun k => k.isAux = false))
        (match c.sharing with | [] => .empty | _ :: _ => buildSharingTreeAux ctx 0 .empty c.sharing) := by
      cases c.sharing with
      | nil => trivial
      | cons _ _ => exact ConvRefs.exprTreeAll_buildSharingTreeAux hC 0 _ trivial
    cases hcol : plainIndCollect rt blockAddr
        (match c.sharing with | [] => .empty | _ :: _ => buildSharingTreeAux ctx 0 .empty c.sharing)
        ctx 0 ms with
    | none => rw [hcol] at h; exact nomatch h
    | some pr =>
      obtain ⟨inds, ctors, indLvls⟩ := pr
      rw [hcol] at h; dsimp only at h
      cases hrecs : plainIndCollectRecs rt consts blobs blockAddr c ms indLvls
          (buildIdxDigestTree c.refs) (buildRefKeysTree rt c.refs)
          (buildIdxKeyTree (mutRecurKeys rt blake3PureWords blockAddr 0 ms)) 0 ms with
      | none => rw [hrecs] at h; exact nomatch h
      | some blockRecs =>
        rw [hrecs] at h
        obtain ⟨hI, hCt⟩ := plainIndCollect_refsNonAux hC hS hcol
        rcases List.mem_append.mp h with h1 | h3
        · rcases List.mem_append.mp h1 with hI' | hCt'
          · exact hI ci hI'
          · exact hCt ci hCt'
        · exact plainIndCollectRecs_refsNonAux hRef hRecur hrecs ci h3

/-- Every constant emitted by `plainStandaloneRec` contains no auxiliary key. -/
theorem plainStandaloneRec_refsNonAux {rt : WRoleTable} {consts : ConstTrie} {blobs : BlobTrie}
    {a : DigestWords} {c : WConstant} {r : WRec} {ci : ConstantInfo .anon}
    (h : ci ∈ plainStandaloneRec rt consts blobs a c r) :
    ConstInfoRefsIn (fun k => k.isAux = false) ci := by
  unfold plainStandaloneRec at h
  dsimp only at h
  cases hm : majorIndLvlsAndCtors? rt consts c r with
  | none => rw [hm] at h; exact nomatch h
  | some pr =>
    obtain ⟨indLvls, cKeys⟩ := pr
    rw [hm] at h; dsimp only at h
    cases hwr : convertWRec (keyOfAddr rt a) indLvls cKeys r c.sharing
        (buildIdxDigestTree c.refs) (buildRefKeysTree rt c.refs)
        (idxKeyInsert .empty 0 (keyOfAddr rt a)) c.univs blobs with
    | none => rw [hwr] at h; exact nomatch h
    | some rInfo =>
      rw [hwr] at h
      simp only [List.mem_singleton] at h; subst h
      exact convertWRec_refsIn (keyOfAddr_isAux_false rt a)
        (majorIndLvlsAndCtors?_nonAux hm)
        (keyTreeAll_buildRefKeysTree rt c.refs (fun x _ => keyOfAddr_isAux_false rt x))
        (ConvRefs.keyTreeAll_insert (t := .empty) trivial 0 (keyOfAddr_isAux_false rt a))
        hwr

private theorem plainRecFamilyGo_refsNonAux {rt : WRoleTable} {consts : ConstTrie}
    {blobs : BlobTrie} {recBlock : DigestWords} {c : WConstant} {indLvls : Nat}
    {refsTree : IdxDigestTree} {refKeysTree recurKeysTree : IdxKeyTree}
    (hRef : ConvRefs.KeyTreeAll (fun k => k.isAux = false) refKeysTree)
    (hRecur : ConvRefs.KeyTreeAll (fun k => k.isAux = false) recurKeysTree) :
    ∀ {j : Nat} {rms : List WMutConst} {rs : List (ConstantInfo .anon)},
      plainRecFamilyGo rt consts blobs recBlock c indLvls refsTree refKeysTree recurKeysTree
        j rms = some rs →
      ∀ ci ∈ rs, ConstInfoRefsIn (fun k => k.isAux = false) ci
  | _, [], _, h => by cases h; intro _ hm; exact nomatch hm
  | j, .recr r :: rest, _, h => by
    simp only [plainRecFamilyGo] at h
    cases hck : ctorKeysOfRecMajor? rt consts c r with
    | none => rw [hck] at h; exact nomatch h
    | some cKeys =>
      rw [hck] at h; dsimp only at h
      cases hwr : convertWRec (keyOfAddr rt (mutMemberProjAddr blake3PureWords recBlock j (.recr r)))
          indLvls cKeys r c.sharing refsTree refKeysTree recurKeysTree c.univs blobs with
      | none => rw [hwr] at h; exact nomatch h
      | some rInfo =>
        cases hr : plainRecFamilyGo rt consts blobs recBlock c indLvls refsTree refKeysTree
            recurKeysTree (Nat.succ j) rest with
        | none => rw [hwr, hr] at h; exact nomatch h
        | some restRs =>
          rw [hwr, hr] at h; cases h
          intro ci hci
          rcases List.mem_cons.mp hci with rfl | hmem
          · exact convertWRec_refsIn (keyOfAddr_isAux_false rt _)
              (ctorKeysOfRecMajor?_nonAux hck) hRef hRecur hwr
          · exact plainRecFamilyGo_refsNonAux hRef hRecur hr ci hmem
  | _, .indc _ :: _, _, h | _, .defn _ :: _, _, h => nomatch h

/-- Every constant emitted by `plainRecFamily` contains no auxiliary key. -/
theorem plainRecFamily_refsNonAux {rt : WRoleTable} {consts : ConstTrie} {blobs : BlobTrie}
    {recBlock : DigestWords} {c : WConstant} {rms : List WMutConst} {ci : ConstantInfo .anon}
    (h : ci ∈ plainRecFamily rt consts blobs recBlock c rms) :
    ConstInfoRefsIn (fun k => k.isAux = false) ci := by
  unfold plainRecFamily at h
  cases hf : firstMutsRecIndLvls? rt consts c rms with
  | none => rw [hf] at h; exact nomatch h
  | some indLvls =>
    rw [hf] at h; dsimp only at h
    cases hgo : plainRecFamilyGo rt consts blobs recBlock c indLvls
        (buildIdxDigestTree c.refs) (buildRefKeysTree rt c.refs)
        (buildIdxKeyTree (mutRecurKeys rt blake3PureWords recBlock 0 rms)) 0 rms with
    | none => rw [hgo] at h; exact nomatch h
    | some rs =>
      rw [hgo] at h
      exact plainRecFamilyGo_refsNonAux
        (keyTreeAll_buildRefKeysTree rt c.refs (fun x _ => keyOfAddr_isAux_false rt x))
        (keyTreeAll_buildIdxKeyTree _ (mutRecurKeys_nonAux rt blake3PureWords recBlock 0 rms))
        hgo ci h

private theorem plainDefnMembersGo_refsNonAux {rt : WRoleTable} {blockAddr : DigestWords}
    {rctx : RootConvCtx}
    (hC : ConvRefs.CtxKeysIn (fun k => k.isAux = false) rctx.actx.conv)
    (hS : ConvRefs.ShareTreeAll (Expr.RefsIn (fun k => k.isAux = false)) rctx.actx.slots) :
    ∀ {idx rootOff : Nat} {ms : List WMutConst} {cs : List (ConstantInfo .anon)},
      plainDefnMembersGo rt blockAddr rctx idx rootOff ms = some cs →
      ∀ ci ∈ cs, ConstInfoRefsIn (fun k => k.isAux = false) ci
  | _, _, [], _, h => by cases h; intro _ hm; exact nomatch hm
  | idx, rootOff, .defn wd :: rest, _, h => by
    simp only [plainDefnMembersGo] at h
    cases ht : (convertRootSlotCtx rctx rootOff wd.typ).toExpr? with
    | none => rw [ht] at h; exact nomatch h
    | some tyE =>
      cases hv : (convertRootSlotCtx rctx (Nat.succ rootOff) wd.value).toExpr? with
      | none => rw [ht, hv] at h; exact nomatch h
      | some valE =>
        rw [ht, hv] at h; dsimp only at h
        have hTy := ConvRefs.convertRootSlotCtx_refsIn hC hS rootOff wd.typ ht
        have hVal := ConvRefs.convertRootSlotCtx_refsIn hC hS (Nat.succ rootOff) wd.value hv
        have hKey := keyOfAddr_isAux_false rt (mutMemberProjAddr blake3PureWords blockAddr idx (.defn wd))
        cases hwk : wd.kind with
        | defn =>
          rw [hwk] at h
          cases hws : wd.safety with
          | unsaf | part => rw [hws] at h; exact nomatch h
          | safe =>
            rw [hws] at h; dsimp only at h
            cases hr : plainDefnMembersGo rt blockAddr rctx (Nat.succ idx) (Nat.add rootOff 2) rest with
            | none => rw [hr] at h; exact nomatch h
            | some restCs =>
              rw [hr] at h; cases h
              intro ci hci
              simp only [declToPlainConsts, List.cons_append, List.nil_append, List.mem_cons] at hci
              rcases hci with rfl | hmem
              · exact ⟨hKey, hTy, hVal⟩
              · exact plainDefnMembersGo_refsNonAux hC hS hr ci hmem
        | thm =>
          rw [hwk] at h; dsimp only at h
          cases hr : plainDefnMembersGo rt blockAddr rctx (Nat.succ idx) (Nat.add rootOff 2) rest with
          | none => rw [hr] at h; exact nomatch h
          | some restCs =>
            rw [hr] at h; cases h
            intro ci hci
            simp only [declToPlainConsts, List.cons_append, List.nil_append, List.mem_cons] at hci
            rcases hci with rfl | hmem
            · exact ⟨hKey, hTy, hVal⟩
            · exact plainDefnMembersGo_refsNonAux hC hS hr ci hmem
        | opaq =>
          rw [hwk] at h
          cases hws : wd.safety with
          | unsaf => rw [hws] at h; exact nomatch h
          | safe | part =>
            rw [hws] at h; dsimp only at h
            cases hr : plainDefnMembersGo rt blockAddr rctx (Nat.succ idx) (Nat.add rootOff 2) rest with
            | none => rw [hr] at h; exact nomatch h
            | some restCs =>
              rw [hr] at h; cases h
              intro ci hci
              simp only [declToPlainConsts, List.cons_append, List.nil_append, List.mem_cons] at hci
              rcases hci with rfl | hmem
              · exact ⟨hKey, hTy⟩
              · exact plainDefnMembersGo_refsNonAux hC hS hr ci hmem
  | _, _, .indc _ :: _, _, h | _, _, .recr _ :: _, _, h => nomatch h

/-- Every constant emitted by `plainDefnMembers` contains no auxiliary key. -/
theorem plainDefnMembers_refsNonAux {rt : WRoleTable} {blobs : BlobTrie}
    {blockAddr : DigestWords} {c : WConstant} {ms : List WMutConst} {ci : ConstantInfo .anon}
    (h : ci ∈ plainDefnMembers rt blobs blockAddr c ms) :
    ConstInfoRefsIn (fun k => k.isAux = false) ci := by
  unfold plainDefnMembers at h
  dsimp only at h
  let conv : ConvCtx :=
    { refsTree := buildIdxDigestTree c.refs
      refKeysTree := buildRefKeysTree rt c.refs
      recurKeysTree := buildIdxKeyTree (mutRecurKeys rt blake3PureWords blockAddr 0 ms)
      univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      blobs }
  have hC : ConvRefs.CtxKeysIn (fun k => k.isAux = false) conv :=
    ⟨keyTreeAll_buildRefKeysTree rt c.refs (fun x _ => keyOfAddr_isAux_false rt x),
     keyTreeAll_buildIdxKeyTree _ (mutRecurKeys_nonAux rt blake3PureWords blockAddr 0 ms)⟩
  let rctx := mkRootConvCtx conv c.binders false 0 c.sharing
  have hCr : ConvRefs.CtxKeysIn (fun k => k.isAux = false) rctx.actx.conv := by
    exact hC
  have hSr : ConvRefs.ShareTreeAll (Expr.RefsIn (fun k => k.isAux = false)) rctx.actx.slots :=
    ConvRefs.shareTreeAll_mkRootConvCtx hC c.binders false 0 c.sharing
  cases hgo : plainDefnMembersGo rt blockAddr rctx 0 0 ms with
  | none => rw [hgo] at h; exact nomatch h
  | some cs =>
    rw [hgo] at h
    exact plainDefnMembersGo_refsNonAux hCr hSr hgo ci h

/-- **No auxiliary keys in plainly decoded constants:** every constant emitted by
`plainConstsOf` (across singletons, inductive blocks including inline recursors, standalone
recursors, recursor families, and mutual definition blocks) has a non-auxiliary name and
references only non-auxiliary keys. -/
theorem plainConstsOf_refsNonAux {rt : WRoleTable} {consts : ConstTrie} {blobs : BlobTrie}
    {a : DigestWords} {ci : ConstantInfo .anon}
    (h : ci ∈ plainConstsOf rt consts blobs a) :
    ConstInfoRefsIn (fun k => k.isAux = false) ci := by
  unfold plainConstsOf at h
  cases hlk : constTrieLookup consts a with
  | none => rw [hlk] at h; exact nomatch h
  | some lc =>
    rw [hlk] at h
    dsimp only at h
    cases hi : lc.c.info with
    | defn _ | axio _ | quot _ =>
      rw [hi] at h; exact plainSingleton_refsNonAux h
    | recr r =>
      rw [hi] at h; exact plainStandaloneRec_refsNonAux h
    | muts ms =>
      rw [hi] at h
      dsimp only at h
      cases hmi : mutsHasIndc ms with
      | true => rw [hmi] at h; exact plainIndMembers_refsNonAux h
      | false =>
        cases hmr : mutsAllRecr ms with
        | true => rw [hmi, hmr] at h; exact plainRecFamily_refsNonAux h
        | false => rw [hmi, hmr] at h; exact plainDefnMembers_refsNonAux h
    | iPrj _ _ | cPrj _ _ _ | rPrj _ _ | dPrj _ _ =>
      rw [hi] at h; exact nomatch h

/-- Corollary: no constant emitted by `plainConstsOf` mentions any model-family auxiliary key. -/
theorem plainConstsOf_refsNonModel {rt : WRoleTable} {consts : ConstTrie} {blobs : BlobTrie}
    {a : DigestWords} {ci : ConstantInfo .anon}
    (h : ci ∈ plainConstsOf rt consts blobs a) :
    ConstInfoRefsIn (fun k => isModelAux k = false) ci :=
  constInfoRefsIn_mono (fun _ => isModelAux_false_of_isAux_false) (plainConstsOf_refsNonAux h)

/-- Corollary: every constant emitted by `plainConstsOf` has a non-auxiliary name. -/
theorem plainConstsOf_name_isAux_false {rt : WRoleTable} {consts : ConstTrie} {blobs : BlobTrie}
    {a : DigestWords} {ci : ConstantInfo .anon}
    (h : ci ∈ plainConstsOf rt consts blobs a) : ci.name.isAux = false :=
  constInfoRefsIn_name (plainConstsOf_refsNonAux h)

/-! ## Section 4: Executed Leaf Run & Anti-Padding Hashed Pool -/

/-- The back half of `ClaimVerify.runInterleavedWith`: executes `execInterleavedFinalLoop`
from a fresh `FinalEnv` initialized with `prim` and `mkFinalTrie planned`, checking that the
slot counter reaches `planned.length`. -/
def runSteps (prim : PrimEnable) (ev : Evidences .anon) (planned : List (ConstantInfo .anon))
    (steps : List InterleavedStep) : Option (FinalEnv .anon × Env .anon) :=
  let ctx0 := mkFinalEnvWithPrim prim (mkFinalTrie planned) 0
  match execInterleavedFinalLoop ev (ctx0, 0, Env.empty) steps with
  | none => none
  | some (ctx', limit', env') =>
    match Nat.beq limit' planned.length with
    | true => some (ctx', env')
    | false => none

/-- The executed kernel run of a single kernel-kind leaf (`Check`, `CheckEnv`, `Eval`, or
`Binding`). `kind` and `validator` are the parsed header fields of the hash-checked claim. -/
structure LeafRun where
  kind      : ClaimKind
  validator : Nat
  rt        : WRoleTable
  st        : LoadedEnv
  seeds     : List DigestWords
  steps     : List InterleavedStep
  fin       : FinalEnv .anon
  env       : Env .anon

/-- All constants installed unchecked via `.assumed` steps during `r`. -/
def LeafRun.assumedConsts (r : LeafRun) : List (ConstantInfo .anon) :=
  r.steps.flatMap fun
    | .assumed cis => cis
    | .owned _ _ => []

/-- Prefix of `PureVerify.verifyBindingStore` up to `runCertifiedKernelTrie`. -/
def prepareBindingStore (s : Store) (validator : Nat) (payload : ByteList) :
    Option PreparedKernelClaim :=
  match Nat.beq validator 3 with
  | false => none
  | true =>
    let pSpec := parseAddrWords payload
    match pSpec.ok && digestWordsEq pSpec.addr specDigestWords with
    | false => none
    | true =>
      let pBind := parseAddrWords pSpec.rest
      match pBind.ok with
      | false => none
      | true =>
        match pBind.rest with
        | .cons _ _ => none
        | .nil =>
          match loadRoleTableStore s pBind.addr with
          | none => none
          | some rt =>
            match allRolesBoundB rt with
            | false => none
            | true =>
              let roleAddrs := bindingAddrs rt.bound
              let evAddrs := collectEvProofAddrs rt.evidence
              match collectStoreFuel s rt false false .empty .empty claimWalkFuel
                      (listAppendWorkItem (mkWorkItems false roleAddrs) (mkWorkItems false evAddrs))
                      .empty default with
              | none => none
              | some st =>
                match buildDeclsFromLoaded rt blake3PureWords st with
                | none => none
                | some (ds, ev, preOk) =>
                  some (.selfContained rt st (nonInertBindingAddrs rt.bound) ds ev preOk)

/-- Execute a `PreparedKernelClaim` via the exact kernel runner called by `PureVerify.verify`:
`runCertifiedKernelTrie` for `.selfContained` and `planInterleavedLoop` + `runSteps`
(matching `runInterleavedWith`) for `.compositional`. If the verifier later unifies its
drivers in `PureVerify.lean`, callers replace this helper with that executed entry point. -/
def execPreparedKernel (kind : ClaimKind) (validator : Nat) :
    PreparedKernelClaim → Option LeafRun
  | .selfContained rt st seeds ds ev preOk =>
    match runCertifiedKernelTrie preOk ev ds with
    | none => none
    | some (fin, env) =>
      some { kind, validator, rt, st, seeds, steps := [.owned ds preOk], fin, env }
  | .compositional rt st seeds =>
    let allow := validatorAllowsNativePrims validator
    let evRes := resolveEvEntries rt blake3PureWords st rt.evidence
    match planInterleavedLoop rt blake3PureWords st evRes.2 .empty
            { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
              natOps := true, natAssumed := allow } [] st.order with
    | none => none
    | some (planned, steps) =>
      let prim := match allow with
        | true => primEnableForPlan (mkFinalTrie planned) steps
        | false => PrimEnable.none
      match runSteps prim evRes.1 planned steps with
      | none => none
      | some (fin, env) => some { kind, validator, rt, st, seeds, steps, fin, env }

/-- Extract the executed `LeafRun` of a kernel-kind claim (`Check`, `CheckEnv`, `Eval`,
`Binding`) from `s` at claim digest `(d0..d7)`. Returns `none` for non-kernel kinds
(`Contains`, `Reveal`, `retired`, `unknown`) and whenever the verifier rejects. -/
def leafRun? (s : Store) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Option LeafRun :=
  match s.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => none
  | some claimBytes =>
    let hdr := parseClaimHeader claimBytes
    match hdr.ok with
    | false => none
    | true =>
      match hdr.kind with
      | .check =>
        match prepareCheckStore s hdr.validator hdr.rest with
        | none => none
        | some prep => execPreparedKernel .check hdr.validator prep
      | .checkEnv =>
        match prepareCheckEnvStore s hdr.validator hdr.rest with
        | none => none
        | some prep => execPreparedKernel .checkEnv hdr.validator prep
      | .eval =>
        match prepareEvalStore s hdr.validator hdr.rest with
        | none => none
        | some pe => execPreparedKernel .eval hdr.validator pe.kernel
      | .binding =>
        match prepareBindingStore s hdr.validator hdr.rest with
        | none => none
        | some prep => execPreparedKernel .binding hdr.validator prep
      | .contains | .reveal | .retired | .unknown => none

/-- Extend `X₀` idempotently with `r.env`'s constants in chronological (oldest-first) order
(first writer wins). Because `Env.consts` is stored newest-first, `r.env.consts.reverse` is
passed to `installIdempSpec` so constants are not installed in reverse chronological order. -/
def extendEnvWithRun (X₀ : Env .anon) (r : LeafRun) : Env .anon :=
  installIdempSpec X₀ r.env.consts.reverse

/-- Fold a list of leaf runs into a single environment (first writer wins, chronological order
within each leaf via `extendEnvWithRun`). -/
def aggrEnv (rs : List LeafRun) : Env .anon :=
  rs.foldl extendEnvWithRun Env.empty

private def constBucketEntries : ConstBucket → List (DigestWords × LoadedConst)
  | .nil => []
  | .cons k v rest => (k, v) :: constBucketEntries rest

/-- Enumerate all `(addr, LoadedConst)` entries stored in a `ConstTrie`. -/
def constTrieEntries : ConstTrie → List (DigestWords × LoadedConst)
  | .empty => []
  | .leaf k v => [(k, v)]
  | .branch c0 c1 c2 c3 =>
      constTrieEntries c0 ++ constTrieEntries c1 ++ constTrieEntries c2 ++ constTrieEntries c3
  | .bucket es => constBucketEntries es

private theorem constBucketLookup_mem {k : DigestWords} {v : LoadedConst} :
    ∀ {es : ConstBucket}, constBucketLookup k es = some v → (k, v) ∈ constBucketEntries es
  | .nil, h => nomatch h
  | .cons ek ev rest, h => by
    simp only [constBucketLookup] at h
    cases heq : digestWordsEq ek k with
    | true =>
      rw [heq] at h; cases h
      have hkeq := digestWordsEq_eq_true heq; subst hkeq
      exact List.mem_cons_self
    | false =>
      rw [heq] at h
      exact List.mem_cons_of_mem _ (constBucketLookup_mem h)

private theorem constTriePick_entries_sub (c : Nat) (t : ConstTrie) :
    ∀ e ∈ constTrieEntries (constTriePick c t), e ∈ constTrieEntries t := by
  cases t with
  | branch c0 c1 c2 c3 =>
    intro e he
    simp only [constTrieEntries, List.mem_append]
    match c with
    | 0 => exact Or.inl (Or.inl (Or.inl he))
    | 1 => exact Or.inl (Or.inl (Or.inr he))
    | 2 => exact Or.inl (Or.inr he)
    | _ + 3 => exact Or.inr he
  | _ => intro _ he; exact he

private theorem constTrieLookupAux_entries_sub (w0 : Nat) (t : ConstTrie) :
    ∀ e ∈ constTrieEntries (constTrieLookupAux w0 t), e ∈ constTrieEntries t := by
  unfold constTrieLookupAux
  dsimp only
  have hsub4 : ∀ e ∈ constTrieEntries
      (constTriePick (byteCrumbs4 (UInt8.ofNat w0)).c3
        (constTriePick (byteCrumbs4 (UInt8.ofNat w0)).c2
          (constTriePick (byteCrumbs4 (UInt8.ofNat w0)).c1
            (constTriePick (byteCrumbs4 (UInt8.ofNat w0)).c0 t)))),
      e ∈ constTrieEntries t :=
    fun e he => constTriePick_entries_sub _ _ e
      (constTriePick_entries_sub _ _ e
        (constTriePick_entries_sub _ _ e
          (constTriePick_entries_sub _ _ e he)))
  split
  · intro e he
    exact hsub4 e (constTriePick_entries_sub _ _ e (constTriePick_entries_sub _ _ e he))
  · exact hsub4

private theorem constTrieLookupLeaf_mem {t : ConstTrie} {k : DigestWords} {v : LoadedConst}
    (h : constTrieLookupLeaf t k = some v) : (k, v) ∈ constTrieEntries t := by
  cases t with
  | empty | branch _ _ _ _ => exact nomatch h
  | leaf ek ev =>
    simp only [constTrieLookupLeaf] at h
    cases heq : digestWordsEq ek k with
    | true =>
      rw [heq] at h; cases h
      have hkeq := digestWordsEq_eq_true heq; subst hkeq
      exact List.mem_cons_self
    | false => rw [heq] at h; exact nomatch h
  | bucket es => exact constBucketLookup_mem h

theorem mem_constTrieEntries_of_lookup {t : ConstTrie} {k : DigestWords} {v : LoadedConst}
    (h : constTrieLookup t k = some v) : (k, v) ∈ constTrieEntries t := by
  cases t with
  | empty => exact nomatch h
  | branch c0 c1 c2 c3 =>
    exact constTrieLookupAux_entries_sub k.w0 (.branch c0 c1 c2 c3) _
      (constTrieLookupLeaf_mem h)
  | leaf _ _ | bucket _ => exact constTrieLookupLeaf_mem h

private def blobBucketEntries : BlobBucket → List (DigestWords × ByteList)
  | .nil => []
  | .cons k v rest => (k, v) :: blobBucketEntries rest

/-- Enumerate all `(addr, ByteList)` entries stored in a `BlobTrie`. -/
def blobTrieEntries : BlobTrie → List (DigestWords × ByteList)
  | .empty => []
  | .leaf k v => [(k, v)]
  | .branch c0 c1 c2 c3 =>
      blobTrieEntries c0 ++ blobTrieEntries c1 ++ blobTrieEntries c2 ++ blobTrieEntries c3
  | .bucket es => blobBucketEntries es

private theorem blobBucketLookup_mem {k : DigestWords} {v : ByteList} :
    ∀ {es : BlobBucket}, blobBucketLookup k es = some v → (k, v) ∈ blobBucketEntries es
  | .nil, h => nomatch h
  | .cons ek ev rest, h => by
    simp only [blobBucketLookup] at h
    cases heq : digestWordsEq ek k with
    | true =>
      rw [heq] at h; cases h
      have hkeq := digestWordsEq_eq_true heq; subst hkeq
      exact List.mem_cons_self
    | false =>
      rw [heq] at h
      exact List.mem_cons_of_mem _ (blobBucketLookup_mem h)

private theorem blobTriePick_entries_sub (c : Nat) (t : BlobTrie) :
    ∀ e ∈ blobTrieEntries (blobTriePick c t), e ∈ blobTrieEntries t := by
  cases t with
  | branch c0 c1 c2 c3 =>
    intro e he
    simp only [blobTrieEntries, List.mem_append]
    match c with
    | 0 => exact Or.inl (Or.inl (Or.inl he))
    | 1 => exact Or.inl (Or.inl (Or.inr he))
    | 2 => exact Or.inl (Or.inr he)
    | _ + 3 => exact Or.inr he
  | _ => intro _ he; exact he

private theorem blobTrieLookupAux_entries_sub (w0 : Nat) (t : BlobTrie) :
    ∀ e ∈ blobTrieEntries (blobTrieLookupAux w0 t), e ∈ blobTrieEntries t := by
  unfold blobTrieLookupAux
  dsimp only
  have hsub4 : ∀ e ∈ blobTrieEntries
      (blobTriePick (byteCrumbs4 (UInt8.ofNat w0)).c3
        (blobTriePick (byteCrumbs4 (UInt8.ofNat w0)).c2
          (blobTriePick (byteCrumbs4 (UInt8.ofNat w0)).c1
            (blobTriePick (byteCrumbs4 (UInt8.ofNat w0)).c0 t)))),
      e ∈ blobTrieEntries t :=
    fun e he => blobTriePick_entries_sub _ _ e
      (blobTriePick_entries_sub _ _ e
        (blobTriePick_entries_sub _ _ e
          (blobTriePick_entries_sub _ _ e he)))
  split
  · intro e he
    exact hsub4 e (blobTriePick_entries_sub _ _ e (blobTriePick_entries_sub _ _ e he))
  · exact hsub4

private theorem blobTrieLookupLeaf_mem {t : BlobTrie} {k : DigestWords} {v : ByteList}
    (h : blobTrieLookupLeaf t k = some v) : (k, v) ∈ blobTrieEntries t := by
  cases t with
  | empty | branch _ _ _ _ => exact nomatch h
  | leaf ek ev =>
    simp only [blobTrieLookupLeaf] at h
    cases heq : digestWordsEq ek k with
    | true =>
      rw [heq] at h; cases h
      have hkeq := digestWordsEq_eq_true heq; subst hkeq
      exact List.mem_cons_self
    | false => rw [heq] at h; exact nomatch h
  | bucket es => exact blobBucketLookup_mem h

theorem mem_blobTrieEntries_of_lookup {t : BlobTrie} {k : DigestWords} {v : ByteList}
    (h : blobTrieLookup t k = some v) : (k, v) ∈ blobTrieEntries t := by
  cases t with
  | empty => exact nomatch h
  | branch c0 c1 c2 c3 =>
    exact blobTrieLookupAux_entries_sub k.w0 (.branch c0 c1 c2 c3) _
      (blobTrieLookupLeaf_mem h)
  | leaf _ _ | bucket _ => exact blobTrieLookupLeaf_mem h

/-- Extract the binding role-table address from a kernel-kind claim byte list. -/
def claimBindingAddr? (claim : ByteList) : Option DigestWords :=
  let hdr := parseClaimHeader claim
  if !hdr.ok then none
  else
    match hdr.kind with
    | .check | .checkEnv | .eval =>
      let pCtx := parseClaimContext hdr.rest
      if pCtx.ok then some pCtx.bindingAddr else none
    | .binding =>
      let pSpec := parseAddrWords hdr.rest
      if !(pSpec.ok && digestWordsEq pSpec.addr specDigestWords) then none
      else
        let pBind := parseAddrWords pSpec.rest
        if pBind.ok then some pBind.addr else none
    | .contains | .reveal | .retired | .unknown => none

private def trailingEvalRootAddr? (validator : Nat) (rest : ByteList) : List DigestWords :=
  if Nat.beq validator 10 || Nat.beq validator 11 then
    let pEval := parseAddrWords rest
    if pEval.ok then [pEval.addr] else []
  else []

/-- Extract all `AssumptionTree` root digests referenced by a kernel-kind claim (`axioms`,
`CheckEnv` root, `assumptions`, and validator `10`/`11` `eval_root`). -/
def claimTreeRoots (claim : ByteList) : List DigestWords :=
  let hdr := parseClaimHeader claim
  if !hdr.ok then []
  else
    match hdr.kind with
    | .check =>
      let pCtx := parseClaimContext hdr.rest
      if !pCtx.ok then []
      else
        let pTarget := parseAddrWords pCtx.rest
        if !pTarget.ok then []
        else
          let pAsm := parseOptAddrWords pTarget.rest
          if !pAsm.ok then []
          else
            (if pCtx.hasAxioms then [pCtx.axiomsAddr] else []) ++
            (if pAsm.hasAddr then [pAsm.addr] else []) ++
            trailingEvalRootAddr? hdr.validator pAsm.rest
    | .checkEnv =>
      let pCtx := parseClaimContext hdr.rest
      if !pCtx.ok then []
      else
        let pRoot := parseAddrWords pCtx.rest
        if !pRoot.ok then []
        else
          let pAsm := parseOptAddrWords pRoot.rest
          if !pAsm.ok then []
          else
            (if pCtx.hasAxioms then [pCtx.axiomsAddr] else []) ++
            [pRoot.addr] ++
            (if pAsm.hasAddr then [pAsm.addr] else []) ++
            trailingEvalRootAddr? hdr.validator pAsm.rest
    | .eval =>
      let pCtx := parseClaimContext hdr.rest
      if !pCtx.ok then []
      else
        let pIn := parseAddrWords pCtx.rest
        if !pIn.ok then []
        else
          let pOut := parseAddrWords pIn.rest
          if !pOut.ok then []
          else
            let pAsm := parseOptAddrWords pOut.rest
            if !pAsm.ok then []
            else
              (if pCtx.hasAxioms then [pCtx.axiomsAddr] else []) ++
              (if pAsm.hasAddr then [pAsm.addr] else [])
    | .binding | .contains | .reveal | .retired | .unknown => []

private def atreeHashedNodesAux : Nat → ByteList → Option (List ByteArray × DigestWords × ByteList)
  | 0, _ => none
  | fuel + 1, s =>
    match s with
    | .nil => none
    | .cons tag rest =>
      if Nat.beq tag 0 then
        let pA := parseAddrWords rest
        if !pA.ok then none
        else
          let pre := .cons 0 (digestWordsToByteList pA.addr)
          some ([byteArrayOfByteList pre], blake3PureWords pre, pA.rest)
      else if Nat.beq tag 1 then
        some ([], zeroDigestWords, rest)
      else if Nat.beq tag 2 then
        match atreeHashedNodesAux fuel rest with
        | none => none
        | some (nL, hL, rest1) =>
          match atreeHashedNodesAux fuel rest1 with
          | none => none
          | some (nR, hR, rest2) =>
            let pre := .cons 1 (prependDigestWords hL (digestWordsToByteList hR))
            some (byteArrayOfByteList pre :: (nL ++ nR), blake3PureWords pre, rest2)
      else none

/-- Collect the 33-byte leaf (`0x00 || addr32`) and 65-byte internal (`0x01 || l32 || r32`)
Merkle preimages hashed by `loadAssumptionTreeStore s root`. Returns `[]` if absent or
invalid. -/
def atreeHashedNodes (s : Store) (root : DigestWords) : List ByteArray :=
  match s.readTree root with
  | none => []
  | some raw =>
    match raw with
    | .cons 226 body =>
      match atreeHashedNodesAux wireParseFuel body with
      | some (nodes, h, .nil) => if digestWordsEq h root then nodes else []
      | _ => []
    | _ => []

/-- Collect all `.muts` member and constructor projection byte strings hashed by
`mutMemberProjAddr` / `mutCtorProjAddr` for a block at `blk`. -/
def mutsProjHashedBytes (blk : DigestWords) : Nat → List WMutConst → List ByteArray
  | _, [] => []
  | idx, .defn _ :: rest =>
      byteArrayOfByteList (serWProjConstant 7 idx none blk) ::
        mutsProjHashedBytes blk (Nat.succ idx) rest
  | idx, .indc ind :: rest =>
      byteArrayOfByteList (serWProjConstant 6 idx none blk) ::
        (ind.ctors.map (fun ct => byteArrayOfByteList (serWProjConstant 4 idx (some ct.cidx) blk)) ++
          mutsProjHashedBytes blk (Nat.succ idx) rest)
  | idx, .recr _ :: rest =>
      byteArrayOfByteList (serWProjConstant 5 idx none blk) ::
        mutsProjHashedBytes blk (Nat.succ idx) rest

/-- **Anti-padding verifier-hashed byte pool for one leaf run `(p, r)`:** contains only
1. `p.claim` (hashed by `Store.readClaim`),
2. the authenticated role-table bytes referenced by `p.claim` (hashed by `Store.readRole`),
3. the authenticated raw constant bytes loaded into `r.st.consts` (hashed by `Store.readConst`),
   plus the projection encodings `serWProjConstant` of loaded `.muts` blocks,
4. the authenticated blob bytes loaded into `r.st.blobs` (hashed by `Store.readBlob`), and
5. the 33- and 65-byte Merkle node preimages of the claim's authenticated `AssumptionTree`s.

Never includes `p.hints`, `p.advice`, or unread entries of `p.consts`, `p.blobs`, `p.roles`,
or `p.trees`. -/
def leafHashedBytes (p : VerifyParams) (r : LeafRun) : List ByteArray :=
  let s := p.index
  let claimB := byteArrayOfByteList p.claim
  let roleBs :=
    match claimBindingAddr? p.claim with
    | some bAddr =>
      match s.readRole bAddr with
      | some bs => [byteArrayOfByteList bs]
      | none => []
    | none => []
  let constEntries := constTrieEntries r.st.consts
  let constBs := constEntries.filterMap fun (a, _) =>
    (s.readConst a).map byteArrayOfByteList
  let projBs := constEntries.flatMap fun (a, lc) =>
    match lc.c.info with
    | .muts ms => mutsProjHashedBytes a 0 ms
    | _ => []
  let blobBs := (blobTrieEntries r.st.blobs).map fun (_, bs) => byteArrayOfByteList bs
  let treeBs := (claimTreeRoots p.claim).flatMap (atreeHashedNodes s)
  claimB :: (roleBs ++ constBs ++ projBs ++ blobBs ++ treeBs)

/-- Compute `leafHashedBytes p r` at the executed run `r` of `leafRun? p.index d`, falling back
to `[byteArrayOfByteList p.claim]` when `leafRun?` returns `none`. -/
def leafHashedBytesAt (p : VerifyParams) (d : DigestWords) : List ByteArray :=
  match leafRun? p.index d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 with
  | some r => leafHashedBytes p r
  | none => [byteArrayOfByteList p.claim]

theorem leafHashedBytes_hints_irrel (p : VerifyParams) (r : LeafRun)
    (hs : List (DigestWords × Nat)) :
    leafHashedBytes { p with hints := hs } r = leafHashedBytes p r := rfl

theorem leafHashedBytes_advice_irrel (p : VerifyParams) (r : LeafRun)
    (adv : List (DigestWords × ByteList)) :
    leafHashedBytes { p with advice := adv } r = leafHashedBytes p r := rfl

/-- The 32-byte all-zero `Address` (empty `AssumptionTree` Merkle root). -/
def zeroAddress : _root_.Address :=
  addressOfDigestWords zeroDigestWords

/-- Concrete witness that `_root_.Address.blake3Pure` fails to be binding on the finite pool
`tbl` (matching `IxCCAiur.Compression.Refine.AggrTreePinned.Blake3CollisionWitness` without
importing `IxCCAiur.Compression.Refine.*`): either two distinct byte arrays in `tbl` hash to
the same `_root_.Address.blake3Pure` digest (`RunHashedCollision tbl []`), or a 33- or 65-byte
Merkle preimage in `tbl` hashes to `zeroAddress`. -/
def Blake3CollisionWitness (tbl : List ByteArray) : Prop :=
  Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision tbl [] ∨
  ∃ a ∈ tbl, (a.size = 33 ∨ a.size = 65) ∧
    _root_.Address.blake3Pure a = zeroAddress

theorem not_blake3CollisionWitness_nil : ¬ Blake3CollisionWitness [] := by
  rintro (⟨a, ha, _⟩ | ⟨a, ha, _⟩) <;> exact nomatch ha

theorem blake3CollisionWitness_mono {tbl₁ tbl₂ : List ByteArray}
    (hsub : ∀ x ∈ tbl₁, x ∈ tbl₂) (h : Blake3CollisionWitness tbl₁) :
    Blake3CollisionWitness tbl₂ := by
  rcases h with hcol | ⟨a, ha, hsz, hz⟩
  · exact Or.inl (hcol.mono hsub (fun _ hy => (List.not_mem_nil hy).elim))
  · exact Or.inr ⟨a, hsub a ha, hsz, hz⟩

private theorem collision_of_blake3_ref {pool : List ByteArray} {raw : ByteList}
    {addr : DigestWords} {ref : ByteArray}
    (hmem : byteArrayOfByteList raw ∈ pool)
    (hraw : blake3PureWords raw = addr)
    (href : digestWordsOfAddress (_root_.Address.blake3Pure ref) = addr) :
    byteArrayOfByteList raw = ref ∨ Blake3CollisionWitness (ref :: pool) := by
  by_cases heq : byteArrayOfByteList raw = ref
  · exact Or.inl heq
  · refine Or.inr (Or.inl ⟨byteArrayOfByteList raw, List.mem_cons_of_mem ref hmem, ref, ?_, heq, ?_⟩)
    · exact List.mem_append_left [] List.mem_cons_self
    · exact addressBlake3_eq_of_blake3PureWords_eq
        (Blake3.Pure.hash ref).property (hraw.trans href.symm)

/-- Reference-bytes binding over the anti-padding hashed pool `leafHashedBytes p r`: matching
any external reference `ByteArray` by `_root_.Address.blake3Pure` against the claim, binding
role table, any loaded constant record in `r.st.consts`, or any loaded blob in `r.st.blobs`
yields either exact byte equality or a concrete `Blake3CollisionWitness` in
`ref :: leafHashedBytes p r`. -/
def HashedPoolBinding (p : VerifyParams) (d : DigestWords) (r : LeafRun) : Prop :=
  (∀ ref : ByteArray,
    digestWordsOfAddress (_root_.Address.blake3Pure ref) = d →
    byteArrayOfByteList p.claim = ref ∨
      Blake3CollisionWitness (ref :: leafHashedBytes p r)) ∧
  (∀ bAddr raw (ref : ByteArray),
    claimBindingAddr? p.claim = some bAddr →
    p.index.readRole bAddr = some raw →
    digestWordsOfAddress (_root_.Address.blake3Pure ref) = bAddr →
    byteArrayOfByteList raw = ref ∨
      Blake3CollisionWitness (ref :: leafHashedBytes p r)) ∧
  (∀ a raw (ref : ByteArray),
    constTrieLookup r.st.consts a ≠ none →
    p.index.readConst a = some raw →
    digestWordsOfAddress (_root_.Address.blake3Pure ref) = a →
    byteArrayOfByteList raw = ref ∨
      Blake3CollisionWitness (ref :: leafHashedBytes p r)) ∧
  (∀ a raw (ref : ByteArray),
    blobTrieLookup r.st.blobs a = some raw →
    digestWordsOfAddress (_root_.Address.blake3Pure ref) = a →
    byteArrayOfByteList raw = ref ∨
      Blake3CollisionWitness (ref :: leafHashedBytes p r))

/-! ## Section 5: Fidelity Predicates -/

/-- Structural kernel-installation relation between a canonicalized plainly decoded constant
and a canonicalized installed constant. -/
def InstallsRaw : ConstantInfo .anon → ConstantInfo .anon → Prop
  | .defnInfo cv v _, .defnInfo cv' v' _ =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      Rules.Annot 0 cv.type cv'.type ∧ Rules.Annot 0 v v'
  | .thmInfo cv _, .thmInfo cv' _ =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      Rules.Annot 0 cv.type cv'.type
  | .axiomInfo cv, .axiomInfo cv' =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      Rules.Annot 0 cv.type cv'.type
  | .indInfo cv _, .indInfo cv' _ =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      Rules.Annot 0 cv.type cv'.type
  | .ctorInfo cv nP nF, .ctorInfo cv' nP' nF' =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      nP' = nP ∧ nF' = nF ∧ Rules.Annot 0 cv.type cv'.type
  | .recInfo cv mI rP rules, .recInfo cv' mI' rP' rules' =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      mI' = mI ∧ rP' = rP ∧ Rules.Annot 0 cv.type cv'.type ∧
      List.Forall₂
        (fun r r' => r'.ctor = r.ctor ∧ r'.nfields = r.nfields ∧ Rules.Annot 0 r.rhs r'.rhs)
        rules rules'
  | _, _ => False

/-- `ci` is the kernel's installation of the plainly decoded constant `c₀`, compared after
applying `canonNoHint` (`ConstantInfo.canonCoherent ∘ eraseHint`).

Notes on exact fields:
- **Reducibility hints:** normalized to `.regular 0` by `eraseHint` (unauthenticated advice).
- **Theorem values:** dropped (and erased to `.bvar 0` by `canonCoherent`), because assumed
  theorems are parsed without proof bodies and IxCK never delta-unfolds theorems.
- **Opaque declarations:** `declToPlainConsts` lowers `.opaqueDecl cv _` to `.axiomInfo cv`,
  dropping the realizability witness just as IxCK's install does, so opaque records compare
  under the `.axiomInfo` arm.
- **Inductive `caps`:** install-computed from the block (`IndCaps .anon`) and unconstrained
  here; pinned instead by the kernel's `caps_ok` invariant and cross-leaf agreement.
- **Recursor rules:** compares `ctor`, `nfields`, and `rhs`. The remaining `RecRule` fields
  (`ctorParams`, `fire`, `k`, `eta`, `paramsBlind`) are install-computed in
  `IxCK/Kernel/Env.lean` from parse placeholders `0`/`.inert`/`false` and are not compared.
- **Projection tables:** `.projInfo` returns `False` because the plain decoder emits only
  non-auxiliary constants; projection tables reside at auxiliary keys `projTableName T`.
- **`Rules.Annot 0` vs `=`:** currently compares expression slots via `Rules.Annot 0` (the
  relational specification of `annotateFinal`, which attaches `PropWhen` tags, normalizes
  `.proj` structure names, and eliminates `let` via ζ-reduction). Note `Rules.Annot` does not
  yet include a constructor for elaborating `.proj` on a modeled structure into
  `projFnName T i`. If an annotation-free checker replaces `annotateFinal`, each
  `Rules.Annot 0 e e'` slot tightens to `e' = e` (or the corresponding relation if `let`
  reduction remains). -/
def Installs (c₀ ci : ConstantInfo .anon) : Prop :=
  InstallsRaw (canonNoHint c₀) (canonNoHint ci)

@[simp] theorem installs_canonNoHint_iff (c₀ ci : ConstantInfo .anon) :
    Installs (canonNoHint c₀) (canonNoHint ci) ↔ Installs c₀ ci := by
  simp [Installs]

/-- Every non-auxiliary constant installed in `r.env` is either one of the 19 pinned kernel
basis constants or the kernel installation of a constant plainly decoded from some hash-checked
record present in `r.st.consts` (quantifying over `constTrieLookup r.st.consts a ≠ none`, not
merely `a ∈ r.st.order`, so `recBlock` records stored in `r.st.consts` without being appended
to `r.st.order` are covered). -/
def PublicFidelity (r : LeafRun) : Prop :=
  ∀ k ci, r.env.find? k = some ci → k.isAux = false →
    PinnedBasis ci ∨
    ∃ a, constTrieLookup r.st.consts a ≠ none ∧
      ∃ c₀ ∈ plainConstsOf r.rt r.st.consts r.st.blobs a,
        c₀.name = k ∧ Installs c₀ ci

/-- Authentication and isolation invariant of a `LoadedEnv` valid across both self-contained
and compositional collector modes.

Unlike `VerifySemantics.LoadedEnvInv` — which additionally enforces `st.assumedSet = .empty`
and strict `ConstTrieAuthStrict` (every constant parsed via `parseWConstantWithRefs`) —
`LoadedEnvAuth` allows behind-frontier assumed `.thm`/`.opaq` records parsed via
`parseWConstantAssumedWithRefs` (`PartitionGlue.ConstTrieAuthBoth`). For self-contained leaves
(`hasAsm = false` or `Binding`), `ClaimMatches` also exposes full `VerifySemantics.LoadedEnvInv`. -/
structure LoadedEnvAuth (s : Store) (st : LoadedEnv) : Prop where
  consts              : ConstTrieAuthBoth s st.consts
  blobs               : BlobTrieAuthStrict s st.blobs
  modelKeysAux        : ModelKeysOnlyAux st.modelKeys
  modelKeysNoAdv      : s.advice = .empty → st.modelKeys = .empty
  modelKeysFromAdvice : ModelKeysFromAdviceStore s st.modelKeys

theorem loadedEnvInv_toAuth {s : Store} {st : LoadedEnv} (h : LoadedEnvInv s st) :
    LoadedEnvAuth s st where
  consts addr lc hlk := by
    obtain ⟨raw, pc, hrc, hp, hceq⟩ := h.consts addr lc hlk
    exact ⟨raw, pc, hrc, hceq.symm, Or.inl hp⟩
  blobs := h.blobs
  modelKeysAux := h.modelKeysAux
  modelKeysNoAdv := h.modelKeysNoAdv
  modelKeysFromAdvice := h.modelKeysFromAdvice

theorem hashedPoolBinding_of_run {p : VerifyParams} {d : DigestWords} {r : LeafRun}
    (hclaim : blake3PureWords p.claim = d)
    (hauth : LoadedEnvAuth p.index r.st) :
    HashedPoolBinding p d r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ref href
    exact collision_of_blake3_ref List.mem_cons_self hclaim href
  · intro bAddr raw ref hb hr href
    have hraw := (readAuth_sound hr).2
    refine collision_of_blake3_ref ?_ hraw href
    unfold leafHashedBytes
    dsimp only
    rw [hb]; dsimp only; rw [hr]
    exact List.mem_cons_of_mem _ (by simp)
  · intro a raw ref hne hr href
    cases hlk : constTrieLookup r.st.consts a with
    | none => exact absurd hlk hne
    | some lc =>
      have hraw := (readAuth_sound hr).2
      have hmemE := mem_constTrieEntries_of_lookup hlk
      refine collision_of_blake3_ref ?_ hraw href
      unfold leafHashedBytes
      apply List.mem_cons_of_mem
      simp only [List.mem_append, List.mem_filterMap]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(a, lc), hmemE, by simp [hr]⟩)))
  · intro a raw ref hlk href
    have hraw := (readAuth_sound (hauth.blobs a raw hlk)).2
    have hmemE := mem_blobTrieEntries_of_lookup hlk
    refine collision_of_blake3_ref ?_ hraw href
    unfold leafHashedBytes
    apply List.mem_cons_of_mem
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨(a, raw), hmemE, rfl⟩)

/-- Trailing-byte match after `optAsm` for `Check` and `CheckEnv`: validators `10`/`11` carry
a 32-byte `eval_root` followed by EOF whose `AssumptionTree` authenticates in `p.trees` with
non-empty leaves; validators `3`/`4` terminate immediately at EOF. -/
def TrailingEvalRootMatches (p : VerifyParams) (validator : Nat) (rest : ByteList) : Prop :=
  checkTrailingEvalRootStore p.index validator rest = true ∧
  if Nat.beq validator 10 || Nat.beq validator 11 then
    ∃ pEval evalLeaves,
      parseAddrWords rest = pEval ∧
      pEval.ok = true ∧
      pEval.rest = .nil ∧
      AuthATreeIn p pEval.addr evalLeaves ∧
      evalLeaves ≠ []
  else
    rest = .nil

/-- Parsed common claim context (`spec`, `binding`, optional `axioms`), exposing
`specDigestWords`, `AuthRoleTableIn`, and optional authenticated `axiomsAddr`. -/
def ClaimContextMatches (p : VerifyParams) (rt : WRoleTable) (rest : ByteList)
    (pCtx : ParseClaimContext) : Prop :=
  parseClaimContext rest = pCtx ∧
  pCtx.ok = true ∧
  (∃ pSpec, parseAddrWords rest = pSpec ∧ pSpec.ok = true ∧ pSpec.addr = specDigestWords) ∧
  AuthRoleTableIn p pCtx.bindingAddr rt ∧
  (pCtx.hasAxioms = true → ∃ axLeaves, AuthATreeIn p pCtx.axiomsAddr axLeaves)

/-- Full claim-header, context, authentication, `LoadedEnv`, and seed-list match linking `p`
and claim digest `d` to the executed leaf run `r`. -/
def ClaimMatches (p : VerifyParams) (d : DigestWords) (r : LeafRun) : Prop :=
  blake3PureWords p.claim = d ∧
  LoadedEnvAuth p.index r.st ∧
  BlobTrieAuthIn p r.st.blobs ∧
  (p.advice = [] → r.st.modelKeys = .empty) ∧
  ∃ hdr : ClaimHeader,
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = r.kind ∧
    hdr.validator = r.validator ∧
    match r.kind with
    | .check =>
      isCheckValidator r.validator = true ∧
      ∃ (pCtx : ParseClaimContext) (pTarget : ParseAddrWords) (pAsm : ParseOptAddrWords),
        ClaimContextMatches p r.rt hdr.rest pCtx ∧
        parseAddrWords pCtx.rest = pTarget ∧ pTarget.ok = true ∧
        parseOptAddrWords pTarget.rest = pAsm ∧ pAsm.ok = true ∧
        TrailingEvalRootMatches p r.validator pAsm.rest ∧
        (pAsm.hasAddr = true →
          ∃ asmLeaves, AuthATreeIn p pAsm.addr asmLeaves ∧ pTarget.addr ∉ asmLeaves) ∧
        (pAsm.hasAddr = false → LoadedEnvInv p.index r.st) ∧
        addrIsInertRole r.rt pTarget.addr = false ∧
        r.seeds = [pTarget.addr] ∧
        (ByteListOk p.claim → (r.validator = 3 ∨ r.validator = 4) →
          Ix.Claim.de (byteArrayOfByteList p.claim) =
            .ok (.check
              { spec := addressOfDigestWords specDigestWords
                binding := addressOfDigestWords pCtx.bindingAddr
                axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
                bindingAssumed := Nat.beq r.validator 4
                literalClass := false }
              (addressOfDigestWords pTarget.addr)
              (if pAsm.hasAddr then some (addressOfDigestWords pAsm.addr) else none)))
    | .checkEnv =>
      isCheckValidator r.validator = true ∧
      ∃ (pCtx : ParseClaimContext) (pRoot : ParseAddrWords) (pAsm : ParseOptAddrWords)
        (rootLeaves : List DigestWords),
        ClaimContextMatches p r.rt hdr.rest pCtx ∧
        parseAddrWords pCtx.rest = pRoot ∧ pRoot.ok = true ∧
        parseOptAddrWords pRoot.rest = pAsm ∧ pAsm.ok = true ∧
        TrailingEvalRootMatches p r.validator pAsm.rest ∧
        AuthATreeIn p pRoot.addr rootLeaves ∧
        rootLeaves ≠ [] ∧
        (pAsm.hasAddr = true →
          ∃ asmLeaves, AuthATreeIn p pAsm.addr asmLeaves ∧
            ∀ a ∈ rootLeaves, a ∉ asmLeaves) ∧
        (pAsm.hasAddr = false → LoadedEnvInv p.index r.st) ∧
        (∀ a ∈ rootLeaves, addrIsInertRole r.rt a = false) ∧
        r.seeds = rootLeaves ∧
        (ByteListOk p.claim → (r.validator = 3 ∨ r.validator = 4) →
          Ix.Claim.de (byteArrayOfByteList p.claim) =
            .ok (.checkEnv
              { spec := addressOfDigestWords specDigestWords
                binding := addressOfDigestWords pCtx.bindingAddr
                axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
                bindingAssumed := Nat.beq r.validator 4
                literalClass := false }
              (addressOfDigestWords pRoot.addr)
              (if pAsm.hasAddr then some (addressOfDigestWords pAsm.addr) else none)))
    | .eval =>
      r.validator = 3 ∧
      ∃ (pCtx : ParseClaimContext) (pIn pOut : ParseAddrWords) (pAsm : ParseOptAddrWords),
        ClaimContextMatches p r.rt hdr.rest pCtx ∧
        parseAddrWords pCtx.rest = pIn ∧ pIn.ok = true ∧
        parseAddrWords pIn.rest = pOut ∧ pOut.ok = true ∧
        parseOptAddrWords pOut.rest = pAsm ∧ pAsm.ok = true ∧
        pAsm.rest = .nil ∧
        (pAsm.hasAddr = true →
          ∃ asmLeaves, AuthATreeIn p pAsm.addr asmLeaves ∧
            pIn.addr ∉ asmLeaves ∧ pOut.addr ∉ asmLeaves) ∧
        (pAsm.hasAddr = false → LoadedEnvInv p.index r.st) ∧
        AuthConstStrictIn p pIn.addr ∧
        AuthConstStrictIn p pOut.addr ∧
        r.seeds = [pIn.addr, pOut.addr] ∧
        (ByteListOk p.claim →
          Ix.Claim.de (byteArrayOfByteList p.claim) =
            .ok (.eval
              { spec := addressOfDigestWords specDigestWords
                binding := addressOfDigestWords pCtx.bindingAddr
                axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
                bindingAssumed := false
                literalClass := false }
              (addressOfDigestWords pIn.addr)
              (addressOfDigestWords pOut.addr)
              (if pAsm.hasAddr then some (addressOfDigestWords pAsm.addr) else none)))
    | .binding =>
      r.validator = 3 ∧
      ∃ (pSpec pBind : ParseAddrWords),
        parseAddrWords hdr.rest = pSpec ∧ pSpec.ok = true ∧
        pSpec.addr = specDigestWords ∧
        parseAddrWords pSpec.rest = pBind ∧ pBind.ok = true ∧
        pBind.rest = .nil ∧
        AuthRoleTableIn p pBind.addr r.rt ∧
        LoadedEnvInv p.index r.st ∧
        r.seeds = nonInertBindingAddrs r.rt.bound ∧
        (ByteListOk p.claim →
          Ix.Claim.de (byteArrayOfByteList p.claim) =
            .ok (.binding
              (addressOfDigestWords specDigestWords)
              (addressOfDigestWords pBind.addr)))
    | .contains | .reveal | .retired | .unknown => False

/-- Semantic base environment `X₀` against which a leaf run `r` is interpreted.

- `model`: a verified set-theoretic model of the whole base `X₀` (including auxiliary keys).
  `EnvModelM` already enforces `nat_ops` and `div_mod` on every stored `Nat`-op definition,
  so no separate `AssumedNatOpsCertified` field is required.
- `assumed`: every constant installed unchecked by `r` appears in `X₀` up to `CoherentEq`
  (`ConstantInfo.canonCoherent ∘ eraseHint`), accommodating assumed theorems parsed without
  proof bodies and per-leaf channel-3 reducibility hints.
- `agree`: wherever `X₀` and `r.env` both define a non-model key, their entries satisfy
  `CoherentEq`.
- `tables`: wherever `X₀` and `r.env` both define a non-model inductive type, their projection
  tables agree up to `Option.map canonNoHint` (preventing `EnvExt.tables` mismatches when
  `r.env.consts.reverse` is installed idempotently onto `X₀`).
- `prim`: native primitive operations enabled in `r.fin.prim` are valid in `X₀` (vacuous for
  validators `3`/`10`, where `r.fin.prim = PrimEnable.none`). Weakening `PrimEnableValidND`
  along an environment extension via `PrimEnableValidND.weaken_thmBlind` requires
  `PrimOpsPreserved` in addition to `EnvExtThmBlind` (not bare `EnvExt`). -/
structure LeafBase.{w} (V : Type w) [SetTheory V] (r : LeafRun) (X₀ : Env .anon) : Prop where
  model   : EnvModelT V .verified X₀
  assumed : ∀ ci ∈ r.assumedConsts,
    ∃ ci₀, X₀.find? ci.name = some ci₀ ∧ CoherentEq ci₀ ci
  agree   : ∀ k ci₀ ci', X₀.find? k = some ci₀ → r.env.find? k = some ci' →
    isModelAux k = false → CoherentEq ci₀ ci'
  tables  : ∀ T cv₀ caps₀ cv' caps',
    X₀.find? T = some (.indInfo cv₀ caps₀) → r.env.find? T = some (.indInfo cv' caps') →
    isModelAux T = false →
    (X₀.find? (projTableName T)).map canonNoHint =
      (r.env.find? (projTableName T)).map canonNoHint
  prim    : r.fin.prim.any = true → PrimEnableValidND r.fin.prim X₀

/-- The empty environment is a valid `LeafBase` for any self-contained run (`r.assumedConsts = []`)
with `r.fin.prim = PrimEnable.none`. -/
theorem leafBase_empty.{w} {V : Type w} [SetTheory V] {r : LeafRun}
    (hasm : r.assumedConsts = []) (hprim : r.fin.prim = PrimEnable.none) :
    LeafBase V r Env.empty where
  model := EnvModelT.empty
  assumed ci hci := by rw [hasm] at hci; exact nomatch hci
  agree _ _ _ h0 := by exact nomatch h0
  tables _ _ _ _ _ h0 := by exact nomatch h0
  prim hp := by rw [hprim] at hp; exact nomatch hp

/-- Coherent environment embedding restricted to non-model keys, comparing entries up to
`CoherentEq` (`ConstantInfo.canonCoherent ∘ eraseHint`), and preserving projection tables for
every non-model inductive in `env`. Model-auxiliary keys are excluded because two leaves owning
the same modeled block may install distinct model witnesses at `auxKey T .model`, while
`installIdempSpec` preserves the first writer. -/
structure EnvExtCoherentNonModel (env X : Env .anon) : Prop where
  find : ∀ {k : Key .anon} {c : ConstantInfo .anon},
    env.find? k = some c → isModelAux k = false →
    ∃ cX, X.find? k = some cX ∧ CoherentEq c cX
  tables : ∀ {T : Key .anon} {cv : ConstantVal .anon} {caps : IndCaps .anon},
    env.find? T = some (.indInfo cv caps) → isModelAux T = false →
    (X.find? (projTableName T)).map canonNoHint =
      (env.find? (projTableName T)).map canonNoHint

/-- Semantic conclusion for an accepted `Eval` leaf run `r` in a base-extended verified
environment `X` (retaining the semantic conjuncts of `VerifySemantics.EvalSelfContainedSemantic`,
while evaluating the set-theoretic model in `X` so compositional `Eval` leaves with non-empty
assumption trees are covered). -/
def EvalMeaning.{w} (V : Type w) [SetTheory V] (r : LeafRun) (X : Env .anon) : Prop :=
  ∃ (inAddr outAddr : DigestWords)
    (hsem : EvalSound.EvalPairSemantic r.env (keyOfAddr r.rt inAddr) (keyOfAddr r.rt outAddr)),
    r.seeds = [inAddr, outAddr] ∧
    Ix.Kernel.Rules.DefEq r.env 0 hsem.vIn hsem.vOut ∧
    Ix.Kernel.Rules.DefEq X 0 hsem.vIn hsem.vOut ∧
    (∃ M : Ix.Kernel.Model V X,
      (∀ φ : LevelParam → Nat,
        M.cval (keyOfAddr r.rt inAddr) φ = M.cval (keyOfAddr r.rt outAddr) φ) ∧
      (∀ hintIn : ReducibilityHint,
        X.find? (keyOfAddr r.rt inAddr) = some (.defnInfo hsem.cvIn hsem.vIn hintIn) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
          Denotes M.cval X φ ρ hsem.vIn (M.cval (keyOfAddr r.rt inAddr) φ) ∧
          Denotes M.cval X φ ρ hsem.vOut (M.cval (keyOfAddr r.rt inAddr) φ))) ∧
    (hsem.cvIn.levelParams = [] →
      Ix.Kernel.Rules.DefEq X 0 (.const (keyOfAddr r.rt inAddr) [])
        (.const (keyOfAddr r.rt outAddr) []) ∧
      Ix.DynamicLink.GroundedEval X
        (.const (keyOfAddr r.rt inAddr) []) (.const (keyOfAddr r.rt outAddr) [])
        hsem.cvIn.type) ∧
    (r.assumedConsts = [] →
      ThmTyped r.env ∧
      EnvModelT V .verified r.env ∧
      Soundness.KernelModelBundle V r.env ∧
      Nonempty (Ix.Kernel.Model V r.env) ∧
      Ix.Kernel.Consistent r.env)

/-- Semantic conclusion for an accepted `Binding` leaf run `r` (retaining the semantic
conjuncts of `VerifySemantics.BindingSemantic`, unconditionally because `Binding` claims are
always self-contained at validator `3`). -/
def BindingMeaning.{w} (V : Type w) [SetTheory V] (p : VerifyParams) (r : LeafRun) : Prop :=
  r.assumedConsts = [] ∧
  allRolesBoundB r.rt = true ∧
  (∀ role : Role, ∃ b ∈ r.rt.bound, b.roleIdx = roleIdx role) ∧
  PrimEqnsBridge.AllEqnsBound r.rt ∧
  r.fin.trie.WF ∧
  r.fin.prim = PrimEnable.none ∧
  FinalEnvAgree r.env r.fin ∧
  (∀ k, finalFind? r.fin.trie k = r.env.find? k) ∧
  EnvWF r.env ∧
  RecCtorsResolved r.env ∧
  NatOpGuardInv r.env ∧
  EnvModelT V .verified r.env ∧
  Soundness.KernelModelBundle V r.env ∧
  Nonempty (Ix.Kernel.Model V r.env) ∧
  Ix.Kernel.Consistent r.env ∧
  (∀ b ∈ r.rt.bound, roleIdxIsNeverInstalled b.roleIdx = false →
    SeedStoredInEnv r.rt p r.env b.addr) ∧
  checkRoleBindingKinds r.rt blake3PureWords r.st r.rt.bound = true ∧
  (∃ ev : Evidences .anon,
    checkRoleEquationsStrictFO r.fin r.rt ev = true ∧
    r.fin.hasStr = true ∧
    checkBindingRoleShapesFO r.fin = true ∧
    PrimEqnsBridge.checkRoleEquationsStrict r.fin r.rt ev = true ∧
    PrimEqnsBridge.checkBindingRoleShapesMinFinal r.fin = true) ∧
  PrimEqnsBridge.BindingRoleShapes r.env ∧
  Ix.Kernel.Binding.PrimEqnEnv r.env ∧
  Ix.Kernel.Binding.PrimEqnEnv r.env.eraseThmVals ∧
  (∀ pe : PrimEnable, PrimEnableValid pe r.env) ∧
  (∀ pe : PrimEnable, PrimEnableValidND pe r.env)

/-! ## Section 6: Draft Capstone Statements -/

/-- **Draft single-leaf fidelity capstone statement** (no section `variable`s; explicit
universe parameter `w`).

- Requires `ParamsByteListOk p` so every `ByteList` in `p` holds valid bytes (`< 256`), making
  `ByteList ↔ ByteArray` lossless for `Ix.Claim.de` and `_root_.Address.blake3Pure`.
- `(C)` `ClaimMatches p d r` ties `r` to the parsed claim header, `specDigestWords`,
  `AuthRoleTableIn`, optional `axiomsAddr`, validator `10`/`11` `eval_root`, `LoadedEnvAuth`
  (and `LoadedEnvInv` when self-contained), and `r.seeds`.
- `(F)` `PublicFidelity r` covers every non-auxiliary constant in `r.env` against every record
  in `r.st.consts` (including `recBlock` entries absent from `r.st.order`), plus exact
  `r.fin.trie` / `r.env` lookup agreement.
- `(S)` Uses `seedsStored ... = true` for `Check`, `CheckEnv`, and `Binding` (so `.muts` block
  seeds check every member and constructor, matching `PureVerify.verify{Check,CheckEnv,Binding}Store`),
  and `(finalFind? r.fin.trie (keyOfAddr r.rt a)).isSome = true` for `Eval` (matching
  `PureVerify.verifyEvalStore`, which executes `checkEvalEnvPair` rather than `seedsStored`).
- `(T)` & `(K-eval)` Under any `X₀` satisfying `LeafBase V r X₀`, installing `r.env.consts` in
  chronological order (`extendEnvWithRun X₀ r`) yields `EnvExt`, `EnvModelT V .verified X`,
  `Nonempty (Model V X)`, `Consistent X`, `EnvExtCoherentNonModel r.env X`, and `EvalMeaning`
  when `r.kind = .eval` (covering compositional `Eval`).
- `(K-binding)` Yields `BindingMeaning V p r` when `r.kind = .binding`.
- `(H)` Exposes `HashedPoolBinding p d r` over the anti-padding pool `leafHashedBytes p r` and
  `Blake3CollisionWitness`. -/
def VerifyLeafFidelityStmt.{w} : Prop :=
  ∀ (V : Type w) [SetTheory V] (p : VerifyParams) (d : DigestWords),
    ParamsByteListOk p →
    verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 →
    (parseClaimHeader p.claim).kind ∈
      [ClaimKind.check, ClaimKind.checkEnv, ClaimKind.eval, ClaimKind.binding] →
    ∃ r : LeafRun,
      leafRun? p.index d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = some r ∧
      ClaimMatches p d r ∧
      PublicFidelity r ∧
      (∀ k, finalFind? r.fin.trie k = r.env.find? k) ∧
      (r.kind ≠ .eval → seedsStored r.rt blake3PureWords r.st r.fin.trie r.seeds = true) ∧
      (r.kind = .eval → ∀ a ∈ r.seeds,
        (finalFind? r.fin.trie (keyOfAddr r.rt a)).isSome = true) ∧
      (∀ X₀ : Env .anon, LeafBase V r X₀ →
        let X := extendEnvWithRun X₀ r
        EnvExt X₀ X ∧
        EnvModelT V .verified X ∧
        Nonempty (Ix.Kernel.Model V X) ∧
        Ix.Kernel.Consistent X ∧
        EnvExtCoherentNonModel r.env X ∧
        (r.kind = .eval → EvalMeaning V r X)) ∧
      (r.kind = .binding → BindingMeaning V p r) ∧
      HashedPoolBinding p d r

/-- True iff `k` is one of the four kernel-checked claim kinds (`Check`, `CheckEnv`, `Eval`,
`Binding`), excluding non-kernel kinds (`Contains`, `Reveal`, `retired`, `unknown`). -/
def isKernelKind : ClaimKind → Bool
  | .check | .checkEnv | .eval | .binding => true
  | .contains | .reveal | .retired | .unknown => false

/-- Look up the first byte array in `tbl` whose `_root_.Address.blake3Pure` digest matches `d`. -/
def lookupClaimPreimage (tbl : List ByteArray) (d : DigestWords) : Option ByteArray :=
  tbl.find? fun ba => digestWordsEq (digestWordsOfAddress (_root_.Address.blake3Pure ba)) d

/-- Read the `ClaimKind` of the preimage of `d` in `tbl`, if present and well-framed. -/
def claimKindIn? (tbl : List ByteArray) (d : DigestWords) : Option ClaimKind :=
  match lookupClaimPreimage tbl d with
  | none => none
  | some ba =>
    let hdr := parseClaimHeader (byteListOfByteArray ba)
    if hdr.ok then some hdr.kind else none

/-- True iff `d` resolves in `tbl` to a kernel-checked claim (`Check`, `CheckEnv`, `Eval`, or
`Binding`). -/
def isKernelLeaf (tbl : List ByteArray) (d : DigestWords) : Bool :=
  match claimKindIn? tbl d with
  | some k => isKernelKind k
  | none => false

/-- True iff `d` resolves in `tbl` to a `Binding` claim. -/
def isBindingLeaf (tbl : List ByteArray) (d : DigestWords) : Bool :=
  match claimKindIn? tbl d with
  | some .binding => true
  | _ => false

/-- Filter raw tree-order leaf digests to kernel-checked leaves only (skipping `Contains`,
`Reveal`, and any non-kernel leaves so `mapM leafRun?` does not fail on them), placing
`Binding` leaves first (they are self-contained and discharge native-primitive validity for
validator-`4`/`11` leaves) while preserving tree order within each partition. -/
def kernelLeaves (tbl : List ByteArray) (rawLeaves : List DigestWords) : List DigestWords :=
  let kLeaves := rawLeaves.filter (isKernelLeaf tbl)
  kLeaves.filter (isBindingLeaf tbl) ++ kLeaves.filter (fun d => !isBindingLeaf tbl d)

theorem mem_kernelLeaves_iff (tbl : List ByteArray) (rawLeaves : List DigestWords)
    (d : DigestWords) :
    d ∈ kernelLeaves tbl rawLeaves ↔ d ∈ rawLeaves ∧ isKernelLeaf tbl d = true := by
  unfold kernelLeaves
  simp only [List.mem_append, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    cases hb : isBindingLeaf tbl d
    · exact Or.inr ⟨h, rfl⟩
    · exact Or.inl ⟨h, rfl⟩

/-- Decoded metadata of a kernel-kind claim read from raw claim bytes. -/
structure RootClaimInfo where
  kind         : ClaimKind
  validator    : Nat
  specAddr     : DigestWords
  bindingAddr  : DigestWords
  axiomsAddr   : Option DigestWords
  assumptions  : Option DigestWords
  /-- `[target]` for `Check`, `[root]` (a tree root) for `CheckEnv`, `[in, out]` for `Eval`,
  and `[]` for `Binding` (whose subjects are `nonInertBindingAddrs rt.bound`). -/
  subjectAddrs : List DigestWords
  evalRoot     : Option DigestWords
  deriving BEq, DecidableEq, Repr

private def parseTrailingEvalOpt (validator : Nat) (rest : ByteList) :
    Option (Option DigestWords) :=
  if Nat.beq validator 10 || Nat.beq validator 11 then
    let pEval := parseAddrWords rest
    if pEval.ok then
      match pEval.rest with
      | .nil => some (some pEval.addr)
      | .cons _ _ => none
    else none
  else
    match rest with
    | .nil => some none
    | .cons _ _ => none

/-- Pure parser of a kernel-kind claim `ByteArray` into `RootClaimInfo`, mirroring
`PureVerify.lean` and rejecting trailing bytes or wrong `specDigestWords`. -/
def parseRootClaim (ba : ByteArray) : Option RootClaimInfo :=
  let hdr := parseClaimHeader (byteListOfByteArray ba)
  if !hdr.ok then none
  else
    match hdr.kind with
    | .check =>
      if !isCheckValidator hdr.validator then none
      else
        let pCtx := parseClaimContext hdr.rest
        let pTarget := parseAddrWords pCtx.rest
        let pAsm := parseOptAddrWords pTarget.rest
        if !(pCtx.ok && pTarget.ok && pAsm.ok) then none
        else
          match parseTrailingEvalOpt hdr.validator pAsm.rest with
          | none => none
          | some evalRoot =>
            some { kind := .check, validator := hdr.validator, specAddr := specDigestWords,
                   bindingAddr := pCtx.bindingAddr,
                   axiomsAddr := if pCtx.hasAxioms then some pCtx.axiomsAddr else none,
                   assumptions := if pAsm.hasAddr then some pAsm.addr else none,
                   subjectAddrs := [pTarget.addr], evalRoot }
    | .checkEnv =>
      if !isCheckValidator hdr.validator then none
      else
        let pCtx := parseClaimContext hdr.rest
        let pRoot := parseAddrWords pCtx.rest
        let pAsm := parseOptAddrWords pRoot.rest
        if !(pCtx.ok && pRoot.ok && pAsm.ok) then none
        else
          match parseTrailingEvalOpt hdr.validator pAsm.rest with
          | none => none
          | some evalRoot =>
            some { kind := .checkEnv, validator := hdr.validator, specAddr := specDigestWords,
                   bindingAddr := pCtx.bindingAddr,
                   axiomsAddr := if pCtx.hasAxioms then some pCtx.axiomsAddr else none,
                   assumptions := if pAsm.hasAddr then some pAsm.addr else none,
                   subjectAddrs := [pRoot.addr], evalRoot }
    | .eval =>
      if !Nat.beq hdr.validator 3 then none
      else
        let pCtx := parseClaimContext hdr.rest
        let pIn := parseAddrWords pCtx.rest
        let pOut := parseAddrWords pIn.rest
        let pAsm := parseOptAddrWords pOut.rest
        if !(pCtx.ok && pIn.ok && pOut.ok && pAsm.ok) then none
        else
          match pAsm.rest with
          | .cons _ _ => none
          | .nil =>
            some { kind := .eval, validator := hdr.validator, specAddr := specDigestWords,
                   bindingAddr := pCtx.bindingAddr,
                   axiomsAddr := if pCtx.hasAxioms then some pCtx.axiomsAddr else none,
                   assumptions := if pAsm.hasAddr then some pAsm.addr else none,
                   subjectAddrs := [pIn.addr, pOut.addr], evalRoot := none }
    | .binding =>
      if !Nat.beq hdr.validator 3 then none
      else
        let pSpec := parseAddrWords hdr.rest
        let pBind := parseAddrWords pSpec.rest
        if !(pSpec.ok && digestWordsEq pSpec.addr specDigestWords && pBind.ok) then none
        else
          match pBind.rest with
          | .cons _ _ => none
          | .nil =>
            some { kind := .binding, validator := hdr.validator, specAddr := specDigestWords,
                   bindingAddr := pBind.addr, axiomsAddr := none, assumptions := none,
                   subjectAddrs := [], evalRoot := none }
    | .contains | .reveal | .retired | .unknown => none

/-- Look up the preimage of `out : Address` in `tbl` via `_root_.Address.blake3Pure` and decode
it with `parseRootClaim`. -/
def rootClaim? (tbl : List ByteArray) (out : _root_.Address) : Option RootClaimInfo :=
  match tbl.find? (fun ba => decide (_root_.Address.blake3Pure ba = out)) with
  | none => none
  | some ba => parseRootClaim ba

/-- Look up and validate the root claim's `WRoleTable` from its `_root_.Address.blake3Pure`
preimage in `tbl`. -/
def rootRoleTable? (tbl : List ByteArray) (c : RootClaimInfo) : Option WRoleTable :=
  match lookupClaimPreimage tbl c.bindingAddr with
  | none => none
  | some ba =>
    match parseWRoleTableExact (byteListOfByteArray ba) with
    | none => none
    | some rt => if checkWRoleTable rt then some rt else none

/-- Look up a tag-`226` `AssumptionTree` in `tbl` whose `parseATreeBodyPure` Merkle root equals
`root`, returning its leaf digests. -/
def parseATreeFromTable? (tbl : List ByteArray) (root : DigestWords) : Option (List DigestWords) :=
  tbl.findSome? fun ba =>
    match byteListOfByteArray ba with
    | .cons 226 body =>
      let p := parseATreeBodyPure wireParseFuel body
      if p.ok && (match p.rest with | .nil => true | .cons _ _ => false) &&
         digestWordsEq p.rootHash root then
        some (digestWordsListToList p.leaves)
      else none
    | _ => none

/-- Expand a decoded claim's subjects using `tbl` (expanding `CheckEnv`'s Merkle tree root and
reading `Binding`'s non-inert bound addresses from `rootRoleTable?`). -/
def rootClaimSubjects? (tbl : List ByteArray) (c : RootClaimInfo) : Option (List DigestWords) :=
  match c.kind with
  | .check | .eval => some c.subjectAddrs
  | .checkEnv =>
    match c.subjectAddrs with
    | [root] => parseATreeFromTable? tbl root
    | _ => none
  | .binding =>
    match rootRoleTable? tbl c with
    | some rt => some (nonInertBindingAddrs rt.bound)
    | none => none
  | .contains | .reveal | .retired | .unknown => none

/-- Expand a decoded claim's assumption leaves using `tbl` (`some []` when unconditional). -/
def rootClaimAssumptions? (tbl : List ByteArray) (c : RootClaimInfo) : Option (List DigestWords) :=
  match c.assumptions with
  | none => some []
  | some asmRoot => parseATreeFromTable? tbl asmRoot

/-- Lookup-based counterpart to `ClaimVerify.seedStored` on `X : Env .anon`, keyed by `rt` and
expanding `.muts` block seeds to every member and constructor. -/
def seedStoredInEnv (rt : WRoleTable) (consts : ConstTrie) (X : Env .anon)
    (a : DigestWords) : Prop :=
  match constTrieLookup consts a with
  | none => False
  | some lc =>
    match lc.c.info with
    | .muts ms =>
      ms ≠ [] ∧
      ∀ idx m, ms[idx]? = some m →
        (X.find? (keyOfAddr rt (mutMemberProjAddr blake3PureWords a idx m))).isSome = true ∧
        match m with
        | .indc ind =>
          ∀ ct ∈ ind.ctors,
            (X.find? (keyOfAddr rt (mutCtorProjAddr blake3PureWords a idx ct.cidx))).isSome = true
        | .defn _ | .recr _ => True
    | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
      (X.find? (keyOfAddr rt a)).isSome = true

/-- Parametric interface to an aggregation-tree verifier (such as
`IxCCAiur.Compression.AggregatePure.verifyAggregateRoot` composed with
`AggrTreePinned.verifyAggregateRoot_to_acceptedAggrTree`, `JoinRel` / `StructuralJoinRel`,
and the shrunk-envelope wrapper `AggrEnvelope`), defined here without importing
`IxCCAiur.Compression.*`.

Covers single-binding aggregation trees whose accepted joins preserve `(spec, binding)`,
discharge every kernel leaf's assumptions from strictly earlier kernel leaves in tree order
(or from the root's outstanding assumptions), cover all root subjects, and require a `Binding`
leaf whenever any validator-`4`/`11` leaf is discharged to a validator-`3`/`10` root.
Cross-binding shapes that combine two distinct `bindingAddr`s are outside this single-`rootRt`
contract. -/
structure AggrTreeInterface where
  /-- Witness type for an aggregation tree (e.g. `AggrTreeWitness`). -/
  Tree : Type
  /-- Acceptance predicate on `(allowedDigest, outClaimDigest, tbl, t)` (where `tbl` is the
  preimage table supplied by or extracted from `t`, and child-VK pinning checks discharge
  `AllTreeChildrenPinnedAdmissible`). -/
  Accepted : _root_.Address → _root_.Address → List ByteArray → Tree → Prop
  /-- All non-recursive leaf claim digests of `t` in left-to-right tree order (including
  non-kernel leaves such as `Contains` and `eval_root` leaves). -/
  treeLeaves : Tree → List DigestWords
  /-- Every kernel leaf's preimage in `tbl` decodes cleanly, shares `(specDigestWords,
  c.bindingAddr)` with the root claim, and expands its assumptions/subjects in `tbl`. -/
  accepted_sameContext :
    ∀ {allowed out : _root_.Address} {tbl : List ByteArray} {t : Tree} {c : RootClaimInfo},
      Accepted allowed out tbl t → rootClaim? tbl out = some c →
      ∀ d ∈ (treeLeaves t).filter (isKernelLeaf tbl),
        ∃ ba ci asms subs,
          lookupClaimPreimage tbl d = some ba ∧
          parseRootClaim ba = some ci ∧
          ci.specAddr = specDigestWords ∧
          ci.bindingAddr = c.bindingAddr ∧
          rootClaimAssumptions? tbl ci = some asms ∧
          rootClaimSubjects? tbl ci = some subs
  /-- Tree-order assumption discharge: every assumption of the `i`-th kernel leaf in tree order
  belongs either to the root claim's outstanding assumptions or to the subjects of some earlier
  kernel leaf `j < i`. -/
  accepted_discharge :
    ∀ {allowed out : _root_.Address} {tbl : List ByteArray} {t : Tree} {c : RootClaimInfo}
      {rootAsms : List DigestWords},
      Accepted allowed out tbl t → rootClaim? tbl out = some c →
      rootClaimAssumptions? tbl c = some rootAsms →
      let kRaw := (treeLeaves t).filter (isKernelLeaf tbl)
      ∀ (i : Nat) (di : DigestWords), kRaw[i]? = some di →
        ∀ ba ci asms,
          lookupClaimPreimage tbl di = some ba →
          parseRootClaim ba = some ci →
          rootClaimAssumptions? tbl ci = some asms →
          ∀ a ∈ asms,
            a ∈ rootAsms ∨
            ∃ (j : Nat) (dj : DigestWords) (baj : ByteArray) (cj : RootClaimInfo)
              (subsj : List DigestWords),
              j < i ∧ kRaw[j]? = some dj ∧
              lookupClaimPreimage tbl dj = some baj ∧
              parseRootClaim baj = some cj ∧
              rootClaimSubjects? tbl cj = some subsj ∧
              a ∈ subsj
  /-- Binding discharge: when the root claim has validator `3` or `10` and any kernel leaf has
  validator `4` or `11`, at least one `Binding` leaf appears among the kernel leaves. -/
  accepted_bindingDischarged :
    ∀ {allowed out : _root_.Address} {tbl : List ByteArray} {t : Tree} {c : RootClaimInfo},
      Accepted allowed out tbl t → rootClaim? tbl out = some c →
      (c.validator = 3 ∨ c.validator = 10) →
      (∃ d ∈ (treeLeaves t).filter (isKernelLeaf tbl),
        ∃ ba ci, lookupClaimPreimage tbl d = some ba ∧ parseRootClaim ba = some ci ∧
          (ci.validator = 4 ∨ ci.validator = 11)) →
      ∃ dB ∈ (treeLeaves t).filter (isKernelLeaf tbl), isBindingLeaf tbl dB = true
  /-- Root-subject coverage: every subject of the root claim is a subject of some kernel leaf. -/
  accepted_subjectsCovered :
    ∀ {allowed out : _root_.Address} {tbl : List ByteArray} {t : Tree} {c : RootClaimInfo}
      {subjects : List DigestWords},
      Accepted allowed out tbl t → rootClaim? tbl out = some c →
      rootClaimSubjects? tbl c = some subjects →
      ∀ a ∈ subjects,
        ∃ d ∈ (treeLeaves t).filter (isKernelLeaf tbl),
          ∃ ba ci subs,
            lookupClaimPreimage tbl d = some ba ∧
            parseRootClaim ba = some ci ∧
            rootClaimSubjects? tbl ci = some subs ∧
            a ∈ subs

/-- **Draft aggregate fidelity capstone statement** (no section `variable`s; explicit universe
parameter `w`), parameterized by:
- `I : AggrTreeInterface` (the aggregation-tree verifier contract), and
- `LeafRel : VerifyParams → DigestWords → Prop` (a caller-supplied leaf-soundness relation,
  such as the non-error event of a relativized-ROM multi-leaf STARK extractor, carrying a
  proof `hLeafSound` that every accepted `(p, d)` satisfies `ParamsByteListOk p`,
  `verify p d = 1`, and `_root_.Address.blake3Pure (byteArrayOfByteList p.claim)` matching `d`).

This statement makes **no** deterministic STARK-extraction claim: the probabilistic recursion
theorem bounds `Pr[Accepted ∧ ¬ ∃ ps, ∀ d ∈ kernelLeaves, LeafRel (ps d) d]` (via a union
bound over leaves and child-VK pinning checks) and composes with this deterministic theorem on
the complementary event. Conditional roots (`c.assumptions = some _`) and binding-assumed
roots (`c.validator = 4 ∨ c.validator = 11`) generalize `aggrEnv` by replacing `Env.empty`
with a universally quantified base environment `X₀`. -/
def AggregateFidelityStmt.{w} (I : AggrTreeInterface)
    (LeafRel : VerifyParams → DigestWords → Prop) : Prop :=
  (∀ p d, LeafRel p d →
    ParamsByteListOk p ∧
    verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 ∧
    digestWordsOfAddress (_root_.Address.blake3Pure (byteArrayOfByteList p.claim)) = d) →
  ∀ (V : Type w) [SetTheory V]
    (allowed out : _root_.Address) (t : I.Tree) (tbl : List ByteArray)
    (rootBytes : ByteArray) (c : RootClaimInfo) (rootRt : WRoleTable)
    (subjects : List DigestWords),
    I.Accepted allowed out tbl t →
    rootBytes ∈ tbl →
    _root_.Address.blake3Pure rootBytes = out →
    parseRootClaim rootBytes = some c →
    rootRoleTable? tbl c = some rootRt →
    rootClaimSubjects? tbl c = some subjects →
    c.assumptions = none →
    (c.validator = 3 ∨ c.validator = 10) →
    ∀ (ps : DigestWords → VerifyParams),
      let kLeaves := kernelLeaves tbl (I.treeLeaves t)
      (∀ d ∈ kLeaves, LeafRel (ps d) d) →
      Blake3CollisionWitness (tbl ++ kLeaves.flatMap (fun d => leafHashedBytesAt (ps d) d)) ∨
      ∃ rs : List LeafRun,
        kLeaves.mapM (fun d =>
          leafRun? (ps d).index d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7) = some rs ∧
        let X := aggrEnv rs
        -- Every leaf shares the root claim's authenticated role table
        (∀ r ∈ rs, r.rt = rootRt) ∧
        -- (M) one verified model of the aggregated environment
        EnvModelT V .verified X ∧
        Nonempty (Ix.Kernel.Model V X) ∧
        Ix.Kernel.Consistent X ∧
        -- (L) every leaf's non-model constants embed coherently into X (up to canonCoherent ∘ eraseHint)
        (∀ r ∈ rs, ∀ k ci, r.env.find? k = some ci → isModelAux k = false →
          ∃ cX, X.find? k = some cX ∧ CoherentEq ci cX) ∧
        -- (F) every non-aux constant in X is a pinned basis constant or installs a plainly
        -- decoded constant from some leaf's hash-checked `r.st.consts` (incl. `recBlock`)
        (∀ k ci, X.find? k = some ci → k.isAux = false →
          PinnedBasis ci ∨
          ∃ r ∈ rs, ∃ a, constTrieLookup r.st.consts a ≠ none ∧
            ∃ c₀ ∈ plainConstsOf rootRt r.st.consts r.st.blobs a,
              c₀.name = k ∧ Installs c₀ ci) ∧
        -- (S) every subject of the root claim is stored in X, keyed by the root claim's `rootRt`
        (∀ a ∈ subjects, ∃ r ∈ rs, seedStoredInEnv rootRt r.st.consts X a)

end IxCCAiur.IxVM.FidelitySpec
