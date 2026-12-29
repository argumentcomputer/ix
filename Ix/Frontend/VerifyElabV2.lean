/-
  Ix.Frontend.VerifyElabV2: `Ix 0.7` ("Gauss") Pure Verification Entrypoint for
  Tier-1 Proof-Irrelevant Statement Certification (`ElabClaimV2` with `proofWitness?`),
  Lean 4.35–4.37 Module Visibility (`Ix.Frontend.Visibility`), `ImportManifestV2`,
  Safe `set_option` Allowlist, `IxonLiteV6` `64 B` `B2M16` Parity, and All 5 Pollack Defenses.

  100% additive — leaves `VerifyElabV1.lean`, `ImportManifest.lean`, and `VerifyElabSound.lean`
  completely frozen for `0.6` compatibility.
  Zero `IO`, zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`,
  zero `bv_decide`, zero `@[implemented_by]`.
-/
import Ix.Claim
import Ix.Address.Pure
import Ix.Frontend.Sym
import Ix.Frontend.Parser.Command
import Ix.Frontend.Elab.CorePure
import Ix.Frontend.ImportManifest
import Ix.Frontend.Visibility
import Ix.Frontend.ImportManifestV2
import Ix.Frontend.Circuit.IxonLiteV6
import Ix.Frontend.Circuit.Wire
import Ix.Frontend.VerifyElabV1

set_option autoImplicit false

namespace Ix.Frontend.VerifyElabV2

open _root_.Ix
open _root_.Ix.ClaimV1
open _root_.Ix.Merkle
open _root_.Ix.Frontend
open _root_.Ix.Frontend.Parser
open _root_.Ix.Frontend.Elab
open _root_.Ix.Frontend.ImportManifest
open _root_.Ix.Frontend.Visibility
open _root_.Ix.Frontend.ImportManifestV2
open _root_.Ix.Frontend.Circuit.IxonLiteV6
open _root_.Ix.Frontend.Circuit.Wire
open _root_.Ix.IxonV6.RoleTableV6
open _root_.Ix.Frontend.VerifyElabV1

/-! ## Section 1: `ElabClaimV2` & Canonical Binary Wire Codec -/

/-- `Ix 0.7` ("Gauss") elaboration claim extending `ElabClaimV1` with Tier-1 proof-irrelevant
    statement certification (`proofWitness?`) and module-visibility identity (`moduleName`).

    Flags byte layout:
    - `0x01`: `seedPrelude`
    - `0x02`: `importsAddr` present (`ImportManifestV2` root!)
    - `0x04`: `syntaxAddr` present
    - `0x08`: `exportsAddr` present
    - `0x10`: RETIRED `FLAG_FULL_COMPILER` (strictly rejected!)
    - `0x20`: `proofWitness?` present (Tier-1 `Prop`-only statement certification!)
    - `0xC0`: reserved (strictly rejected!) -/
structure ElabClaimV2 where
  base          : ElabClaimV1
  proofWitness? : Option AddressV1 := none
  moduleName    : String := ""
  deriving BEq, Repr, Inhabited

namespace ElabClaimV2

def MAGIC_V2 : List UInt8 := [0xE8, 0x0B, 0x00, 0x07, 0x03]

def FLAG_SEED_PRELUDE       : UInt8 := 0x01
def FLAG_HAS_IMPORTS        : UInt8 := 0x02
def FLAG_HAS_SYNTAX         : UInt8 := 0x04
def FLAG_HAS_EXPORTS        : UInt8 := 0x08
def FLAG_FULL_COMPILER_RET  : UInt8 := 0x10
def FLAG_HAS_PROOF_WITNESS  : UInt8 := 0x20
def FLAG_FORBIDDEN_MASK     : UInt8 := 0xD0 -- 0x10 (retired) ||| 0x40 ||| 0x80

def flagsByte (c : ElabClaimV2) : UInt8 :=
  (if c.base.seedPrelude then FLAG_SEED_PRELUDE else 0) |||
  (if c.base.importsAddr.isSome then FLAG_HAS_IMPORTS else 0) |||
  (if c.base.syntaxAddr.isSome then FLAG_HAS_SYNTAX else 0) |||
  (if c.base.exportsAddr.isSome then FLAG_HAS_EXPORTS else 0) |||
  (if c.proofWitness?.isSome then FLAG_HAS_PROOF_WITNESS else 0)

def WF (c : ElabClaimV2) : Prop :=
  c.base.WF ∧ (∀ a, c.proofWitness? = some a → a.hash.size = 64)

def encodeFlagOptAddr : Option AddressV1 → List UInt8
  | none   => []
  | some a => encodeAddr64Bytes a

def decodeFlagOptAddr (present : Bool) (bs : List UInt8) :
    Except String (Option AddressV1 × List UInt8) :=
  if present then do
    let (a, rest) ← decodeAddr64Bytes bs
    pure (some a, rest)
  else
    pure (none, bs)

def encodeBytes (c : ElabClaimV2) : List UInt8 :=
  MAGIC_V2 ++
  [c.base.kind.toU8, c.flagsByte] ++
  encodeAddr64Bytes c.base.sourceAddr ++
  encodeAddr64Bytes c.base.outputAddr ++
  encodeFlagOptAddr c.base.importsAddr ++
  encodeFlagOptAddr c.base.syntaxAddr ++
  encodeFlagOptAddr c.base.exportsAddr ++
  encodeFlagOptAddr c.proofWitness? ++
  encodeStringBytes c.moduleName

def decodeBytes (bs : List UInt8) : Except String ElabClaimV2 := do
  let r0 ← match bs with
    | 0xE8 :: 0x0B :: 0x00 :: 0x07 :: 0x03 :: rest => pure rest
    | _ => throw "ElabClaimV2: invalid wire header (expected E8 0B 00 07 03)"
  let (kindByte, flags, r1) ← match r0 with
    | kb :: fb :: rest => pure (kb, fb, rest)
    | _ => throw "ElabClaimV2: unexpected EOF reading kind/flags"
  let some kind := Ixon.ElabOutputKind.ofU8? kindByte
    | throw s!"ElabClaimV2: invalid output kind {kindByte}"
  if (flags &&& FLAG_FORBIDDEN_MASK) != 0 then
    throw s!"ElabClaimV2: retired FLAG_FULL_COMPILER (0x10) or reserved flag bits set in {flags}"
  let (sourceAddr, r2) ← decodeAddr64Bytes r1
  let (outputAddr, r3) ← decodeAddr64Bytes r2
  let (importsAddr, r4) ← decodeFlagOptAddr ((flags &&& FLAG_HAS_IMPORTS) != 0) r3
  let (syntaxAddr, r5) ← decodeFlagOptAddr ((flags &&& FLAG_HAS_SYNTAX) != 0) r4
  let (exportsAddr, r6) ← decodeFlagOptAddr ((flags &&& FLAG_HAS_EXPORTS) != 0) r5
  let (proofWitness?, r7) ← decodeFlagOptAddr ((flags &&& FLAG_HAS_PROOF_WITNESS) != 0) r6
  let (moduleName, r8) ← decodeStringBytes r7
  match r8 with
  | [] =>
    pure {
      base := {
        kind
        seedPrelude := (flags &&& FLAG_SEED_PRELUDE) != 0
        sourceAddr
        outputAddr
        importsAddr
        syntaxAddr
        exportsAddr
      }
      proofWitness?
      moduleName
    }
  | _ => throw "ElabClaimV2: trailing bytes after claim payload"

def encode (c : ElabClaimV2) : ByteArray :=
  ByteArray.mk (Array.mk (encodeBytes c))

def decode (bs : ByteArray) : Except String ElabClaimV2 :=
  decodeBytes bs.data.toList

/-- `64 B` `B2M16` commitment digest of an `ElabClaimV2`. -/
def commitV2 (c : ElabClaimV2) : AddressV1 :=
  AddressV1.b2m16Pure (encode c)

theorem commitV2_size (c : ElabClaimV2) : c.commitV2.hash.size = 64 :=
  AddressV1.b2m16Pure_size _

private theorem decodeFlagOptAddr_encodeFlagOptAddr (oa : Option AddressV1)
    (hsz : ∀ a, oa = some a → a.hash.size = 64) (tail : List UInt8) :
    decodeFlagOptAddr oa.isSome (encodeFlagOptAddr oa ++ tail) = .ok (oa, tail) := by
  cases oa with
  | none => rfl
  | some a =>
    unfold decodeFlagOptAddr encodeFlagOptAddr
    simp only [Option.isSome_some, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    rw [decodeAddr64Bytes_encodeAddr64Bytes a (hsz a rfl) tail]

private theorem flagsByte_bits (b1 b2 b3 b4 b5 : Bool) :
    let f : UInt8 :=
      (if b1 then FLAG_SEED_PRELUDE else 0) |||
      (if b2 then FLAG_HAS_IMPORTS else 0) |||
      (if b3 then FLAG_HAS_SYNTAX else 0) |||
      (if b4 then FLAG_HAS_EXPORTS else 0) |||
      (if b5 then FLAG_HAS_PROOF_WITNESS else 0)
    ((f &&& FLAG_FORBIDDEN_MASK) != 0) = false ∧
    ((f &&& FLAG_SEED_PRELUDE) != 0) = b1 ∧
    ((f &&& FLAG_HAS_IMPORTS) != 0) = b2 ∧
    ((f &&& FLAG_HAS_SYNTAX) != 0) = b3 ∧
    ((f &&& FLAG_HAS_EXPORTS) != 0) = b4 ∧
    ((f &&& FLAG_HAS_PROOF_WITNESS) != 0) = b5 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

/-- Canonical wire round-trip proof for `ElabClaimV2`. -/
theorem roundtrip (c : ElabClaimV2) (hwf : c.WF) :
    decode (encode c) = .ok c := by
  rcases hwf with ⟨⟨hsrc, hout, himp, hstx, hexp⟩, hwit⟩
  have hbits := flagsByte_bits c.base.seedPrelude c.base.importsAddr.isSome
    c.base.syntaxAddr.isSome c.base.exportsAddr.isSome c.proofWitness?.isSome
  rcases hbits with ⟨hforb, hb1, hb2, hb3, hb4, hb5⟩
  have hmod := decodeStringBytes_encodeStringBytes c.moduleName []
  rw [List.append_nil] at hmod
  unfold decode encode
  change decodeBytes (encodeBytes c) = .ok c
  unfold encodeBytes decodeBytes MAGIC_V2
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    pure, Except.pure, bind, Except.bind, Ixon.ElabOutputKind.ofU8?_toU8]
  change (if (c.flagsByte &&& FLAG_FORBIDDEN_MASK) != 0 then _ else _) = _
  have hforb' : ((c.flagsByte &&& FLAG_FORBIDDEN_MASK) != 0) = false := hforb
  have hb1' : ((c.flagsByte &&& FLAG_SEED_PRELUDE) != 0) = c.base.seedPrelude := hb1
  have hb2' : ((c.flagsByte &&& FLAG_HAS_IMPORTS) != 0) = c.base.importsAddr.isSome := hb2
  have hb3' : ((c.flagsByte &&& FLAG_HAS_SYNTAX) != 0) = c.base.syntaxAddr.isSome := hb3
  have hb4' : ((c.flagsByte &&& FLAG_HAS_EXPORTS) != 0) = c.base.exportsAddr.isSome := hb4
  have hb5' : ((c.flagsByte &&& FLAG_HAS_PROOF_WITNESS) != 0) = c.proofWitness?.isSome := hb5
  simp only [hforb', Bool.false_eq_true, ↓reduceIte,
    decodeAddr64Bytes_encodeAddr64Bytes c.base.sourceAddr hsrc,
    decodeAddr64Bytes_encodeAddr64Bytes c.base.outputAddr hout,
    hb2', decodeFlagOptAddr_encodeFlagOptAddr c.base.importsAddr himp,
    hb3', decodeFlagOptAddr_encodeFlagOptAddr c.base.syntaxAddr hstx,
    hb4', decodeFlagOptAddr_encodeFlagOptAddr c.base.exportsAddr hexp,
    hb5', decodeFlagOptAddr_encodeFlagOptAddr c.proofWitness? hwit,
    hmod, hb1']

end ElabClaimV2

/-! ## Section 2: Tier-1 Proof Witness Bundle (`ProofWitnessBundleV2`) -/

/-- Untrusted Tier-1 proof witness for a single `Prop`-typed `theorem` (or `Prop` `instance`)
    declaration, paired with its certified statement `P` and verified `Γ ⊢ e : P` by `IxCK`/`IxVM`
    — skipping re-elaboration of the `:= by <tactics>` proof search. -/
structure TheoremProofWitnessV2 where
  declName      : Ix.Name
  levelParams   : Array Ix.Name := #[]
  proofTerm     : Ix.Expr
  witnessDigest : AddressV1
  deriving Repr, Inhabited

/-- Compute canonical `64 B` `B2M16` digest of a Tier-1 proof witness term. -/
def witnessTermDigest (declName : Ix.Name) (levelParams : Array Ix.Name)
    (proofTerm : Ix.Expr) : AddressV1 :=
  hashDomain "ix/elab/wit/v2\x00\x00"
    (encodeNameCanonV1 declName ++ encodeNameArrayCanonV1 levelParams ++ encodeExprCanonV1 proofTerm)

/-- Convenience constructor computing the exact `witnessDigest` for a proof term. -/
def mkTheoremProofWitnessV2 (declName : Ix.Name) (levelParams : Array Ix.Name)
    (proofTerm : Ix.Expr) : TheoremProofWitnessV2 :=
  { declName, levelParams, proofTerm
    witnessDigest := witnessTermDigest declName levelParams proofTerm }

/-- Authenticated bundle of Tier-1 proof witnesses committed by `ElabClaimV2.proofWitness?`. -/
structure ProofWitnessBundleV2 where
  witnesses : Array TheoremProofWitnessV2 := #[]
  deriving Repr, Inhabited

namespace ProofWitnessBundleV2

/-- Compute canonical `64 B` `B2M16` commitment digest over all witnesses in `wb`. -/
def computeDigest (wb : ProofWitnessBundleV2) : AddressV1 :=
  let payload := wb.witnesses.foldl (fun acc w =>
    acc ++ encodeNameCanonV1 w.declName ++ encodeNameArrayCanonV1 w.levelParams ++
      w.witnessDigest.hash ++ encodeExprCanonV1 w.proofTerm)
    (pushU64LE ByteArray.empty wb.witnesses.size.toUInt64)
  hashDomain "ix/elab/witb/v2\x00" payload

/-- Look up a Tier-1 proof witness by declaration full name. -/
def findByName? (wb : ProofWitnessBundleV2) (nm : Ix.Name) : Option TheoremProofWitnessV2 :=
  wb.witnesses.find? (·.declName == nm)

end ProofWitnessBundleV2

def validateProofWitnessesList : List TheoremProofWitnessV2 → List Ix.Name → Except String Unit
  | [], _ => .ok ()
  | w :: rest, seen => do
    if seen.contains w.declName then
      throw s!"VerifyElabV2 (Tier 1): duplicate proof witness for '{w.declName}'"
    unless w.witnessDigest.hash.size == 64 do
      throw s!"VerifyElabV2 (Tier 1): non-64B witnessDigest for '{w.declName}'"
    let expW := witnessTermDigest w.declName w.levelParams w.proofTerm
    unless w.witnessDigest == expW do
      throw s!"VerifyElabV2 (Tier 1): witnessDigest mismatch for '{w.declName}'"
    if hasLooseBVars w.proofTerm then
      throw s!"VerifyElabV2 (Tier 1): proof witness for '{w.declName}' contains loose bound variables"
    if hasExprMVar w.proofTerm || hasExprLevelMVar w.proofTerm then
      throw s!"VerifyElabV2 (Tier 1): proof witness for '{w.declName}' contains unresolved metavariables"
    if exprMentionsBannedAxiom w.proofTerm then
      throw s!"Pollack Defense 5: proof witness for '{w.declName}' references banned axiom (sorryAx / Lean.ofReduceBool / Lean.ofReduceNat / Lean.trustCompiler / _Ix.decideCert)"
    validateProofWitnessesList rest (w.declName :: seen)

/-- Validate a `ProofWitnessBundleV2` against `expectedDigest`, enforcing:
    1. Non-empty bundle with unique `declName` entries.
    2. Exact `witnessTermDigest` match per witness and exact `computeDigest` match for the bundle.
    3. Closedness (no loose BVars, no expr/level MVars).
    4. **Strict Pollack Defense 5:** unconditionally rejects `sorryAx`, `Lean.ofReduceBool`,
       `Lean.ofReduceNat`, `Lean.trustCompiler`, and `_Ix.decideCert` in every witness! -/
def validateProofWitnessBundleV2 (wb : ProofWitnessBundleV2) (expectedDigest : AddressV1) :
    Except String Unit := do
  if wb.witnesses.isEmpty then
    throw "VerifyElabV2 (Tier 1): proofWitness? is set but ProofWitnessBundleV2 is empty"
  validateProofWitnessesList wb.witnesses.toList []
  let actual := wb.computeDigest
  unless actual == expectedDigest do
    throw s!"VerifyElabV2 (Tier 1): proofWitness? B2M16 digest mismatch (got {actual}, expected {expectedDigest})"
  pure ()

/-! ## Section 3: Safe `set_option` Scanner & Lean 4.37 Header Directive Extractor -/

/-- Split a single string into whitespace-delimited tokens (pure, comment-stripped input). -/
def splitWhitespaceTokens (s : String) : List String :=
  (s.splitOn "\n").flatMap fun l1 =>
    (l1.splitOn "\r").flatMap fun l2 =>
      (l2.splitOn "\t").flatMap fun l3 =>
        (l3.splitOn " ").filter (!·.isEmpty)

/-- Parse a `set_option` value token (`true`, `false`, decimal `Nat`, or quoted `"..."` string). -/
def parseOptionValToken (tok : String) : Except String OptionVal :=
  if tok == "true" then .ok (.ofBool true)
  else if tok == "false" then .ok (.ofBool false)
  else if tok.startsWith "\"" && tok.endsWith "\"" && tok.length ≥ 2 then
    .ok (.ofString (String.ofList ((tok.toList.drop 1).dropLast)))
  else
    match tok.toNat? with
    | some n => .ok (.ofNat n)
    | none   => .error s!"VerifyElabV2: unsupported set_option value literal '{tok}'"

/-- Walk ALL tokens of comment-stripped source text, locating every `set_option` occurrence
    (including comment-interleaved, tactic-embedded, or `in`-scoped directives) and enforcing
    the strict allowlist (`validateSafeOptionEntry`) on every single one! -/
def scanAndValidateTokensOptions : List String → List (String × OptionVal) →
    Except String (List (String × OptionVal))
  | [], revAcc => .ok revAcc.reverse
  | tok :: rest, revAcc =>
    if tok == "set_option" then
      match rest with
      | key :: valTok :: rest2 => do
        let optVal ← parseOptionValToken valTok
        validateSafeOptionEntry key optVal
        scanAndValidateTokensOptions rest2 ((key, optVal) :: revAcc)
      | _ => .error "VerifyElabV2: malformed set_option directive (expected `set_option <key> <val>`)"
    else
      scanAndValidateTokensOptions rest revAcc

/-- Strict comment-aware `set_option` validation over raw source text:
    1. Enforces V1 `checkNoBannedAutoImplicitOptionStrict srcText`.
    2. Strips `-- ...` and nested `/- ... -/` comments via `stripLeanComments`.
    3. Validates EVERY `set_option` directive anywhere in the file against the safe allowlist,
       hard-banning `autoImplicit`, `relaxedAutoImplicit`, `debug.*`, `compiler.*`, and `unsafe*`. -/
def validateSourceOptionsV2 (srcText : String) : Except String (List (String × OptionVal)) := do
  checkNoBannedAutoImplicitOptionStrict srcText
  let stripped := stripLeanComments srcText
  scanAndValidateTokensOptions (splitWhitespaceTokens stripped) []

/-- Verify that every source `set_option` is consistent with `manifest.pinnedOptions`
    (rejecting any contradiction with manifest-pinned configuration). -/
def checkOptionsAgainstPinned (sourceOpts pinnedOpts : List (String × OptionVal)) :
    Except String Unit := do
  for (k, v) in sourceOpts do
    match pinnedOpts.find? (·.1 == k) with
    | some (_, vPin) =>
      unless v == vPin do
        throw s!"VerifyElabV2: source set_option '{k}' conflicts with ImportManifestV2.pinnedOptions"
    | none => pure ()
  pure ()

/-- Parsed Lean 4.35–4.37 module header directives extracted from comment-stripped source. -/
structure V2SourceDirectives where
  isModuleFile    : Bool := false
  importEdges     : List ImportEdge := []
  sourceOptions   : List (String × OptionVal) := []
  normalizedSrc   : String := ""
  deriving BEq, Repr, Inhabited

def extractV2LinesLoop : List String → Bool → List ImportEdge → List String → Bool →
    Except String (Bool × List ImportEdge × List String)
  | [], isMod, impRev, normRev, _ => .ok (isMod, impRev.reverse, normRev.reverse)
  | line :: rest, isMod, impRev, normRev, inHeader => do
    let toks := splitWhitespaceTokens line
    match toks with
    | [] =>
      extractV2LinesLoop rest isMod impRev ("" :: normRev) inHeader
    | ["module"] =>
      if inHeader then
        extractV2LinesLoop rest true impRev ("" :: normRev) true
      else
        throw "VerifyElabV2: `module` directive must appear in file header"
    | "public" :: "import" :: "all" :: modNm :: [] =>
      extractV2LinesLoop rest isMod
        ({ target := modNm, isExported := true, importAll := true } :: impRev)
        (("import " ++ modNm) :: normRev) inHeader
    | "private" :: "import" :: "all" :: modNm :: [] =>
      extractV2LinesLoop rest isMod
        ({ target := modNm, isExported := false, importAll := true } :: impRev)
        (("import " ++ modNm) :: normRev) inHeader
    | "import" :: "all" :: modNm :: [] =>
      extractV2LinesLoop rest isMod
        ({ target := modNm, isExported := !isMod, importAll := true } :: impRev)
        (("import " ++ modNm) :: normRev) inHeader
    | "public" :: "import" :: modNm :: [] =>
      extractV2LinesLoop rest isMod
        ({ target := modNm, isExported := true, importAll := false } :: impRev)
        (("import " ++ modNm) :: normRev) inHeader
    | "private" :: "import" :: modNm :: [] =>
      extractV2LinesLoop rest isMod
        ({ target := modNm, isExported := false, importAll := false } :: impRev)
        (("import " ++ modNm) :: normRev) inHeader
    | "meta" :: "import" :: modNm :: [] =>
      extractV2LinesLoop rest isMod
        ({ target := modNm, isExported := false, importAll := false, isMeta := true } :: impRev)
        (("import " ++ modNm) :: normRev) inHeader
    | "import" :: modNm :: [] =>
      let impRev' :=
        if !modNm.startsWith "#" then
          { target := modNm, isExported := !isMod, importAll := false } :: impRev
        else impRev
      extractV2LinesLoop rest isMod impRev' (line :: normRev) inHeader
    | "set_option" :: key :: valTok :: [] => do
      let optVal ← parseOptionValToken valTok
      validateSafeOptionEntry key optVal
      extractV2LinesLoop rest isMod impRev ("" :: normRev) inHeader
    | "set_option" :: key :: valTok :: "in" :: restToks => do
      let optVal ← parseOptionValToken valTok
      validateSafeOptionEntry key optVal
      extractV2LinesLoop rest isMod impRev ((String.intercalate " " restToks) :: normRev) false
    | _ =>
      extractV2LinesLoop rest isMod impRev (line :: normRev) false

/-- Extract top-level Lean 4.37 `module`, `import` / `public import` / `private import` /
    `import all` / `meta import`, and validated `set_option` header lines, producing
    normalized source text compatible with the frozen `Ix 0.6` parser (`parseModuleBytesStrict`).
    Every `set_option` in the file is ALREADY validated by `validateSourceOptionsV2`! -/
def extractV2SourceDirectives (srcText : String) : Except String V2SourceDirectives := do
  let sourceOptions ← validateSourceOptionsV2 srcText
  let stripped := stripLeanComments srcText
  let (isModuleFile, importEdges, normLines) ←
    extractV2LinesLoop (stripped.splitOn "\n") false [] [] true
  pure {
    isModuleFile
    importEdges
    sourceOptions
    normalizedSrc := String.intercalate "\n" normLines
  }

/-! ## Section 4: `ImportBundleV2` & Visibility-Enforced Reconstruction -/

/-- Authenticated `Ix 0.7` import bundle pairing `ImportManifestV2` with Merkle proofs,
    authenticated parser spec, `RoleTableV6`, TC selection witnesses, transitive import graph,
    hidden targets, and `realizeConst` requests. -/
structure ImportBundleV2 where
  manifest       : ImportManifestV2
  parserSpec     : AuthParserSpecV1
  roleTableBytes : ByteArray
  tcWitnesses    : Array TcSelectionWitness := #[]
  symInclusions  : Array VerifiedSymInclusion := #[]
  /-- Transitive import graph of imported modules (used to deterministically compute
      uninterrupted `import all` reachability — caller CANNOT forge `seesPrivate = true`!). -/
  moduleGraph    : List (String × List ImportEdge) := []
  /-- Hidden targets excluded from visibility & realization lookups during elaboration. -/
  hiddenTargets  : List String := []
  /-- Optional `realizeConst` requests verified against Lean 4.37 visibility scoping. -/
  realizations   : Array VisibilityEnv.RealizeRequest := #[]

/-- Deterministically reconstructed `Ix 0.7` import + visibility state. -/
structure ValidatedImportsV2 where
  roleTable       : RoleTableV6
  roleTableDigest : AddressV1
  parserEnv       : IxParserEnv
  baseEnv         : IxElabEnv
  knownNames      : NameSet
  importedTcNames : NameSet
  visibilityEnv   : VisibilityEnv

/-- Deterministically construct `VisibilityEnv` from `(currModule, isModuleFile, directEdges,
    bundle.moduleGraph, bundle.manifest.visibilityMap, bundle.hiddenTargets)`.
    Fail-closed Lean 4.37 strict visibility: `seesPrivate = true` is ALWAYS granted ONLY to
    `currModule` and modules reached via an uninterrupted chain of `import all` edges! -/
def buildVisibilityEnvV2 (currModule : String) (isModuleFile : Bool)
    (directEdges : List ImportEdge) (bundle : ImportBundleV2) : VisibilityEnv :=
  let fullGraph := (currModule, directEdges) :: bundle.moduleGraph.filter (·.1 != currModule)
  let accesses := computeModuleAccesses fullGraph currModule true 256
  bundle.manifest.toVisibilityEnv currModule isModuleFile accesses bundle.hiddenTargets

def checkSymInclusionsVisibilityList (visEnv : VisibilityEnv) :
    List VerifiedSymInclusion → Except String Unit
  | [] => .ok ()
  | inc :: rest => do
    unless visEnv.canSeeConstName false inc.entry.fullName do
      throw s!"VerifyElabV2 (Visibility): imported symbol '{inc.entry.fullName}' violates Lean 4.37 module visibility (private declaration cannot leak across non-'import all' boundary or hidden target)"
    checkSymInclusionsVisibilityList visEnv rest

/-- Check every imported symbol inclusion in `symInclusions` against `visEnv`:
    rejects importing any `privateOnly` declaration from a module without effective `import all`
    or any hidden target! -/
def checkSymInclusionsVisibility (visEnv : VisibilityEnv)
    (incs : Array VerifiedSymInclusion) : Except String Unit :=
  checkSymInclusionsVisibilityList visEnv incs.toList

def checkRealizationsList (visEnv : VisibilityEnv) :
    List VisibilityEnv.RealizeRequest → Except String Unit
  | [] => .ok ()
  | req :: rest => do
    let _ ← visEnv.checkRealizeConst req
    checkRealizationsList visEnv rest

/-- Validate an `ImportBundleV2` against `expectedImportsAddr` (`ImportManifestV2` digest),
    deterministically reconstructing `parserEnv`, `baseEnv`, `knownNames`, `importedTcNames`,
    and `visibilityEnv`, while enforcing module visibility on ALL imported symbols and
    `realizeConst` requests! -/
def validateImportBundleV2 (bundle : ImportBundleV2) (expectedImportsAddr : AddressV1)
    (currModule : String) (isModuleFile : Bool) (directEdges : List ImportEdge) :
    Except String ValidatedImportsV2 := do
  let (rt, rtDigest) ← validateRoleTableV6Bytes bundle.roleTableBytes
  unless rtDigest == bundle.manifest.base.roleTableDigest do
    throw "VerifyElabV2: RoleTableV6 digest does not match ImportManifestV2.base.roleTableDigest"
  validateManifestV2 bundle.manifest expectedImportsAddr
  let parserEnv ← verifyAndReconstructParserEnv bundle.parserSpec bundle.manifest.base.parserEnvRoot
  checkDefense3WitnessedTcCoe bundle.manifest.base bundle.tcWitnesses
  let visEnv := buildVisibilityEnvV2 currModule isModuleFile directEdges bundle
  checkSymInclusionsVisibility visEnv bundle.symInclusions
  checkRealizationsList visEnv bundle.realizations.toList
  let (baseEnv, knownNames, importedTcNames) ←
    reconstructBaseEnvFromInclusions bundle.manifest.base bundle.symInclusions
  pure {
    roleTable := rt
    roleTableDigest := rtDigest
    parserEnv
    baseEnv
    knownNames
    importedTcNames
    visibilityEnv := visEnv
  }

/-! ## Section 5: Tier-1 Anti-Smuggling, `Prop` Certification, and Visibility Checks -/

/-- Banned command/macro/sorry syntax node kinds that MUST NOT appear inside a Tier-1
    `theorem` proof body or `where` clause (blocking command/macro smuggling escaping `by`). -/
def isSmuggledBodySyntaxKind (k : Ix.Name) : Bool :=
  k == SyntaxKind.macroDecl ||
  k == SyntaxKind.notationDecl ||
  k == SyntaxKind.importDecl ||
  k == SyntaxKind.hashImport ||
  k == SyntaxKind.buildMapDecl ||
  k == SyntaxKind.namespaceDecl ||
  k == SyntaxKind.sectionDecl ||
  k == SyntaxKind.endDecl ||
  k == SyntaxKind.openDecl ||
  k == SyntaxKind.variableDecl ||
  k == SyntaxKind.universeDecl ||
  k == SyntaxKind.defDecl ||
  k == SyntaxKind.abbrevDecl ||
  k == SyntaxKind.theoremDecl ||
  k == SyntaxKind.axiomDecl ||
  k == SyntaxKind.opaqueDecl ||
  k == SyntaxKind.instanceDecl ||
  k == SyntaxKind.inductiveDecl ||
  k == SyntaxKind.structureDecl ||
  k == SyntaxKind.classDecl ||
  k == SyntaxKind.sorryTerm ||
  k == SyntaxKind.tacticSorry

/-- Banned raw atom/identifier tokens inside a Tier-1 `theorem` `by` block or `where` clause. -/
def isSmuggledBodyAtom (s : String) : Bool :=
  s == "set_option" ||
  s == "sorry" ||
  s == "sorryAx" ||
  s == "admit" ||
  s == "native_decide" ||
  s == "_Ix.decideCert" ||
  s == "Lean.ofReduceBool" ||
  s == "Lean.ofReduceNat" ||
  s == "Lean.trustCompiler" ||
  s == "macro" ||
  s == "macro_rules" ||
  s == "notation" ||
  s == "syntax" ||
  s == "unsafe"

/-- Recursively verify that a Tier-1 theorem body (`by <tactics>` and any wrapping `where`
    `letRecTerm`) contains ZERO smuggled commands, macros, notations, `set_option`, `sorry`,
    or banned oracle axioms. -/
def checkTheoremBodyNoSmugglingAux : Nat → Stx → Except String Unit
  | 0, _ => throw "VerifyElabV2 (Tier 1): fuel exhausted scanning theorem body for smuggling"
  | fuel + 1, stx =>
    match stx with
    | .atom _ sym =>
      let txt := Sym.toString sym
      if isSmuggledBodyAtom txt then
        throw s!"VerifyElabV2 (Tier 1): forbidden token '{txt}' smuggled inside theorem proof body"
      else pure ()
    | .ident _ rawSym idF =>
      let rawTxt := Sym.toString rawSym
      let idTxt := Name.toStringTotal (FName.toIxName idF)
      if isSmuggledBodyAtom rawTxt || isSmuggledBodyAtom idTxt then
        throw s!"VerifyElabV2 (Tier 1): forbidden identifier '{idTxt}' smuggled inside theorem proof body"
      else pure ()
    | .node _ kF args =>
      let k := FName.toIxName kF
      if isSmuggledBodySyntaxKind k then
        throw s!"VerifyElabV2 (Tier 1): forbidden command/macro/sorry syntax node inside theorem proof body"
      else
        checkTheoremBodyNoSmugglingAux fuel args
    | .scons h t => do
      checkTheoremBodyNoSmugglingAux fuel h
      checkTheoremBodyNoSmugglingAux fuel t
    | _ => pure ()

def checkTheoremBodyNoSmuggling (bodyStx : Stx) : Except String Unit :=
  checkTheoremBodyNoSmugglingAux (Stx.totalNodes bodyStx + 16) bodyStx

/-- Check whether `declKind` is strictly forbidden from accepting a Tier-1 `proofWitness?`
    (`def`, `abbrev`, `opaque`, `inductive`, `structure`, `class`, `axiom` MUST ALWAYS
    undergo full deterministic elaboration!). -/
def declKindForbidsProofWitness : DeclKind → Bool
  | .thm  => false
  | .inst => false -- further gated by `isPropTypePure`: non-`Prop` instances are rejected!
  | _     => true

def validateTier1WitnessTargetsList (modIdx : ModuleIndex) :
    List TheoremProofWitnessV2 → Except String Unit
  | [] => .ok ()
  | w :: rest => do
    let some dIdx := modIdx.declByName.get? w.declName
      | throw s!"VerifyElabV2 (Tier 1): proof witness targets undeclared constant '{w.declName}'"
    let some decl := modIdx.decls[dIdx]?
      | throw s!"VerifyElabV2 (Tier 1): internal index mismatch for '{w.declName}'"
    if declKindForbidsProofWitness decl.kind then
      throw s!"VerifyElabV2 (Tier 1): proofWitness? is FORBIDDEN on non-Prop declaration '{w.declName}' (kind={repr decl.kind}); full deterministic elaboration is mandatory"
    let cmd := decl.stx
    let (isUnsafe, isPartial) := extractSafetyModifiers (Syntax.getArg cmd 0)
    if isUnsafe || isPartial then
      throw s!"VerifyElabV2 (Tier 1): proofWitness? forbidden on unsafe/partial declaration '{w.declName}'"
    let optTypeNode := Syntax.getArg cmd 6
    if Syntax.isNone optTypeNode || Syntax.isMissing optTypeNode then
      throw s!"VerifyElabV2 (Tier 1): witnessed theorem '{w.declName}' requires an explicit type signature P : Prop"
    if Syntax.getNumArgs cmd ≥ 9 then
      checkTheoremBodyNoSmuggling (Syntax.getArg cmd 8)
    else
      throw s!"VerifyElabV2 (Tier 1): witnessed theorem '{w.declName}' must use `:= <body/by ...>` syntax"
    if hasLooseBVars w.proofTerm || hasExprMVar w.proofTerm || hasExprLevelMVar w.proofTerm then
      throw s!"VerifyElabV2 (Tier 1): proof witness for '{w.declName}' is not closed"
    if exprMentionsBannedAxiom w.proofTerm then
      throw s!"Pollack Defense 5: proof witness for '{w.declName}' references banned axiom"
    validateTier1WitnessTargetsList modIdx rest

/-- Validate ALL Tier-1 witness targets against `modIdx` BEFORE elaboration:
    1. Every witness `w` MUST name a declaration declared in `modIdx`.
    2. **CRITICAL INVARIANT 1:** `def`, `abbrev`, `opaque`, `inductive`, `structure`, `class`,
       and `axiom` UNCONDITIONALLY REJECT `proofWitness?`!
    3. Target declaration MUST NOT be `unsafe` or `partial`.
    4. Target declaration MUST have an explicit type signature `P`.
    5. Target declaration's body MUST pass `checkTheoremBodyNoSmuggling`.
    6. **CRITICAL INVARIANT 3:** Witness `proofTerm` MUST be closed and pass Defense 5
       (zero `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`,
       `_Ix.decideCert`). -/
def validateTier1WitnessTargets (modIdx : ModuleIndex) (wb : ProofWitnessBundleV2) :
    Except String Unit :=
  validateTier1WitnessTargetsList modIdx wb.witnesses.toList

/-- Pure `Prop` sort verification (`Γ ⊢ ty : Sort 0`):
    returns `true` ONLY when `inferTypePure` infers a sort whose normalized universe level
    is strictly `Level.zero` (`Prop`). Returns `false` for `Type u`, `Sort (u+1)`, `Nat`,
    `Inhabited Nat`, `Prop` itself (`Prop : Type 0`), or any non-`Prop` type! -/
def isPropTypePure (ctx : ElabContext) (st : ElabState) (fuel : Nat) (ty : Ix.Expr) :
    Except String Bool :=
  match inferTypePure ctx st fuel ty with
  | .error e => .error s!"VerifyElabV2 (Tier 1): failed inferring sort of statement type: {e.msg}"
  | .ok tySort st1 =>
    let tySortW := whnfPure ctx st1 fuel tySort
    match stripMData tySortW with
    | .sort lvl _ =>
      let lvl' := normalizeLevel (instantiateLevelMVarsPure st1.mctx 32 lvl)
      match lvl' with
      | .zero _ => .ok true
      | _       => .ok false
    | _ => .ok false

/-- Check that every constant `.const nm _ _` referenced by `e` is visible in `visEnv`
    at scope `inPublicScope` (blocking private import leaks and hidden targets!). -/
def checkExprVisibilityAux (visEnv : VisibilityEnv) (inPublicScope : Bool) :
    Nat → Ix.Expr → Except String Unit
  | 0, _ => throw "VerifyElabV2 (Visibility): fuel exhausted checking expression visibility"
  | fuel + 1, e =>
    match e with
    | .const nm _ _ => do
      let nmStr := Name.toStringTotal nm
      unless visEnv.canSeeConstName inPublicScope nmStr do
        throw s!"VerifyElabV2 (Visibility): constant '{nmStr}' is not visible in current scope (private import leak or hidden target)"
      pure ()
    | .app f a _ => do
      checkExprVisibilityAux visEnv inPublicScope fuel f
      checkExprVisibilityAux visEnv inPublicScope fuel a
    | .lam _ ty body _ _ | .forallE _ ty body _ _ => do
      checkExprVisibilityAux visEnv inPublicScope fuel ty
      checkExprVisibilityAux visEnv inPublicScope fuel body
    | .letE _ ty val body _ _ => do
      checkExprVisibilityAux visEnv inPublicScope fuel ty
      checkExprVisibilityAux visEnv inPublicScope fuel val
      checkExprVisibilityAux visEnv inPublicScope fuel body
    | .proj tyNm _ s _ => do
      let tyStr := Name.toStringTotal tyNm
      unless visEnv.canSeeConstName inPublicScope tyStr do
        throw s!"VerifyElabV2 (Visibility): projected structure '{tyStr}' is not visible in current scope"
      checkExprVisibilityAux visEnv inPublicScope fuel s
    | .mdata _ inner _ =>
      checkExprVisibilityAux visEnv inPublicScope fuel inner
    | _ => pure ()

def checkExprVisibility (visEnv : VisibilityEnv) (inPublicScope : Bool) (e : Ix.Expr) :
    Except String Unit :=
  checkExprVisibilityAux visEnv inPublicScope 4096 e

/-- Verify visibility confinement across ALL declarations in the elaborated module:
    - Public declaration types MUST NOT reference `privateOnly` declarations (neither local
      nor imported, even with `import all`!).
    - Declaration bodies/proofs and Tier-1 witnesses MUST NOT reference `privateOnly`
      declarations from non-`import all` modules or hidden targets!
    - `@[expose]` declaration bodies are checked in public scope (`inPublicScope = true`). -/
def checkElaboratedEnvVisibility (elabEnv : IxElabEnv) (modIdx : ModuleIndex)
    (visEnv : VisibilityEnv) : Except String Unit := do
  for decl in modIdx.decls do
    match elabEnv.find? decl.fullName with
    | none => pure ()
    | some ci =>
      let cnst := Expr.ConstantInfo.getCnstPure ci
      let attrs := extractDeclAttributes (Syntax.getArg decl.stx 0)
      let isPublicDecl := !decl.scope.isPrivate
      let isExposedBody := isPublicDecl && (decl.kind == .abbrev || attrs.contains (Name.simple (str% "expose")))
      -- Type signature of a public declaration is checked in public scope!
      checkExprVisibility visEnv isPublicDecl cnst.type
      match ci with
      | .defnInfo d   => checkExprVisibility visEnv isExposedBody d.value
      | .thmInfo t    => checkExprVisibility visEnv false t.value
      | .opaqueInfo o => checkExprVisibility visEnv false o.value
      | .inductInfo iv =>
        for ctorNm in iv.ctors do
          if let some cci := elabEnv.find? ctorNm then
            checkExprVisibility visEnv isPublicDecl (Expr.ConstantInfo.getCnstPure cci).type
      | _ => pure ()
  pure ()

/-! ## Section 6: Tier-1 Header-Only Statement Certification & Hybrid Module Elaborator -/

/-- Elaborate ONLY the declaration header (`P`, binders, explicit universe params) of a
    witnessed `theorem` (or `Prop`-typed `instance`), verify `P : Prop`, verify Pollack
    Defense 5 on `P` and `w.proofTerm`, and install `.thmInfo` with `w.proofTerm` —
    **completely skipping re-elaboration of the `by <tactics>` proof search**! -/
def elabTier1WitnessedDecl (ctx : ElabContext) (st : ElabState) (decl : ModuleDecl)
    (w : TheoremProofWitnessV2) (fuel : Nat := 128) : Except String ElabState := do
  if declKindForbidsProofWitness decl.kind then
    throw s!"VerifyElabV2 (Tier 1): proofWitness? forbidden on non-Prop declaration '{decl.fullName}'"
  let cmd := decl.stx
  let (isUnsafe, isPartial) := extractSafetyModifiers (Syntax.getArg cmd 0)
  if isUnsafe || isPartial then
    throw s!"VerifyElabV2 (Tier 1): witnessed theorem '{decl.fullName}' cannot be unsafe or partial"
  let vPrefNode := Syntax.getArg cmd 5
  let retContract := (decodeContractPrefix vPrefNode).toValueContract
  unless retContract == .shared do
    throw s!"VerifyElabV2 (Tier 1): witnessed theorem '{decl.fullName}' forbids non-shared value contract"
  let optTypeNode := Syntax.getArg cmd 6
  if Syntax.isNone optTypeNode || Syntax.isMissing optTypeNode then
    throw s!"VerifyElabV2 (Tier 1): witnessed theorem '{decl.fullName}' requires explicit type P : Prop"
  if Syntax.getNumArgs cmd ≥ 9 then
    checkTheoremBodyNoSmuggling (Syntax.getArg cmd 8)
  else
    throw s!"VerifyElabV2 (Tier 1): witnessed theorem '{decl.fullName}' missing `:=` body"
  let s1 : ElabState := match st with | ⟨env, _, nextIdx, _, _⟩ => ⟨env, {}, nextIdx, [], #[]⟩
  let rawVarGroups := decodeBinderNodesLoop decl.scope.varBinders.toList []
  let rawParamGroups := decodeBinderNodesLoop (Syntax.getArgs (Syntax.getArg cmd 4)).toList []
  let varGroups := filterUsedVarGroups rawVarGroups rawParamGroups [optTypeNode]
  -- Defense 1: ZERO auto-implicit insertion!
  let paramGroups := varGroups ++ rawParamGroups
  let ctx1 : ElabContext := { ctx with
    lctx := LocalContext.empty, scope := decl.scope
    currDecl? := some decl.fullName, univParams := decl.univParams }
  let (paramFVars, ctx2, s2) ←
    match elabBinderGroupsCorePure ctx1 s1 fuel paramGroups with
    | .ok (pfvs, c2) st2 => .ok (pfvs, c2, st2)
    | .error e => .error s!"VerifyElabV2 (Tier 1): binder elaboration failed for '{decl.fullName}': {e.msg}"
  let (retTy, s3) ←
    match elabTermCoreDirect ctx2 s2 fuel optTypeNode none with
    | .error e => .error s!"VerifyElabV2 (Tier 1): statement type elaboration failed for '{decl.fullName}': {e.msg}"
    | .ok t sa =>
      match ensureSortIfNotForallPure ctx2 sa 32 t with
      | .error e => .error s!"VerifyElabV2 (Tier 1): statement type is not a Sort for '{decl.fullName}': {e.msg}"
      | .ok _ sb => .ok (instantiateMVarsPure sb.mctx 32 t, sb)
  let finalType0 := instantiateMVarsPure s3.mctx 32 (mkForallFVarsPure ctx2 paramFVars retTy .shared)
  let (finalType, s3) := promoteTypeStarLevelMVarsPure (decl.univParams ++ decl.scope.levelNames) s3 finalType0
  if hasExprLevelMVar finalType || hasExprMVar finalType || hasLooseBVars finalType then
    throw s!"VerifyElabV2 (Tier 1): statement type of '{decl.fullName}' has unresolved metavariables or loose BVars"
  -- CRITICAL FAIL-CLOSED INVARIANT 1: verify `finalType : Prop` (`Sort 0`)!
  let isP ← isPropTypePure { ctx1 with lctx := LocalContext.empty } s3 64 finalType
  unless isP do
    throw s!"VerifyElabV2 (Tier 1): proofWitness? REJECTED on non-Prop declaration '{decl.fullName}' (statement type is not in Prop!)"
  let finalLvls := Array.mk (dedupNamesAcc [] (decl.univParams ++ decl.scope.levelNames ++ s3.autoBoundUnivs))
  unless w.levelParams == finalLvls do
    throw s!"VerifyElabV2 (Tier 1): witness levelParams {repr w.levelParams} != certified header levelParams {repr finalLvls} for '{decl.fullName}'"
  if exprMentionsBannedAxiom finalType || exprMentionsBannedAxiom w.proofTerm then
    throw s!"Pollack Defense 5: witnessed theorem '{decl.fullName}' references banned axiom"
  if exprViolatesSafety s3.env false false finalType || exprViolatesSafety s3.env false false w.proofTerm then
    throw s!"Pollack Defense 5: witnessed theorem '{decl.fullName}' references unsafe or partial constant"
  -- Install strictly as opaque `.thmInfo` (proof-irrelevant; NEVER delta-unfolded!).
  let thmCi : Ix.ConstantInfo := .thmInfo {
    cnst := { name := decl.fullName, levelParams := finalLvls, type := finalType }
    value := w.proofTerm
    all := #[decl.fullName]
  }
  let env1 := s3.env.addConst thmCi
  let attrs := extractDeclAttributes (Syntax.getArg cmd 0)
  let env2 :=
    if decl.kind == .inst || attrs.contains (Name.simple (str% "instance")) then
      let (_, retBody) := peelInstanceBinders 128 finalType 0
      let (headClass, _) := getAppFnArgs (stripMData retBody)
      match headClass with
      | .const className _ _ => env1.addInstance { instName := decl.fullName, className }
      | _ => env1
    else env1
  let env3 :=
    if attrs.contains (Name.simple (str% "simp")) then
      env2.addInstance { instName := decl.fullName, className := Name.mkStr2 (str% "_Ix") (str% "simpLemma") }
    else env2
  pure (setEnvPure s3 env3)

/-- Elaborate a module using Tier-1 statement-only certification for witnessed `Prop`-typed
    `theorem` / `Prop`-`instance` declarations and full deterministic `CorePure` elaboration
    for all non-witnessed declarations (`def`, `abbrev`, `opaque`, non-`Prop` `instance`,
    `inductive`, `structure`, `class`, unwitnessed `theorem`). -/
def elabModuleWithTier1Witnesses (modStx : Stx) (initEnv : IxElabEnv := IxElabEnv.empty)
    (seedPrelude : Bool := true) (wb? : Option ProofWitnessBundleV2 := none) :
    Except String (IxElabEnv × Array Ix.Name) := do
  let modIdx ← buildModuleIndex modStx
  if let some wb := wb? then
    validateTier1WitnessTargets modIdx wb
  let baseEnv0 := initEnv.withImportMap (initEnv.importMap.merge modIdx.importMap)
  let baseEnv1 := baseEnv0.addMacroRules modIdx.macroRules.toList
  let baseEnv := if seedPrelude then seedCorePreludeIfMissing baseEnv1 modIdx else baseEnv1
  let sched ← scheduleModuleDeclsMap modIdx baseEnv.consts
  let initCtx : ElabContext := { modIdx := sched.modIdx }
  let mut curSt : ElabState := { env := baseEnv }
  let declList := sched.modIdx.decls.toList
  let mut certifiedTier1 : Array Ix.Name := #[]
  for scc in sched.sccs do
    let sccDecls := collectSccDeclsLoop declList scc.declIdxs.toList []
    if sccDecls.isEmpty then continue
    let allInd := allDeclsAreIndLoop sccDecls.toList
    if allInd then
      -- Inductive/structure/class SCCs NEVER accept proofWitness?.
      if let some wb := wb? then
        for d in sccDecls do
          if (wb.findByName? d.fullName).isSome then
            throw s!"VerifyElabV2 (Tier 1): proofWitness? forbidden on inductive/structure/class '{d.fullName}'"
      match elabInductiveSCCCorePure initCtx curSt sccDecls 128 with
      | .ok _ st1 => curSt := st1
      | .error e  => throw e.msg
    else
      let witnessedInScc : Array (ModuleDecl × TheoremProofWitnessV2) := match wb? with
        | none => #[]
        | some wb => sccDecls.filterMap fun (d : ModuleDecl) => (wb.findByName? d.fullName).map (d, ·)
      if witnessedInScc.isEmpty then
        match elabValueSCCCorePure initCtx curSt sccDecls (scc.kind != SccKind.singleNonRec) 128 with
        | .ok _ st1 => curSt := st1
        | .error e  => throw e.msg
      else
        unless sccDecls.size == 1 && witnessedInScc.size == 1 do
          throw "VerifyElabV2 (Tier 1): proofWitness? is forbidden inside mutual recursive SCCs"
        let (decl, wit) := witnessedInScc[0]!
        curSt ← elabTier1WitnessedDecl initCtx curSt decl wit 128
        certifiedTier1 := certifiedTier1.push decl.fullName
  -- Ensure every supplied witness was genuinely consumed and certified!
  if let some wb := wb? then
    for w in wb.witnesses do
      unless certifiedTier1.contains w.declName do
        throw s!"VerifyElabV2 (Tier 1): unconsumed proof witness for '{w.declName}'"
  pure (curSt.env, certifiedTier1)

/-! ## Section 7: `verifyStandaloneElabV2` and `verifyPairedElabV2` -/

/-- Successful result of standalone `Ix 0.7` `ElabClaimV2` verification. -/
structure VerifiedElabV2 where
  claim              : ElabClaimV2
  claimDigest        : AddressV1
  outputAddr         : AddressV1
  importsAddr?       : Option AddressV1
  roleTableDigest?   : Option AddressV1
  proofWitnessAddr?  : Option AddressV1
  certifiedTheorems  : Array Ix.Name
  appliedOptions     : List (String × OptionVal)
  constantCount      : Nat

/-- Successful result of paired `Ix 0.7` verification linking `ElabClaimV2` (Tier-1 statement
    certification + Pollack Defenses 1–5 + Visibility) to an unconditional `ClaimV1.checkEnv`
    or `ClaimV1.check` (`IxCK`/`IxVM` typing `Γ ⊢ e : P`). -/
structure PairedElabLinkV2 where
  elabResult  : VerifiedElabV2
  targetClaim : ClaimV1
  linkedAddr  : AddressV1

/-- Post-elaboration Pollack Defenses 3, 4, 5 AND Lean 4.37 Visibility Confinement. -/
def checkPostElabDefensesV2
    (elabEnv : IxElabEnv)
    (modStx : Stx)
    (modIdx : ModuleIndex)
    (surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm))
    (importBundle? : Option ImportBundleV2)
    (importedTcNames : NameSet)
    (visEnv : VisibilityEnv) : Except String Unit := do
  -- Defense 4: non-bypassable AST check on every surface `match` expression.
  checkDefense4ModuleSyntax elabEnv modStx
  for (indName, arms) in surfaceMatches do
    checkDefense4SurfaceMatch elabEnv indName arms
  -- Defense 3: every external TC/coercion lookup bound to a contiguous higher-priority witness.
  if let some bundle := importBundle? then
    let queries := extractElaboratedTcQueries elabEnv modIdx importedTcNames
    verifyElaboratedTcQueriesBound queries bundle.manifest.base bundle.tcWitnesses
  -- Defense 5: unconditionally reject sorryAx / ofReduceBool / ofReduceNat / trustCompiler / _Ix.decideCert / unsafe / partial.
  checkDefense5NoSorryUnsafePartial elabEnv
  -- Lean 4.37 module visibility confinement (no private import leaks, no hidden targets!).
  checkElaboratedEnvVisibility elabEnv modIdx visEnv

/-- Resolved import + visibility bundle state returned by `resolveImportsV2`. -/
structure ResolvedImportsV2 where
  roleTable?      : Option RoleTableV6
  roleTableDigest? : Option AddressV1
  parserEnv       : IxParserEnv
  baseEnv         : IxElabEnv
  knownNames      : NameSet
  importedTcNames : NameSet
  visEnv          : VisibilityEnv

/-- Authenticate `ImportBundleV2` against `ec.base.importsAddr` (fail-closed on mismatch). -/
def resolveImportsV2 (ec : ElabClaimV2) (dirs : V2SourceDirectives)
    (importBundle? : Option ImportBundleV2) : Except String ResolvedImportsV2 :=
  match ec.base.importsAddr, importBundle? with
  | some expImp, some bundle => do
    checkOptionsAgainstPinned dirs.sourceOptions bundle.manifest.pinnedOptions
    let v ← validateImportBundleV2 bundle expImp ec.moduleName dirs.isModuleFile dirs.importEdges
    pure {
      roleTable? := some v.roleTable
      roleTableDigest? := some v.roleTableDigest
      parserEnv := v.parserEnv
      baseEnv := v.baseEnv
      knownNames := v.knownNames
      importedTcNames := v.importedTcNames
      visEnv := v.visibilityEnv
    }
  | some _, none =>
    throw "VerifyElabV2: ElabClaimV2 specifies importsAddr but no ImportBundleV2 was provided"
  | none, some _ =>
    throw "VerifyElabV2: ElabClaimV2 has importsAddr = none, so supplying an ImportBundleV2 is forbidden"
  | none, none =>
    let emptyVis : VisibilityEnv := {
      currModule := ec.moduleName
      isModuleFile := dirs.isModuleFile
      moduleAccesses := computeModuleAccesses [(ec.moduleName, dirs.importEdges)] ec.moduleName true 256
    }
    pure {
      roleTable? := none
      roleTableDigest? := none
      parserEnv := defaultParserEnv
      baseEnv := IxElabEnv.empty
      knownNames := NameSet.empty
      importedTcNames := NameSet.empty
      visEnv := emptyVis
    }

/-- Authenticate Tier-1 `ProofWitnessBundleV2` against `ec.proofWitness?` (fail-closed on mismatch). -/
def resolveProofWitnessV2 (ec : ElabClaimV2) (proofWitnessBundle? : Option ProofWitnessBundleV2) :
    Except String Unit :=
  match ec.proofWitness?, proofWitnessBundle? with
  | some expWit, some wb => validateProofWitnessBundleV2 wb expWit
  | some _, none =>
    throw "VerifyElabV2 (Tier 1): ElabClaimV2 specifies proofWitness? but no ProofWitnessBundleV2 was provided"
  | none, some _ =>
    throw "VerifyElabV2 (Tier 1): ElabClaimV2 has proofWitness? = none, so supplying a ProofWitnessBundleV2 is forbidden"
  | none, none => pure ()

/-- Run Pollack Defense 1 against `modStx` using either the authenticated manifest or a zero dummy. -/
def checkDefense1OptV2 (srcText : String) (importBundle? : Option ImportBundleV2)
    (modStx : Stx) (knownNames : NameSet) : Except String Unit :=
  match importBundle? with
  | some bundle => checkDefense1NoAutoImplicit srcText bundle.manifest.base modStx knownNames
  | none =>
    let dummyManifest : ImportManifestV1 := {
      dirRoot := AddressV1.zero
      entryCount := 0
      parserEnvRoot := AddressV1.zero
      tcRoot := AddressV1.zero
      tcEntryCount := 0
      roleTableDigest := AddressV1.zero
      autoImplicitAllowed := false
      relaxedAutoImplicitAllowed := false
    }
    checkDefense1NoAutoImplicit srcText dummyManifest modStx knownNames

/-- Verify optional `ec.base.syntaxAddr` against `syntaxAddrV1 modStx`. -/
def checkOptSyntaxAddrV2 (syntaxAddr? : Option AddressV1) (actualStxAddr : AddressV1) :
    Except String Unit :=
  match syntaxAddr? with
  | none => pure ()
  | some expStx =>
    if actualStxAddr == expStx then pure ()
    else throw s!"VerifyElabV2: syntaxAddr B2M16 mismatch (got {actualStxAddr}, expected {expStx})"

/-- Validate optional Tier-1 witness targets against `modIdx`. -/
def checkOptTier1TargetsV2 (modIdx : ModuleIndex)
    (proofWitnessBundle? : Option ProofWitnessBundleV2) : Except String Unit :=
  match proofWitnessBundle? with
  | none => pure ()
  | some wb => validateTier1WitnessTargets modIdx wb

/-- Pure `Ix 0.7` ("Gauss") standalone verification entrypoint for `ElabClaimV2`:
    1. Decodes `ElabClaimV2` (rejecting retired `FLAG_FULL_COMPILER = 0x10`).
    2. Binds exact raw `srcBytes` (`B2M16`) and enforces Defense 2 UTF-8/bidi/invisible ban.
    3. Enforces safe `set_option` allowlist (hard-banning `autoImplicit`, `relaxedAutoImplicit`,
       `debug.*`, `compiler.*`, `unsafe*`) and extracts Lean 4.37 `module`/`import all` headers.
    4. Authenticates `ImportBundleV2` (`ImportManifestV2` with `irRoot`, `extRoot`,
       `visibilityMap`, `pinnedOptions`) and computes deterministic `VisibilityEnv`.
    5. Validates `ProofWitnessBundleV2` (`proofWitness?`) fail-closed (`none`/`some` mismatch
       rejected, `.parseOnly` rejects `proofWitness?`, Defense 5 on every witness!).
    6. Parses strictly, enforces Defense 1 (no unbound auto-implicits across all decl kinds),
       and runs `elabModuleWithTier1Witnesses` (rejecting `proofWitness?` on ANY non-`Prop`
       declaration while skipping `by ...` proof search on verified `Prop` theorems!).
    7. Enforces Defenses 3, 4, 5 + module visibility confinement and exact `outputAddr` parity. -/
def verifyStandaloneElabV2
    (claimBytes : ByteArray)
    (srcBytes : ByteArray)
    (importBundle? : Option ImportBundleV2 := none)
    (proofWitnessBundle? : Option ProofWitnessBundleV2 := none)
    (targetConstName? : Option Ix.Name := none)
    (surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm) := #[])
    (adviceMap : List (Ixon.Univ × Ixon.Univ) := []) : Except String VerifiedElabV2 := do
  let ec ← ElabClaimV2.decode claimBytes
  let actualSrcAddr := AddressV1.b2m16Pure srcBytes
  unless actualSrcAddr == ec.base.sourceAddr do
    throw s!"VerifyElabV2: sourceAddr B2M16 mismatch (got {actualSrcAddr}, expected {ec.base.sourceAddr})"
  let srcSym := Sym.ofUInt8List srcBytes.data.toList
  unless Sym.validateUtf8SourceSafe srcSym do
    throw "Pollack Defense 2: invalid UTF-8 or banned bidi/invisible/control character in source"
  let srcText := Sym.toString srcSym

  -- Safe `set_option` allowlist and Lean 4.37 module/import-all header extraction.
  let dirs ← extractV2SourceDirectives srcText
  -- Authenticate `ImportBundleV2` + `ImportManifestV2` + `RoleTableV6` + `VisibilityEnv`.
  let imp ← resolveImportsV2 ec dirs importBundle?
  -- Authenticate Tier-1 `ProofWitnessBundleV2` against `ec.proofWitness?`.
  resolveProofWitnessV2 ec proofWitnessBundle?
  -- Parse normalized source strictly (Defense 2 + Defense 1) using ONLY reconstructed `parserEnv`.
  let (modStx, _) ← parseModuleBytesStrict (Sym.ofString dirs.normalizedSrc) imp.parserEnv
  -- Defense 1: no unbound auto-implicit variables across ALL decl kinds.
  checkDefense1OptV2 srcText importBundle? modStx imp.knownNames
  -- Verify optional `syntaxAddr`.
  let actualStxAddr := syntaxAddrV1 modStx
  checkOptSyntaxAddrV2 ec.base.syntaxAddr actualStxAddr
  -- Index module and pre-validate Tier-1 witness targets (forbidding `proofWitness?` on non-`Prop` decls!).
  let modIdx ← buildModuleIndex modStx
  checkOptTier1TargetsV2 modIdx proofWitnessBundle?

  match ec.base.kind with
  | .parseOnly =>
    if ec.base.seedPrelude || ec.base.syntaxAddr.isSome || ec.base.exportsAddr.isSome || ec.proofWitness?.isSome then
      throw "VerifyElabV2: parseOnly ElabClaimV2 forbids seedPrelude/syntaxAddr/exportsAddr/proofWitness?"
    unless actualStxAddr == ec.base.outputAddr do
      throw s!"VerifyElabV2: parseOnly outputAddr mismatch (got {actualStxAddr}, expected {ec.base.outputAddr})"
    pure {
      claim := ec
      claimDigest := ec.commitV2
      outputAddr := actualStxAddr
      importsAddr? := ec.base.importsAddr
      roleTableDigest? := imp.roleTableDigest?
      proofWitnessAddr? := ec.proofWitness?
      certifiedTheorems := #[]
      appliedOptions := dirs.sourceOptions
      constantCount := 0
    }
  | .alphaEnv =>
    let (elabEnv, certThms) ← elabModuleWithTier1Witnesses modStx imp.baseEnv ec.base.seedPrelude proofWitnessBundle?
    checkPostElabDefensesV2 elabEnv modStx modIdx surfaceMatches importBundle? imp.importedTcNames imp.visEnv
    let actualOut ← alphaEnvAddrV1 elabEnv
    unless actualOut == ec.base.outputAddr do
      throw s!"VerifyElabV2: alphaEnv outputAddr mismatch (got {actualOut}, expected {ec.base.outputAddr})"
    pure {
      claim := ec
      claimDigest := ec.commitV2
      outputAddr := actualOut
      importsAddr? := ec.base.importsAddr
      roleTableDigest? := imp.roleTableDigest?
      proofWitnessAddr? := ec.proofWitness?
      certifiedTheorems := certThms
      appliedOptions := dirs.sourceOptions
      constantCount := elabEnv.constOrder.length
    }
  | .ixonEnv =>
    let (elabEnv, certThms) ← elabModuleWithTier1Witnesses modStx imp.baseEnv ec.base.seedPrelude proofWitnessBundle?
    checkPostElabDefensesV2 elabEnv modStx modIdx surfaceMatches importBundle? imp.importedTcNames imp.visEnv
    let liteV6 ← compileClosedEnvV6 elabEnv imp.roleTable? adviceMap
    let some rootAddr := canonicalMerkleRootV6 liteV6
      | throw "VerifyElabV2: IxonLiteV6 produced no claimable ConstantV6 records"
    unless rootAddr == ec.base.outputAddr do
      throw s!"VerifyElabV2: ixonEnv MerkleV1 root mismatch (got {rootAddr}, expected {ec.base.outputAddr})"
    pure {
      claim := ec
      claimDigest := ec.commitV2
      outputAddr := rootAddr
      importsAddr? := ec.base.importsAddr
      roleTableDigest? := imp.roleTableDigest?
      proofWitnessAddr? := ec.proofWitness?
      certifiedTheorems := certThms
      appliedOptions := dirs.sourceOptions
      constantCount := liteV6.consts.size
    }
  | .singleConst =>
    if ec.base.exportsAddr.isSome then
      throw "VerifyElabV2: singleConst ElabClaimV2 forbids exportsAddr"
    let some targetName := targetConstName?
      | throw "VerifyElabV2: singleConst claim requires explicit authenticated targetConstName?"
    unless modIdx.declByName.contains targetName do
      throw s!"VerifyElabV2: target constant '{targetName}' is not declared in source module"
    let (elabEnv, certThms) ← elabModuleWithTier1Witnesses modStx imp.baseEnv ec.base.seedPrelude proofWitnessBundle?
    checkPostElabDefensesV2 elabEnv modStx modIdx surfaceMatches importBundle? imp.importedTcNames imp.visEnv
    let liteV6 ← compileClosedEnvV6 elabEnv imp.roleTable? adviceMap
    let some targetAddr64 := liteV6.named.get? targetName
      | throw s!"VerifyElabV2: target constant '{targetName}' not found in compiled ConstantV6 env"
    unless liteV6.claimable.contains targetAddr64 do
      throw s!"VerifyElabV2: target constant '{targetName}' is not claimable (unsafe/partial/inert)"
    let targetAddr := addrV1Of64 targetAddr64
    unless targetAddr == ec.base.outputAddr do
      throw s!"VerifyElabV2: singleConst outputAddr mismatch (got {targetAddr}, expected {ec.base.outputAddr})"
    pure {
      claim := ec
      claimDigest := ec.commitV2
      outputAddr := targetAddr
      importsAddr? := ec.base.importsAddr
      roleTableDigest? := imp.roleTableDigest?
      proofWitnessAddr? := ec.proofWitness?
      certifiedTheorems := certThms
      appliedOptions := dirs.sourceOptions
      constantCount := liteV6.consts.size
    }

/-- Strict unconditional context & assumption gate for paired `Ix 0.7` verification. -/
def validatePairedContextV2 (ctx : ClaimContextV1) (assumptions : Option AddressV1)
    (elabRes : VerifiedElabV2)
    (expectedBinding? : Option AddressV1 := none)
    (expectedSpec? : Option AddressV1 := none)
    (allowedAxiomSets : Array AddressV1 := #[]) : Except String Unit := do
  if let some asm := assumptions then
    throw s!"VerifyElabV2: conditional target claim with non-empty assumptions {asm} is forbidden"
  if ctx.bindingAssumed then
    throw "VerifyElabV2: target claim with bindingAssumed = true is forbidden"
  if ctx.literalClass then
    throw "VerifyElabV2: target claim with literalClass = true is forbidden"
  if let some ax := ctx.axioms then
    unless allowedAxiomSets.contains ax do
      throw s!"VerifyElabV2: target claim depends on unapproved non-standard axioms {ax}"
  if ctx.spec == AddressV1.zero then
    throw "VerifyElabV2: target claim has zero specification digest"
  if let some expSpec := expectedSpec? then
    unless ctx.spec == expSpec do
      throw s!"VerifyElabV2: target claim spec {ctx.spec} != expected {expSpec}"
  if ctx.binding == AddressV1.zero then
    throw "VerifyElabV2: target claim has zero role-table binding digest"
  if let some rtDig := elabRes.roleTableDigest? then
    unless ctx.binding == rtDig do
      throw s!"VerifyElabV2: target claim role-table binding {ctx.binding} != RoleTableV6 digest {rtDig}"
  if let some expBind := expectedBinding? then
    unless ctx.binding == expBind do
      throw s!"VerifyElabV2: target claim role-table binding {ctx.binding} != expected {expBind}"
  pure ()

/-- Pure `Ix 0.7` paired verification entrypoint composing Tier-1 statement certification
    (`verifyStandaloneElabV2`) with an unconditional `ClaimV1.checkEnv` / `ClaimV1.check`
    (`IxCK`/`IxVM` `Γ ⊢ e : P` kernel check). -/
def verifyPairedElabV2
    (elabClaimBytes : ByteArray)
    (targetClaimBytes : ByteArray)
    (srcBytes : ByteArray)
    (importBundle? : Option ImportBundleV2 := none)
    (proofWitnessBundle? : Option ProofWitnessBundleV2 := none)
    (targetConstName? : Option Ix.Name := none)
    (surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm) := #[])
    (adviceMap : List (Ixon.Univ × Ixon.Univ) := [])
    (maxMinor? : Option UInt8 := none)
    (expectedBinding? : Option AddressV1 := none)
    (expectedSpec? : Option AddressV1 := none)
    (allowedAxiomSets : Array AddressV1 := #[]) : Except String PairedElabLinkV2 := do
  let elabRes ← verifyStandaloneElabV2 elabClaimBytes srcBytes importBundle?
    proofWitnessBundle? targetConstName? surfaceMatches adviceMap
  let targetClaim ← Ix.ClaimV1.de targetClaimBytes maxMinor?
  let linkedAddr ←
    match targetClaim with
    | .checkEnv ctx root assumptions =>
      validatePairedContextV2 ctx assumptions elabRes expectedBinding? expectedSpec? allowedAxiomSets
      unless elabRes.claim.base.kind == .ixonEnv do
        throw s!"VerifyElabV2: expected kind=ixonEnv to link with checkEnv, got {repr elabRes.claim.base.kind}"
      unless elabRes.outputAddr == root do
        throw s!"VerifyElabV2: ElabClaimV2 outputAddr {elabRes.outputAddr} != checkEnv root {root}"
      pure root
    | .check ctx constAddr assumptions =>
      validatePairedContextV2 ctx assumptions elabRes expectedBinding? expectedSpec? allowedAxiomSets
      unless elabRes.claim.base.kind == .singleConst do
        throw s!"VerifyElabV2: expected kind=singleConst to link with check, got {repr elabRes.claim.base.kind}"
      unless targetConstName?.isSome do
        throw "VerifyElabV2: singleConst paired check requires explicit targetConstName?"
      unless elabRes.outputAddr == constAddr do
        throw s!"VerifyElabV2: ElabClaimV2 outputAddr {elabRes.outputAddr} != check constAddr {constAddr}"
      pure constAddr
    | other =>
      throw s!"VerifyElabV2: cannot link ElabClaimV2 against non-typing claim {repr other}"
  pure { elabResult := elabRes, targetClaim, linkedAddr }

end Ix.Frontend.VerifyElabV2
