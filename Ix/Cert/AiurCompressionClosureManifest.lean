import IxCK.Kernel.Audit.ClosureManifest
import Ix.Cert.AiurCompression.Audit

/-! # Definitional Closure Manifest of the Aiur Compression Statements, Pinned

`Ix.Cert.AiurCompression.Audit` freezes the printed statements of its theorems
(`#guard_msgs` on `#check`), which name definitions and hypothesis records by
name only: a change to the body of a definition or to the fields of a
structure a statement names leaves every such pin passing. This manifest pins
their meaning. Its roots are exactly the constants that audit's `#check`
commands name; every definition, inductive, constructor, recursor and statement
type reachable from them is canonically serialized and hashed with SHA-256
(`IxCK.Kernel.Audit.ClosureManifest`); theorem proofs are not entered. Any change
to the definitional closure changes the digest and fails the build of this
module.

Updating it (only with a reviewed change to the statements or the definitions
they name): build this module with
`IX_AIUR_COMPRESSION_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/aiur-compression-closure-manifest.txt`,
then update `pinnedDigest` below with the reported SHA-256 digest and commit both.
-/

namespace Ix.Cert.AiurCompressionClosureManifest

/-- The constants `Ix.Cert.AiurCompression.Audit` pins by `#check`. -/
def roots : Array Lean.Name := #[
  ``Ix.Cert.AiurCompression.bn254AiurEscape_false_on_honest,
  ``Ix.Cert.AiurCompression.Consistency.bn254AiurCompression_consistent,
  ``Ix.Cert.AiurCompression.Consistency.bn254AiurCompression_singleLayer_consistent,
  ``Ix.Cert.AiurCompression.Consistency.toyPairing_nontrivial,
  ``Ix.Cert.AiurCompression.aiur_compression_statement_binding_unique,
  ``Ix.Cert.AiurCompression.aiur_scs_outer_sound,
  ``Ix.Cert.AiurCompression.aiurScs_rejects_wrong_public_limb,
  ``Ix.Cert.AiurCompression.aiurScs_rejects_noncanonical_output,
  ``Ix.Cert.AiurCompression.negControl_wrong_root_key_pin,
  ``Ix.Cert.AiurCompression.negControl_tampered_statement_words,
  ``Ix.Cert.AiurCompression.negControl_unpinned_manifest,
  ``Ix.Cert.AiurCompression.negControl_policy_key_and_stage_tampering,
  ``Ix.Cert.AiurCompression.negControl_bls12381_torsion_rejected,
  ``Ix.Cert.AiurCompression.compressWrapProgram_exact_pinned,
  ``Ix.Cert.AiurCompression.compressGLProgram_exact_pinned,
  ``Ix.Cert.AiurCompression.kzgPackedTerminal_exact_pinned,
  ``Ix.Cert.AiurCompression.compressBN_exact_pinned,
  ``Ix.Cert.AiurCompression.compressBNPacked_exact_pinned,
  ``Ix.Cert.AiurCompression.kzgPackedDeserialize_exact_pinned,
  ``Ix.Cert.AiurCompression.finalSource_ok_spec,
  ``Ix.Cert.AiurCompression.compressGLFixedSource_exact_pinned,
  ``Ix.Cert.AiurCompression.compressGLFixedProgram_exact_pinned,
  ``Ix.Cert.AiurCompression.narrowFixedSource_exact_pinned,
  ``Ix.Cert.AiurCompression.narrowFixedProgram_exact_pinned,
  ``Ix.Cert.AiurCompression.finalNarrowSource_ok_spec,
  ``Ix.Cert.AiurCompression.finalNarrowProgram_ok_spec,
  ``Ix.Cert.AiurCompression.exactPin_rejects_dropped_anchor_check,
  ``Ix.Cert.AiurCompression.moduleFunctionsExactPinned_implies_digest_eq,
  ``Ix.Cert.AiurCompression.validateFinalNarrowConfig_ok_spec,
  ``Ix.Cert.AiurCompression.narrowFixedBLSSource_exact_pinned,
  ``Ix.Cert.AiurCompression.narrowFixedBLSProgram_exact_pinned,
  ``Ix.Cert.AiurCompression.finalNarrowBLSSource_ok_spec,
  ``Ix.Cert.AiurCompression.finalNarrowBLSProgram_ok_spec,
  ``Ix.Cert.AiurCompression.exactPinBLS_rejects_dropped_subgroup_check,
  ``Ix.Cert.AiurCompression.validateFinalNarrowConfigBLS_ok_spec,
  ``Ix.Cert.AiurCompression.compressWrap_statement_binds_root_or_collision,
  ``Ix.Cert.AiurCompression.rootClaimsBytesOfClaim_binds_or_collision,
  ``Ix.Cert.AiurCompression.WrapPolicySpec.claimsBytes_injective,
  ``Ix.Cert.AiurCompression.PackedPolicy.encode_injective,
  ``Ix.Cert.AiurCompression.manifestPinned_chain_integrity,
  ``Ix.Cert.AiurCompression.bn254_l3_deferred_fold_sound,
  ``Ix.Cert.AiurCompression.bn254_kstage_deferred_fold_sound,
  ``Ix.Cert.AiurCompression.bn254_kstage_deferred_fold_nonvacuous,
  ``Ix.Cert.AiurCompression.bls12381_l3_deferred_fold_sound,
  ``Ix.Cert.AiurCompression.bls12381_kstage_deferred_fold_sound,
  ``Ix.Cert.AiurCompression.bls12381_kstage_deferred_fold_nonvacuous
]

/-- The imported audit module and its repository-relative source file, whose `#check`
commands must match `roots` exactly (enforced at compile time by `#check_audit_roots`). -/
def auditSources : Array (Lean.Name × System.FilePath) := #[
  (`Ix.Cert.AiurCompression.Audit, "Ix/Cert/AiurCompression/Audit.lean")
]

private def stripLeanCommentsAndStrings (s : String) : String := Id.run do
  let chars := s.toList.toArray
  let mut out : Array Char := Array.mkEmpty chars.size
  let mut i := 0
  let mut blockDepth : Nat := 0
  let mut inLine := false
  let mut inStr := false
  let mut esc := false
  for _ in [:chars.size] do
    if h : i < chars.size then
      let c := chars[i]
      let next? := chars[i + 1]?
      if inLine then
        if c == '\n' then
          inLine := false
          out := out.push '\n'
        else
          out := out.push ' '
        i := i + 1
      else if inStr then
        if esc then
          esc := false
          out := out.push ' '
        else if c == '\\' then
          esc := true
          out := out.push ' '
        else if c == '"' then
          inStr := false
          out := out.push ' '
        else
          out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
      else if blockDepth > 0 then
        if c == '/' && next? == some '-' then
          blockDepth := blockDepth + 1
          out := out.push ' ' |>.push ' '
          i := i + 2
        else if c == '-' && next? == some '/' then
          blockDepth := blockDepth - 1
          out := out.push ' ' |>.push ' '
          i := i + 2
        else
          out := out.push (if c == '\n' then '\n' else ' ')
          i := i + 1
      else
        if c == '-' && next? == some '-' then
          inLine := true
          out := out.push ' ' |>.push ' '
          i := i + 2
        else if c == '/' && next? == some '-' then
          blockDepth := 1
          out := out.push ' ' |>.push ' '
          i := i + 2
        else if c == '"' then
          inStr := true
          out := out.push ' '
          i := i + 1
        else
          out := out.push c
          i := i + 1
    else
      break
  return String.ofList out.toList

private def splitWhitespace (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : List Char := []
  for c in s.toList do
    if c.isWhitespace then
      if !cur.isEmpty then
        out := out.push (String.ofList cur.reverse)
        cur := []
    else
      cur := c :: cur
  if !cur.isEmpty then
    out := out.push (String.ofList cur.reverse)
  return out

private def extractAuditCheckNames (text : String) : Array String := Id.run do
  let toks := splitWhitespace (stripLeanCommentsAndStrings text)
  let mut out : Array String := #[]
  let mut i := 0
  while i < toks.size do
    if toks[i]! == "#check" then
      if h : i + 1 < toks.size then
        let raw := toks[i + 1]
        let name := match raw.toList with
          | '@' :: cs => String.ofList cs
          | _ => raw
        if !name.isEmpty then
          out := out.push name
        i := i + 2
      else
        i := i + 1
    else
      i := i + 1
  return out

/-- The committed text of the manifest, relative to the repository root. -/
def manifestPath : System.FilePath := "Tests/Fixtures/aiur-compression-closure-manifest.txt"

/-- The SHA-256 digest of the manifest's text (its lines, each followed by a newline).
Regenerate with `IX_AIUR_COMPRESSION_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/aiur-compression-closure-manifest.txt`. -/
def pinnedDigest : String := "14eacc1c66d775cd9d72ca1ba9d7b9cbcb3c91f662d8b00ec5a41c480cb737f5"

open Lean Elab Command in
/-- Mechanical drift check (IX-51): verify that `roots` matches the exact set of constants
`#check`ed in `Ix.Cert.AiurCompression.Audit`. -/
elab "#check_audit_roots" : command => do
  let env ← getEnv
  let trackedMods : Std.HashSet Lean.Name :=
    auditSources.foldl (fun s p => s.insert p.1) {}
  let mut untracked : Array String := #[]
  for imp in env.header.imports do
    if imp.module != `IxCK.Kernel.Audit.ClosureManifest && imp.module != `Init &&
        !trackedMods.contains imp.module then
      untracked := untracked.push imp.module.toString
  if !untracked.isEmpty then
    throwError "AiurCompressionClosureManifest: imported audit module(s) not listed in auditSources: {untracked.toList}"
  let mut audited : Array String := #[]
  let mut auditedSet : Std.HashSet String := {}
  for (_, relPath) in auditSources do
    let resolved ← Ix.Kernel.Audit.ClosureManifest.resolveManifestPath relPath
    let text ← IO.FS.readFile resolved
    for name in extractAuditCheckNames text do
      audited := audited.push name
      auditedSet := auditedSet.insert name
  let mut rootSet : Std.HashSet String := {}
  let mut dupRoots : Array String := #[]
  for r in roots do
    let s := r.toString
    if rootSet.contains s then
      dupRoots := dupRoots.push s
    rootSet := rootSet.insert s
  let missing := audited.filter (!rootSet.contains ·)
  let extra := (roots.map (·.toString)).filter (!auditedSet.contains ·)
  if !dupRoots.isEmpty || !missing.isEmpty || !extra.isEmpty then
    let fmt (xs : Array String) : String := "\n  ".intercalate (xs.toList.take 40)
    throwError (m!"AiurCompressionClosureManifest roots drifted from `Ix.Cert.AiurCompression.Audit` `#check` pins " ++
      m!"(audited={audited.size}, roots={roots.size}, duplicates={dupRoots.size}, " ++
      m!"missing={missing.size}, extra={extra.size}):\n" ++
      m!"Missing from roots:\n  {fmt missing}\n" ++
      m!"Extra in roots:\n  {fmt extra}\n" ++
      m!"Duplicate roots:\n  {fmt dupRoots}")

open Lean Elab Command in
elab "#check_closure_manifest" : command =>
  Ix.Kernel.Audit.ClosureManifest.checkClosureManifest
    roots manifestPath pinnedDigest "IX_AIUR_COMPRESSION_CLOSURE_MANIFEST_WRITE"

#check_audit_roots
#check_closure_manifest

end Ix.Cert.AiurCompressionClosureManifest
