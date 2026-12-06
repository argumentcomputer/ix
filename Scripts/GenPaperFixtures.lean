/-
  # Appendix A Paper Fixture Generator & Round-Trip Verifier (`Scripts/GenPaperFixtures.lean`)

  Uses the real `Ix.CompileM`, `Ixon`, `Ix.Claim`, `Ix.Merkle`, `Ix.SpecDigest`,
  `Ix.DynamicLink`, `Ixon.ElabClaim`, and `Ixon.CircuitMeta` serializers to emit
  and round-trip-verify every worked-example artifact in Appendix A of the Ix
  paper (`theorem propId (P : Prop) (h : P) : P := h`), together with the
  `ElabClaim` (`0xE8 0x0B`), `CircuitMeta` (`0xE8 0x10`), and `DynamicLink`
  (`0xE8 0x0D` / `0xE8 0x0F`) wire codecs.

  Fails closed (exit code 1) if any serialization round-trip, byte length, digest,
  or alpha-renaming invariance check disagrees.
-/

import Ix.CompileM
import Ix.CompileCertified
import Ix.Frontend
import Ix.Ixon
import Ix.Ixon.ElabClaim
import Ix.Ixon.CircuitMeta
import Ix.Claim
import Ix.Merkle
import Ix.SpecDigest
import Ix.DynamicLink.Spec
import Ix.DynamicLink.Codec
import Ix.Address.Pure

set_option autoImplicit false

namespace Scripts.GenPaperFixtures

open Ixon Ix

/-- Render a `ByteArray` as space-separated uppercase hex bytes (Appendix A style). -/
def toHexSpaced (bs : ByteArray) : String :=
  String.intercalate " " <| bs.data.toList.map fun b =>
    let hi := b.toNat / 16
    let lo := b.toNat % 16
    let ch (d : Nat) : Char :=
      if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('A'.toNat + (d - 10))
    String.ofList [ch hi, ch lo]

/-- Render a `ByteArray` as contiguous lowercase hex (digest style). -/
def toHexLower (bs : ByteArray) : String :=
  String.ofList <| bs.data.toList.flatMap fun b =>
    let hi := b.toNat / 16
    let lo := b.toNat % 16
    let ch (d : Nat) : Char :=
      if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('a'.toNat + (d - 10))
    [ch hi, ch lo]

/-- Assert a boolean condition with a descriptive failure message. -/
def ensure (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    throw (IO.userError s!"GenPaperFixtures FAIL: {msg}")

/-- Construct a `Lean.ConstantInfo` for `theorem <declName> (<pName> : Prop) (<hName> : <pName>) : <pName> := <hName>`. -/
def mkPropIdInfo (declName pName hName : Lean.Name) : Lean.ConstantInfo :=
  let prop := Lean.Expr.sort .zero
  let ty := Lean.Expr.forallE pName prop
    (Lean.Expr.forallE hName (.bvar 0) (.bvar 1) .default) .default
  let val := Lean.Expr.lam pName prop
    (Lean.Expr.lam hName (.bvar 0) (.bvar 0) .default) .default
  .thmInfo { name := declName, levelParams := [], type := ty, value := val }

/-- Compile a single standalone constant through the real certified `Ix.CompileM` pipeline. -/
def compileSingle (env : Lean.Environment) (declName : Lean.Name)
    (info : Lean.ConstantInfo) (binderData : Bool) : IO (Ixon.Env × Address × ByteArray) := do
  let out ← match ← Ix.CompileM.compileCertified env [(declName, info)] 1 (binderData := binderData) with
    | .ok o => pure o
    | .error e => throw (IO.userError s!"compileCertified failed: {e}")
  ensure out.failures.toMap.isEmpty s!"compileCertified had failures for {declName}"
  let consts := out.env.consts.toArray
  ensure (consts.size == 1) s!"expected 1 compiled constant, got {consts.size}"
  let (addr, lc) := consts[0]!
  let rawBytes := lc.rawBytes
  ensure (Address.blake3Pure rawBytes == addr)
    "compiled constant address must equal Address.blake3Pure rawBytes"
  return (out.env, addr, rawBytes)

/-- Build the minimal unbound anonymous `.ixe` bundle containing a single constant `c` at `addr`
    with `main := some addr`, zero assumptions, empty blobs/hints/named/comms, and the
    mandatory anonymous root name in Section 4 (matching Appendix A's worked example). -/
def mkAnonSingleBundle (addr : Address) (constBytes : ByteArray) : Except String Ixon.Env := do
  let c ← Ixon.deConstantExact constBytes
  let lc := LazyConstant.ofConstant c
  let anonName := Ix.Name.mkAnon
  let env : Ixon.Env := {
    consts := ({} : Std.HashMap Address LazyConstant).insert addr lc
    named := {}
    blobs := {}
    comms := {}
    names := ({} : Std.HashMap Address Ix.Name).insert anonName.getHash anonName
    main := some addr
    assumptions := {}
    anonHints := {}
    roleBinding := none
  }
  return env

def run : IO Unit := do
  let emptyEnv ← Lean.mkEmptyEnvironment

  -- 1. Compile `theorem propId (P : Prop) (h : P) : P := h` via real `Ix.CompileM.compileCertified`
  --    (both with production binder data and without binder data for comparison).
  let propInfo := mkPropIdInfo `propId `P `h
  let (fullEnv, aProd, constBytesProd) ← compileSingle emptyEnv `propId propInfo true
  let (_, aNoBinders, constBytesNoBinders) ← compileSingle emptyEnv `propId propInfo false

  -- 2. Verify alpha-renaming invariance: renaming `propId`, `P`, `h` -> `propIdRenamed`, `Q`, `q`
  let renamedInfo := mkPropIdInfo `propIdRenamed `Q `q
  let (_, aRenamed, constBytesRenamed) ← compileSingle emptyEnv `propIdRenamed renamedInfo true
  ensure (constBytesProd == constBytesRenamed && aProd == aRenamed)
    "renaming propId/P/h must preserve anonymous constant bytes and address"

  -- 3. Verify round-trip constant deserialization & re-serialization
  let decProd ← IO.ofExcept (Ixon.deConstantExact constBytesProd)
  ensure (Ixon.serConstant decProd == constBytesProd)
    "propId (production) constant round-trip mismatch"
  let decNoBind ← IO.ofExcept (Ixon.deConstantExact constBytesNoBinders)
  ensure (Ixon.serConstant decNoBind == constBytesNoBinders)
    "propId (no-binder-data) constant round-trip mismatch"

  -- 4. Canonical Merkle root r = H(00 || a)
  let rProd ← match Ix.Merkle.merkleRootCanonical #[aProd] with
    | some r => pure r
    | none => throw (IO.userError "merkleRootCanonical returned none on singleton")
  let leafPreimage := (ByteArray.mk #[0x00]) ++ aProd.hash
  ensure (Address.blake3Pure leafPreimage == rProd)
    "canonical singleton Merkle root must equal BLAKE3(0x00 || a)"

  -- 5. Unbound anonymous bundle (E4) + full named bundle (E4) via real `Ixon.serEnv`
  let anonEnv ← IO.ofExcept (mkAnonSingleBundle aProd constBytesProd)
  let anonBundleBytes ← IO.ofExcept (Ixon.serEnv anonEnv)
  let anonDecoded ← IO.ofExcept (Ixon.deEnv anonBundleBytes)
  let anonReserialized ← IO.ofExcept (Ixon.serEnv anonDecoded)
  ensure (anonReserialized == anonBundleBytes)
    "unbound anonymous .ixe bundle round-trip mismatch"
  ensure (anonBundleBytes.data[0]! == 0xE4)
    s!"expected unbound .ixe header 0xE4, got {anonBundleBytes.data[0]!}"

  let fullBundleBytes ← IO.ofExcept (Ixon.serEnv fullEnv)
  let fullDecoded ← IO.ofExcept (Ixon.deEnv fullBundleBytes)
  let fullReserialized ← IO.ofExcept (Ixon.serEnv fullDecoded)
  ensure (fullReserialized == fullBundleBytes)
    "full named .ixe bundle round-trip mismatch"

  -- 6. Real Claim serializations & round-trips under shipped `OBJECT_FORMAT = 4`
  let specDig ← IO.ofExcept Ix.SpecDigest.specDigest
  let sampleBinding := Address.blake3Pure "ix-paper-appendix-a-binding".toUTF8
  let ctx : Ix.ClaimContext := { spec := specDig, binding := sampleBinding, axioms := none }

  let checkClaim := Ix.Claim.check ctx aProd none
  let checkBytes := Ix.Claim.ser checkClaim
  ensure (checkBytes.size == 101) s!"expected Check claim size 101 B, got {checkBytes.size}"
  ensure ((← IO.ofExcept (Ix.Claim.de checkBytes)) == checkClaim) "Check claim round-trip failed"

  let checkEnvClaim := Ix.Claim.checkEnv ctx rProd none
  let checkEnvBytes := Ix.Claim.ser checkEnvClaim
  ensure (checkEnvBytes.size == 101) s!"expected CheckEnv claim size 101 B, got {checkEnvBytes.size}"
  ensure ((← IO.ofExcept (Ix.Claim.de checkEnvBytes)) == checkEnvClaim) "CheckEnv claim round-trip failed"

  let evalClaim := Ix.Claim.eval ctx aProd aProd none
  let evalBytes := Ix.Claim.ser evalClaim
  ensure (evalBytes.size == 133) s!"expected Eval claim size 133 B, got {evalBytes.size}"
  ensure ((← IO.ofExcept (Ix.Claim.de evalBytes)) == evalClaim) "Eval claim round-trip failed"

  let containsClaim := Ix.Claim.contains rProd aProd
  let containsBytes := Ix.Claim.ser containsClaim
  ensure (containsBytes.size == 67) s!"expected Contains claim size 67 B, got {containsBytes.size}"
  ensure ((← IO.ofExcept (Ix.Claim.de containsBytes)) == containsClaim) "Contains claim round-trip failed"

  let secret := Address.blake3Pure "ix-paper-appendix-a-secret".toUTF8
  let comm : Ixon.Comm := ⟨secret, aProd⟩
  let commAddr := Address.blake3Pure (Ixon.serCommTagged comm)
  let revealClaim := Ix.Claim.reveal commAddr (.defn none (some .safe) none none none none) none
  let revealBytes := Ix.Claim.ser revealClaim
  ensure (revealBytes.size == 39) s!"expected Reveal safety-only size 39 B, got {revealBytes.size}"
  ensure ((← IO.ofExcept (Ix.Claim.de revealBytes)) == revealClaim) "Reveal claim round-trip failed"

  let catalogClaim := Ix.Claim.catalog rProd
  let catalogBytes := Ix.Claim.ser catalogClaim
  ensure (catalogBytes.size == 36) s!"expected Catalog claim size 36 B, got {catalogBytes.size}"
  ensure ((← IO.ofExcept (Ix.Claim.de catalogBytes)) == catalogClaim) "Catalog claim round-trip failed"

  let bindingClaim := Ix.Claim.binding specDig sampleBinding
  let bindingBytes := Ix.Claim.ser bindingClaim
  ensure (bindingBytes.size == 68) s!"expected Binding claim size 68 B, got {bindingBytes.size}"
  ensure ((← IO.ofExcept (Ix.Claim.de bindingBytes)) == bindingClaim) "Binding claim round-trip failed"

  -- 7. Unified ElabClaim (`0xE8 0x0B | 04 03`, 70 B minimal) + BoundedStatementElab (`propId` & `AnthropicFLT`)
  let (_, propElabClaim) ← IO.ofExcept
    (Ixon.BoundedStatementElab.elabPropIdStatement Ixon.BoundedStatementElab.propIdSource (some decProd))
  let propElabBytes := Ixon.ElabClaim.ser propElabClaim
  ensure (propElabBytes.size == 70) s!"expected ElabClaim size 70 B, got {propElabBytes.size}"
  ensure ((← IO.ofExcept (Ixon.ElabClaim.de propElabBytes)) == propElabClaim) "ElabClaim round-trip failed"
  ensure ((Ix.Claim.de propElabBytes).isOk == false) "Ix.Claim.de must reject ElabClaim"
  -- Verify alpha-renaming invariance of bounded elaborator
  let (cAlpha, _) ← IO.ofExcept
    (Ixon.BoundedStatementElab.elabPropIdStatement
      "theorem propId2 (Q : Prop) (q : Q) : Q := q" (some decProd))
  ensure (Ixon.serConstant cAlpha == constBytesProd) "bounded elaborator alpha-invariance failed"

  let (_, _, fltIxonEnv, _) ← IO.ofExcept
    (Ix.Frontend.compileSourceToIxon Ixon.BoundedStatementElab.fltStatementSource "AnthropicFLT.ix")
  let fltConstAddr ← match fltIxonEnv.getAddr? (Ix.Frontend.Name.rehash (Ix.Frontend.Name.simple "FermatLastTheorem")) with
    | some a => pure a
    | none => throw (IO.userError "FermatLastTheorem missing from compiled FLT Ixon.Env")
  let fltElabClaim ← IO.ofExcept
    (Ixon.BoundedStatementElab.mkFltElabClaim
      Ixon.BoundedStatementElab.fltStatementSource fltConstAddr)
  let fltElabBytes := Ixon.ElabClaim.ser fltElabClaim
  ensure (fltElabBytes.size == 70) s!"expected FLT ElabClaim size 70 B, got {fltElabBytes.size}"
  ensure ((← IO.ofExcept (Ixon.ElabClaim.de fltElabBytes)) == fltElabClaim) "FLT ElabClaim round-trip failed"
  ensure (fltElabClaim.outputAddr == fltConstAddr) "FLT ElabClaim outputAddr mismatch"

  -- 8. DynamicLinkStatement (`0xE8 0x0D`) & LinkedCircuitEntry (`0xE8 0x0F`) round-trip
  let sampleVk := Address.blake3Pure "ix-paper-eval-abi-vk".toUTF8
  let sampleCert := Address.blake3Pure "ix-paper-eval-abi-cert".toUTF8
  let dlStmt := propElabClaim.toPairDynamicLinkStatement
    { vkDigest := sampleVk, entryIdx := 0 }
    (some { spec := specDig
            binding := sampleBinding
            targetConst := aProd
            codec := .ixonAddrPair
            certConst := sampleCert })
  let dlBytes := Ix.DynamicLink.serDynamicLink dlStmt
  ensure ((← IO.ofExcept (Ix.DynamicLink.deDynamicLink dlBytes)) == dlStmt) "DynamicLinkStatement round-trip failed"
  ensure (dlStmt.expectedMultiStarkClaim.size == 18) "ixonAddrPair claim must have 18 words"
  let linkedEntry ← match dlStmt.linkedEntry? aProd with
    | some e => pure e
    | none => throw (IO.userError "linkedEntry? returned none for bridged DynamicLinkStatement")
  let linkedBytes := Ix.DynamicLink.serLinkedCircuitEntry linkedEntry
  ensure ((← IO.ofExcept (Ix.DynamicLink.deLinkedCircuitEntry linkedBytes)) == linkedEntry)
    "LinkedCircuitEntry round-trip failed"

  -- 9. Section 7 `CircuitMeta` (`0xE8 0x10`) section round-trip
  let sampleCm : Ixon.CircuitMeta := {
    rangeCheck := .pairTable
    autoInline := true
    inlineMaxNodes := 48
    byAddress := #[(aProd, { inline := .always, group := some "eval_abi" })]
  }
  let cmSectionBytes ← IO.ofExcept (Ixon.CircuitMeta.serSection sampleCm)
  let cmDecoded ← IO.ofExcept (Ixon.runGetExact Ixon.CircuitMeta.getSection cmSectionBytes)
  ensure (cmDecoded == sampleCm) "CircuitMeta §7 section round-trip failed"
  ensure (cmSectionBytes.data[0]! == 0xE8 && cmSectionBytes.data[1]! == 0x10)
    "CircuitMeta §7 header must be 0xE8 0x10"

  -- Print verified Appendix A fixture report
  IO.println "=== IX APPENDIX A VERIFIED WIRE FIXTURES (REAL SERIALIZER) ==="
  IO.println s!"object_format:      0x0{Ixon.Env.OBJECT_FORMAT} (v{Ixon.Env.OBJECT_FORMAT})"
  IO.println s!"spec_digest (s):    {toHexLower specDig.hash}"
  IO.println s!"propId (prod, {constBytesProd.size} B): {toHexSpaced constBytesProd}"
  IO.println s!"a = H(const_prod):  {toHexLower aProd.hash}"
  IO.println s!"r = H(00 || a):     {toHexLower rProd.hash}"
  IO.println s!"propId (no-bd, {constBytesNoBinders.size} B): {toHexSpaced constBytesNoBinders}"
  IO.println s!"a_nobd = H(const):  {toHexLower aNoBinders.hash}"
  IO.println s!"anon_name H(00):    {toHexLower Ix.Name.mkAnon.getHash.hash}"
  IO.println s!"Bundle anon ({anonBundleBytes.size} B): {toHexSpaced anonBundleBytes}"
  IO.println s!"Bundle named ({fullBundleBytes.size} B): {toHexSpaced fullBundleBytes}"
  IO.println "--- Claim wire lengths (OBJECT_FORMAT = 0x04, 2-byte scope [04, validator]) ---"
  IO.println s!"Check (E4 04 03):     {checkBytes.size} B  (header: {toHexSpaced (checkBytes.extract 0 3)})"
  IO.println s!"CheckEnv (E5 04 03):  {checkEnvBytes.size} B  (header: {toHexSpaced (checkEnvBytes.extract 0 3)})"
  IO.println s!"Eval (E3 04 03):      {evalBytes.size} B  (header: {toHexSpaced (evalBytes.extract 0 3)})"
  IO.println s!"Contains (E7 04 00):  {containsBytes.size} B  (header: {toHexSpaced (containsBytes.extract 0 3)})"
  IO.println s!"Reveal (E6 04 00):    {revealBytes.size} B  (header: {toHexSpaced (revealBytes.extract 0 3)})"
  IO.println s!"Catalog (E8 00 04 03):{catalogBytes.size} B  (header: {toHexSpaced (catalogBytes.extract 0 4)})"
  IO.println s!"Binding (E8 02 04 03):{bindingBytes.size} B  (header: {toHexSpaced (bindingBytes.extract 0 4)})"
  IO.println s!"ElabClaim (E8 0B 04 03): {propElabBytes.size} B (header: {toHexSpaced (propElabBytes.extract 0 4)})"
  IO.println s!"  propId source ({Ixon.BoundedStatementElab.propIdSource.toUTF8.size} B): {toHexLower propElabClaim.sourceAddr.hash}"
  IO.println s!"  FLT source ({Ixon.BoundedStatementElab.fltStatementSource.toUTF8.size} B): {toHexLower fltElabClaim.sourceAddr.hash}"
  IO.println s!"  FLT FermatLastTheorem constAddr: {toHexLower fltConstAddr.hash}"
  IO.println s!"DynamicLink (E8 0D):  {dlBytes.size} B (18-word ixonAddrPair claim)"
  IO.println s!"LinkedEntry (E8 0F):  {linkedBytes.size} B"
  IO.println s!"CircuitMeta (E8 10):  {cmSectionBytes.size} B (header: {toHexSpaced (cmSectionBytes.extract 0 2)})"
  IO.println "ALL APPENDIX A & WIRE-CODEC ROUND-TRIP CHECKS PASSED."

end Scripts.GenPaperFixtures

def main : IO Unit := Scripts.GenPaperFixtures.run
