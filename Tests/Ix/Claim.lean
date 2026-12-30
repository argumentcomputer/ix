/-
  Serialization roundtrip and encoding tests for Ix.Claim types.
-/

module
public import Ix.Claim
public import Ix.SpecDigest
public import Tests.Gen.Claim

open LSpec LSpec.Prop
open Ixon (runGet)
open Ix (RevealConstructorInfo RevealRecursorRule RevealConstantInfo Claim)

set_option compiler.extract_closed false

/-! ## Roundtrip helper -/

def claimSerde (c : Claim) : Bool :=
  let bytes := Claim.ser c
  match Claim.de bytes, runGet Claim.get bytes with
  | .ok c1, .ok c2 => c == c1 && c == c2
  | _, _ => false

def proofSerde (p : Ixon.Proof) : Bool :=
  let bytes := Ixon.Proof.ser p
  match Ixon.Proof.de bytes with
  | .ok p' => p'.claim == p.claim && p'.proof == p.proof
  | .error _ => false

/-! ## Unit tests -/

private def mkAddr1 (_ : Unit) : Address := Address.blake3 "hello".toUTF8
private def mkAddr2 (_ : Unit) : Address := Address.blake3 "world".toUTF8
private def mkAddr3 (_ : Unit) : Address := Address.blake3 "test".toUTF8

/-- This specification set, a stand-in binding hash, the standard axioms only.
    The same fixture as `test_ctx` in `crates/ixon/src/proof.rs`. -/
private def mkCtx (_ : Unit) : Ix.ClaimContext :=
  { spec := Ix.SpecDigest.specDigest.toOption.getD default
    binding := Address.blake3 "binding".toUTF8
    axioms := none }

def claimUnits : LSpec.Spec := do
  -- Typechecking claims: both no-asm and with-asm forms.
  itBool "Eval no-asm roundtrip" (claimSerde (.eval (mkCtx ()) (mkAddr1 ()) (mkAddr2 ()) none))
  itBool "Eval with-asm roundtrip"
    (claimSerde (.eval (mkCtx ()) (mkAddr1 ()) (mkAddr2 ()) (some (mkAddr3 ()))))
  itBool "Check no-asm roundtrip" (claimSerde (.check (mkCtx ()) (mkAddr1 ()) none))
  itBool "Check with-asm roundtrip"
    (claimSerde (.check (mkCtx ()) (mkAddr1 ()) (some (mkAddr2 ()))))
  itBool "CheckEnv no-asm roundtrip" (claimSerde (.checkEnv (mkCtx ()) (mkAddr1 ()) none))
  itBool "CheckEnv with-asm roundtrip"
    (claimSerde (.checkEnv (mkCtx ()) (mkAddr1 ()) (some (mkAddr2 ()))))
  -- Contains
  itBool "Contains roundtrip" (claimSerde (.contains (mkAddr1 ()) (mkAddr2 ())))
  -- Catalog (the first multi-byte claim tag)
  itBool "Catalog roundtrip" (claimSerde (.catalog (mkAddr1 ())))
  itBool "CheckEnv under a literal class roundtrip"
    (claimSerde (.checkEnv { mkCtx () with literalClass := true } (mkAddr1 ()) none))
  -- Reveal claim variants (carried over from previous suite)
  itBool "Reveal defn safety-only" (claimSerde (.reveal (mkAddr1 ())
    (.defn none (some .safe) none none none none) none))
  itBool "Reveal defn all fields" (claimSerde (.reveal (mkAddr1 ())
    (.defn (some .defn) (some .safe) (some 3) (some (mkAddr2 ())) (some (mkAddr3 ()))
      (some { alloc := .noAlloc, boundedStack := true })) (some (mkAddr3 ()))))
  itBool "Reveal axio with type" (claimSerde (.reveal (mkAddr1 ())
    (.axio none none (some (mkAddr2 ()))) none))
  itBool "Reveal recr with rules" (claimSerde (.reveal (mkAddr1 ())
    (.recr (some true) none (some 2) none none none none none
      (some #[⟨0, 3, mkAddr2 ()⟩])) none))
  itBool "Reveal muts with component" (claimSerde (.reveal (mkAddr1 ())
    (.muts #[(0, .defn (some .defn) (some .safe) none none none
      (some { alloc := .noRc, boundedStack := false }))]) none))
  itBool "Reveal muts constructor field modes" (claimSerde (.reveal (mkAddr1 ())
    (.muts #[(0, .indc none none none none none
      (some #[(0, { fieldModes := some #[.inherited, .shared] }),
              (1, { fieldModes := some #[] })]))]) (some (mkAddr2 ()))))
  itBool "Reveal cPrj" (claimSerde (.reveal (mkAddr1 ())
    (.cPrj (some 0) (some 1) (some (mkAddr2 ()))) none))
  itBool "Reveal rPrj" (claimSerde (.reveal (mkAddr1 ())
    (.rPrj (some 2) (some (mkAddr2 ()))) none))
  itBool "Reveal iPrj" (claimSerde (.reveal (mkAddr1 ())
    (.iPrj (some 3) (some (mkAddr2 ()))) none))
  itBool "Reveal dPrj" (claimSerde (.reveal (mkAddr1 ())
    (.dPrj (some 0) (some (mkAddr2 ()))) none))
  itBool "Reveal defn all none" (claimSerde (.reveal (mkAddr1 ())
    (.defn none none none none none none) none))
  itBool "Reveal quot" (claimSerde (.reveal (mkAddr1 ())
    (.quot (some .type) (some 1) (some (mkAddr2 ()))) none))
  -- Compile claims
  itBool "Compile immortal roundtrip" (claimSerde (.compile
    { env := mkAddr1 (), roleTable := none, target := mkAddr2 (), policy := .immortal, abiArity := 2, elfHash := mkAddr3 () }))
  itBool "Compile zeroRc roundtrip" (claimSerde (.compile
    { env := mkAddr1 (), roleTable := some (mkAddr2 ()), target := mkAddr2 (), policy := .zeroRc, abiArity := 3, elfHash := mkAddr3 () }))
  itBool "Compile plainRc roundtrip" (claimSerde (.compile
    { env := mkAddr1 (), roleTable := some (mkAddr3 ()), target := mkAddr2 (), policy := .plainRc, abiArity := 1, elfHash := mkAddr3 () }))
  itBool "Compile proof roundtrip" (proofSerde
    { claim := .compile { env := mkAddr1 (), roleTable := some (mkAddr1 ()), target := mkAddr2 (), policy := .zeroRc, abiArity := 2, elfHash := mkAddr3 () }
      proof := ⟨#[0x10, 0x20, 0x30]⟩ })

/-! ## Byte-level encoding tests

  Claim variants 3..=7 are single-byte TagN (`f = 4`) headers
  `0xE3`..`0xE7`, followed by the scope bytes (object format 4, then the
  validator). The typing claims (validator 3, erased-lean-v2) then carry
  their context: specification digest, binding hash and an axioms opt byte,
  65 bytes when there are no further axioms. Each claim has an opt byte (`0x00` for `none`,
  `0x01`+32-byte address for `some`).
-/

def claimEncodingTests : LSpec.Spec := do
  let mkEvalBytes (_ : Unit) : ByteArray := Claim.ser (.eval (mkCtx ()) (mkAddr1 ()) (mkAddr2 ()) none)
  let mkEvalWithAsm (_ : Unit) : ByteArray := Claim.ser (.eval (mkCtx ()) (mkAddr1 ()) (mkAddr2 ()) (some (mkAddr3 ())))
  let mkCheckBytes (_ : Unit) : ByteArray := Claim.ser (.check (mkCtx ()) (mkAddr1 ()) none)
  let mkCheckWithAsm (_ : Unit) : ByteArray := Claim.ser (.check (mkCtx ()) (mkAddr1 ()) (some (mkAddr2 ())))
  let mkCheckEnvBytes (_ : Unit) : ByteArray := Claim.ser (.checkEnv (mkCtx ()) (mkAddr1 ()) none)
  let mkContainsBytes (_ : Unit) : ByteArray := Claim.ser (.contains (mkAddr1 ()) (mkAddr2 ()))
  let mkRevealSafetyOnly (_ : Unit) : ByteArray := Claim.ser
    (.reveal (mkAddr1 ()) (.defn none (some .safe) none none none none) none)
  let mkRevealAllFields (_ : Unit) : ByteArray := Claim.ser (.reveal (mkAddr1 ())
    (.defn (some .defn) (some .safe) (some 3) (some (mkAddr2 ())) (some (mkAddr3 ()))
      (some { alloc := .noAlloc, boundedStack := true })) (some (mkAddr3 ())))
  -- Two scope bytes follow each claim tag, then the 129-byte context (64B spec + 64B binding + 1B opt).
  -- Eval = 261 bytes; with asm = 325
  itBool "Eval tag byte is 0xE3" ((mkEvalBytes ()).get! 0 == (0xE3 : UInt8))
  it "Eval scope is object format 4, erased-lean-v2" do
    let evalBytes := mkEvalBytes ()
    expect (evalBytes.get! 1 == (4 : UInt8) && evalBytes.get! 2 == (3 : UInt8))
  it "Eval context follows the scope" do
    let ctx := mkCtx ()
    let evalBytes := Claim.ser (.eval ctx (mkAddr1 ()) (mkAddr2 ()) none)
    expect (evalBytes.extract 3 67 == ctx.spec.hash
      && evalBytes.extract 67 131 == ctx.binding.hash
      && evalBytes.get! 131 == (0 : UInt8))
  itBool "Eval no-asm size is 261" ((mkEvalBytes ()).size == 261)
  itBool "Eval with-asm size is 325" ((mkEvalWithAsm ()).size == 325)
  -- Check: tag + scope + context + 64 + option = 197 bytes; with asm = 261
  itBool "Check tag byte is 0xE4" ((mkCheckBytes ()).get! 0 == (0xE4 : UInt8))
  itBool "Check no-asm size is 197" ((mkCheckBytes ()).size == 197)
  itBool "Check with-asm size is 261" ((mkCheckWithAsm ()).size == 261)
  -- CheckEnv: tag + scope + context + 64 + option = 197 bytes
  itBool "CheckEnv tag byte is 0xE5" ((mkCheckEnvBytes ()).get! 0 == (0xE5 : UInt8))
  itBool "CheckEnv no-asm size is 197" ((mkCheckEnvBytes ()).size == 197)
  it "Check for the retired erased-lean-v1 validator is refused" do
    let checkBytes := mkCheckBytes ()
    let retiredRefused : Bool := match Claim.de (checkBytes.set! 2 1) with
      | .error e => (e.splitOn "erased-lean-v1 is retired").length > 1
      | .ok _ => false
    expect retiredRefused
  itBool "Check with an axioms commitment roundtrips"
    (claimSerde (.check { mkCtx () with axioms := some (mkAddr3 ()) } (mkAddr1 ()) none))
  -- Reveal claim: 0xE6
  itBool "Reveal tag byte is 0xE6" ((mkRevealSafetyOnly ()).get! 0 == (0xE6 : UInt8))
  -- Reveal: tag + scope + 64B commitment + variant + mask + safety + binders(none) = 71
  itBool "Reveal safety-only defn size is 71" ((mkRevealSafetyOnly ()).size == 71)
  itBool "Reveal all-fields defn is larger"
    (decide ((mkRevealAllFields ()).size > (mkRevealSafetyOnly ()).size))
  -- Contains: tag + scope + two 64B addresses = 131
  itBool "Contains tag byte is 0xE7" ((mkContainsBytes ()).get! 0 == (0xE7 : UInt8))
  itBool "Contains size is 131" ((mkContainsBytes ()).size == 131)
  -- Compile: deterministic 199- and 263-byte wire vectors shared with IxCC.CompileClaim (64B B2M16)
  let mkCc (_ : Unit) : Ix.CompileClaim :=
    { env := ⟨ByteArray.mk (Array.replicate 64 0x11)⟩
      roleTable := none
      target := ⟨ByteArray.mk (Array.replicate 64 0x22)⟩
      policy := .plainRc
      abiArity := 3
      elfHash := ⟨ByteArray.mk (Array.replicate 64 0x33)⟩ }
  let mkCompileBytes (_ : Unit) : ByteArray := Claim.ser (.compile (mkCc ()))
  -- The claim names the role table (validator `07`): `00` after `env` for an
  -- environment without a role binding, `01` and the table's address otherwise.
  let mkBoundCc (_ : Unit) : Ix.CompileClaim :=
    { mkCc () with roleTable := some ⟨ByteArray.mk (Array.replicate 64 0x44)⟩ }
  let mkExpectedBoundBytes (_ : Unit) : ByteArray :=
    ByteArray.mk (#[0xE8, 0x05, 0x04, 0x07]
      ++ Array.replicate 64 0x11 ++ #[0x01] ++ Array.replicate 64 0x44
      ++ Array.replicate 64 0x22 ++ #[0x02, 0x03] ++ Array.replicate 64 0x33)
  -- The former format (validator `06`, no role table) is refused.
  let mkFormerBytes (_ : Unit) : ByteArray :=
    ByteArray.mk (#[0xE8, 0x05, 0x04, 0x06]
      ++ Array.replicate 64 0x11 ++ Array.replicate 64 0x22
      ++ #[0x02, 0x03] ++ Array.replicate 64 0x33)
  let mkExpectedCompileBytes (_ : Unit) : ByteArray :=
    ByteArray.mk (#[0xE8, 0x05, 0x04, 0x07]
      ++ Array.replicate 64 0x11 ++ #[0x00]
      ++ Array.replicate 64 0x22
      ++ #[0x02, 0x03]
      ++ Array.replicate 64 0x33)
  -- `abiArity`'s `N0` code at its boundaries; `IxCC/IxCCTests/Pipeline/Compiler.lean`
  -- pins the same vectors for `IxCC.CompileClaim` (B4-2). `80 80` is 256.
  let arityClaimBytes (arity : List UInt8) : ByteArray :=
    ByteArray.mk (#[0xE8, 0x05, 0x04, 0x07] ++ Array.replicate 64 0x11 ++ #[0x00]
      ++ Array.replicate 64 0x22 ++ #[0x02] ++ arity.toArray ++ Array.replicate 64 0x33)
  let arityVectors : List (UInt64 × List UInt8) := [
    (0, [0x00]), (5, [0x05]), (6, [0x06]), (127, [0x7F]), (128, [0x80, 0x00]),
    (256, [0x80, 0x80]), (16511, [0xBF, 0xFF]), (16512, [0xC0, 0x00, 0x00]),
    (18446744073709551615, [0xC3, 0x7F, 0xBF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF])]
  let arityRejected : List (List UInt8) :=
    [[0xC4], [0xC3, 0x80, 0xBF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF]]
  itBool "Compile wire header is E8 05 04 07"
    ((mkCompileBytes ()).extract 0 4 == ⟨#[0xE8, 0x05, 0x04, 0x07]⟩)
  itBool "Compile wire size is 199 without a role table" ((mkCompileBytes ()).size == 199)
  itBool "Compile wire matches deterministic 199-byte vector"
    (mkCompileBytes () == mkExpectedCompileBytes ())
  itBool "Compile with a role table matches deterministic 263-byte vector and roundtrips"
    (let boundCc := mkBoundCc ()
     let expectedBoundBytes := mkExpectedBoundBytes ()
     Claim.ser (.compile boundCc) == expectedBoundBytes &&
       (Claim.de expectedBoundBytes).toOption == some (.compile boundCc))
  itBool "Compile former format (validator 06, no role table) is refused"
    (let formerBytes := mkFormerBytes ()
     let expectedCompileBytes := mkExpectedCompileBytes ()
     (Claim.de formerBytes).toOption.isNone && (Claim.de (formerBytes.set! 3 0x07)).toOption.isNone
       && (Claim.de (expectedCompileBytes.set! 3 0x06)).toOption.isNone
       && (Claim.de (expectedCompileBytes.set! 3 0x09)).toOption.isNone
       && (Claim.de (expectedCompileBytes.set! 68 0x02)).toOption.isNone)
  itBool "Compile deterministic vector roundtrips via Claim.de"
    ((Claim.de (mkCompileBytes ())).toOption == some (.compile (mkCc ())))
  itBool "Compile abiArity N0 vectors shared with IxCC.CompileClaim"
    (let cc := mkCc ()
     arityVectors.all fun (arity, bytes) =>
       Claim.ser (.compile { cc with abiArity := arity }) == arityClaimBytes bytes &&
         (Claim.de (arityClaimBytes bytes)).toOption == some (.compile { cc with abiArity := arity }))
  itBool "Compile invalid and overflowing abiArity codes are refused"
    (arityRejected.all fun bytes => (Claim.de (arityClaimBytes bytes)).toOption.isNone)
  itBool "Compile is not read under the role-binding (E8 03) or literal-class (E8 04) tags"
    (let compileBytes := mkCompileBytes ()
     (Claim.de (compileBytes.set! 1 0x03)).toOption.isNone
       && (Claim.de (compileBytes.set! 1 0x04)).toOption.isNone)
  itBool "Compile proof (F8 00) wraps the compile claim"
    (let cc := mkCc ()
     let proof : Ixon.Proof := { claim := .compile cc, proof := ⟨#[7]⟩ }
     let bytes := Ixon.Proof.ser proof
     bytes.extract 0 2 == ⟨#[0xF8, 0x00]⟩ &&
       (Ixon.Proof.de bytes).toOption.map (·.claim) == some (.compile cc))

/-! ## Catalog claim: wire pin + Rust digest parity

  The catalog claim is the first multi-byte claim tag (`0xE8 0x00`:
  TagN rung 2, since claim variants 0–7 fill rung 1). Its exact wire form is a
  cross-serializer commitment: `catalog_claim_wire_bytes_pinned` in
  `crates/ixon/src/proof.rs` asserts the SAME digest hex over the same
  fixture, so the two serializers cannot drift on the large-tag path
  without one of the pins going red.
-/

private def mkCatMembers (_ : Unit) : Address := Address.blake3 "members".toUTF8

/-- Must equal the Rust pin in `proof.rs::catalog_claim_wire_bytes_pinned`. -/
private def catalogDigestPin : String :=
  "4f5686bd1a8386231370703d58223aca769c82c835964d4914ca41305a8030f3"

def catalogClaimTests : LSpec.Spec := do
  let mkBytes := fun () => Claim.ser (.catalog (mkCatMembers ()))
  it "Catalog tag is 2 bytes 0xE8 0x00 (TagN 4 0xE 8)" do
    let bytes := mkBytes ()
    expect (bytes.get! 0 == (0xE8 : UInt8) && bytes.get! 1 == (0x00 : UInt8))
  it "Catalog scope is object format 4, erased-lean-v2" do
    let bytes := mkBytes ()
    expect (bytes.get! 2 == (4 : UInt8) && bytes.get! 3 == (3 : UInt8))
  itBool "Catalog is the scope and the members root, 68 bytes" ((mkBytes ()).size == 4 + 64)
  itBool "Catalog wire bytes and digest match Rust pin (proof.rs::catalog_claim_wire_bytes_pinned)"
    (let expected : ByteArray := ⟨#[0xE8, 0x00, 4, 3]⟩ ++ (mkCatMembers ()).hash
     mkBytes () == expected && Address.blake3 (mkBytes ()) == Address.blake3 expected)
  it "Catalog proof wrapper tag is single-byte 0xF5" do
    let proof : Ixon.Proof := { claim := .catalog (mkCatMembers ()), proof := .empty }
    let proofBytes := Ixon.Proof.ser proof
    expect (proofBytes.get! 0 == (0xF5 : UInt8))
  it "Catalog proof wrapper roundtrips" do
    let proof : Ixon.Proof := { claim := .catalog (mkCatMembers ()), proof := .empty }
    let proofBytes := Ixon.Proof.ser proof
    let proofRoundtrips : Bool := match Ixon.Proof.de proofBytes with
      | .ok p => p.claim == proof.claim && p.proof == proof.proof
      | .error _ => false
    expect proofRoundtrips

/-- A reveal mask bit beyond the variant's fields is refused, so one claim has
one encoding. The Rust reader refuses the same bytes
(`proof.rs::reveal_mask_refuses_unknown_bits`): a Reveal claim over the zero
commitment, its variant byte, the one-byte mask, then `0x00` (`binders = none`). -/
def revealMaskTests : LSpec.Spec := do
  let mkHeader (_ : Unit) : Array UInt8 := #[0xE6, 0x04, 0x00] ++ Array.replicate 64 0
  let bytes (variant mask : UInt8) : ByteArray := ⟨mkHeader () ++ #[variant, mask, 0x00]⟩
  itBool "Reveal defn with no fields reads" (Ix.Claim.de (bytes 0 0) matches .ok _)
  itBool "Reveal defn mask bit 5 reads valid DefAsserts"
    (Ix.Claim.de ⟨mkHeader () ++ #[0, 0x20, 0x06, 0x00]⟩ matches .ok _)
  itBool "Reveal defn mask bit 5 refuses alloc 3"
    (Ix.Claim.de ⟨mkHeader () ++ #[0, 0x20, 0x03, 0x00]⟩ matches .error _)
  itBool "Reveal defn mask bit 5 refuses code 8"
    (Ix.Claim.de ⟨mkHeader () ++ #[0, 0x20, 0x08, 0x00]⟩ matches .error _)
  itBool "Reveal defn mask bit 6 refused" (Ix.Claim.de (bytes 0 0x40) matches .error _)
  itBool "Reveal muts ctor mask bit 6 reads fieldModes"
    (Ix.Claim.de ⟨mkHeader () ++ #[8, 1, 1, 0, 1, 0x20, 1, 0, 0x40, 2, 0, 1, 0x00]⟩ matches .ok _)
  itBool "Reveal muts ctor fieldMode 2 refused"
    (Ix.Claim.de ⟨mkHeader () ++ #[8, 1, 1, 0, 1, 0x20, 1, 0, 0x40, 2, 0, 2, 0x00]⟩ matches .error _)
  itBool "Reveal muts ctor mask bit 7 refused"
    (Ix.Claim.de ⟨mkHeader () ++ #[8, 1, 1, 0, 1, 0x20, 1, 0, 0x80, 0x00, 0x00]⟩ matches .error _)
  itBool "Reveal binders opt tag 2 refused"
    (Ix.Claim.de ⟨mkHeader () ++ #[0, 0, 0x02]⟩ matches .error _)
  itBool "Reveal axio with no fields reads" (Ix.Claim.de (bytes 2 0) matches .ok _)
  itBool "Reveal axio mask bit 3 refused" (Ix.Claim.de (bytes 2 0x08) matches .error _)
  itBool "Reveal dprj mask bit 2 refused" (Ix.Claim.de (bytes 7 0x04) matches .error _)

def elabClaimTests : LSpec.Spec := do
  let src := Address.blake3 "elab-claim-test-src".toUTF8
  let out := Address.blake3 "elab-claim-test-out".toUTF8
  let stx := Address.blake3 "elab-claim-test-stx".toUTF8
  let exp := Address.blake3 "elab-claim-test-exp".toUTF8
  let ec : Ixon.ElabClaim := {
    kind := .ixonEnv
    seedPrelude := true
    fullCompiler := false
    sourceAddr := src
    outputAddr := out
    syntaxAddr := some stx
    exportsAddr := some exp
  }
  let claimBytes := Claim.ser (.elab ec)
  itBool "ElabClaim tag is 2 bytes 0xE8 0x0B (TagN 4 0xE 19)"
    (claimBytes.get! 0 == (0xE8 : UInt8) && claimBytes.get! 1 == (0x0B : UInt8))
  itBool "ElabClaim scope is object format 4, erased-lean-v2"
    (claimBytes.get! 2 == (4 : UInt8) && claimBytes.get! 3 == (3 : UInt8))
  itBool "Ix.Claim.de roundtrips Ix.Claim.elab"
    (match Claim.de claimBytes with | .ok (.elab ec') => ec' == ec | _ => false)
  itBool "ElabClaim proof wrapper tag is 2 bytes 0xF8 0x02 (TagN 4 0xF 10)" (
    let proof : Ixon.Proof := { claim := .elab ec, proof := "IXAIUR2\x00test".toUTF8 }
    let pb := Ixon.Proof.ser proof
    pb.get! 0 == (0xF8 : UInt8) && pb.get! 1 == (0x02 : UInt8)
  )
  itBool "ElabClaim proof wrapper roundtrips via Ixon.Proof.de" (
    let proof : Ixon.Proof := { claim := .elab ec, proof := "IXAIUR2\x00test".toUTF8 }
    match Ixon.Proof.de (Ixon.Proof.ser proof) with
    | .ok p => p.claim == proof.claim && p.proof == proof.proof
    | .error _ => false
  )
  itBool "Ixon.Proof.de still refuses DynamicLinkProof variant 9 (0xF8 0x01)" (
    let bad : ByteArray := ⟨#[0xF8, 0x01, 0x04, 0x03, 0x00]⟩
    Ixon.Proof.de bad matches .error _
  )

/-! ## Suite -/

public def Tests.Claim.suite : LSpec.Spec := do
  claimUnits
  claimEncodingTests
  catalogClaimTests
  elabClaimTests
  revealMaskTests
  prop "Claim serde roundtrips" fun (c : Claim) => claimSerde c
