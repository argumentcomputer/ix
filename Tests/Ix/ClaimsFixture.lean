module

public import Ix.ClaimContext

public section

namespace Tests.ClaimsFixture

def fixtures : Array (String × Ix.Claim) :=
  let a := Address.blake3 "a".toUTF8
  let b := Address.blake3 "b".toUTF8
  let asm := some (Address.blake3 "asm".toUTF8)
  let ctx : Ix.ClaimContext :=
    { spec := Ix.SpecDigest.specDigest.toOption.getD default
      binding := Address.blake3 "binding".toUTF8
      axioms := none }
  let assumed := { ctx with bindingAssumed := true }
  let klass := { ctx with literalClass := true }
  #[ ("eval", .eval ctx a b asm), ("check", .check ctx a none),
     ("check_env", .checkEnv ctx a asm), ("reveal", .reveal a (.axio none none none) none),
     ("reveal_empty_muts", .reveal a (.muts #[]) none),
     ("contains", .contains a b), ("catalog", .catalog a),
     ("check_assumed", .check assumed a none),
     ("check_env_assumed", .checkEnv assumed a asm),
     ("binding", .binding ctx.spec ctx.binding),
     ("check_env_class", .checkEnv klass a asm) ]

/-- Lean-only `Claim.compile` fixture exercised by the strict envelope and
    proof-wrapper checks below (`claims.tsv` holds only the cross-language
    variants shared with `crates/ixon/src/proof.rs`). -/
def compileFixture : String × Ix.Claim :=
  ("compile", .compile
    { env := ⟨ByteArray.mk (Array.replicate 32 0x11)⟩
      roleTable := some ⟨ByteArray.mk (Array.replicate 32 0x44)⟩
      target := ⟨ByteArray.mk (Array.replicate 32 0x22)⟩
      policy := .plainRc
      abiArity := 3
      elfHash := ⟨ByteArray.mk (Array.replicate 32 0x33)⟩ })

/-- The variants whose claims may assume their binding (validator 4). -/
def mayAssume (claim : Ix.Claim) : Bool :=
  Ix.Claim.variantMayAssume (Ix.Claim.variantOf claim)

def fixtureText : String := Id.run do
  let mut text := s!"# Ixon claims (object format {Ixon.Env.OBJECT_FORMAT}): name, BLAKE3, canonical bytes\n"
  for (name, claim) in fixtures do
    text := text ++ s!"{name}\t{Ix.Claim.commit claim}\t{hexOfBytes (Ix.Claim.ser claim)}\n"
  return text

/-- The retired resource claim's tag (`E8 01`) and its proof's (`F6`), with the
scope and payload they had: every reader refuses them with the retired
message. -/
def checkRetired : IO Unit := do
  let payload := ByteArray.mk (Array.replicate 64 0)
  let claimBytes := ByteArray.mk #[0xE8, 0x01, Ixon.Env.OBJECT_FORMAT, 2] ++ payload
  match Ix.Claim.de claimBytes with
  | .ok _ => throw <| IO.userError "the retired resource claim decoded"
  | .error e =>
    unless e.startsWith "claim: variant 9 (the resource claim) is retired" do
      throw <| IO.userError s!"resource claim: unexpected error {e}"
  let proofBytes := ByteArray.mk #[0xF6, Ixon.Env.OBJECT_FORMAT, 2] ++ payload ++ ByteArray.mk #[3, 1, 2, 3]
  match Ixon.Proof.de proofBytes with
  | .ok _ => throw <| IO.userError "the retired resource proof decoded"
  | .error e =>
    unless e.startsWith "proof: variant 6 (the resource proof) is retired" do
      throw <| IO.userError s!"resource proof: unexpected error {e}"

def run : IO Unit := do
  let expected ← IO.FS.readFile "Tests/Fixtures/ixon/claims.tsv"
  unless expected == fixtureText do
    throw <| IO.userError "claim fixture differs from its producer; regenerate it with \
      `lake exe ixon-tests --export-fixtures`"
  for (_, claim) in fixtures.push compileFixture do
    let bytes := Ix.Claim.ser claim
    if let .reveal _ (.muts #[]) none := claim then
      -- Replace the canonical zero mask with mask 1 and a zero count.
      let alt := bytes.extract 0 (bytes.size - 2) ++ ByteArray.mk #[1, 0, 0]
      unless (Ix.Claim.de alt).toOption.isNone do
        throw <| IO.userError "alternate empty Muts encoding accepted"
    unless (Ix.Claim.de bytes).toOption == some claim do throw <| IO.userError "claim roundtrip"
    for n in [:bytes.size] do
      unless (Ix.Claim.de (bytes.extract 0 n)).toOption.isNone do
        throw <| IO.userError "truncated claim accepted"
    unless (Ix.Claim.de (bytes.push 0)).toOption.isNone do throw <| IO.userError "trailing claim accepted"
    let header := if Ix.Claim.variantOf claim >= 8 then 2 else 1
    match Ix.Claim.de (bytes.set! header 3) with
    | .ok _ => throw <| IO.userError "version 3 object format accepted"
    | .error e =>
      unless e.startsWith "claim: unsupported object format 3, expected 4" do
        throw <| IO.userError s!"version 3 object format: unexpected error {e}"
    unless (Ix.Claim.de (bytes.set! (header + 1) 255)).toOption.isNone do throw <| IO.userError "wrong validator accepted"
    -- Validator 4 (the binding assumed) is read only for `check` and
    -- `checkEnv`, and as exactly that.
    match Ix.Claim.de (bytes.set! (header + 1) Ix.Claim.VALIDATOR_ERASED_LEAN_ASSUMED),
        claim with
    | .ok (.check ctx' a' asm'), .check ctx a asm =>
      unless ctx' == { ctx with bindingAssumed := true } && a' == a && asm' == asm do
        throw <| IO.userError "validator 4 check read wrongly"
    | .ok (.checkEnv ctx' r' asm'), .checkEnv ctx r asm =>
      unless ctx' == { ctx with bindingAssumed := true, literalClass := false } && r' == r && asm' == asm do
        throw <| IO.userError "validator 4 check-env read wrongly"
    | .ok _, _ => throw <| IO.userError "validator 4 accepted for a variant that cannot assume"
    | .error _, _ =>
      if mayAssume claim then throw <| IO.userError "validator 4 refused for check or check-env"
    -- Validator 5 (a literal class) is read only for `checkEnv`, and as
    -- exactly that.
    match Ix.Claim.de (bytes.set! (header + 1) Ix.Claim.VALIDATOR_ERASED_LEAN_CLASS), claim with
    | .ok (.checkEnv ctx' r' asm'), .checkEnv ctx r asm =>
      unless ctx' == { ctx with bindingAssumed := false, literalClass := true } && r' == r && asm' == asm do
        throw <| IO.userError "validator 5 check-env read wrongly"
    | .ok _, _ => throw <| IO.userError "validator 5 accepted for a variant other than check-env"
    | .error _, .checkEnv .. => throw <| IO.userError "validator 5 refused for check-env"
    | .error _, _ => pure ()
    let proof : Ixon.Proof := { claim, proof := ⟨#[1, 2, 3]⟩ }
    let proofBytes := Ixon.Proof.ser proof
    let decoded ← IO.ofExcept (Ixon.Proof.de proofBytes)
    unless decoded.claim == claim && decoded.proof == proof.proof do throw <| IO.userError "proof roundtrip"
    unless (Ixon.Proof.de (proofBytes.push 0)).toOption.isNone do throw <| IO.userError "trailing proof bytes accepted"
    -- Proof variants 0–7 use a one-byte header (`0xF0`–`0xF7`), while proof
    -- variant 8 (`compile`) uses the two-byte header `F8 00`.
    let proofHeader := if Ixon.Proof.variantOf claim >= 8 then 2 else 1
    unless proofBytes[proofHeader]! == Ixon.Env.OBJECT_FORMAT do
      throw <| IO.userError "proof scope offset"
    unless (Ixon.Proof.de (proofBytes.set! proofHeader 3)).toOption.isNone do
      throw <| IO.userError "proof with version 3 object format accepted"
  checkRetired
  IO.println s!"Ixon claims (object format {Ixon.Env.OBJECT_FORMAT}): fixtures, strict envelopes, proof wrappers, and the retired resource claim passed"

end Tests.ClaimsFixture

end
