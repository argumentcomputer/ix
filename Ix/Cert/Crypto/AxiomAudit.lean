import Ix.Cert.Crypto.Models
import Ix.Cert.AiurCompression.EndpointSecurity

/-! # Axiom pins for the pairing-endpoint theorems of the root package

Each headline theorem depends on the three standard axioms only. A change that introduces
`sorryAx`, a custom axiom or `Lean.ofReduceBool` fails these checks.
-/

/--
info: 'Ix.Cert.Crypto.KzgAgm.kzg_agm_binding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.Crypto.KzgAgm.kzg_agm_binding

/--
info: 'Ix.Cert.Crypto.KzgAgm.kzg_agm_binding_qdlog' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.Crypto.KzgAgm.kzg_agm_binding_qdlog

/--
info: 'Ix.Cert.Crypto.KzgAgm.kzg_agm_linear_extract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.Crypto.KzgAgm.kzg_agm_linear_extract

/--
info: 'Ix.Cert.AiurCompression.aiur_scs_terminal_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.AiurCompression.aiur_scs_terminal_sound

/--
info: 'Ix.Cert.AiurCompression.aiur_scs_terminal_binds_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.AiurCompression.aiur_scs_terminal_binds_statement

/--
info: 'Ix.Cert.AiurCompression.EndpointSecurity.bn254_terminal_endpoint_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.AiurCompression.EndpointSecurity.bn254_terminal_endpoint_sound

/--
info: 'Ix.Cert.AiurCompression.EndpointSecurity.bn254_terminal_sz_term_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.AiurCompression.EndpointSecurity.bn254_terminal_sz_term_le

/--
info: 'Ix.Cert.AiurCompression.EndpointSecurity.bls12381_kzg_endpoint_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.AiurCompression.EndpointSecurity.bls12381_kzg_endpoint_binding

/--
info: 'Ix.Cert.Crypto.knowledgeSound_of_never_accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.Crypto.knowledgeSound_of_never_accepts

/--
info: 'Ix.Cert.Crypto.knowledgeSoundAgainst_of_never_accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.Crypto.knowledgeSoundAgainst_of_never_accepts

/--
info: 'Ix.Cert.Crypto.knowledgeSoundAgainst_honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.Crypto.knowledgeSoundAgainst_honest

/--
info: 'Ix.Cert.Crypto.not_knowledgeSoundAgainst_alwaysAccept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.Crypto.not_knowledgeSoundAgainst_alwaysAccept

/--
info: 'Ix.Cert.AiurCompression.not_plonkBsb22KnowledgeSound_of_false_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.AiurCompression.not_plonkBsb22KnowledgeSound_of_false_accept
