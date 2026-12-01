import MultiStark.BLS.KzgPackedTerminal
import Blake3.Rust

/-! The fixed-key narrow compression stage of a BLS12-381 packed-SHPLONK chain
(`IXAUKG01` policy): stage one, verifying the packed CompressGL proof under
one pinned CompressGL key.

The CompressGL key is embedded in `KzgPackedTerminal`'s fixed tables, so this
program's own key commits to it; its BLAKE3 digest is computed from the same
bytes at export and fixed here, so the policy's authorized GL key is compared
with the key actually verified.

Deferred BLS12-381 G1 subgroup check: proof commitments, embedded key points,
and opening witnesses are decoded on `E(Fq)` (`BLS12381G1::from_bytes_on_curve`),
and `step_v1` enforces `BLS12381G1::assert_subgroup` once on the freshly
reduced SHPLONK pair `(current_a, current_b)` (just 2 subgroup checks total
instead of ~50 per-point checks; `previous_a = previous_b = INFINITY ∈ G1` at
stage 1). By the `π_G1 : E(Fq) → G1` homomorphism (`gcd(h1, r) = 1`), this
enforces the exact prime-order SHPLONK relation and outputs `(a, b) ∈ G1 × G1`.

The public call is the policy digest (8 u32 words), stage (1 word), and
original statement (8 u32 words), returning the six u128 accumulator chunks. -/
namespace MultiStark.NarrowFixedBLS
open Aiur

private def template : Modules.Program Nat := aiur⟦
module CompressNarrowFixed {
  type Digest=KzgIO::Digest;
  table key_digest_inputs: () {}
  table key_digest_outputs: [Field;8] {}
  map key_digest()->[Field;8] = key_digest_inputs => key_digest_outputs;

  fn step_v1(policy_digest: Digest, stage: Field, statement: Digest) -> [Field;6] {
    CompressBN::digest_onto(policy_digest,&(Lists::Node::Nil)); CompressBN::digest_onto(statement,&(Lists::Node::Nil));
    KzgIO::digest_word(stage);
    assert_eq!(stage,1,"the fixed-key narrow stage verifies the CompressGL proof");
    let (policy_bytes,policy_length)=KzgIO::sized_channel(4);
    assert_eq!(Blake3::pack_digest(KzgBlake3::hash_input(policy_bytes,policy_length)),policy_digest,"compression policy digest mismatch");
    let policy=KzgPackedDeserialize::chain_policy(policy_bytes);
    let KzgDeserialize::Policy::Mk(anchors,gl_key,_gl_entry,_bn_key,_bn_entry)=policy;
    let key_digest=key_digest();
    assert_eq!(key_digest,gl_key,"unauthorized compression predecessor key");
    let key=KzgPackedTerminal::key();
    let KzgPackedDeserialize::Key::Mk(_seed,_max_log,_budget,_generator,key_anchors,_circuits,_fixed)=key;
    KzgIO::equal_bytes(anchors,key_anchors);
    let claims=KzgDeserialize::claims(KzgIO::channel(2));
    let (previous_a,previous_b)=CompressBN::previous(policy,policy_digest,stage,statement,claims);
    let (transcript,current_a,current_b)=KzgPackedTerminal::verify_key(key,KzgPackedDeserialize::proof(KzgIO::channel(3)),claims);
    BLS12381G1::assert_subgroup(current_a);
    BLS12381G1::assert_subgroup(current_b);
    let (a,b)=CompressBNPacked::fold(transcript,policy_digest,statement,stage,key_digest,previous_a,previous_b,current_a,current_b);
    KzgAccumulator::pack(a,b)
  }
}
⟧

#aiur_check MultiStark.BLS.libraries.append MultiStark.BLS.source |>.append MultiStark.BLS.Packed.source
  |>.append MultiStark.BLS.Source.kzgPackedTerminal |>.append template

def entry : String := "CompressNarrowFixed::step_v1"

/-- The template with the digest of the embedded CompressGL `key`. -/
def source (key : ByteArray) : Modules.Program Nat :=
  let keyDigest := BLS.PackedTerminal.digestWords (Blake3.Rust.hash key).val
  let tables : List (Generic.Table Nat) := [
    ⟨"key_digest_inputs",.tuple [],[.tuple []]⟩,
    ⟨"key_digest_outputs",.array .field 8,[.array (keyDigest.map .literal)]⟩]
  { template with modules := template.modules.map fun m =>
    {m with body := match m.body with
      | .definitions d => .definitions {d with program.tables := tables}
      | body => body} }

def program (key : ByteArray) : Except String (Modules.Program BLS.F) := do
  let verifier ← BLS.PackedTerminal.program key
  return verifier.append ((source key).toField BLS.F)

def compilePackage (key : ByteArray) : IO ByteArray := do
  let program ← IO.ofExcept (program key)
  let prepared ← IO.ofExcept (Modules.prepare program [entry])
  let exported ← IO.ofExcept prepared.exportExecution
  let (exported, circuits) ← Trace.exportPlanParallelWide BLS.modulus ZMod.val
    prepared.environment.source prepared.entries exported
  IO.ofExcept (Artifact.packageWide exported BLS.modulus ZMod.val (some circuits))

end MultiStark.NarrowFixedBLS
