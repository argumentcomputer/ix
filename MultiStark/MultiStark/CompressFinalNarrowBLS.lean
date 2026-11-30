import MultiStark.BLS.KzgPackedTerminal
import MultiStark.CompressFinal
import MultiStark.CompressFinalNarrow
import Blake3.Rust

/-! Terminal Aiur relation over the narrow last BLS12-381 stage of a
packed-SHPLONK chain (`IXAUKG01` policy), with two 128-bit public statement
limbs.

The predecessor is one fixed stage: the fixed-key narrow stage
(`CompressNarrowFixed::step_v1`, 17 arguments and 6 accumulator chunks, 23
claim values) laid out by the narrow template backend, whose packed key is
embedded in `KzgPackedTerminal`'s fixed tables. The key's BLAKE3 digest is
computed from those same bytes at export and fixed here, and the entry
requires it to be the policy's authorized narrow key. The narrow key verifies
exactly one stage, so the terminal stage is a configuration constant and the
predecessor claim's stage is the stage before it.

The entry authenticates the chain policy against the configured digest, binds
its 192-byte G2 anchors (`2 × 96` compressed BLS12-381 G2 bytes) to the key's
and the configured pairing anchors, checks the narrow claim chunks against the
configured policy, stage and public statement, verifies the narrow proof under
the embedded key, and folds the carried accumulator with the transcript-derived
weight (`CompressBNPacked::fold`). It returns the folded pair `acc = (a, b)` as
twenty-two affine words (`2 × (5 x-limbs + 5 y-limbs + infinity)`).

The relation does not discharge the deferred pairing, and the returned pair is
not a verified accumulator. What it checks:

- the carried pair `previous` is unpacked by `KzgAccumulator::unpack`
  (`BLS12381G1::from_bytes`), so both points are canonical, on the curve and
  in the prime-order subgroup `G1`;
- the narrow proof's commitments, key points and opening witnesses are
  canonical points of `E(Fq)` (`from_bytes_on_curve`), so the reduced pair
  `current` and `acc = current + [w] previous` lie in `E(Fq) × E(Fq)`,
  computed with affine operations that are exact on all of `E(Fq)`; neither
  `current` nor `acc` is checked for `G1` membership.

A consumer of the output must check both `a, b ∈ G1` and the pairing equation
`e(a, [1]₂) · e(b, [τ]₂) = 1` against the configured anchors. With
`#E(Fq) = h1 · r` and `gcd(h1, r) = 1`, the projection `E(Fq) → G1` is a group
homomorphism, so `acc ∈ G1 × G1` together with `previous ∈ G1 × G1` gives
`current = acc - [w] previous ∈ G1 × G1` and hence the prime-order SHPLONK
relation for the narrow proof. -/
namespace MultiStark.FinalNarrowBLS
open Aiur

private def template : Modules.Program Nat := aiur⟦
module CompressFinalNarrow {
  type Digest=KzgIO::Digest;
  type Values=Lists::List<Field>;
  -- Replaced, with every table below, by `source`.
  const CHUNKS: Field = 0;
  table configuration_inputs: () {}
  table configuration_outputs: ([Field;8],[Field;192],Field,Field) {}
  map configuration()->([Field;8],[Field;192],Field,Field) = configuration_inputs => configuration_outputs;
  table key_digest_inputs: () {}
  table key_digest_outputs: [Field;8] {}
  map key_digest()->[Field;8] = key_digest_inputs => key_digest_outputs;
  -- Per claim chunk: tag, instance key, value count.
  table header_inputs: (Field,) {}
  table header_values: [Field;3] {}
  map header(index: Field)->[Field;3] = header_inputs => header_values;

  inline fn word(bytes:[Field;4])->Field {
    bytes[0]+256*bytes[1]+65536*bytes[2]+16777216*bytes[3]
  }

  fn statement(low:Field,high:Field)->Digest {
    let a=BLS12381G1Encoding::chunk_bytes(low);
    let b=BLS12381G1Encoding::chunk_bytes(high);
    [word(a[0 .. 4]),word(a[4 .. 8]),word(a[8 .. 12]),word(a[12 .. 16]),
     word(b[0 .. 4]),word(b[4 .. 8]),word(b[8 .. 12]),word(b[12 .. 16])]
  }

  fn anchor_stream(raw:[Field;192])->KzgIO::Input {
    let tail=KzgIO::prepend_words32(Blake3::address_from_fields(raw[160 .. 192]),&(Lists::Node::Nil));
    let tail=KzgIO::prepend_words32(Blake3::address_from_fields(raw[128 .. 160]),tail);
    let tail=KzgIO::prepend_words32(Blake3::address_from_fields(raw[96 .. 128]),tail);
    let tail=KzgIO::prepend_words32(Blake3::address_from_fields(raw[64 .. 96]),tail);
    let tail=KzgIO::prepend_words32(Blake3::address_from_fields(raw[32 .. 64]),tail);
    (KzgIO::prepend_words32(Blake3::address_from_fields(raw[0 .. 32]),tail),0)
  }

  -- The chunk values in order, each chunk's header checked.
  fn values(claims:Lists::List<Values>,index:Field)->Values {
    match *claims {
      Lists::Node::Nil=>{assert_eq!(index,CHUNKS,"narrow claim chunk count");&(Lists::Node::Nil)},
      Lists::Node::Cons(claim,rest)=>{
        let expected=header(index);
        let Lists::Node::Cons(tag,claim)=*claim;
        let Lists::Node::Cons(owner,chunk)=*claim;
        assert_eq!(tag,expected[0],"narrow claim chunk tag");
        assert_eq!(owner,expected[1],"narrow claim instance");
        assert_eq!(Lists::length(chunk),expected[2],"narrow claim chunk width");
        Lists::concat(chunk,values(rest,index+1))
      },
    }
  }

  fn previous(values:Values,policy_digest:Digest,stage:Field,statement:Digest)->(BLS12381G1::Point,BLS12381G1::Point) {
    let (claimed_policy,values)=CompressBN::take8(values);
    assert_eq!(claimed_policy,policy_digest,"narrow predecessor policy");
    let Lists::Node::Cons(previous_stage,values)=*values;
    assert_eq!(previous_stage,stage-1,"narrow predecessor stage");
    let (claimed_statement,values)=CompressBN::take8(values);
    assert_eq!(claimed_statement,statement,"narrow predecessor statement");
    let Lists::Node::Cons(a0,values)=*values; let Lists::Node::Cons(a1,values)=*values;
    let Lists::Node::Cons(a2,values)=*values; let Lists::Node::Cons(b0,values)=*values;
    let Lists::Node::Cons(b1,values)=*values; let Lists::Node::Cons(b2,values)=*values;
    let Lists::Node::Nil=*values;
    KzgAccumulator::unpack([a0,a1,a2,b0,b1,b2])
  }

  fn verify_accumulator_v1(statement_low:Field,statement_high:Field)->[Field;22] {
    let statement=statement(statement_low,statement_high);
    let (policy_digest,expected_anchors,stage,_last_stage)=configuration();
    let (policy_bytes,policy_length)=KzgIO::sized_channel(4);
    assert_eq!(Blake3::pack_digest(KzgBlake3::hash_input(policy_bytes,policy_length)),policy_digest,"compression policy digest mismatch");
    let policy=KzgPackedDeserialize::chain_policy(policy_bytes);
    let KzgDeserialize::Policy::Mk(anchors,_gl_key,_gl_entry,bn_key,_bn_entry)=policy;
    let key_digest=key_digest();
    assert_eq!(key_digest,bn_key,"unauthorized narrow compression predecessor key");
    let key=KzgPackedTerminal::key();
    let KzgPackedDeserialize::Key::Mk(_seed,_max_log,_budget,_generator,key_anchors,_circuits,_fixed)=key;
    KzgIO::equal_bytes(anchors,key_anchors);
    KzgIO::equal_bytes(anchors,anchor_stream(expected_anchors));
    let claims=KzgDeserialize::claims(KzgIO::channel(2));
    -- `previous` is in `G1 × G1` (`KzgAccumulator::unpack`); `current` and the
    -- returned pair are only on `E(Fq)`, and `G1` membership of the returned
    -- pair is left to its consumer together with the pairing check.
    let (previous_a,previous_b)=previous(values(claims,0),policy_digest,stage,statement);
    let (transcript,current_a,current_b)=KzgPackedTerminal::verify_key(key,KzgPackedDeserialize::proof(KzgIO::channel(3)),claims);
    let (a,b)=CompressBNPacked::fold(transcript,policy_digest,statement,stage,key_digest,previous_a,previous_b,current_a,current_b);
    let a=BLS12381G1::to_raw(a);
    let b=BLS12381G1::to_raw(b);
    [a[0],a[1],a[2],a[3],a[4],a[5],a[6],a[7],a[8],a[9],a[10],
     b[0],b[1],b[2],b[3],b[4],b[5],b[6],b[7],b[8],b[9],b[10]]
  }
}
⟧

#aiur_check MultiStark.BLS.libraries.append MultiStark.BLS.source |>.append MultiStark.BLS.Packed.source
  |>.append MultiStark.BLS.Source.kzgPackedTerminal |>.append template

def entry : String := "CompressFinalNarrow::verify_accumulator_v1"

/-! Export-side validation of BLS12-381 G2 anchor coordinates against their
192-byte compressed Zcash/arkworks representation (`c1 BE || c0 BE`, byte 0
flags `0x80` compressed + `0x20` lexicographically largest `y`). Each anchor
must have canonical coordinates and lie on the twist `y^2 = x^3 + 4(1 + u)`;
membership in the prime-order G2 subgroup is not checked here. -/

private def pFq : Nat := Aiur.Library.Field.BLS12381.Fq.modulus

private structure Fp2 where
  re : Nat
  im : Nat
  deriving DecidableEq

private def fp2 (re im : Nat) : Fp2 := ⟨re % pFq, im % pFq⟩
private def fp2Add (a b : Fp2) : Fp2 := fp2 (a.re + b.re) (a.im + b.im)
private def fp2Sub (a b : Fp2) : Fp2 := fp2 (a.re + pFq - b.re) (a.im + pFq - b.im)
private def fp2Neg (a : Fp2) : Fp2 := fp2Sub (fp2 0 0) a
private def fp2Mul (a b : Fp2) : Fp2 :=
  fp2 ((a.re * b.re) % pFq + pFq - (a.im * b.im) % pFq) (a.re * b.im + a.im * b.re)

private def big48 (n : Nat) : List Nat :=
  (List.range 48).reverse.map fun i => (n / 256 ^ i) % 256

private def compressG2 (x y : Fp2) : List Nat :=
  let negY := fp2Neg y
  let sign := y.im > negY.im || (y.im == negY.im && y.re > negY.re)
  (big48 x.im).modify 0 (· + 128 + if sign then 32 else 0) ++ big48 x.re

private def validateAnchor (coordinates : List Nat) : Except String (List Nat) := do
  let [x0, x1, y0, y1] := coordinates | throw "BLS12-381 G2 anchor requires four Fq coordinates"
  unless coordinates.all (· < pFq) do throw "noncanonical BLS12-381 G2 anchor coordinate"
  let x := fp2 x0 x1
  let y := fp2 y0 y1
  -- BLS12-381 G2 twist curve: y^2 = x^3 + 4(1 + u).
  let bG2 := fp2 4 4
  unless fp2Mul y y == fp2Add (fp2Mul (fp2Mul x x) x) bG2 do
    throw "BLS12-381 G2 anchor is not on curve"
  return compressG2 x y

def validateAnchors (coordinates : List (List Nat)) (anchors : List Nat) : Except String Unit := do
  let [a, b] := coordinates | throw "exactly two BLS12-381 G2 anchors are required"
  let ca ← validateAnchor a
  let cb ← validateAnchor b
  unless ca ++ cb == anchors do
    throw "BLS12-381 G2 coordinates differ from compressed anchors"

/-- The template with its configuration row, claim headers and the digest of
`key`. The configuration's stage interval must be the one terminal stage. -/
def source (configuration : Final.Configuration) (headers : List FinalNarrow.Header) (key : ByteArray) :
    Except String (Modules.Program Nat) := do
  unless configuration.policyDigest.length == 8 && configuration.policyDigest.all (· < 2^32) do
    throw "final policy digest requires eight u32 words"
  unless configuration.anchors.length == 192 && configuration.anchors.all (· < 256) do
    throw "final BLS12-381 pairing anchors require 192 canonical bytes"
  unless 2 ≤ configuration.minStage && configuration.minStage == configuration.maxStage &&
      configuration.maxStage < 2^32 do
    throw "the narrow terminal follows one fixed BLS12-381 stage"
  unless headers.length != 0 && headers.all (fun h => h.tag < MultiStark.BLS.modulus &&
      h.key < MultiStark.BLS.modulus && h.values != 0) do
    throw "invalid narrow claim headers"
  unless (headers.map (·.values)).sum == 23 do
    throw "narrow claim headers must cover the BLS12-381 step_v1 call (17 args + 6 chunks)"
  let keyDigest := BLS.PackedTerminal.digestWords (Blake3.Rust.hash key).val
  let row : Generic.Expr Nat := .tuple [
    .array (configuration.policyDigest.map .literal),
    .array (configuration.anchors.map .literal),
    .literal configuration.minStage,.literal configuration.maxStage]
  let tables : List (Generic.Table Nat) := [
    ⟨"configuration_inputs",.tuple [],[.tuple []]⟩,
    ⟨"configuration_outputs",.tuple [.array .field 8,.array .field 192,.field,.field],[row]⟩,
    ⟨"key_digest_inputs",.tuple [],[.tuple []]⟩,
    ⟨"key_digest_outputs",.array .field 8,[.array (keyDigest.map .literal)]⟩,
    ⟨"header_inputs",.tuple [.field],(List.range headers.length).map fun i => .tuple [.literal i]⟩,
    ⟨"header_values",.array .field 3,headers.map fun h =>
      .array [.literal h.tag,.literal h.key,.literal h.values]⟩]
  return { template with modules := template.modules.map fun m =>
    {m with body := match m.body with
      | .definitions d => .definitions {d with program := { d.program with
          tables := tables
          consts := d.program.consts.map fun c =>
            if c.name == "CHUNKS" then ⟨c.name, .literal headers.length⟩ else c } }
      | body => body} }

/-- Anchor coordinates and compressed 192-byte anchors are validated before
compilation. -/
def program (configuration : Final.Configuration) (headers : List FinalNarrow.Header)
    (key : ByteArray) : Except String (Modules.Program BLS.F) := do
  validateAnchors configuration.anchorCoordinates configuration.anchors
  let verifier ← BLS.PackedTerminal.program key
  let terminal ← source configuration headers key
  return verifier.append (terminal.toField BLS.F)

def compilePackage (configuration : Final.Configuration)
    (headers : List FinalNarrow.Header) (key : ByteArray) : IO ByteArray := do
  let program ← IO.ofExcept (program configuration headers key)
  let prepared ← IO.ofExcept (Modules.prepare program [entry])
  let exported ← IO.ofExcept prepared.exportExecution
  let (exported, circuits) ← Trace.exportPlanParallelWide BLS.modulus ZMod.val
    prepared.environment.source prepared.entries exported
  IO.ofExcept (Artifact.packageWide exported BLS.modulus ZMod.val (some circuits))

end MultiStark.FinalNarrowBLS
