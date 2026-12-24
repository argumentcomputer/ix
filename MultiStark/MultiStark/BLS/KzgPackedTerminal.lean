import MultiStark.BLS.KzgPackedProgram
import Blake3.Pure

/-! Terminal verification of one fixed BLS12-381 predecessor key. The key is
embedded in this program's fixed tables, so the terminal's own circuit commits
to it. `parseKey` accounts for BLS12-381's 48-byte G1 generator and 192-byte G2
anchor pair.

**Deferred G1 Subgroup-Check Soundness Invariant:**
Over BLS12-381 `E(Fq) : y^2 = x^3 + 4`, `#E(Fq) = h1 · r` with `gcd(h1, r) = 1`,
so `E(Fq) ≅ G1 ⊕ E[h1]`, the canonical projection `π_G1 : E(Fq) → G1` is a
group homomorphism, and affine chord/tangent operations (`add`, `double`, `neg`)
are exact on all of `E(Fq)`. Consequently:
- Key points, proof commitments, and opening witnesses are deserialized as
  canonical on-curve `E(Fq)` points via `BLS12381G1::from_bytes_on_curve`.
- `verify_key` returns `(transcript, cur_a, cur_b) ∈ E(Fq) × E(Fq)` WITHOUT
  running `BLS12381G1::assert_subgroup`, so callers choose the minimal sound
  enforcement boundary:
  - Standalone `KzgPackedTerminal::verify` and non-terminal stage
    `CompressNarrowFixed::step_v1` explicitly enforce
    `BLS12381G1::assert_subgroup(cur_a)` and `BLS12381G1::assert_subgroup(cur_b)`
    (2 calls total).
  - The deferred-accumulator terminal
    `CompressFinalNarrow::verify_accumulator_v1` (`CompressFinalNarrowBLS`)
    unpacks the carried accumulator `prev ∈ G1 × G1` via
    `KzgAccumulator::unpack` and returns `acc = cur + [w] prev` unchecked; its
    consumer must establish `acc ∈ G1 × G1` with the pairing check. By subgroup
    closure of `G1 ≤ E(Fq)`, `prev ∈ G1 × G1` and `acc ∈ G1 × G1` imply
    `cur = acc - [w] prev ∈ G1 × G1`. -/
namespace MultiStark.BLS.Source

def kzgPackedTerminal : Aiur.Modules.Program Nat := aiur⟦
module KzgPackedTerminal {
  -- Replaced, with every table below, by `withKey`.
  const KEY_WORDS: Field = 0;
  const KEY_OFFSET: Field = 0;
  const CIRCUITS: Field = 0;
  table key_inputs: (Field,) {}
  table key_values: [Field; 4] {}
  map key_word(index: Field) -> [Field; 4] = key_inputs => key_values;
  -- One row per constructor, in tag order; `withKey` instantiates them.
  table node_templates: KzgDeserialize::Node {
    KzgDeserialize::Node::Const(0), KzgDeserialize::Node::Var(0, 0, 0), KzgDeserialize::Node::Public(0),
    KzgDeserialize::Node::First, KzgDeserialize::Node::Last, KzgDeserialize::Node::Transition,
    KzgDeserialize::Node::Add(0, 0), KzgDeserialize::Node::Sub(0, 0), KzgDeserialize::Node::Mul(0, 0),
    KzgDeserialize::Node::Neg(0) }
  table node_inputs: (Field,) {}
  table node_values: KzgDeserialize::Node {}
  map key_node(index: Field) -> KzgDeserialize::Node = node_inputs => node_values;
  table id_inputs: (Field,) {}
  table id_values: [Field; 1] {}
  map key_id(index: Field) -> [Field; 1] = id_inputs => id_values;
  -- Multiplicity node, first argument id, argument count.
  table lookup_inputs: (Field,) {}
  table lookup_values: [Field; 3] {}
  map key_lookup(index: Field) -> [Field; 3] = lookup_inputs => lookup_values;
  -- Shape (8), node base and count, root base and count, lookup base and
  -- count, main and fixed next-row flags, copy count.
  table circuit_inputs: (Field,) {}
  table circuit_values: [Field; 17] {}
  map key_circuit(index: Field) -> [Field; 17] = circuit_inputs => circuit_values;

  fn key_words(index: Field, remaining: Field) -> KzgIO::Words {
    match remaining {
      0 => &(Lists::Node::Nil),
      _ => &(Lists::Node::Cons(UInt32::from_fields(key_word(index)), key_words(index + 1, remaining - 1))),
    }
  }

  fn ids(index: Field, count: Field) -> Lists::List<Field> {
    match count {
      0 => &(Lists::Node::Nil),
      _ => {let id = key_id(index); &(Lists::Node::Cons(id[0], ids(index + 1, count - 1)))},
    }
  }

  fn lookups(index: Field, count: Field) -> Lists::List<KzgDeserialize::Lookup> {
    match count {
      0 => &(Lists::Node::Nil),
      _ => {
        let v = key_lookup(index);
        &(Lists::Node::Cons(KzgDeserialize::Lookup::Mk(v[0], ids(v[1], v[2])), lookups(index + 1, count - 1)))
      },
    }
  }

  fn circuits(index: Field, count: Field) -> Lists::List<KzgDeserialize::Circuit> {
    match count {
      0 => &(Lists::Node::Nil),
      _ => {
        let v = key_circuit(index);
        let base = &(Lists::Node::Cons(KzgDeserialize::Node::Const(v[8]), &(Lists::Node::Nil)));
        let circuit = KzgDeserialize::Circuit::Mk([v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]],
          base, ids(v[10], v[11]), lookups(v[12], v[13]), v[14], v[15]);
        KzgPackedDeserialize::copies_of(circuit, v[16], circuits(index + 1, count - 1))
      },
    }
  }

  fn key() -> KzgPackedDeserialize::Key {
    let input = (key_words(0, KEY_WORDS), KEY_OFFSET);
    let input = KzgIO::magic(input, [73,88,65,85,83,75,48,50]);
    let (seed, input) = KzgIO::blob(input);
    let (max_log, input) = KzgIO::u32(input);
    assert_eq!(UInt32::less_than_fields(max_log, 33), 1, "packed trace cap exceeds Fr domain");
    assert_eq!(UInt32::less_than_fields(0, max_log), 1, "packed trace cap below two rows");
    let (budget, input) = KzgIO::u32(input); KzgDeserialize::supported_power(budget, 1, 32);
    let (generator, input) = KzgIO::point(input);
    let (_gx, _gy, g_inf) = BLS12381G1::coordinates(generator);
    assert_eq!(g_inf, 0, "KZG infinity generator");
    let (anchors, input) = KzgIO::read_bytes(input, 192);
    let circuits = circuits(0, CIRCUITS);
    KzgPackedDeserialize::Key::Mk(seed, max_log, budget, generator, anchors, circuits,
      KzgPackedDeserialize::fixed(input, Lists::length(circuits)))
  }

  fn eval_at(base: Field, index: Field, context: KzgAlgebra::Context) -> Field {
    let (main,main_next,fixed,fixed_next,stage2,stage2_next,publics,first,last,transition) = *context;
    match key_node(base + index) {
      KzgDeserialize::Node::Const(value) => value,
      KzgDeserialize::Node::Var(source,offset,column) => {
        let row = match source+source+offset {0=>fixed,1=>fixed_next,2=>main,3=>main_next,4=>stage2,5=>stage2_next};
        Lists::lookup(row,column)
      },
      KzgDeserialize::Node::Public(index) => match index {0=>publics[0],1=>publics[1],2=>publics[2],3=>publics[3]},
      KzgDeserialize::Node::First => first,
      KzgDeserialize::Node::Last => last,
      KzgDeserialize::Node::Transition => transition,
      KzgDeserialize::Node::Add(a,b) => eval_at(base,a,context)+eval_at(base,b,context),
      KzgDeserialize::Node::Sub(a,b) => eval_at(base,a,context)-eval_at(base,b,context),
      KzgDeserialize::Node::Mul(a,b) => eval_at(base,a,context)*eval_at(base,b,context),
      KzgDeserialize::Node::Neg(a) => 0-eval_at(base,a,context),
    }
  }

  fn fold_roots(roots: Lists::List<Field>, base: Field, context: KzgAlgebra::Context, alpha: Field, accumulator: Field) -> Field {
    match *roots {
      Lists::Node::Nil=>accumulator,
      Lists::Node::Cons(root,rest)=>fold_roots(rest,base,context,alpha,accumulator*alpha+eval_at(base,root,context)),
    }
  }

  fn lookup_fingerprint(args: Lists::List<Field>, base: Field, context: KzgAlgebra::Context, gamma: Field) -> Field {
    match *args {Lists::Node::Nil=>0,
      Lists::Node::Cons(arg,rest)=>eval_at(base,arg,context)+gamma*lookup_fingerprint(rest,base,context,gamma)}
  }

  fn group_summary(lookups: Lists::List<KzgDeserialize::Lookup>, remaining: Field,
      base: Field, context: KzgAlgebra::Context, beta: Field, gamma: Field, product: Field, numerator: Field)
      -> (Field,Field,Lists::List<KzgDeserialize::Lookup>) {
    match remaining {
      0=>(product,numerator,lookups),
      _=>match *lookups {
        Lists::Node::Nil=>(product,numerator,lookups),
        Lists::Node::Cons(lookup,rest)=>{
          let KzgDeserialize::Lookup::Mk(multiplicity,args)=lookup;
          let message=beta+lookup_fingerprint(args,base,context,gamma);
          group_summary(rest,remaining-1,base,context,beta,gamma,
            product*message,numerator*message+eval_at(base,multiplicity,context)*product)
        },
      },
    }
  }

  fn fold_lookups(lookups: Lists::List<KzgDeserialize::Lookup>, size: Field, index: Field,
      base: Field, context: KzgAlgebra::Context, beta: Field, gamma: Field, alpha: Field,
      current: Lists::List<Field>, next: Lists::List<Field>, injection: Field, accumulator: Field) -> Field {
    match *lookups {
      Lists::Node::Nil=>accumulator*alpha+Lists::lookup(next,0)-Lists::lookup(current,0)+injection,
      _=>{
        let (product,numerator,rest)=group_summary(lookups,size,base,context,beta,gamma,1,0);
        let last=Lists::is_empty(rest);
        let target=match last {1=>Lists::lookup(next,0)+injection,0=>Lists::lookup(current,index+1)};
        let value=product*(target-Lists::lookup(current,index))-numerator;
        let accumulator=accumulator*alpha+value;
        match last {1=>accumulator,0=>fold_lookups(rest,size,index+1,base,context,beta,gamma,alpha,current,next,injection,accumulator)}
      },
    }
  }

  fn verify_frames(frames:Lists::List<KzgPackedShape::Frame>,beta:Field,gamma:Field,alpha:Field,zeta:Field,accumulator:Field)->() {
    match *frames {
      Lists::Node::Nil=>{assert_eq!(accumulator,0,"packed unbalanced final accumulator");()},
      Lists::Node::Cons(frame,rest)=>{
        let KzgPackedShape::Frame::Mk(circuit,log,next_accumulator,mo,so,qo,fo,_owns)=frame;
        let KzgDeserialize::Circuit::Mk(shape,nodes,roots,lookups,_mn,_fn)=circuit;
        let Lists::Node::Cons(head,_none)=*nodes;
        let KzgDeserialize::Node::Const(base)=head;
        let z_n=KzgAlgebra::exp_power2(zeta,log);let vanishing=z_n-1;
        assert_eq!(Fields::is_zero(vanishing),0,"packed challenge lies on trace domain");
        let g=KzgAlgebra::two_adic_gen(log);let transition=zeta-1/g;
        let first=vanishing/(zeta-1);let last=vanishing/transition;
        let current=KzgAlgebra::first_row(so);let next=KzgAlgebra::next_row(so);
        let context=&(KzgAlgebra::first_row(mo),KzgAlgebra::next_row(mo),KzgAlgebra::first_row(fo),KzgAlgebra::next_row(fo),
          current,next,[beta,gamma,accumulator,next_accumulator],first,last,transition);
        let folded=fold_roots(roots,base,context,alpha,0);
        let injection=last*(next_accumulator-accumulator)/(KzgShape::power2(log)*g);
        let folded=fold_lookups(lookups,shape[6],0,base,context,beta,gamma,alpha,current,next,injection,folded);
        let quotient=KzgAlgebra::polynomial(KzgAlgebra::first_row(qo),z_n);
        assert_eq!(folded,vanishing*quotient,"packed quotient relation");
        verify_frames(rest,beta,gamma,alpha,zeta,next_accumulator)
      },
    }
  }

  -- Returns `(transcript, cur_a, cur_b) ∈ E(Fq) × E(Fq)` without calling
  -- `BLS12381G1::assert_subgroup`: non-terminal callers (`verify`,
  -- `CompressNarrowFixed::step_v1`) MUST enforce `assert_subgroup(cur_a)` and
  -- `assert_subgroup(cur_b)`; the deferred terminal
  -- `CompressFinalNarrow::verify_accumulator_v1` leaves `G1` membership of
  -- `acc = cur + [w] prev` to its consumer, from which `cur ∈ G1 × G1` follows
  -- by subgroup closure with `prev ∈ G1 × G1` (`KzgAccumulator::unpack`).
  fn verify_key(key:KzgPackedDeserialize::Key,proof:KzgPackedDeserialize::Proof,claims:Lists::List<Lists::List<Field>>)
      ->(KzgTranscript::Transcript,BLS12381G1::Point,BLS12381G1::Point) {
    let frames=KzgPackedShape::frames(key,proof);
    let KzgPackedDeserialize::Key::Mk(seed,max_log,_budget,generator,_anchors,circuits,fixed)=key;
    let KzgPackedDeserialize::Proof::Mk(active,logs,main,stage2,quotient,accumulators,_mo,_so,_qo,_fo,extras,w1,w2)=proof;
    let transcript=KzgPackedVerifier::observe_key(seed,circuits,active,fixed);
    let transcript=KzgTranscript::observe_input(transcript,KzgPcsPacked::commitment_bytes(main));
    let transcript=KzgTranscript::observe_fields(transcript,logs);
    let transcript=KzgTranscript::observe_claims(transcript,claims);
    let (beta,transcript)=KzgTranscript::sample(transcript);
    let transcript=KzgTranscript::observe_field(transcript,beta);
    let (gamma,transcript)=KzgTranscript::sample(transcript);
    let transcript=KzgTranscript::observe_field(transcript,gamma);
    let initial=KzgAlgebra::claims_accumulator(claims,beta,gamma);
    let transcript=KzgTranscript::observe_input(transcript,KzgPcsPacked::commitment_bytes(stage2));
    let transcript=KzgTranscript::observe_fields(transcript,accumulators);
    let (alpha,transcript)=KzgTranscript::sample(transcript);
    let transcript=KzgTranscript::observe_input(transcript,KzgPcsPacked::commitment_bytes(quotient));
    let (zeta,transcript)=KzgTranscript::sample(transcript);
    assert_eq!(Fields::is_zero(zeta),0,"zero packed evaluation challenge");
    verify_frames(frames,beta,gamma,alpha,zeta,initial);
    let rounds=KzgPcsPacked::rounds(frames,main,stage2,quotient,fixed);
    KzgPcsPacked::reduce(transcript,rounds,extras,w1,w2,zeta,generator,max_log)
  }

  fn verify(expected_claims: KzgIO::Digest) -> [Field; 6] {
    KzgIO::digest_bytes(expected_claims);
    let (claims_bytes, claims_length) = KzgIO::sized_channel(2);
    let proof_bytes = KzgIO::channel(3);
    assert_eq!(Blake3::pack_digest(KzgBlake3::hash_input(claims_bytes, claims_length)), expected_claims,
      "packed claims digest mismatch");
    let (_transcript, a, b) = verify_key(key(), KzgPackedDeserialize::proof(proof_bytes), KzgDeserialize::claims(claims_bytes));
    BLS12381G1::assert_subgroup(a);
    BLS12381G1::assert_subgroup(b);
    KzgAccumulator::pack(a, b)
  }
}
⟧

end MultiStark.BLS.Source

namespace MultiStark.BLS.PackedTerminal
open Aiur

def entry := "KzgPackedTerminal::verify"

#aiur_check MultiStark.BLS.libraries.append MultiStark.BLS.source |>.append MultiStark.BLS.Packed.source
  |>.append MultiStark.BLS.Source.kzgPackedTerminal

/-! Export-side parser of a packed BLS12-381 key (`KzgPackedDeserialize::key`'s grammar). -/

inductive Node where
  | const (value : Nat)
  | var (source offset column : Nat)
  | publicInput (index : Nat)
  | first | last | transition
  | add (a b : Nat) | sub (a b : Nat) | mul (a b : Nat)
  | neg (a : Nat)

structure Circuit where
  shape : Array Nat
  nodes : Array Node
  roots : Array Nat
  lookups : Array (Nat × Array Nat)
  mainNext : Nat
  fixedNext : Nat
  copies : Nat

structure ParsedKey where
  /-- The key bytes without the circuit count and circuits. -/
  rest : ByteArray
  circuits : Array Circuit

abbrev Parse := StateT Nat (Except String)

def byte (key : ByteArray) : Parse Nat := do
  let p ← get
  unless p < key.size do throw "packed key truncated"
  set (p + 1)
  pure (key.get! p).toNat

def u32 (key : ByteArray) : Parse Nat := do
  let a ← byte key; let b ← byte key; let c ← byte key; let d ← byte key
  pure (a + 256 * b + 65536 * c + 16777216 * d)

def skip (key : ByteArray) (count : Nat) : Parse Unit := do
  let p ← get
  unless p + count ≤ key.size do throw "packed key truncated"
  set (p + count)

def scalar (key : ByteArray) : Parse Nat := do
  let mut value := 0
  for i in [0:32] do
    value := value + (← byte key) * 256 ^ i
  unless value < MultiStark.BLS.modulus do throw "noncanonical KZG Fr encoding"
  pure value

def node (key : ByteArray) (index : Nat) (widths : Array Nat) : Parse (Node × Bool × Bool) := do
  let child (key : ByteArray) : Parse Nat := do
    let c ← u32 key
    unless c < index do throw "KZG graph child does not precede parent"
    pure c
  match ← byte key with
  | 0 => pure (.const (← scalar key), false, false)
  | 1 =>
    let source ← byte key
    let offset ← byte key
    let column ← u32 key
    unless offset ≤ 1 do throw "KZG graph row offset"
    let bound ← match source with
      | 0 => pure widths[3]! | 1 => pure widths[4]! | 2 => pure widths[5]!
      | _ => throw "KZG graph source"
    unless column < bound do throw "KZG graph column"
    pure (.var source offset column, source == 1 && offset == 1, source == 0 && offset == 1)
  | 2 =>
    let i ← u32 key
    unless i < 4 do throw "KZG public column"
    pure (.publicInput i, false, false)
  | 3 => pure (.first, false, false)
  | 4 => pure (.last, false, false)
  | 5 => pure (.transition, false, false)
  | 9 => pure (.neg (← child key), false, false)
  | 6 => do let a ← child key; let b ← child key; pure (.add a b, false, false)
  | 7 => do let a ← child key; let b ← child key; pure (.sub a b, false, false)
  | 8 => do let a ← child key; let b ← child key; pure (.mul a b, false, false)
  | _ => throw "unknown KZG graph node"

partial def quotientDegree (degree candidate : Nat) : Nat :=
  if degree < candidate + 2 then candidate else quotientDegree degree (candidate * 2)

def ids (key : ByteArray) (count bound : Nat) : Parse (Array Nat) := do
  let mut out := #[]
  for _ in [0:count] do
    let id ← u32 key
    unless id < bound do throw "KZG graph child does not precede parent"
    out := out.push id
  pure out

private def isPow2Le (val maxLog : Nat) : Bool :=
  val > 0 && (val &&& (val - 1)) == 0 && val ≤ (1 <<< maxLog)

def circuit (key : ByteArray) (budget maxLog copies : Nat) : Parse Circuit := do
  let mut shape := #[]
  for _ in [0:8] do shape := shape.push (← u32 key)
  unless 0 < shape[4]! do throw "KZG zero main width"
  unless 0 < shape[6]! do throw "zero KZG lookup group size"
  unless shape[6]! < 9 do throw "KZG lookup group too large"
  unless shape[1]! < budget + 2 do throw "KZG quotient budget exceeded"
  unless shape[7]! == quotientDegree shape[1]! 1 do throw "KZG quotient degree metadata"
  unless (shape[2]! == 0) == (shape[3]! == 0) do throw "KZG fixed shape metadata"
  unless shape[2]! == 0 || isPow2Le shape[2]! maxLog do throw "KZG unsupported fixed height"
  let nodeCount ← u32 key
  let mut nodes := #[]
  let mut mainNext := false
  let mut fixedNext := false
  for index in [0:nodeCount] do
    let (n, m, f) ← node key index shape
    nodes := nodes.push n
    mainNext := mainNext || m
    fixedNext := fixedNext || f
  let mut plainLen := 0
  for n in nodes do
    match n with
    | .var 2 _ _ | .publicInput _ => break
    | _ => plainLen := plainLen + 1
  let mut lookupLen := 0
  for n in nodes do
    match n with
    | .var 2 _ _ | .publicInput _ | .first | .last | .transition => break
    | _ => lookupLen := lookupLen + 1
  let rootCount ← u32 key
  let roots ← ids key rootCount plainLen
  let lookupCount ← u32 key
  let mut lookups := #[]
  for _ in [0:lookupCount] do
    let multiplicity ← u32 key
    unless multiplicity < lookupLen do throw "KZG lookup multiplicity outside lookup prefix"
    let width ← u32 key
    lookups := lookups.push (multiplicity, ← ids key width lookupLen)
  let groups := max 1 ((lookupCount + shape[6]! - 1) / shape[6]!)
  unless shape[5]! == groups do throw "KZG stage-two width metadata"
  unless shape[0]! == rootCount + groups do throw "KZG constraint count metadata"
  let mut degs := Array.mkEmpty nodeCount
  let mut tdegs := Array.mkEmpty nodeCount
  for n in nodes do
    let d := match n with
      | .const _ | .publicInput _ | .transition => 0
      | .var _ _ _ | .first | .last => 1
      | .add a b | .sub a b => max degs[a]! degs[b]!
      | .mul a b => degs[a]! + degs[b]!
      | .neg a => degs[a]!
    let td := match n with
      | .transition => 1
      | .add a b | .sub a b => max tdegs[a]! tdegs[b]!
      | .mul a b => tdegs[a]! + tdegs[b]!
      | .neg a => tdegs[a]!
      | _ => 0
    if d ≥ 4294967296 || td ≥ 4294967296 then throw "KZG node degree overflow"
    degs := degs.push d
    tdegs := tdegs.push td
  let cap := shape[7]! + 1
  let mut userMd := 0
  for r in roots do
    unless tdegs[r]! < cap do throw "KZG constraint exceeds quotient degree"
    userMd := max userMd degs[r]!
  let k := shape[6]!
  let numGrps := (lookupCount + k - 1) / k
  let mut lkpMd := 1
  for g in [0:numGrps] do
    let start := g * k
    let stop := min (start + k) lookupCount
    let mut sum := 0
    let mut mds := Array.mkEmpty (stop - start)
    for j in [start:stop] do
      let (_, args) := lookups[j]!
      let mdL := args.foldl (fun acc a => max acc degs[a]!) 0
      sum := sum + mdL
      mds := mds.push mdL
    lkpMd := max lkpMd (sum + 1)
    for off in [0:(stop - start)] do
      let (m, _) := lookups[start + off]!
      lkpMd := max lkpMd (degs[m]! + (sum - mds[off]!))
  unless shape[1]! == max userMd lkpMd do throw "KZG max constraint degree metadata"
  pure { shape, nodes, roots, lookups, copies,
         mainNext := if mainNext then 1 else 0, fixedNext := if fixedNext then 1 else 0 }

structure FixedShape where
  log : Nat
  width : Nat
  hasNext : Nat

structure FixedCommitment where
  shapes : Array FixedShape
  points : Array ByteArray

inductive FixedSection where
  | none
  | some (commit : FixedCommitment)
  | shared (commit : FixedCommitment) (slots : Array Nat)

private def flagChunkStart : UInt32 := 1
private def flagChunkEnd : UInt32 := 2
private def flagParent : UInt32 := 4
private def flagRoot : UInt32 := 8
private def flagDeriveKeyContext : UInt32 := 32
private def flagDeriveKeyMaterial : UInt32 := 64

private def readWordLE (bytes : ByteArray) (start len off : Nat) : UInt32 :=
  let getB (i : Nat) : Nat :=
    if off + i < len then
      match bytes[start + off + i]? with
      | some b => b.toNat
      | none => 0
    else 0
  UInt32.ofNat (getB 0 + (getB 1 <<< 8) + (getB 2 <<< 16) + (getB 3 <<< 24))

private def blockWordsSlice (bytes : ByteArray) (start len : Nat) : Blake3.Pure.Block :=
  Vector.ofFn fun w => readWordLE bytes start len (w.val * 4)

private def chunkLoopSlice (flags : UInt32) (counter : UInt64) (cv : Blake3.Pure.CV)
    (isStart : Bool) (bytes : ByteArray) (start len : Nat) : Blake3.Pure.Output :=
  let startFlag := if isStart then flagChunkStart else 0
  if _h : len ≤ 64 then
    ⟨cv, blockWordsSlice bytes start len, len.toUInt32, counter, flags ||| startFlag ||| flagChunkEnd⟩
  else
    let next := Blake3.Pure.compress cv (blockWordsSlice bytes start 64) counter 64 (flags ||| startFlag)
    chunkLoopSlice flags counter next false bytes (start + 64) (len - 64)
termination_by len
decreasing_by omega

private def subtreeSlice (key : Blake3.Pure.CV) (flags : UInt32) (counter : Nat)
    (bytes : ByteArray) (start len : Nat) : Blake3.Pure.Output :=
  if _h : len ≤ 1024 then
    chunkLoopSlice flags counter.toUInt64 key true bytes start len
  else
    let split := Blake3.Pure.leftLen len
    let left := subtreeSlice key flags counter bytes start split
    let right := subtreeSlice key flags (counter + split / 1024) bytes (start + split) (len - split)
    ⟨key, left.chainingValue ++ right.chainingValue, 64, 0, flags ||| flagParent⟩
termination_by len
decreasing_by
  · exact Blake3.Pure.leftLen_lt (by omega)
  · have := Blake3.Pure.leftLen_positive len; omega

private def digestCVSlice (key : Blake3.Pure.CV) (flags : UInt32) (bytes : ByteArray) : Blake3.Pure.CV :=
  let out := subtreeSlice key flags 0 bytes 0 bytes.size
  Blake3.Pure.compress out.cv out.block 0 out.blockLen (out.flags ||| flagRoot)

private def hashBytes (bytes : ByteArray) : ByteArray :=
  ⟨(Blake3.Pure.cvBytes (digestCVSlice Blake3.Pure.iv 0 bytes)).toArray⟩

private def deriveKeyBytes (ctx : String) (bytes : ByteArray) : ByteArray :=
  let ctxCv := digestCVSlice Blake3.Pure.iv flagDeriveKeyContext ctx.toUTF8
  ⟨(Blake3.Pure.cvBytes (digestCVSlice ctxCv flagDeriveKeyMaterial bytes)).toArray⟩

private def pushU32LE (buf : ByteArray) (n : Nat) : ByteArray :=
  let buf := buf.push (n &&& 0xFF).toUInt8
  let buf := buf.push ((n >>> 8) &&& 0xFF).toUInt8
  let buf := buf.push ((n >>> 16) &&& 0xFF).toUInt8
  buf.push ((n >>> 24) &&& 0xFF).toUInt8

private def pushU64LE (buf : ByteArray) (n : Nat) : ByteArray :=
  pushU32LE (pushU32LE buf n) (n >>> 32)

private def pushScalarLE (buf : ByteArray) (v : Nat) : ByteArray := Id.run do
  let mut out := buf
  let mut cur := v
  for _ in [0:32] do
    out := out.push (cur &&& 0xFF).toUInt8
    cur := cur >>> 8
  out

private def encodeVkCircuit (c : Circuit) : ByteArray := Id.run do
  let mut degrees := Array.mkEmpty c.nodes.size
  for n in c.nodes do
    let d := match n with
      | .const _ | .publicInput _ | .transition => 0
      | .var _ _ _ | .first | .last => 1
      | .add a b | .sub a b => max degrees[a]! degrees[b]!
      | .mul a b => degrees[a]! + degrees[b]!
      | .neg a => degrees[a]!
    degrees := degrees.push d
  let mut userMaxDeg := 0
  for r in c.roots do
    userMaxDeg := max userMaxDeg degrees[r]!
  let lookupPrefixLen :=
    if c.lookups.isEmpty then 0
    else Id.run do
      let mut maxId := 0
      for (mult, args) in c.lookups do
        maxId := max maxId mult
        for arg in args do
          maxId := max maxId arg
      maxId + 1
  let s := c.shape
  let mut buf := ByteArray.empty
  buf := pushU64LE buf s[4]!
  buf := pushU64LE buf s[3]!
  buf := pushU64LE buf s[2]!
  buf := pushU64LE buf c.lookups.size
  buf := pushU64LE buf s[5]!
  buf := pushU64LE buf 4
  buf := pushU64LE buf s[6]!
  buf := pushU64LE buf s[0]!
  buf := pushU64LE buf s[1]!
  buf := pushU64LE buf lookupPrefixLen
  buf := pushU32LE buf userMaxDeg
  buf := pushU64LE buf c.nodes.size
  for n in c.nodes do
    match n with
    | .const v =>
      buf := buf.push 0
      buf := pushScalarLE buf v
    | .var src off col =>
      buf := buf.push 1
      buf := buf.push src.toUInt8
      buf := buf.push off.toUInt8
      buf := pushU32LE buf col
    | .publicInput idx =>
      buf := buf.push 2
      buf := pushU32LE buf idx
    | .first => buf := buf.push 3
    | .last => buf := buf.push 4
    | .transition => buf := buf.push 5
    | .add a b =>
      buf := buf.push 6
      buf := pushU32LE buf a
      buf := pushU32LE buf b
    | .sub a b =>
      buf := buf.push 7
      buf := pushU32LE buf a
      buf := pushU32LE buf b
    | .mul a b =>
      buf := buf.push 8
      buf := pushU32LE buf a
      buf := pushU32LE buf b
    | .neg a =>
      buf := buf.push 9
      buf := pushU32LE buf a
  buf := pushU64LE buf c.roots.size
  for r in c.roots do
    buf := pushU32LE buf r
  buf := pushU64LE buf c.lookups.size
  for (mult, args) in c.lookups do
    buf := pushU32LE buf mult
    buf := pushU64LE buf args.size
    for arg in args do
      buf := pushU32LE buf arg
  buf

/-- Canonical verifying-key digest under `BLAKE3_derive_key("multi-stark/v6/vk", ...)`,
matching `multi_stark::system::compute_vk_digest::<Bls12381Scalar, Bls12381Scalar>`
and `KzgWire.computeVkDigest`. -/
def computeVkDigest (circuits : Array Circuit) : ByteArray := Id.run do
  let totalCircuits := circuits.foldl (fun acc c => acc + c.copies) 0
  let mut buf := pushU64LE ByteArray.empty 1
  buf := buf.push 0
  buf := pushU64LE buf totalCircuits
  for c in circuits do
    let encoded := encodeVkCircuit c
    for _ in [0:c.copies] do
      buf := buf.append encoded
  deriveKeyBytes "multi-stark/v6/vk" buf

private def pushFixedCommit (buf : ByteArray) (comm : FixedCommitment) : ByteArray := Id.run do
  let mut out := buf.push 1
  out := pushU64LE out comm.shapes.size
  for sh in comm.shapes do
    out := out.push sh.log.toUInt8
    out := out.push sh.hasNext.toUInt8
    out := pushU32LE out sh.width
  out := pushU64LE out comm.points.size
  for pt in comm.points do
    out := out.append pt
  out

/-- Canonical packed-SHPLONK system key digest matching
`crates/proof-compression/src/kzg/packed_shplonk/config.rs::bind_packed_system_key`
and `KzgWire.computePackedKeyDigest`. -/
def computePackedKeyDigest (circuits : Array Circuit) (fixed : FixedSection) : ByteArray := Id.run do
  let vkDigest := computeVkDigest circuits
  let totalCircuits := circuits.foldl (fun acc c => acc + c.copies) 0
  let mut buf := "ix/packed-shplonk/system-key/v1".toUTF8.push 0
  buf := buf.append vkDigest
  buf := pushU64LE buf totalCircuits
  match fixed with
  | .none =>
    for _ in [0:totalCircuits] do
      buf := buf.push 0
    buf := buf.push 0
  | .some comm =>
    let mut cnt := 0
    for c in circuits do
      for _ in [0:c.copies] do
        if c.shape[3]! != 0 then
          buf := buf.push 1
          buf := pushU64LE buf cnt
          cnt := cnt + 1
        else
          buf := buf.push 0
    buf := pushFixedCommit buf comm
  | .shared comm slots =>
    for slot in slots do
      if slot == 0 then
        buf := buf.push 0
      else
        buf := buf.push 1
        buf := pushU64LE buf (slot - 1)
    buf := pushFixedCommit buf comm
  hashBytes buf

/-- Canonical transcript-seed suffix binding `vk_digest`, `preprocessed_indices`, and
`preprocessed_commit` into the packed-SHPLONK Fiat-Shamir transcript, matching
`KzgConfig::with_key_digest` + `PackedShplonkConfig::reseed` and `KzgWire.packedKeySeedSuffix`. -/
def packedKeySeedSuffix (circuits : Array Circuit) (fixed : FixedSection) : ByteArray :=
  let keyDigest := computePackedKeyDigest circuits fixed
  let domain := "ix/aiur/kzg-key/v1".toUTF8.push 0
  let tag := "ix/multi-stark/packed-shplonk/v1".toUTF8.push 0
  (domain.append keyDigest).append tag

/-- Returns `true` iff `seed` ends with the canonical `packedKeySeedSuffix`. -/
def seedBindsPackedKey (seed : ByteArray) (circuits : Array Circuit) (fixed : FixedSection) : Bool :=
  let suffix := packedKeySeedSuffix circuits fixed
  seed.size ≥ suffix.size && seed.extract (seed.size - suffix.size) seed.size == suffix

def parseCommitment (blob : ByteArray) : Except String FixedCommitment := do
  let parse : Parse FixedCommitment := do
    unless blob.size ≥ 8 && (blob.extract 0 8).data.toList.map (·.toNat) == [73,88,80,83,72,67,48,50] do
      throw "KZG packed commitment magic mismatch"
    skip blob 8
    let shapeCount ← u32 blob
    let mut shapes := #[]
    for _ in [0:shapeCount] do
      let log ← byte blob
      let width ← u32 blob
      let hasNext ← byte blob
      unless log < 33 do throw "packed matrix domain"
      unless width != 0 do throw "empty packed matrix"
      unless hasNext ≤ 1 do throw "packed matrix class"
      shapes := shapes.push { log, width, hasNext }
    let pointCount ← u32 blob
    let mut points := #[]
    for _ in [0:pointCount] do
      let p ← get
      unless p + 48 ≤ blob.size do throw "packed commitment truncated"
      points := points.push (blob.extract p (p + 48))
      set (p + 48)
    let endPos ← get
    unless endPos == blob.size do throw "trailing packed commitment bytes"
    pure { shapes, points }
  let (comm, _) ← parse.run 0
  pure comm

def parseFixed (key : ByteArray) (totalCircuits : Nat) : Parse FixedSection := do
  let tag ← byte key
  match tag with
  | 0 =>
    let p ← get
    unless p == key.size do throw "trailing packed key bytes"
    pure .none
  | 1 =>
    let blobLen ← u32 key
    let p ← get
    unless p + blobLen ≤ key.size do throw "packed key truncated"
    let blob := key.extract p (p + blobLen)
    set (p + blobLen)
    let endPos ← get
    unless endPos == key.size do throw "trailing packed key bytes"
    let comm ← liftM (parseCommitment blob)
    pure (.some comm)
  | 2 =>
    let blobLen ← u32 key
    let p ← get
    unless p + blobLen ≤ key.size do throw "packed key truncated"
    let blob := key.extract p (p + blobLen)
    set (p + blobLen)
    let comm ← liftM (parseCommitment blob)
    let slotCount ← u32 key
    unless slotCount == totalCircuits do throw "packed fixed slot count"
    let mut slots := #[]
    for _ in [0:slotCount] do
      slots := slots.push (← u32 key)
    let endPos ← get
    unless endPos == key.size do throw "trailing packed key bytes"
    pure (.shared comm slots)
  | _ => throw "unknown packed fixed section tag"

def parseKey (key : ByteArray) : Except String ParsedKey := do
  let parse : Parse (ByteArray × Nat × Nat × Array Circuit × FixedSection) := do
    unless key.size ≥ 8 && (key.extract 0 8).data.toList.map (·.toNat) == [73,88,65,85,83,75,48,50] do
      throw "KZG wire version mismatch"
    skip key 8
    let seedLen ← u32 key
    let seedStart ← get
    unless seedStart + seedLen ≤ key.size do throw "packed key truncated"
    let seed := key.extract seedStart (seedStart + seedLen)
    set (seedStart + seedLen)
    let maxLog ← u32 key
    unless 0 < maxLog && maxLog ≤ 32 do throw "packed trace cap out of BLS12-381 Fr range"
    let budget ← u32 key
    unless isPow2Le budget 32 do throw "KZG unsupported budget power of two"
    -- BLS12-381 G1 generator (48 compressed IETF bytes) and G2 anchor pair (192 bytes).
    let genPos ← get
    unless genPos + 48 ≤ key.size do throw "packed key truncated"
    let genBytes := key.extract genPos (genPos + 48)
    set (genPos + 48)
    let b0 := (genBytes.get! 0).toNat
    unless (b0 &&& 0x80) != 0 do throw "KZG uncompressed BLS12-381 G1 generator"
    if (b0 &&& 0x40) != 0 then throw "KZG infinity generator"
    let mut gx := 0
    for i in [0:48] do
      let bi := (genBytes.get! i).toNat
      let bv := if i == 0 then bi &&& 0x1F else bi
      gx := gx * 256 + bv
    let fq : Nat := 4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787
    unless gx < fq do throw "KZG noncanonical BLS12-381 G1 generator"
    let rhs := (gx * gx % fq * gx + 4) % fq
    let modPow (base exp m : Nat) : Nat := Id.run do
      let mut res := 1
      let mut b := base % m
      let mut e := exp
      while e > 0 do
        if (e &&& 1) == 1 then res := (res * b) % m
        b := (b * b) % m
        e := e >>> 1
      res
    unless rhs == 0 || modPow rhs ((fq - 1) / 2) fq == 1 do throw "KZG off-curve BLS12-381 G1 generator"
    skip key 192
    let start ← get
    let count ← u32 key
    unless count != 0 do throw "empty packed system"
    let mut circuits := #[]
    let mut totalCircuits := 0
    for _ in [0:count] do
      let copies ← u32 key
      unless copies != 0 do throw "packed circuit without copies"
      circuits := circuits.push (← circuit key budget maxLog copies)
      totalCircuits := totalCircuits + copies
    let stop ← get
    let fixed ← parseFixed key totalCircuits
    pure (seed, start, stop, circuits, fixed)
  let ((seed, start, stop, circuits, fixed), _) ← parse.run 0
  unless seedBindsPackedKey seed circuits fixed do
    throw "packed key transcript seed does not bind canonical system key digest"
  pure { rest := (key.extract 0 start).append (key.extract stop key.size), circuits }

/-- The terminal module with `key`'s tables and constants. -/
def withKey (key : ByteArray) : Except String (Modules.Program Nat) := do
  let parsed ← parseKey key
  -- Leading zero bytes, skipped by the input offset, make whole words.
  let pad := (4 - parsed.rest.size % 4) % 4
  let rest := (ByteArray.mk (Array.replicate pad 0)).append parsed.rest
  let words := rest.size / 4
  let literal (n : Nat) : Generic.Expr Nat := .literal n
  let index (count : Nat) : List (Generic.Expr Nat) := (List.range count).map fun i => .tuple [literal i]
  let row (values : List Nat) : Generic.Expr Nat := .array (values.map literal)
  let source := MultiStark.BLS.Source.kzgPackedTerminal
  let templates ← match source.modules.findSome? fun m => match m.body with
      | .definitions d => d.program.tables.find? (·.name == "node_templates")
      | _ => none with
    | some t => pure t.rows.toArray
    | none => throw "missing node templates"
  let instantiate (tag : Nat) (values : List Nat) : Except String (Generic.Expr Nat) :=
    match templates[tag]? with
    | some (.construct name types ctor args) =>
      if args.length == values.length then pure (.construct name types ctor (values.map literal))
      else throw "node template arity"
    | _ => throw "node template is not a constructor"
  let mut nodeRows := #[]
  let mut idRows := #[]
  let mut lookupRows := #[]
  let mut circuitRows := #[]
  for c in parsed.circuits do
    let nodeBase := nodeRows.size
    for n in c.nodes do
      let r ← match n with
        | .const v => instantiate 0 [v]
        | .var s o col => instantiate 1 [s, o, col]
        | .publicInput i => instantiate 2 [i]
        | .first => instantiate 3 []
        | .last => instantiate 4 []
        | .transition => instantiate 5 []
        | .add a b => instantiate 6 [a, b]
        | .sub a b => instantiate 7 [a, b]
        | .mul a b => instantiate 8 [a, b]
        | .neg a => instantiate 9 [a]
      nodeRows := nodeRows.push r
    let rootBase := idRows.size
    idRows := idRows ++ c.roots.map fun i => row [i]
    let lookupBase := lookupRows.size
    for (multiplicity, args) in c.lookups do
      lookupRows := lookupRows.push (row [multiplicity, idRows.size, args.size])
      idRows := idRows ++ args.map fun i => row [i]
    circuitRows := circuitRows.push (row (c.shape.toList ++
      [nodeBase, c.nodes.size, rootBase, c.roots.size, lookupBase, c.lookups.size, c.mainNext, c.fixedNext, c.copies]))
  let tables : List (Generic.Table Nat) := [
    ⟨"key_inputs", .tuple [.field], index words⟩,
    ⟨"key_values", .array .field 4, (List.range words).map fun i =>
      row ((List.range 4).map fun j => (rest.get! (4 * i + j)).toNat)⟩,
    ⟨"node_inputs", .tuple [.field], index nodeRows.size⟩,
    ⟨"node_values", .named "KzgDeserialize::Node" [], nodeRows.toList⟩,
    ⟨"id_inputs", .tuple [.field], index idRows.size⟩,
    ⟨"id_values", .array .field 1, idRows.toList⟩,
    ⟨"lookup_inputs", .tuple [.field], index lookupRows.size⟩,
    ⟨"lookup_values", .array .field 3, lookupRows.toList⟩,
    ⟨"circuit_inputs", .tuple [.field], index circuitRows.size⟩,
    ⟨"circuit_values", .array .field 17, circuitRows.toList⟩]
  let consts := [("KEY_WORDS", words), ("KEY_OFFSET", pad), ("CIRCUITS", parsed.circuits.size)]
  pure { source with modules := source.modules.map fun m =>
    { m with body := match m.body with
      | .definitions d => .definitions { d with program := { d.program with
          tables := d.program.tables.filterMap fun t =>
            if t.name == "node_templates" then none
            else some { t with rows := (tables.find? (·.name == t.name)).elim t.rows (·.rows) }
          consts := d.program.consts.map fun c =>
            match consts.find? (·.1 == c.name) with
            | some (_, v) => ⟨c.name, .literal v⟩
            | none => c } }
      | body => body } }

def program (key : ByteArray) : Except String (Modules.Program MultiStark.BLS.F) := do
  pure (MultiStark.BLS.Packed.program.append ((← withKey key).toField MultiStark.BLS.F))

def compilePackage (key : ByteArray) (entries : List String := [entry]) : IO ByteArray := do
  let program ← IO.ofExcept (program key)
  let prepared ← IO.ofExcept (Modules.prepare program entries)
  let exported ← IO.ofExcept prepared.exportExecution
  let (exported, circuits) ← Trace.exportPlanParallelWide MultiStark.BLS.modulus ZMod.val
    prepared.environment.source prepared.entries exported
  IO.ofExcept (Artifact.packageWide exported MultiStark.BLS.modulus ZMod.val (some circuits))

/-- Little-endian u32 words of a 32-byte digest, as `Blake3::pack_digest`. -/
def digestWords (digest : ByteArray) : List Nat :=
  (List.range 8).map fun i =>
    (List.range 4).foldl (fun acc j => acc + (digest.get! (4 * i + j)).toNat * 256 ^ j) 0

section SeedBindingTests

private def testBlsGenBytes : ByteArray :=
  ByteArray.mk #[
    0x97, 0xf1, 0xd3, 0xa7, 0x31, 0x97, 0xd7, 0x94,
    0x26, 0x95, 0x63, 0x8c, 0x4f, 0xa9, 0xac, 0x0f,
    0xc3, 0x68, 0x8c, 0x4f, 0x97, 0x74, 0xb9, 0x05,
    0xa1, 0x4e, 0x3a, 0x3f, 0x17, 0x1b, 0xac, 0x58,
    0x6c, 0x55, 0xe8, 0x3f, 0xf9, 0x7a, 0x1a, 0xef,
    0xfb, 0x3a, 0xf0, 0x0a, 0xdb, 0x22, 0xc6, 0xbb]

private def testMkPackedKey (seed : ByteArray) (withFixed : Bool)
    (constVal : Nat := 7) (fixedPtByte : UInt8 := 0x01)
    (genBytes : ByteArray := testBlsGenBytes) (m1 : Nat := 1) : ByteArray := Id.run do
  let mut buf := "IXAUSK02".toUTF8
  buf := pushU32LE buf seed.size
  buf := buf.append seed
  buf := pushU32LE buf 3     -- maxLog = 3
  buf := pushU32LE buf 4     -- budget = 4
  buf := buf.append genBytes                                -- generator (48B BLS12-381 G1)
  buf := buf.append (ByteArray.mk (Array.replicate 192 0))  -- anchors (192B BLS12-381)
  buf := pushU32LE buf (if withFixed then 2 else 1)
  -- Circuit 0: copies = 2, main_width = 2, 1 lookup, 1 root (derived m1 = 1)
  buf := pushU32LE buf 2     -- copies
  for v in #[2, m1, 0, 0, 2, 1, 1, 1] do
    buf := pushU32LE buf v
  buf := pushU32LE buf 3     -- nodeCount = 3
  buf := buf.push 1 |>.push 1 |>.push 0 |> (pushU32LE · 0)  -- node 0: Var(main, cur, 0)
  buf := buf.push 0 |> (pushScalarLE · constVal)             -- node 1: Const(constVal)
  buf := buf.push 7 |> (pushU32LE · 0) |> (pushU32LE · 1)    -- node 2: Sub(0, 1)
  buf := pushU32LE buf 1 |> (pushU32LE · 2)                  -- roots = [2]
  buf := pushU32LE buf 1                                     -- lookupCount = 1
  buf := pushU32LE buf 0 |> (pushU32LE · 1) |> (pushU32LE · 1) -- mult=0, args=[1]
  if withFixed then
    -- Circuit 1: copies = 1, prep_height = 2, prep_width = 1, main_width = 1, 0 lookups, 1 root
    buf := pushU32LE buf 1   -- copies
    for v in #[2, 1, 2, 1, 1, 1, 1, 1] do
      buf := pushU32LE buf v
    buf := pushU32LE buf 3   -- nodeCount = 3
    buf := buf.push 1 |>.push 1 |>.push 0 |> (pushU32LE · 0) -- node 0: Var(main, cur, 0)
    buf := buf.push 1 |>.push 0 |>.push 0 |> (pushU32LE · 0) -- node 1: Var(prep, cur, 0)
    buf := buf.push 7 |> (pushU32LE · 0) |> (pushU32LE · 1)  -- node 2: Sub(0, 1)
    buf := pushU32LE buf 1 |> (pushU32LE · 2)                -- roots = [2]
    buf := pushU32LE buf 0                                   -- lookupCount = 0
    -- Fixed section tag = 1 (IXPSHC02 commitment, 48B compressed G1 point)
    let mut comm := "IXPSHC02".toUTF8
    comm := pushU32LE comm 1
    comm := comm.push 1 |> (pushU32LE · 1) |>.push 0         -- log=1, width=1, next=0
    comm := pushU32LE comm 1
    comm := comm.append (ByteArray.mk (Array.replicate 48 fixedPtByte))
    buf := buf.push 1
    buf := pushU32LE buf comm.size
    buf := buf.append comm
  else
    buf := buf.push 0
  buf

private def testCircuits (withFixed : Bool) (constVal : Nat := 7) : Array Circuit :=
  let c0 : Circuit :=
    { shape := #[2, 1, 0, 0, 2, 1, 1, 1]
      nodes := #[.var 1 0 0, .const constVal, .sub 0 1]
      roots := #[2]
      lookups := #[(0, #[1])]
      mainNext := 0, fixedNext := 0, copies := 2 }
  if withFixed then
    let c1 : Circuit :=
      { shape := #[2, 1, 2, 1, 1, 1, 1, 1]
        nodes := #[.var 1 0 0, .var 0 0 0, .sub 0 1]
        roots := #[2]
        lookups := #[]
        mainNext := 0, fixedNext := 0, copies := 1 }
    #[c0, c1]
  else
    #[c0]

private def testFixed (withFixed : Bool) (fixedPtByte : UInt8 := 0x01) : FixedSection :=
  if withFixed then
    .some { shapes := #[{ log := 1, width := 1, hasNext := 0 }]
            points := #[ByteArray.mk (Array.replicate 48 fixedPtByte)] }
  else
    .none

private def testBoundSeed (withFixed : Bool) : ByteArray :=
  "base-seed".toUTF8.append (packedKeySeedSuffix (testCircuits withFixed) (testFixed withFixed))

#guard hashBytes ByteArray.empty == (Blake3.Pure.hash ByteArray.empty).val
#guard hashBytes "ix-bls12-381-packed-key-check".toUTF8 ==
  (Blake3.Pure.hash "ix-bls12-381-packed-key-check".toUTF8).val

-- Validly bound keys (without and with fixed commitment) parse cleanly.
#guard (parseKey (testMkPackedKey (testBoundSeed false) false)).isOk
#guard (parseKey (testMkPackedKey (testBoundSeed true) true)).isOk

-- Unbound seed is rejected.
#guard !(parseKey (testMkPackedKey "unbound-seed".toUTF8 false)).isOk
#guard !(parseKey (testMkPackedKey "unbound-seed".toUTF8 true)).isOk

-- Tampered seed (1-bit flip in canonical suffix) is rejected.
#guard
  let s := testBoundSeed true
  let tampered := s.set! (s.size - 40) (s.get! (s.size - 40) ^^^ 1)
  !(parseKey (testMkPackedKey tampered true)).isOk

-- Tampered circuit constant or fixed commitment point under original seed is rejected.
#guard !(parseKey (testMkPackedKey (testBoundSeed true) true (constVal := 8))).isOk
#guard !(parseKey (testMkPackedKey (testBoundSeed true) true (fixedPtByte := 0x02))).isOk

-- Finding 33 controls: infinity generator and mismatched m1 metadata are rejected.
#guard !(parseKey (testMkPackedKey (testBoundSeed false) false (genBytes := ByteArray.mk (#[0xc0] ++ Array.replicate 47 0)))).isOk
#guard !(parseKey (testMkPackedKey (testBoundSeed false) false (m1 := 2))).isOk

end SeedBindingTests

end MultiStark.BLS.PackedTerminal
