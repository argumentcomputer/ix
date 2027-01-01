import Ix.Cert.Whir.SingleDigestFootprint

/-! # Replay the key and claim queries of an accepted direct v7 envelope

The mode selects one dense reader. Only its graph preimage is hashed.
A second address holds the full framed row encoding. Agreement on these
two answers preserves the decoded key and the claim commitment.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 (Digest64 Goldilocks)
open Cryptix.CertiFRI.P3.Wire (Decoder KeyCircuit encU8 encU64 decodeClaims encodeClaims)
open Cryptix.CertiFRI.P3.V7 (Blake2bDomain)
open Ix.Cert.MultiStark.V7PureVerifier (ixV7RomPolicy)
open _root_.MultiStark.V7.PureVerifierV7
open private decodeV7KeyReader decodeV7ZkKeyReader validateV7Circuit v7KeyCircuitToCircuit
  v7VkDigestPreimage vkAuthUsing from MultiStark.Modules.V7.PureVerifierV7

variable {α β : Type}

/-- Identify the queried bytes with the validated circuits in the result. -/
def KeyInput (zk : Bool) (sys : System Goldilocks Digest64) (msg : ByteArray) : Prop :=
  ∃ (cs : Array KeyCircuit) (us : Array Nat),
    cs.mapM (validateV7Circuit sys.fri.logBlowup zk) = some us ∧
    sys.circuits = cs.map v7KeyCircuitToCircuit ∧
    msg = v7VkDigestPreimage cs us

private def Reads (zk : Bool) (subject : α → System Goldilocks Digest64)
    (header : α → Digest64) (read : (ByteArray → Digest64) → Decoder α) : Prop :=
  ∀ f bytes k, (read f).runList bytes = some k →
    ∃ msg, KeyInput zk (subject k) msg ∧ f msg = header k ∧
      ∀ g, g msg = f msg → (read g).runList bytes = some k

private theorem prefixRead {zk : Bool} {subject : α → System Goldilocks Digest64}
    {header : α → Digest64} (p : Decoder β)
    {next : (ByteArray → Digest64) → β → Decoder α}
    (step : ∀ v, Reads zk subject header (fun f => next f v)) :
    Reads zk subject header (fun f => p >>= next f) := by
  intro f bs k ok
  cases hv : p bs with
  | none => simp [bind, Decoder.bind, Decoder.runList, hv] at ok
  | some pair =>
    obtain ⟨v, rest⟩ := pair
    have update (g : ByteArray → Digest64) :
        (p >>= next g).runList bs = (next g v).runList rest := by
      simp [bind, Decoder.bind, Decoder.runList, hv]
    obtain ⟨msg, exactKey, digest, replayKey⟩ := step v f rest k ((update f).symm ▸ ok)
    exact ⟨msg, exactKey, digest, fun g same => (update g).trans (replayKey g same)⟩

private theorem tailRead {zk : Bool} {subject : α → System Goldilocks Digest64}
    {header : α → Digest64} (k : α) (d : Digest64) (msg : ByteArray) (p q : Bool)
    (same : d = header k) (graph : KeyInput zk (subject k) msg) :
    Reads zk subject header (fun f => do
      Decoder.ensure (f msg == d && p)
      Decoder.ensure q
      pure k) := by
  intro f bs result ok
  have guard : (f msg == d && p) = true := by
    by_contra bad
    simp only [bind, Decoder.runList, Decoder.bind, Decoder.ensure, bad, ↓reduceIte] at ok
    cases ok
  have second : q = true := by
    by_contra bad
    simp only [bind, Decoder.runList, Decoder.bind, Decoder.ensure,
      guard, bad, ↓reduceIte] at ok
    cases ok
  have eq := eq_of_beq (Bool.and_eq_true_iff.mp guard).1
  cases bs <;>
    simp only [bind, Decoder.runList, Decoder.bind, Decoder.ensure, guard, second,
      ↓reduceIte, pure, Decoder.pure, Option.some.injEq] at ok
  · subst result
    refine ⟨msg, graph, eq.trans same, ?_⟩
    intro g h
    simp only [bind, Decoder.runList, Decoder.bind, Decoder.ensure, h, guard, second,
      ↓reduceIte, pure, Decoder.pure]
  · cases ok

private theorem transparentRead :
    Reads false DecodedV7Key.sys DecodedV7Key.vkDigest64 (decodeV7KeyReader ixV7RomPolicy) := by
  unfold decodeV7KeyReader
  repeat' (apply prefixRead; intro)
  split
  · intro f bs k h
    cases h
  · rename_i us ok
    apply tailRead
    · rfl
    exact ⟨_, us, ok, rfl, rfl⟩

private theorem hidingRead :
    Reads true DecodedV7ZkKey.sys DecodedV7ZkKey.vkDigest64 (decodeV7ZkKeyReader ixV7RomPolicy) := by
  unfold decodeV7ZkKeyReader
  repeat' (apply prefixRead; intro)
  split
  · intro f bs k h
    cases h
  · rename_i us ok
    apply tailRead
    · rfl
    exact ⟨_, us, ok, rfl, rfl⟩

variable {H : Oracle} {vk wire env : ByteArray}

theorem key_read {k : DecodedV7Key} (ok : Direct.key H vk = some k) :
    ∃ msg, KeyInput false k.sys msg ∧ H (query .v7VerifyingKey msg) = k.vkDigest64 ∧
      ∀ G : Oracle, G (query .v7VerifyingKey msg) = k.vkDigest64 → Direct.key G vk = some k := by
  obtain ⟨msg, graph, eq, replayKey⟩ :=
    transparentRead (fun m => H (query .v7VerifyingKey m)) vk.data.toList k ok
  exact ⟨msg, graph, eq, fun G same =>
    replayKey (fun m => G (query .v7VerifyingKey m)) (same.trans eq.symm)⟩

theorem zk_key_read {k : DecodedV7ZkKey} (ok : Direct.zkKey H vk = some k) :
    ∃ msg, KeyInput true k.sys msg ∧ H (query .v7ZkVerifyingKey msg) = k.vkDigest64 ∧
      ∀ G : Oracle, G (query .v7ZkVerifyingKey msg) = k.vkDigest64 → Direct.zkKey G vk = some k := by
  obtain ⟨msg, graph, eq, replayKey⟩ :=
    hidingRead (fun m => H (query .v7ZkVerifyingKey m)) vk.data.toList k ok
  exact ⟨msg, graph, eq, fun G same =>
    replayKey (fun m => G (query .v7ZkVerifyingKey m)) (same.trans eq.symm)⟩

/-- The accepted header checks the framed claim first, then the graph digest. -/
def headerCalls (H : Oracle) (d : Blake2bDomain) (wire msg : ByteArray) : List Entry :=
  [(query .v7Claim wire, H (query .v7Claim wire)), (query d msg, H (query d msg))]

private theorem headerReplay {α : Type} {d : Blake2bDomain} {msg : ByteArray}
    {k : α} {rows : Array (Array Goldilocks)} {read : Oracle → Option α}
    (same : wire = encodeClaims rows)
    (run : ∀ G : Oracle, G (query d msg) = H (query d msg) → read G = some k) :
    Covers H (fun G => (read G, Direct.digest G rows)) (headerCalls H d wire msg) := by
  subst wire
  constructor
  · simp [Agrees, headerCalls]
  · intro G a
    have claim := a _ (List.mem_cons_self ..)
    have head := a _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    dsimp only [Direct.digest] at claim ⊢
    rw [run G head, run H rfl, claim]

/-- Acceptance preserves the exact layout-8 system and claim digest under
agreement at just the two distinct header addresses. -/
theorem transparent_header (ok : Direct.verify H false vk wire env = .ok ()) :
    ∃ (k : DecodedV7Key) (rows : Array (Array Goldilocks)) (msg : ByteArray),
      Direct.key H vk = some k ∧ KeyInput false k.sys msg ∧
      decodeClaims wire = some rows ∧ wire = encodeClaims rows ∧
      query .v7Claim wire ≠ query .v7VerifyingKey msg ∧
      env.extract 77 141 = (H (query .v7Claim wire)).toBytes ∧
      env.extract 13 77 = (H (query .v7VerifyingKey msg)).toBytes ∧
      Covers H (fun G => (Direct.key G vk, Direct.digest G rows))
        (headerCalls H .v7VerifyingKey wire msg) := by
  obtain ⟨k, rows, _, hk, hdr, rd, same, dig, _⟩ := Direct.accepted_transparent_batch ok
  obtain ⟨msg, graph, eq, replayKey⟩ := key_read hk
  exact ⟨k, rows, msg, hk, graph, rd, same, by simp [query_eq_iff], dig, by rw [eq, hdr],
    headerReplay (read := fun G => Direct.key G vk) (k := k) same
      fun G h => replayKey G (h.trans eq)⟩

/-- The hiding mode uses the same claim domain and its own key domain. -/
theorem hiding_header (ok : Direct.verify H true vk wire env = .ok ()) :
    ∃ (k : DecodedV7ZkKey) (rows : Array (Array Goldilocks)) (msg : ByteArray),
      Direct.zkKey H vk = some k ∧ KeyInput true k.sys msg ∧
      decodeClaims wire = some rows ∧ wire = encodeClaims rows ∧
      query .v7Claim wire ≠ query .v7ZkVerifyingKey msg ∧
      env.extract 77 141 = (H (query .v7Claim wire)).toBytes ∧
      env.extract 13 77 = (H (query .v7ZkVerifyingKey msg)).toBytes ∧
      Covers H (fun G => (Direct.zkKey G vk, Direct.digest G rows))
        (headerCalls H .v7ZkVerifyingKey wire msg) := by
  obtain ⟨k, rows, _, hk, hdr, rd, same, dig, _⟩ := Direct.accepted_hiding_batch ok
  obtain ⟨msg, graph, eq, replayKey⟩ := zk_key_read hk
  exact ⟨k, rows, msg, hk, graph, rd, same, by simp [query_eq_iff], dig, by rw [eq, hdr],
    headerReplay (read := fun G => Direct.zkKey G vk) (k := k) same
      fun G h => replayKey G (h.trans eq)⟩

/-- The second digest in Option 1A commits to the header, FRI parameters,
preprocessed indices, heights and the optional fixed commitment. -/
def authInput (k : DecodedV7Key) : ByteArray :=
  let s := k.sys
  let fri := s.fri
  let cs := s.circuits.toList.zipIdx.flatMap fun (c, i) =>
    let idx := match s.preprocessedIndices.getD i none with
      | some n => n
      | none => 0xFFFF
    encU64 c.preprocessedHeight ++ encU64 idx ++ encU64 20
  let prep := match s.preprocessedCommit with
    | none => encU8 0
    | some root => encU8 1 ++ root.toBytes.data.toList
  ⟨(k.vkDigest64.toBytes.data.toList ++ encU8 1 ++ encU64 0 ++
    encU64 fri.logBlowup ++ encU64 fri.logFinalPolyLen ++ encU64 fri.maxLogArity ++
    encU64 fri.numQueries ++ encU64 fri.commitPowBits ++ encU64 fri.queryPowBits ++
    encU64 s.circuits.size ++ cs ++ prep).toArray⟩

private theorem auth_read {k : DecodedV7Key} (ok : Direct.key H vk = some k) :
    Direct.authKey H vk = .ok (H (query .v7VkAuth (authInput k))) := by
  unfold Direct.authKey vkAuthUsing
  rw [ok]
  rfl

theorem authenticated_key {d : Digest64} (ok : Direct.authKey H vk = .ok d) :
    ∃ (k : DecodedV7Key) (msg : ByteArray),
      Direct.key H vk = some k ∧ KeyInput false k.sys msg ∧
      H (query .v7VerifyingKey msg) = k.vkDigest64 ∧
      H (query .v7VkAuth (authInput k)) = d ∧
      query .v7VerifyingKey msg ≠ query .v7VkAuth (authInput k) ∧
      Covers H (fun G => (Direct.key G vk, Direct.authKey G vk))
        [(query .v7VerifyingKey msg, k.vkDigest64), (query .v7VkAuth (authInput k), d)] := by
  cases hk : Direct.key H vk with
  | none =>
    unfold Direct.authKey vkAuthUsing at ok
    rw [hk] at ok
    cases ok
  | some k =>
    obtain ⟨msg, graph, eq, rerun⟩ := key_read hk
    have ha := Except.ok.inj ((auth_read hk).symm.trans ok)
    refine ⟨k, msg, rfl, graph, eq, ha, by simp [query_eq_iff], ?_, ?_⟩
    · simp [Agrees, eq, ha]
    · intro G a
      have kg := rerun G (a _ (List.mem_cons_self ..))
      have ag : G (query .v7VkAuth (authInput k)) = d :=
        a _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      dsimp only
      rw [auth_read kg, ag, ok, kg, hk]

open private verifyEnvelopeUsing from MultiStark.Modules.V7.PureVerifierV7

/-- Once the header and body are replayed on their own records, the entire
envelope returns the same result, including errors in subsequent guards. -/
theorem transparent_join {G : Oracle} {k : DecodedV7Key} {rows : Array (Array Goldilocks)}
    (decoded : decodeClaims wire = some rows) (hk : Direct.key H vk = some k)
    (head : (Direct.key G vk, Direct.digest G rows) = (Direct.key H vk, Direct.digest H rows))
    (body : Direct.check G k rows (env.extract 141 env.size) =
            Direct.check H k rows (env.extract 141 env.size)) :
    Direct.verify G false vk wire env = Direct.verify H false vk wire env := by
  obtain ⟨read, dig⟩ := Prod.mk.inj head
  unfold Direct.check at body
  simp only [Direct.verify, verifyEnvelopeUsing, Bool.false_eq_true, ↓reduceIte,
    decoded, read, hk, dig, body]

theorem hiding_join {G : Oracle} {k : DecodedV7ZkKey} {rows : Array (Array Goldilocks)}
    (decoded : decodeClaims wire = some rows) (hk : Direct.zkKey H vk = some k)
    (head : (Direct.zkKey G vk, Direct.digest G rows) = (Direct.zkKey H vk, Direct.digest H rows))
    (body : Direct.checkZk G k rows (env.extract 141 env.size) =
            Direct.checkZk H k rows (env.extract 141 env.size)) :
    Direct.verify G true vk wire env = Direct.verify H true vk wire env := by
  obtain ⟨read, dig⟩ := Prod.mk.inj head
  unfold Direct.checkZk at body
  simp only [Direct.verify, verifyEnvelopeUsing, ↓reduceIte, decoded, read, hk, dig, body]

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.authenticated_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms authenticated_key
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.transparent_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transparent_join
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.hiding_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hiding_join

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.key_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_read
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.zk_key_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zk_key_read
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.transparent_header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transparent_header
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.hiding_header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hiding_header

end Ix.Cert.Whir.SingleDigest.Footprint
