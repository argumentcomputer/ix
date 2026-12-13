import IxCCAiur.Compression.AggrEnvelope
import IxCCAiur.Compression.AggregateSpec

/-!
# Exact framing and acceptance for the private aggregation envelope

The 25 witness fields round-trip in their specified order. The path table preserves
its consumed payloads and requires strictly increasing addresses. Under the stated byte
and length bounds, encoding and decoding a witness recovers the original record.
Successful verifier execution entails the original aggregation statement.
-/

namespace AggrEnvelope

open StarkWire AggregatePure VerifierEntries

/-- The u64 wire length uses five low bytes and three zero high bytes. -/
def lengthOnto (n : Nat) (tail : ByteList) : ByteList :=
  .cons (n % 256) (.cons (n / 256 % 256) (.cons (n / 65536 % 256)
    (.cons (n / 16777216 % 256) (.cons (n / 4294967296)
    (.cons 0 (.cons 0 (.cons 0 tail)))))))

def payloadOnto (bytes tail : ByteList) : ByteList :=
  lengthOnto (byteListLen bytes) (byteListAppend bytes tail)

def fieldsOnto (values : List ByteList) (tail : ByteList) : ByteList :=
  values.foldr payloadOnto tail

theorem readLength_lengthOnto {n : Nat} (bound : n < 2 ^ 40) (tail : ByteList) :
    readLength (lengthOnto n tail) = ⟨1, n, tail⟩ := by
  have top : n / 4294967296 < 256 := by omega
  have byte (x : Nat) : x % 256 < 256 := Nat.mod_lt _ (by decide)
  simp [readLength, lengthOnto, byte, top]
  omega

theorem takePayload_append (bytes tail : ByteList) (canon : canonicalBytes bytes) :
    takePayload (byteListLen bytes) (byteListAppend bytes tail) = .ok bytes tail := by
  induction bytes with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨byte, small⟩ := canon
    simp [byteListLen, Nat.one_add, byteListAppend, takePayload, byte, ih small]

theorem takePayload_sound (n : Nat) (input bytes rest : ByteList)
    (parsed : takePayload n input = .ok bytes rest) :
    byteListLen bytes = n ∧ canonicalBytes bytes ∧ byteListAppend bytes rest = input := by
  induction n generalizing input bytes rest with
  | zero =>
    simp [takePayload] at parsed
    obtain ⟨rfl, rfl⟩ := parsed
    exact ⟨rfl, trivial, rfl⟩
  | succ n ih =>
    cases input with
    | nil => simp [takePayload] at parsed
    | cons b input =>
      by_cases hb : b < 256
      · cases ht : takePayload n input with
        | bad => simp [takePayload, hb, ht] at parsed
        | ok chunk remainder =>
          simp [takePayload, hb, ht] at parsed
          obtain ⟨rfl, rfl⟩ := parsed
          obtain ⟨len, canonical, consumed⟩ := ih _ _ _ ht
          exact ⟨by simp [byteListLen, Nat.one_add, len], ⟨hb, canonical⟩,
            by simp [byteListAppend, consumed]⟩
      · simp [takePayload, hb] at parsed

theorem readPayload_onto (bytes tail : ByteList) (valid : streamFits bytes streamLimit = true) :
    readPayload (payloadOnto bytes tail) = .ok bytes tail := by
  obtain ⟨len, canonical⟩ := (inputFits_iff bytes).mp valid
  simp [readPayload, payloadOnto, readLength_lengthOnto len, takePayload_append bytes tail canonical]

theorem readFields_onto (values : List ByteList) (tail : ByteList)
    (valid : ∀ bytes ∈ values, streamFits bytes streamLimit = true) :
    readFields values.length (fieldsOnto values tail) = .ok (ByteLists.ofList values) tail := by
  induction values with
  | nil => rfl
  | cons head rest ih =>
    have h := valid head (by simp)
    have t := ih (fun bytes mem => valid bytes (List.mem_cons_of_mem _ mem))
    change readFields (rest.length + 1) (payloadOnto head (fieldsOnto rest tail)) = _
    rw [readFields, readPayload_onto head _ h]
    simp only [t, ByteLists.ofList]



def pathCount : PathTable → Nat
  | .nil => 0
  | .cons _ rest => pathCount rest + 1

def pathsOnto : PathTable → ByteList → ByteList
  | .nil, tail => tail
  | .cons e rest, tail => digestBytesOnto e.candidate (payloadOnto e.bytes (pathsOnto rest tail))

/-- Strict address ordering permits at most one structural choice for any candidate. -/
def PathEntriesOk : OptAddr → PathTable → Prop
  | _, .nil => True
  | prev, .cons e rest =>
      (match prev with | .none => True | .some p => aggrAddressOrder p e.candidate = 0) ∧
      CompressWrapSpec.ValidDigestBytes e.candidate ∧ e.bytes ≠ .nil ∧
      streamFits e.bytes streamLimit = true ∧ PathEntriesOk (.some e.candidate) rest

private theorem readU64_prefix (x : U64Bytes) (tail : ByteList) (valid : CompressWrapSpec.ValidU64Bytes x) :
    readU64LE (u64BytesOnto x tail) = ⟨1, x, tail⟩ := by
  rcases x with ⟨a,b,c,d,e,f,g,h⟩
  change a < 256 ∧ b < 256 ∧ c < 256 ∧ d < 256 ∧ e < 256 ∧ f < 256 ∧ g < 256 ∧ h < 256 at valid
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := valid
  have hsum : a / 256 + b / 256 + c / 256 + d / 256 +
      e / 256 + f / 256 + g / 256 + h / 256 = 0 :=
    (StarkWire.div256_sum8_eq_zero_iff _ _ _ _ _ _ _ _).mpr ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
  simp [readU64LE, u64BytesOnto, hsum]

private theorem readDigest_prefix (x : DigestBytes) (tail : ByteList)
    (valid : CompressWrapSpec.ValidDigestBytes x) : readDigest (digestBytesOnto x tail) = ⟨1,x,tail⟩ := by
  obtain ⟨h0,h1,h2,h3⟩ := valid
  simp [readDigest, digestBytesOnto, readU64_prefix x.d0 _ h0, readU64_prefix x.d1 _ h1,
    readU64_prefix x.d2 _ h2, readU64_prefix x.d3 _ h3]

theorem readPaths_onto (paths : PathTable) (prev : OptAddr) (tail : ByteList)
    (valid : PathEntriesOk prev paths) :
    readPaths (pathCount paths) prev (pathsOnto paths tail) = .ok paths tail := by
  induction paths generalizing prev with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨ordered, addressOk, nonempty, bytesOk, restOk⟩ := valid
    rcases e with ⟨addr, bs⟩
    cases bs with
    | nil => exact False.elim (nonempty rfl)
    | cons b bs =>
      have hp := readPayload_onto (.cons b bs) (pathsOnto rest tail) bytesOk
      have hn := ih (.some addr) restOk
      cases prev with
      | none =>
        simp [pathCount, pathsOnto, readPaths, readDigest_prefix addr _ addressOk, hp, hn]
      | some last =>
        change aggrAddressOrder last addr = 0 at ordered
        simp [pathCount, pathsOnto, readPaths, readDigest_prefix addr _ addressOk, ordered, hp, hn]

def encode (w : AggrStepWitness) : ByteList :=
  .cons 1 (.cons w.shape (.cons w.auxKind0 (.cons w.auxKind1
      (fieldsOnto (fieldsOf w)
        (lengthOnto (pathCount w.structuralPaths) (pathsOnto w.structuralPaths .nil))))))

theorem decode_encode (w : AggrStepWitness) (shape : w.shape < 19)
    (aux0 : w.auxKind0 < 256) (aux1 : w.auxKind1 < 256)
    (fits : streamFits (encode w) streamLimit = true)
    (fields : ∀ bs ∈ fieldsOf w, streamFits bs streamLimit = true)
    (pathBound : pathCount w.structuralPaths < 2 ^ 40)
    (paths : PathEntriesOk .none w.structuralPaths) : decode (encode w) = some w := by
  unfold encode
  apply decode_of_sections w _ _ fits shape aux0 aux1
  · exact readFields_onto (fieldsOf w) _ fields
  · rw [readLength_lengthOnto pathBound]
  · rw [readLength_lengthOnto pathBound]
    exact readPaths_onto w.structuralPaths .none .nil paths

/-- Acceptance of the single public entry supplies a witness to the full aggregation
statement, including its shape-specific child, digest, and structural checks. -/
theorem verify_sound {a c : Digest32Words} {input : ByteList} (accepted : verify a c input = 1) :
    ∃ w, decode input = some w ∧ VerifierEntries.aggrStreamsFit w = true ∧
      AggregateSpec.AggregateStepAccepted a c w := by
  obtain ⟨w, parsed, bounded, hok⟩ := (verify_accepts a c input).mp accepted
  exact ⟨w, parsed, bounded, AggregateSpec.verifyAggregateStep_sound hok⟩

end AggrEnvelope
