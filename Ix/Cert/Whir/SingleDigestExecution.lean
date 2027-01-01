import Ix.Cert.Whir.SingleDigestKeys
import Ix.Cert.Whir.SingleDigestAuditBudget

/-! # Finite replay of successful direct v7 envelopes

The first two queries bind the wire and key graph. The remaining record
comes from the decoded body on the same table. Repetitions are retained.
A bound computed from the key and envelope bytes covers both modes. This
theorem does not turn an arbitrary table into a measured QROM database.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint

open Cryptix.CertiFRI.P3.Wire (decodeClaims encodeClaims)
open Cryptix.CertiFRI.P3 (Goldilocks)
open _root_.MultiStark.V7.PureVerifierV7

variable {H : Oracle} {vk wire env : ByteArray}

private theorem compose {α β γ : Type}
    {left : Oracle → α} {right : Oracle → β} {f : Oracle → γ}
    {xs ys : List Entry}
    (a : Covers H left xs) (b : Covers H right ys)
    (same : ∀ G, left G = left H → right G = right H → f G = f H) :
    Covers H f (xs ++ ys) := by
  refine ⟨?_, fun G h => same G (a.2 G ?_) (b.2 G ?_)⟩
  · intro e mem
    exact (List.mem_append.mp mem).elim (a.1 e) (b.1 e)
  · exact fun e mem => h e (List.mem_append.mpr (.inl mem))
  · exact fun e mem => h e (List.mem_append.mpr (.inr mem))

/-- F9 00. Neither a transcript nor an independently accepted body is required. -/
theorem transparent_execution (ok : Direct.verify H false vk wire env = .ok ()) :
    ∃ (k : DecodedV7Key) (rows : Array (Array Goldilocks)) (msg : ByteArray),
      Direct.key H vk = some k ∧ KeyInput false k.sys msg ∧
      decodeClaims wire = some rows ∧ wire = encodeClaims rows ∧
      env.extract 77 141 = (H (query .v7Claim wire)).toBytes ∧
      env.extract 13 77 = (H (query .v7VerifyingKey msg)).toBytes ∧
      Covers H (fun G => Direct.verify G false vk wire env)
        (headerCalls H .v7VerifyingKey wire msg ++ checkCalls H k (env.extract 141 env.size)) := by
  obtain ⟨k, rows, msg, key, graph, decoded, framed, _, claim, hdr, head⟩ :=
    transparent_header ok
  obtain ⟨_, _, _, _, _, parsed, _, _, rest⟩ := Direct.accepted ok
  simp only [Bool.false_eq_true, ↓reduceIte] at rest
  obtain ⟨other, read, _, ran⟩ := rest
  cases Option.some.inj (parsed.symm.trans decoded)
  cases Option.some.inj (read.symm.trans key)
  have floor : meetsCdhz25FloorFri 0 k.sys.fri = true :=
    (Direct.accepted_floor ok : ∀ a, Direct.key H vk = some a →
      meetsCdhz25FloorFri 0 a.sys.fri = true) k key
  exact ⟨k, rows, msg, key, graph, decoded, framed, claim, hdr,
    compose head (covers_check floor ran) fun _ => transparent_join decoded key⟩

/-- F9 02. The same result includes the hiding challenger and salted paths. -/
theorem hiding_execution (ok : Direct.verify H true vk wire env = .ok ()) :
    ∃ (k : DecodedV7ZkKey) (rows : Array (Array Goldilocks)) (msg : ByteArray),
      Direct.zkKey H vk = some k ∧ KeyInput true k.sys msg ∧
      decodeClaims wire = some rows ∧ wire = encodeClaims rows ∧
      env.extract 77 141 = (H (query .v7Claim wire)).toBytes ∧
      env.extract 13 77 = (H (query .v7ZkVerifyingKey msg)).toBytes ∧
      Covers H (fun G => Direct.verify G true vk wire env)
        (headerCalls H .v7ZkVerifyingKey wire msg ++ checkZkCalls H k (env.extract 141 env.size)) := by
  obtain ⟨k, rows, msg, key, graph, decoded, framed, _, claim, hdr, head⟩ :=
    hiding_header ok
  obtain ⟨_, _, _, _, _, parsed, _, _, rest⟩ := Direct.accepted ok
  simp only [↓reduceIte] at rest
  obtain ⟨other, read, _, ran⟩ := rest
  cases Option.some.inj (parsed.symm.trans decoded)
  cases Option.some.inj (read.symm.trans key)
  have floor : meetsCdhz25FloorFri 0 k.sys.fri = true :=
    (Direct.accepted_floor ok : ∀ a, Direct.zkKey H vk = some a →
      meetsCdhz25FloorFri 0 a.sys.fri = true) k key
  exact ⟨k, rows, msg, key, graph, decoded, framed, claim, hdr,
    compose head (covers_checkZk floor ran) fun _ => hiding_join decoded key⟩

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiBlake2b.P3Bridge
open Ix.Cli.PureStarkVerifierKernel (v7Backend)

/-- A query budget computed from bytes alone. In this size calculation the
header supplies the response needed to parse the graph. The verifier still
computes and compares the graph hash on its actual oracle. The bound applies
only after that check and all body checks have passed. -/
def envelopeCost (zk : Bool) (vk env : ByteArray) : Nat :=
  let response := (Digest64.ofBytes? (env.extract 13 77)).getD default
  let body := env.extract 141 env.size
  if zk then
    match Direct.zkKey (fun _ => response) vk with
    | some k => 2 + checkZkCost k body
    | none => 0
  else
    match Direct.key (fun _ => response) vk with
    | some k => 2 + checkCost k body
    | none => 0

private theorem read_header (d : Digest64) :
    Digest64.ofBytes? d.toBytes = some d := by
  rw [← ofBytes?_toP3Digest, ← toBytes_ofP3Digest d,
    Cryptix.CertiBlake2b.Digest64.ofBytes?_toBytes, Option.map_some, toP3Digest_ofP3Digest]

/-- For any accepted wire and table, the finite record starts with the claim
and then the mode-specific key address. The same byte budget works on every
accepting table. No second transcript, successful sample or key premise. -/
theorem bounded_execution {zk : Bool} (ok : Direct.verify H zk vk wire env = .ok ()) :
    ∃ (msg : ByteArray) (body : List Entry),
      let keyDomain := if zk then Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7ZkVerifyingKey
                       else .v7VerifyingKey
      let log := headerCalls H keyDomain wire msg ++ body
      log.length ≤ envelopeCost zk vk env ∧
      Covers H (fun G => Direct.verify G zk vk wire env) log := by
  cases zk with
  | false =>
    obtain ⟨k, _, msg, read, _, _, _, _, _, reuse⟩ := transparent_execution ok
    obtain ⟨_, _, _, stable⟩ := key_read read
    have fixed := stable (fun _ => k.vkDigest64) rfl
    have head : env.extract 13 77 = k.vkDigest64.toBytes := by
      obtain ⟨a, _, _, h, e, _⟩ := Direct.accepted_transparent_batch ok
      cases Option.some.inj (h.symm.trans read)
      exact e
    have floor : meetsCdhz25FloorFri 0 k.sys.fri = true :=
      (Direct.accepted_floor ok : ∀ a, Direct.key H vk = some a →
        meetsCdhz25FloorFri 0 a.sys.fri = true) k read
    refine ⟨msg, checkCalls H k (env.extract 141 env.size), ?_, reuse⟩
    simp only [headerCalls, List.length_append, List.length_cons, List.length_nil,
      envelopeCost, Bool.false_eq_true, ↓reduceIte, head, read_header,
      Option.getD_some, fixed]
    exact Nat.add_le_add_left (bound_check H k _ floor) 2
  | true =>
    obtain ⟨k, _, msg, read, _, _, _, _, _, reuse⟩ := hiding_execution ok
    obtain ⟨_, _, _, stable⟩ := zk_key_read read
    have fixed := stable (fun _ => k.vkDigest64) rfl
    have head : env.extract 13 77 = k.vkDigest64.toBytes := by
      obtain ⟨a, _, _, h, e, _⟩ := Direct.accepted_hiding_batch ok
      cases Option.some.inj (h.symm.trans read)
      exact e
    have floor : meetsCdhz25FloorFri 0 k.sys.fri = true :=
      (Direct.accepted_floor ok : ∀ a, Direct.zkKey H vk = some a →
        meetsCdhz25FloorFri 0 a.sys.fri = true) k read
    refine ⟨msg, checkZkCalls H k (env.extract 141 env.size), ?_, reuse⟩
    simp only [headerCalls, List.length_append, List.length_cons, List.length_nil,
      envelopeCost, ↓reduceIte, head, read_header, Option.getD_some, fixed]
    exact Nat.add_le_add_left (bound_checkZk H k _ floor) 2

/-- Specialization to the installed v7 and v7-zk callbacks. -/
theorem installed_execution {zk : Bool} (ok : v7Backend.verifyV7Envelope zk vk wire env = .ok ()) :
    ∃ log : List Entry, log.length ≤ envelopeCost zk vk env ∧ Agrees concrete log ∧
      ∀ G, Agrees G log → Direct.verify G zk vk wire env = .ok () := by
  rw [← Direct.installed] at ok
  obtain ⟨_, _, bound, valid, replay⟩ := bounded_execution ok
  exact ⟨_, bound, valid, fun G h => (replay G h).trans ok⟩

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.bounded_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_execution
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.installed_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms installed_execution

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.transparent_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transparent_execution
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.hiding_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hiding_execution

end Ix.Cert.Whir.SingleDigest.Footprint
