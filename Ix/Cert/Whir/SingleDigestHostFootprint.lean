import Ix.Cert.Whir.SingleDigestHost
import Ix.Cert.Whir.SingleDigestFootprint

/-! # Exact B2M16 call records for the host claim wires

Replay the host's split tree on the same digest table as the verifier.
Each chunk issues one salted leaf query. Each parent issues one salted
node query after both child results. Repeated inputs remain in the log.
The host wire stops before the verifier hashes the encoded claim.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint.Host

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (ofP3Digest toBytes_ofP3Digest)
open Cryptix.CertiFRI.P3 (Goldilocks)
open Cryptix.CertiFRI.P3.V7 (Blake2bDomain)
open Cryptix.CertiFRI.P3.Wire (decodeClaims encodeClaims)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.B2M16 (chunkCount chunkLen chunkSize leftSplit chunkCount_pos leftSplit_pos leftSplit_lt)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.Ep1Claim (encodeClaims_of_decodeClaims)
open Ix.Cert.IxVMBridge (claimFp aggrClaimFp)
open IxVM.Refinement (packDigest)

private def fetch (x : Input) : Job Digest64 :=
  .queryBind x fun d => .pure (ofP3Digest d)

private def chunk (bytes : ByteArray) (start : Nat) : ByteArray :=
  let off := start * chunkSize
  bytes.extract off (off + chunkLen bytes.size start)

private def tree (bytes : ByteArray) (start count : Nat) (root : Bool) : Nat → Job Digest64
  | 0 => .pure Digest64.zero
  | fuel + 1 =>
    if count ≤ 1 then fetch (leafInput (chunk bytes start) start.toUInt64 root)
    else
      let n := leftSplit count
      (tree bytes start n false fuel).bind fun l =>
        (tree bytes (start + n) (count - n) false fuel).bind fun r =>
          fetch (nodeInput l r root)

private theorem run_tree (bytes : ByteArray) (start count : Nat) (root : Bool)
    (fuel : Nat) (H : Oracle) :
    (tree bytes start count root fuel).run H = subtree H bytes start count root fuel := by
  induction fuel generalizing start count root with
  | zero => rfl
  | succ fuel ih =>
    rw [tree, subtree]
    split
    · rfl
    · simp only [OracleComp.run_bind, ih]
      rfl

private theorem length_tree (bytes : ByteArray) (start count : Nat) (root : Bool)
    (fuel : Nat) (H : Oracle) (pos : 0 < count) (enough : count ≤ fuel) :
    (calls H (tree bytes start count root fuel)).length = 2 * count - 1 := by
  induction fuel generalizing start count root with
  | zero => omega
  | succ fuel ih =>
    rw [tree]
    split
    · change 1 = 2 * count - 1
      omega
    · have big : 2 ≤ count := by omega
      have lo := leftSplit_pos big
      have hi := leftSplit_lt big
      simp only [calls_bind, List.length_append, fetch, calls, List.length_nil, List.length_cons]
      rw [ih start _ false lo (by omega),
        ih (start + leftSplit count) (count - leftSplit count) false (by omega) (by omega)]
      omega

def cost (bytes : ByteArray) : Nat := 2 * chunkCount bytes.size - 1

def addressJob (bytes : ByteArray) : Job Address :=
  let n := chunkCount bytes.size
  (tree bytes 0 n true (n + 1)).bind fun d => .pure ⟨d.toBytes⟩

theorem run_address (bytes : ByteArray) (H : Oracle) :
    (addressJob bytes).run H = address H bytes := by
  simp only [addressJob, OracleComp.run_bind, run_tree, OracleComp.run_pure, address, b2m16]

theorem address_footprint (H : Oracle) (bytes : ByteArray) :
    let log := calls H (addressJob bytes)
    Covers H (fun G => address G bytes) log ∧ log.length = cost bytes := by
  refine ⟨covers H _ (run_address bytes), ?_⟩
  simp only [addressJob, calls_bind, calls, List.append_nil]
  exact length_tree _ _ _ _ _ _ (chunkCount_pos _) (Nat.le_succ _)

private theorem bound_tree (bytes : ByteArray) (start count : Nat) (root : Bool)
    (fuel : Nat) (pos : 0 < count) (enough : count ≤ fuel) :
    (tree bytes start count root fuel).QueryBound (2 * count - 1) := by
  induction fuel generalizing start count root with
  | zero => omega
  | succ fuel ih =>
    rw [tree]
    split
    · rw [show 2 * count - 1 = 1 by omega]
      exact fun _ => OracleComp.queryBound_pure _ _
    · have big : 2 ≤ count := by omega
      have lo := leftSplit_pos big
      have hi := leftSplit_lt big
      have a := ih start _ false lo (by omega)
      have b := ih (start + leftSplit count) (count - leftSplit count) false (by omega) (by omega)
      rw [show 2 * count - 1 = 2 * leftSplit count - 1 +
        (2 * (count - leftSplit count) - 1 + 1) by omega]
      exact a.bind fun _ => b.bind fun _ => fun _ => OracleComp.queryBound_pure _ _

theorem bound_address (bytes : ByteArray) :
    (addressJob bytes).QueryBound (cost bytes) :=
  (bound_tree bytes 0 _ true _ (chunkCount_pos _) (Nat.le_succ _)).bind (m := 0)
    fun _ => OracleComp.queryBound_pure _ _

private theorem disjoint_tree (bytes : ByteArray) (start count : Nat) (root : Bool)
    (fuel : Nat) (H : Oracle) (d : Blake2bDomain) (msg : ByteArray) :
    ∀ e ∈ calls H (tree bytes start count root fuel), e.1 ≠ query d msg := by
  induction fuel generalizing start count root with
  | zero => simp [tree, calls]
  | succ fuel ih =>
    intro e mem
    rw [tree] at mem
    split at mem
    · simp only [fetch, calls, List.mem_singleton] at mem
      subst e
      exact leafInput_ne_query _ _ _ _ _
    · simp only [calls_bind, List.mem_append, fetch, calls, List.mem_singleton] at mem
      rcases mem with left | right | rfl
      · exact ih _ _ _ _ left
      · exact ih _ _ _ _ right
      · exact nodeInput_ne_query _ _ _ _ _

/-- Even a host chunk whose payload equals a verifier message has a
distinct salted input. This distinguishes inputs alone. -/
theorem address_disjoint (H : Oracle) (bytes : ByteArray) (d : Blake2bDomain) (msg : ByteArray) :
    ∀ e ∈ calls H (addressJob bytes), e.1 ≠ query d msg := by
  simp only [addressJob, calls_bind, calls, List.append_nil]
  exact disjoint_tree _ _ _ _ _ _ _ _

theorem address_small_calls (H : Oracle) (bytes : ByteArray) (small : bytes.size ≤ chunkSize) :
    let x := leafInput bytes 0 true
    calls H (addressJob bytes) = [(x, H x)] := by
  have len : chunkLen bytes.size 0 = bytes.size := by
    unfold chunkLen
    simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
    split_ifs <;> omega
  have ex : chunk bytes 0 = bytes := by
    simp only [chunk, Nat.zero_mul, Nat.zero_add, len, ByteArray.extract_zero_size]
  simp only [addressJob, (Cryptix.B2M16.chunkCount_eq_one_iff _).2 small]
  rw [tree]
  simp only [Nat.le_refl, ↓reduceIte, ex]
  rfl

theorem empty_calls (H : Oracle) :
    let x := leafInput ByteArray.empty 0 true
    calls H (addressJob ByteArray.empty) = [(x, H x)] :=
  address_small_calls H _ (by decide)

/-- The last entry contains the complete root digest. Single chunks
carry the original bytes. Larger inputs end with the two child digests. -/
theorem address_root (H : Oracle) (bytes : ByteArray) :
    ∃ (earlier : List Entry) (x : Input),
      calls H (addressJob bytes) = earlier ++ [(x, H x)] ∧
      (address H bytes).hash = (H x).toBytes ∧
      (x = leafInput bytes 0 true ∨ ∃ l r, x = nodeInput l r true) := by
  by_cases small : bytes.size ≤ chunkSize
  · exact ⟨[], _, address_small_calls H bytes small, address_small H bytes small, .inl rfl⟩
  · have big : ¬chunkCount bytes.size ≤ 1 := by
      intro le
      exact small ((Cryptix.B2M16.chunkCount_eq_one_iff _).1
        (Nat.le_antisymm le (chunkCount_pos _)))
    simp only [addressJob, calls_bind, calls, List.append_nil, address, b2m16]
    rw [tree, subtree]
    simp only [big, ↓reduceIte, calls_bind, run_tree, fetch, calls, node, ← List.append_assoc]
    exact ⟨_, _, rfl, toBytes_ofP3Digest _, .inr ⟨_, _, rfl⟩⟩

def vmJob (idx : Nat) (c : Ix.Claim) : Job ByteArray :=
  (addressJob (Ix.Claim.ser c)).bind fun a =>
    .pure (_root_.MultiStark.serializeClaims #[Aiur.buildClaim idx
      (Ix.IxVM.PackedDigest.packedDigestKey a) #[]])

theorem run_vm (idx : Nat) (c : Ix.Claim) (H : Oracle) :
    (vmJob idx c).run H = vmWire H idx c := by
  simp only [vmJob, OracleComp.run_bind, run_address, OracleComp.run_pure, vmWire]

theorem bound_vm (idx : Nat) (c : Ix.Claim) :
    (vmJob idx c).QueryBound (cost (Ix.Claim.ser c)) :=
  (bound_address _).bind (m := 0) fun _ => OracleComp.queryBound_pure _ _

theorem vm_calls (H : Oracle) (idx : Nat) (c : Ix.Claim) :
    calls H (vmJob idx c) = calls H (addressJob (Ix.Claim.ser c)) := by
  simp only [vmJob, calls_bind, calls, List.append_nil]

theorem vm_footprint (H : Oracle) (idx : Nat) (c : Ix.Claim) :
    let log := calls H (vmJob idx c)
    Covers H (fun G => vmWire G idx c) log ∧ log.length = cost (Ix.Claim.ser c) := by
  refine ⟨covers H _ (run_vm idx c), ?_⟩
  rw [vm_calls]
  exact (address_footprint H _).2

theorem vm_address (H : Oracle) (idx : Nat) (c : Ix.Claim) :
    Covers H (fun G => address G (Ix.Claim.ser c)) (calls H (vmJob idx c)) := by
  rw [vm_calls]
  exact (address_footprint H _).1

theorem vm_disjoint (H : Oracle) (idx : Nat) (c : Ix.Claim) (d : Blake2bDomain)
    (msg : ByteArray) :
    ∀ e ∈ calls H (vmJob idx c), e.1 ≠ query d msg := by
  rw [vm_calls]
  exact address_disjoint H _ d msg

theorem vm_row (H : Oracle) (idx : Nat) (c : Ix.Claim) :
    ∃ row : Array Goldilocks, row.size = 18 ∧
      decodeClaims (vmWire H idx c) = some #[row] ∧ vmWire H idx c = encodeClaims #[row] ∧
      row.toList.map baseToFp = claimFp idx (packDigest (address H (Ix.Claim.ser c))) := by
  obtain ⟨row, read, words⟩ := vmWire_claim H idx c
  have width := congrArg List.length words
  simp only [List.length_map, Array.length_toList, claimFp, List.length_cons,
    List.length_ofFn] at width
  exact ⟨row, width, read, encodeClaims_of_decodeClaims read, words⟩

variable (vmKey : ByteArray) (vmIdx : Nat) (selfKey : ByteArray) (idx : Nat) (statement : ByteArray)

private theorem identity_size (a b : Address) (va ia : Nat)
    (ha : a.hash.size = 64) (hb : b.hash.size = 64) :
    (Aggr.allowedOfDigests a.hash va b.hash ia).size = 144 := by
  change a.hash.data.size = 64 at ha
  change b.hash.data.size = 64 at hb
  change (a.hash.data ++ _root_.MultiStark.u64le va ++ b.hash.data ++
    _root_.MultiStark.u64le ia).size = 144
  simp [ha, hb, _root_.MultiStark.u64le]

theorem allowed_size (H : Oracle) :
    (allowed H vmKey vmIdx selfKey idx).size = 144 :=
  identity_size _ _ _ _ (address_size H vmKey) (address_size H selfKey)

def allowedJob : Job ByteArray :=
  (addressJob vmKey).bind fun vm =>
    (addressJob selfKey).bind fun self =>
      .pure (Aggr.allowedOfDigests vm.hash vmIdx self.hash idx)

theorem run_allowed (H : Oracle) :
    (allowedJob vmKey vmIdx selfKey idx).run H = allowed H vmKey vmIdx selfKey idx := by
  simp only [allowedJob, OracleComp.run_bind, run_address, OracleComp.run_pure, allowed]

theorem allowed_calls (H : Oracle) :
    calls H (allowedJob vmKey vmIdx selfKey idx) =
      calls H (addressJob vmKey) ++ calls H (addressJob selfKey) := by
  simp only [allowedJob, calls_bind, calls, List.append_nil]

def aggregateJob : Job ByteArray :=
  (allowedJob vmKey vmIdx selfKey idx).bind fun ids =>
    (addressJob ids).bind fun ai =>
      (addressJob statement).bind fun out =>
        .pure (_root_.MultiStark.serializeClaims #[Aiur.buildClaim idx
          (Aiur.packDigestWords ai ++ Aiur.packDigestWords out) #[]])

theorem run_aggregate (H : Oracle) :
    (aggregateJob vmKey vmIdx selfKey idx statement).run H =
      aggregateWire H (allowed H vmKey vmIdx selfKey idx) idx statement := by
  simp only [aggregateJob, OracleComp.run_bind, run_allowed, run_address, OracleComp.run_pure,
    aggregateWire]

/-- Each key is hashed once, then the 144-byte identity is a single root
leaf. The statement is hashed separately, even if some inputs coincide. -/
theorem aggregate_calls (H : Oracle) :
    let ids := allowed H vmKey vmIdx selfKey idx
    let x := leafInput ids 0 true
    calls H (aggregateJob vmKey vmIdx selfKey idx statement) =
      (calls H (addressJob vmKey) ++ calls H (addressJob selfKey)) ++
        ([(x, H x)] ++ calls H (addressJob statement)) := by
  have small : (allowed H vmKey vmIdx selfKey idx).size ≤ chunkSize := by
    rw [allowed_size]
    decide
  simp only [aggregateJob, calls_bind, calls, List.append_nil, run_allowed, allowed_calls,
    address_small_calls H _ small]

theorem bound_allowed :
    (allowedJob vmKey vmIdx selfKey idx).QueryBound (cost vmKey + cost selfKey) :=
  (bound_address _).bind fun _ =>
    (bound_address _).bind (m := 0) fun _ => OracleComp.queryBound_pure _ _

theorem allowed_footprint (H : Oracle) (vmKey : ByteArray) (vmIdx : Nat)
    (selfKey : ByteArray) (idx : Nat) :
    let log := calls H (allowedJob vmKey vmIdx selfKey idx)
    Covers H (fun G => allowed G vmKey vmIdx selfKey idx) log ∧
      log.length = cost vmKey + cost selfKey := by
  refine ⟨covers H _ (run_allowed vmKey vmIdx selfKey idx), ?_⟩
  rw [allowed_calls, List.length_append, (address_footprint H vmKey).2,
    (address_footprint H selfKey).2]

/-- The size of the identity is forced by the two full digest results
even before fixing the oracle. -/
theorem bound_aggregate :
    (aggregateJob vmKey vmIdx selfKey idx statement).QueryBound
      (cost vmKey + cost selfKey + 1 + cost statement) := by
  simp only [aggregateJob, allowedJob, addressJob, OracleComp.bind_assoc, OracleComp.pure_bind,
    Nat.add_assoc]
  refine OracleComp.QueryBound.bind
    (bound_tree vmKey 0 _ true _ (chunkCount_pos _) (Nat.le_succ _)) fun vm => ?_
  refine OracleComp.QueryBound.bind
    (bound_tree selfKey 0 _ true _ (chunkCount_pos _) (Nat.le_succ _)) fun self => ?_
  let ids := Aggr.allowedOfDigests vm.toBytes vmIdx self.toBytes idx
  have size : ids.size = 144 :=
    identity_size ⟨vm.toBytes⟩ ⟨self.toBytes⟩ _ _ vm.toBytes_size self.toBytes_size
  have one : cost ids = 1 := by
    rw [cost, size]
    decide
  have bound := bound_tree ids 0 _ true _ (chunkCount_pos ids.size) (Nat.le_succ _)
  unfold cost at one
  rw [one] at bound
  refine OracleComp.QueryBound.bind bound fun _ => ?_
  exact (bound_tree statement 0 _ true _ (chunkCount_pos _) (Nat.le_succ _)).bind (m := 0)
    fun _ => OracleComp.queryBound_pure _ _

theorem aggregate_footprint (H : Oracle) (vmKey : ByteArray) (vmIdx : Nat) (selfKey : ByteArray)
    (idx : Nat) (statement : ByteArray) :
    let log := calls H (aggregateJob vmKey vmIdx selfKey idx statement)
    Covers H (fun G => aggregateWire G (allowed G vmKey vmIdx selfKey idx) idx statement) log ∧
      log.length = cost vmKey + cost selfKey + 1 + cost statement := by
  refine ⟨covers H _ (run_aggregate vmKey vmIdx selfKey idx statement), ?_⟩
  rw [aggregate_calls]
  simp only [List.length_append, List.length_cons, List.length_nil, (address_footprint H vmKey).2,
    (address_footprint H selfKey).2, (address_footprint H statement).2, Nat.zero_add, Nat.add_assoc]

theorem aggregate_row (H : Oracle) :
    let ids := allowed H vmKey vmIdx selfKey idx
    let wire := aggregateWire H ids idx statement
    ∃ row : Array Goldilocks, row.size = 34 ∧ decodeClaims wire = some #[row] ∧
      wire = encodeClaims #[row] ∧ row.toList.map baseToFp =
        aggrClaimFp idx (packDigest (address H ids)) (packDigest (address H statement)) := by
  intro ids wire
  obtain ⟨row, read, words⟩ := aggregateWire_claim H ids idx statement
  have width := congrArg List.length words
  simp only [List.length_map, Array.length_toList, aggrClaimFp, List.length_cons,
    List.length_append, List.length_ofFn] at width
  exact ⟨row, width, read, encodeClaims_of_decodeClaims read, words⟩

private theorem agrees_both {G : Oracle} {a b : List Entry} (h : Agrees G (a ++ b)) :
    Agrees G a ∧ Agrees G b :=
  ⟨fun e mem => h e (List.mem_append.mpr (.inl mem)),
   fun e mem => h e (List.mem_append.mpr (.inr mem))⟩

/-- All four addresses are reproduced, including the identity address
whose input depends on both preceding key results. -/
theorem aggregate_addresses (H : Oracle) :
    Covers H (fun G =>
      let ids := allowed G vmKey vmIdx selfKey idx
      (address G vmKey, address G selfKey, ids, address G ids, address G statement))
      (calls H (aggregateJob vmKey vmIdx selfKey idx statement)) := by
  refine ⟨valid H _, fun G h => ?_⟩
  simp only [aggregateJob, calls_bind, calls, List.append_nil, run_allowed] at h
  obtain ⟨keys, tail⟩ := agrees_both h
  obtain ⟨ident, out⟩ := agrees_both tail
  have same := (allowed_footprint H vmKey vmIdx selfKey idx).1.2 G keys
  rw [allowed_calls] at keys
  obtain ⟨vm, self⟩ := agrees_both keys
  simp only [same, (address_footprint H vmKey).1.2 G vm, (address_footprint H selfKey).1.2 G self,
    (address_footprint H (allowed H vmKey vmIdx selfKey idx)).1.2 G ident,
    (address_footprint H statement).1.2 G out]

theorem aggregate_disjoint (H : Oracle) (d : Blake2bDomain) (msg : ByteArray) :
    ∀ e ∈ calls H (aggregateJob vmKey vmIdx selfKey idx statement), e.1 ≠ query d msg := by
  intro e mem
  simp only [aggregateJob, calls_bind, calls, List.append_nil, allowed_calls, List.mem_append] at mem
  rcases mem with (vm | self) | ident | out
  · exact address_disjoint H _ d msg _ vm
  · exact address_disjoint H _ d msg _ self
  · exact address_disjoint H _ d msg _ ident
  · exact address_disjoint H _ d msg _ out

/-- A v7 VM row cannot decode under the old eight-word layout. -/
theorem no_legacy_vm (H : Oracle) (idx : Nat) (c : Ix.Claim) (oldIdx : Nat)
    (d : Ix.Cert.IxVMBridge.Digest8) :
    ¬Ix.Cert.IxVMBridge.ClaimsFor8 oldIdx d (vmWire H idx c) :=
  fun legacy => Ix.Cert.IxVMBridge.claimsFor8_disjoint_claimsFor legacy (vmWire_claim H idx c)

/-- Equality of VM wires forces equality of all 64 digest bytes, even
when the records came from different tables or different entry indices. -/
theorem vm_wire_digest {G H : Oracle} {i j : Nat} {a b : Ix.Claim}
    (same : vmWire G i a = vmWire H j b) :
    address G (Ix.Claim.ser a) = address H (Ix.Claim.ser b) := by
  obtain ⟨ra, left, ma⟩ := vmWire_claim G i a
  obtain ⟨rb, right, mb⟩ := vmWire_claim H j b
  rw [same, right] at left
  have rows : rb = ra := by simpa using left
  subst rb
  apply IxVM.Refinement.packDigest_inj (address_size _ _) (address_size _ _)
  apply List.ofFn_injective
  exact (List.cons.inj (List.cons.inj (ma.symm.trans mb)).2).2

/-- Both digest positions are recoverable individually. This concludes
equality of addresses, without presuming equal preimages. -/
theorem aggregate_wire_digests {G H : Oracle} {i j : Nat} {a b x y : ByteArray}
    (same : aggregateWire G a i x = aggregateWire H b j y) :
    address G a = address H b ∧ address G x = address H y := by
  obtain ⟨ra, left, ma⟩ := aggregateWire_claim G a i x
  obtain ⟨rb, right, mb⟩ := aggregateWire_claim H b j y
  rw [same, right] at left
  have rows : rb = ra := by simpa using left
  subst rb
  have both := (List.cons.inj (List.cons.inj (ma.symm.trans mb)).2).2
  obtain ⟨first, last⟩ := List.append_inj both (by rw [List.length_ofFn, List.length_ofFn])
  exact ⟨IxVM.Refinement.packDigest_inj (address_size _ _) (address_size _ _)
      (List.ofFn_injective first),
    IxVM.Refinement.packDigest_inj (address_size _ _) (address_size _ _)
      (List.ofFn_injective last)⟩

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.address_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms address_footprint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.address_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms address_disjoint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.address_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms address_root

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.vm_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vm_footprint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.vm_address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vm_address

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.vm_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vm_disjoint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.vm_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vm_row

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregate_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregate_calls

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.allowed_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms allowed_footprint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.bound_aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_aggregate

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregate_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregate_footprint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregate_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregate_row

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregate_addresses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregate_addresses

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregate_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregate_disjoint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.no_legacy_vm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_legacy_vm

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.vm_wire_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vm_wire_digest

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregate_wire_digests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregate_wire_digests

end Ix.Cert.Whir.SingleDigest.Footprint.Host
