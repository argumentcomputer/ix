import IxCCAiur.IxVM.ShardReplay

/-! # Binding the coherence replay to public claims and actual verifier parameters

Each frame pairs the exact verifier input with the caller's claim bytes.
The gate decodes each claim, checks its digest and scope, runs the verifier,
and checks every assumed batch against its checked predecessors.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ShardCoherence
universe u

open Ix.Kernel Wire WireLift IxonWire ClaimVerify PartitionGlue

abbrev Frame := VerifyParams × ByteArray

private def bytesOk : ByteList → Bool
  | .nil => true
  | .cons b rest => if b < 256 then bytesOk rest else false

private theorem bytesOk_iff (bs : ByteList) : bytesOk bs = true ↔ ByteListOk bs := by
  induction bs with
  | nil => simp [bytesOk, ByteListOk]
  | cons b rest ih => by_cases h : b < 256 <;> simp [bytesOk, ByteListOk, h, ih]

private def valid (p : VerifyParams) : Bool :=
  bytesOk p.claim && p.consts.all (fun kv => bytesOk kv.2) &&
    p.blobs.all (fun kv => bytesOk kv.2) && p.roles.all (fun kv => bytesOk kv.2) &&
    p.trees.all (fun kv => bytesOk kv.2) && p.advice.all (fun kv => bytesOk kv.2)

private theorem valid_iff (p : VerifyParams) : valid p = true ↔ ParamsByteListOk p := by
  simp only [valid, ParamsByteListOk, List.all_eq_true, Bool.and_eq_true, bytesOk_iff, and_assoc]

private def accepted (p : VerifyParams) (claim : ByteArray) : Bool :=
  let d := digestWordsOfAddress (Address.blake3Pure claim)
  valid p && decide (byteArrayOfByteList p.claim = claim) &&
    (IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 == 1)

private theorem accepted_spec {p : VerifyParams} {claim : ByteArray}
    (h : accepted p claim = true) :
    let d := digestWordsOfAddress (Address.blake3Pure claim)
    ParamsByteListOk p ∧ byteArrayOfByteList p.claim = claim ∧
      IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 := by
  simpa only [accepted, Bool.and_eq_true, valid_iff, decide_eq_true_eq, beq_iff_eq, and_assoc] using h

private def bindingOk (bytes : ByteArray) (b : Address) : Bool :=
  match Ix.Claim.de bytes with
  | .ok (.binding spec a) => decide (spec = addressOfDigestWords specDigestWords ∧ a = b)
  | _ => false

private theorem bindingOk_spec {bytes : ByteArray} {b : Address}
    (h : bindingOk bytes b = true) :
    Ix.Claim.de bytes = .ok (.binding (addressOfDigestWords specDigestWords) b) := by
  unfold bindingOk at h
  split at h
  · obtain ⟨rfl, rfl⟩ := of_decide_eq_true h
    assumption
  · contradiction

private def scope (b : Address) : Ix.Claim → Bool
  | .check ctx _ _ => decide (ctx.spec = addressOfDigestWords specDigestWords ∧ ctx.binding = b)
  | .checkEnv ctx _ _ => decide (ctx.spec = addressOfDigestWords specDigestWords ∧
      ctx.literalClass = false ∧ ctx.binding = b)
  | _ => false

private theorem scope_iff (b : Address) (c : Ix.Claim) :
    scope b c = true ↔ ShardClaimInScope b c := by
  cases c <;> simp [scope, ShardClaimInScope]

private def verifyShards (b : Address) : List Frame → Option (List ShardLeafInput)
  | [] => some []
  | (p, raw) :: frames =>
    match Ix.Claim.de raw with
    | .error _ => none
    | .ok c =>
      if scope b c && accepted p raw then
        match verifyShards b frames with
        | none => none
        | some ss => some (⟨p, raw, c⟩ :: ss)
      else none

private theorem verifyShards_spec {b : Address} {frames : List Frame} {ss : List ShardLeafInput}
    (h : verifyShards b frames = some ss) :
    ss.map (fun s => (s.params, s.claimBytes)) = frames ∧
      ∀ s ∈ ss, byteArrayOfByteList s.params.claim = s.claimBytes ∧
        ParamsByteListOk s.params ∧ Ix.Claim.de s.claimBytes = .ok s.claim ∧
        ShardClaimInScope b s.claim ∧
        let d := digestWordsOfAddress (Address.blake3Pure s.claimBytes)
        IxCCAiur.IxVM.verify s.params d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 := by
  induction frames generalizing ss with
  | nil => cases h; exact ⟨rfl, fun s hm => nomatch hm⟩
  | cons pair rest ih =>
    obtain ⟨p, raw⟩ := pair
    rw [verifyShards] at h
    split at h
    · contradiction
    rename_i claim decoded
    split at h
    · rename_i checked
      split at h
      · contradiction
      rename_i tail more
      cases h
      obtain ⟨eq, htail⟩ := ih more
      refine ⟨by simp only [List.map_cons, eq], ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · obtain ⟨inscope, verified⟩ := (Bool.and_eq_true _ _).mp checked
        obtain ⟨ok, same, run⟩ := accepted_spec verified
        exact ⟨same, ok, decoded, (scope_iff ..).mp inscope, run⟩
      · exact htail s hs
    · contradiction

/-- Verify an ordered list of typing frames over the supplied binding.
The result exposes precisely which claims, in order, were checked. -/
def verifyFrames (p : VerifyParams) (binding : ByteArray) (b : Address)
    (frames : List Frame) : Option (List ShardLeafInput) :=
  if bindingOk binding b && accepted p binding then
    match verifyShards b frames with
    | none => none
    | some ss => if check p b ss then some ss else none
  else none

theorem verifyFrames_spec {p : VerifyParams} {binding : ByteArray} {b : Address}
    {frames : List Frame} {ss : List ShardLeafInput}
    (h : verifyFrames p binding b frames = some ss) :
    byteArrayOfByteList p.claim = binding ∧
    ss.map (fun s => (s.params, s.claimBytes)) = frames ∧
    (∀ s ∈ ss, byteArrayOfByteList s.params.claim = s.claimBytes) ∧
    VerifiedPartition p binding b ss ∧ PartitionMove1Closed p b ss := by
  unfold verifyFrames at h
  split at h
  · rename_i bind
    split at h
    · contradiction
    rename_i shards verified
    split at h
    · rename_i checked
      cases h
      obtain ⟨shape, leaf⟩ := (Bool.and_eq_true _ _).mp bind
      obtain ⟨ok, same, run⟩ := accepted_spec leaf
      obtain ⟨eq, hss⟩ := verifyShards_spec verified
      exact ⟨same, eq, fun s hs => (hss s hs).1, ⟨ok, bindingOk_spec shape, run,
        fun s hs => (hss s hs).2⟩, check_sound checked⟩
    · contradiction
  · contradiction

/-- The checked partition admits a common model and retains every seed
at its authenticated address, unless two actual hashed inputs collide. -/
theorem verifyFrames_sound (V : Type u) [SetTheory V]
    {p : VerifyParams} {binding : ByteArray} {b : Address}
    {frames : List Frame} {ss : List ShardLeafInput}
    (h : verifyFrames p binding b frames = some ss) :
    ActuallyHashedCollision p binding b frames ∨
    ∃ rt X, Nonempty (Model V X) ∧ Consistent X ∧
      (∀ c ∈ X.consts, c.toConstantVal.type = .const emptyName [] → False) ∧
      ∀ j : Fin ss.length, ∃ st seeds res,
        ShardPreparedAt rt b ss[j] st seeds res ∧ EnvExtCoherent res.2 X ∧
        ∀ a ∈ seeds, ConditionalSound.SeedStoredInEnv rt blake3PureWords st X a ∧
          SeedSingletonByteTied rt st ss[j].params X a := by
  obtain ⟨_, framesEq, _, validPart, closed⟩ := verifyFrames_spec h
  rcases gluePartition_move1_sound.{u, u} V validPart closed with col |
    ⟨rt, _, _, _, _, _, X, _, _, _, _, _, _, _, _, _, models, consistent, noEmpty, _, _, coherent, _, hs⟩
  · exact .inl (framesEq ▸ col)
  · have m := models V
    exact .inr ⟨rt, X, m, consistent, noEmpty, fun j =>
      ⟨_, _, _, (hs j).1, coherent j, (hs j).2⟩⟩

end IxCCAiur.IxVM.ShardCoherence

#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.verifyFrames_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.verifyFrames_sound [propext, Classical.choice, Quot.sound]
