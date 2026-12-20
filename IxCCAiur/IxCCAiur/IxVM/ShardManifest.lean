import IxCCAiur.IxVM.ShardFrames
import Std.Data.HashSet.Lemmas

/-! # Authenticated CheckEnv subject coverage

The public root supplies a serialized subject tree. Each shard contributes
its own authenticated seed list in execution order. Assumption trees can
name only subjects of earlier shards. The two resulting subject lists must
be duplicate-free permutations of the environment's claimable addresses.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ShardCoherence
universe u

open Ix.Kernel Wire WireLift IxonWire ClaimVerify PartitionGlue VerifySemantics

private local instance : LawfulBEq DigestWords where
  rfl := by intro x; cases x; simp [BEq.beq, instBEqDigestWords.beq]
  eq_of_beq := by
    intro x y
    cases x; cases y
    simp [BEq.beq, instBEqDigestWords.beq]

private local instance : Hashable DigestWords where
  hash d := hash (d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7)

private abbrev Seen := Std.HashSet DigestWords

private def addUnique (seen : Seen) : List DigestWords → Option Seen
  | [] => some seen
  | a :: rest => if seen.contains a then none else addUnique (seen.insert a) rest

private theorem addUnique_spec {xs : List DigestWords} {seen out : Seen}
    (h : addUnique seen xs = some out) :
    xs.Nodup ∧ (∀ a ∈ xs, a ∉ seen) ∧ (∀ a, a ∈ out ↔ a ∈ xs ∨ a ∈ seen) := by
  induction xs generalizing seen with
  | nil => cases h; simp
  | cons a xs ih =>
    rw [addUnique] at h
    split at h
    · contradiction
    rename_i fresh
    obtain ⟨nd, disjoint, mem⟩ := ih h
    simp only [Std.HashSet.mem_insert, beq_iff_eq, not_or] at disjoint
    refine ⟨List.nodup_cons.mpr ⟨fun ha => (disjoint a ha).1 rfl, nd⟩, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact fun hmem => fresh (Std.HashSet.contains_iff_mem.mpr hmem)
      · exact (disjoint x hx).2
    · intro x
      rw [mem, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
      simp [eq_comm, or_assoc, or_left_comm]

private def sameSubjects (xs ys : List DigestWords) : Bool :=
  match addUnique ∅ xs, addUnique ∅ ys with
  | some sx, some sy => xs.all sy.contains && ys.all sx.contains
  | _, _ => false

private theorem sameSubjects_spec {xs ys : List DigestWords}
    (h : sameSubjects xs ys = true) :
    xs.Nodup ∧ ys.Nodup ∧ xs.Perm ys := by
  unfold sameSubjects at h
  split at h
  · rename_i sx sy ex ey
    obtain ⟨nx, _, mx⟩ := addUnique_spec ex
    obtain ⟨ny, _, my⟩ := addUnique_spec ey
    refine ⟨nx, ny, (List.perm_ext_iff_of_nodup nx ny).mpr ?_⟩
    simp only [Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_iff_mem, mx, my,
      Std.HashSet.not_mem_empty, or_false] at h
    exact fun a => ⟨h.1 a, h.2 a⟩
  · contradiction

private def contextEq (a b : Ix.ClaimContext) : Bool :=
  decide (a.spec = b.spec ∧ a.binding = b.binding ∧ a.axioms = b.axioms ∧
    a.bindingAssumed = b.bindingAssumed ∧ a.literalClass = b.literalClass)

private theorem contextEq_iff {a b : Ix.ClaimContext} : contextEq a b = true ↔ a = b := by
  cases a; cases b
  simp [contextEq]

private def ready (seen : Seen) (p : VerifyParams) : Option Address → Bool
  | none => true
  | some a =>
    let tree := loadAssumptionTreeStore p.index (digestWordsOfAddress a)
    tree.ok && (digestWordsListToList tree.leaves).all seen.contains

def Discharged (prior : List DigestWords) (p : VerifyParams) : Option Address → Prop
  | none => True
  | some a => ∃ leaves, AuthATreeIn p (digestWordsOfAddress a) leaves ∧ leaves ⊆ prior

private theorem ready_spec {seen : Seen} {prior : List DigestWords} {p : VerifyParams}
    {asm : Option Address} (mem : ∀ a, a ∈ seen ↔ a ∈ prior) (h : ready seen p asm = true) :
    Discharged prior p asm := by
  cases asm with
  | none => trivial
  | some a =>
    simp only [ready, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_iff_mem, mem] at h
    exact ⟨_, loadAssumptionTreeStore_sound rfl h.1, fun _ ha => h.2 _ ha⟩

/-- A shard's public typing context is common across the manifest.
Every assumed leaf is backed by a strictly earlier owner. -/
inductive Ordered (ctx : Ix.ClaimContext) :
    List DigestWords → List ShardLeafInput → List DigestWords → Prop where
  | nil (prior) : Ordered ctx prior [] []
  | cons {prior} {s : ShardLeafInput} {tail root asm seeds rest}
      (claim : s.claim = .checkEnv ctx root asm)
      (discharged : Discharged prior s.params asm)
      (read : shardSeedsOf s.params s.claim = some seeds)
      (next : Ordered ctx (seeds ++ prior) tail rest) :
      Ordered ctx prior (s :: tail) (seeds ++ rest)

theorem Ordered.owner {ctx prior ss xs} (h : Ordered ctx prior ss xs) {a : DigestWords}
    (ha : a ∈ xs) : ∃ s ∈ ss, ∃ seeds, shardSeedsOf s.params s.claim = some seeds ∧ a ∈ seeds := by
  induction h with
  | nil => contradiction
  | cons _ _ read _ ih =>
    rcases List.mem_append.mp ha with here | later
    · exact ⟨_, List.mem_cons_self, _, read, here⟩
    · obtain ⟨s, hs, rest⟩ := ih later
      exact ⟨s, List.mem_cons_of_mem _ hs, rest⟩

theorem Ordered.context {ctx prior ss xs} (h : Ordered ctx prior ss xs)
    {s : ShardLeafInput} (hs : s ∈ ss) :
    ∃ root asm, s.claim = .checkEnv ctx root asm := by
  induction h with
  | nil => contradiction
  | cons claim _ _ _ ih =>
    rcases List.mem_cons.mp hs with rfl | inside
    · exact ⟨_, _, claim⟩
    · exact ih inside

private def collect (ctx : Ix.ClaimContext) : Seen → List ShardLeafInput → Option (List DigestWords)
  | _, [] => some []
  | seen, s :: ss =>
    match s.claim with
    | .checkEnv other _ asm =>
      if contextEq other ctx && ready seen s.params asm then
        match shardSeedsOf s.params s.claim with
        | none => none
        | some seeds =>
          match addUnique seen seeds with
          | none => none
          | some added =>
            match collect ctx added ss with
            | some rest => some (seeds ++ rest)
            | none => none
      else none
    | _ => none

private theorem collect_spec {ctx : Ix.ClaimContext} {seen : Seen} {prior xs : List DigestWords}
    {ss : List ShardLeafInput} (mem : ∀ a, a ∈ seen ↔ a ∈ prior)
    (h : collect ctx seen ss = some xs) : Ordered ctx prior ss xs := by
  induction ss generalizing seen prior xs with
  | nil => cases h; exact .nil _
  | cons s ss ih =>
    rw [collect] at h
    split at h
    · rename_i c root asm claim
      split at h
      · rename_i checks
        obtain ⟨eq, readyNow⟩ := (Bool.and_eq_true _ _).mp checks
        cases contextEq_iff.mp eq
        split at h
        · contradiction
        rename_i seeds read
        split at h
        · contradiction
        rename_i added updated
        split at h
        · rename_i rest next
          cases h
          refine .cons claim (ready_spec mem readyNow) read (ih ?_ next)
          intro a
          rw [(addUnique_spec updated).2.2, mem, List.mem_append]
        · contradiction
      · contradiction
    · contradiction

/-- Public aggregate input. The shard policy may allow an assumed binding
only because the Binding run is checked separately. -/
structure Manifest where
  ctx : Ix.ClaimContext
  root : Address
  claim : ByteArray
  tree : ByteArray
  expected : List Address
  assumeBinding : Bool

def Manifest.shardCtx (m : Manifest) : Ix.ClaimContext :=
  { m.ctx with bindingAssumed := m.assumeBinding }

def Manifest.subjectFrame (m : Manifest) : VerifyParams :=
  { claim := byteListOfByteArray m.claim
    trees := [(digestWordsOfAddress m.root, byteListOfByteArray m.tree)] }

private def rootOk (m : Manifest) : Bool :=
  match Ix.Claim.de m.claim with
  | .ok (.checkEnv ctx root none) =>
    contextEq ctx m.ctx && decide (root = m.root ∧ root.hash.size = 32 ∧
      ctx.spec = addressOfDigestWords specDigestWords ∧ ctx.bindingAssumed = false ∧
      ctx.literalClass = false)
  | _ => false

def checkManifest (m : Manifest) (ss : List ShardLeafInput) : Bool :=
  let root := loadAssumptionTreeStore m.subjectFrame.index (digestWordsOfAddress m.root)
  let leaves := digestWordsListToList root.leaves
  if rootOk m && root.ok && !leaves.isEmpty &&
      m.expected.all (fun a => a.hash.size == 32) &&
      sameSubjects leaves (m.expected.map digestWordsOfAddress) then
    match collect m.shardCtx ∅ ss with
    | some xs => sameSubjects xs leaves
    | none => false
  else false

structure Covers (m : Manifest) (ss : List ShardLeafInput) : Prop where
  decoded : Ix.Claim.de m.claim = .ok (.checkEnv m.ctx m.root none)
  width : m.root.hash.size = 32
  spec : m.ctx.spec = addressOfDigestWords specDigestWords
  binding : m.ctx.bindingAssumed = false
  literal : m.ctx.literalClass = false
  addresses : ∀ a ∈ m.expected, a.hash.size = 32
  subjects : ∃ leaves xs, AuthATreeIn m.subjectFrame (digestWordsOfAddress m.root) leaves ∧
    leaves ≠ [] ∧ leaves.Nodup ∧ leaves.Perm (m.expected.map digestWordsOfAddress) ∧
    Ordered m.shardCtx [] ss xs ∧ xs.Nodup ∧ xs.Perm leaves

theorem checkManifest_sound {m : Manifest} {ss : List ShardLeafInput}
    (h : checkManifest m ss = true) : Covers m ss := by
  unfold checkManifest at h
  dsimp only at h
  split at h
  · rename_i conditions
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      beq_iff_eq] at conditions
    obtain ⟨⟨⟨⟨parsed, ok⟩, ne⟩, widths⟩, exactSet⟩ := conditions
    split at h
    · rename_i xs collected
      obtain ⟨nd, _, perm⟩ := sameSubjects_spec exactSet
      obtain ⟨unique, _, same⟩ := sameSubjects_spec h
      unfold rootOk at parsed
      split at parsed
      · rename_i ctx root read
        obtain ⟨context, policy⟩ := (Bool.and_eq_true _ _).mp parsed
        have eq := contextEq_iff.mp context
        subst ctx
        obtain ⟨eq, width, spec, binding, literal⟩ := of_decide_eq_true policy
        subst root
        exact ⟨read, width, spec, binding, literal, widths, _, xs,
          loadAssumptionTreeStore_sound rfl ok,
          (by intro he; rw [he] at ne; contradiction), nd, perm,
          collect_spec (prior := []) (by simp) collected, unique, same⟩
      · contradiction
    · contradiction
  · contradiction

theorem Covers.owner {m : Manifest} {ss : List ShardLeafInput} (h : Covers m ss)
    {a : Address} (ha : a ∈ m.expected) :
    ∃ j : Fin ss.length, ∃ seeds, shardSeedsOf ss[j].params ss[j].claim = some seeds ∧
      digestWordsOfAddress a ∈ seeds := by
  obtain ⟨_, _, _, _, _, perm, order, _, same⟩ := h.subjects
  have hx := (same.trans perm).mem_iff.mpr (List.mem_map_of_mem (f := digestWordsOfAddress) ha)
  obtain ⟨s, hs, seeds, read, mem⟩ := order.owner hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hs
  exact ⟨j, seeds, read, mem⟩

/-- The binding and each leaf are verified on the exact same input on
which the manifest checks run. -/
def verifyManifest (m : Manifest) (p : VerifyParams) (binding : ByteArray) (frames : List Frame) :
    Option (List ShardLeafInput) :=
  match verifyFrames p binding m.ctx.binding frames with
  | none => none
  | some ss => if checkManifest m ss then some ss else none

theorem verifyManifest_spec {m : Manifest} {p : VerifyParams} {binding : ByteArray}
    {frames : List Frame} {ss : List ShardLeafInput}
    (h : verifyManifest m p binding frames = some ss) :
    verifyFrames p binding m.ctx.binding frames = some ss ∧ Covers m ss := by
  unfold verifyManifest at h
  split at h
  · contradiction
  split at h
  · cases h
    exact ⟨‹_›, checkManifest_sound ‹_›⟩
  · contradiction

theorem verifyManifest_sound (V : Type u) [SetTheory V]
    {m : Manifest} {p : VerifyParams} {binding : ByteArray} {frames : List Frame}
    {ss : List ShardLeafInput} (h : verifyManifest m p binding frames = some ss) :
    Covers m ss ∧ VerifiedPartition p binding m.ctx.binding ss ∧
    ss.map (fun s => (s.params, s.claimBytes)) = frames ∧
    (ActuallyHashedCollision p binding m.ctx.binding frames ∨
    ∃ rt X, Nonempty (Model V X) ∧ Consistent X ∧
      ∀ a ∈ m.expected, ∃ j : Fin ss.length, ∃ st seeds res,
        ShardPreparedAt rt m.ctx.binding ss[j] st seeds res ∧ EnvExtCoherent res.2 X ∧
        digestWordsOfAddress a ∈ seeds ∧
        ConditionalSound.SeedStoredInEnv rt blake3PureWords st X (digestWordsOfAddress a) ∧
        SeedSingletonByteTied rt st ss[j].params X (digestWordsOfAddress a)) := by
  obtain ⟨verified, covered⟩ := verifyManifest_spec h
  obtain ⟨_, order, _, part, _⟩ := verifyFrames_spec verified
  refine ⟨covered, part, order, ?_⟩
  rcases verifyFrames_sound V verified with collision | ⟨rt, X, model, cons, _, each⟩
  · exact .inl collision
  refine .inr ⟨rt, X, model, cons, ?_⟩
  intro a ha
  obtain ⟨j, expected, lookup, mem⟩ := covered.owner ha
  obtain ⟨st, seeds, res, actual, coherent, tied⟩ := each j
  have eq := actual.2.2.2.1
  cases Option.some.inj (lookup.symm.trans eq)
  exact ⟨j, st, _, res, actual, coherent, mem, tied _ mem⟩

end IxCCAiur.IxVM.ShardCoherence

#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.checkManifest_sound
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.verifyManifest_sound
  [propext, Classical.choice, Quot.sound]
