import Ix.Cert.IxVMBridge.Displayed
import IxVM_A_Refinement.Endpoint.ConsistencyCorollary
import IxVM_A_Refinement.StatementRel.StoreInhabit
import IxVM_A_Refinement.Assembly.TypingStore
import IxVM_A_Refinement.Claim.TopWalkTyping
import IxVM_A_Refinement.Claim.TopProj

/-! # The theorem at a displayed claim's target address

The walk and the semantic fold can use different stores. The caller reads
the target from a self-hashed view. Agreement on overlapping records, blobs
and the binding makes that reading the one kept by the fold. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace IxVM.Refinement.Endpoint

open IxVM.Consistency
open IxVM_A (F)
open Aiur.Generic.SourceSemantics (Call ObsFn)
open Ix.Kernel (RoleTable ConstantVal ConstantInfo Expr SetTheory)
open Ix.Kernel.SetTheory
open Ix.Cert.IxVMBridge (DisplayedConsumer)

private def outsideBasis (c : Ixon.Constant) : Bool :=
  match c.info with
  | .defn _ | .dPrj _ | .muts _ => true
  | _ => false

private theorem quotK_not_thm {cv : ConstantVal .anon} {v : Expr .anon}
    (h : ConstantInfo.thmInfo cv v ∈ Ix.Kernel.BasisKind.quotK.declsA) : False := by
  simp only [Ix.Kernel.BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · unfold Ix.Kernel.quotA at h; cases h
  · unfold Ix.Kernel.quotMkA at h; cases h
  · unfold Ix.Kernel.quotLiftA at h; cases h
  · unfold Ix.Kernel.quotIndA at h; cases h
  · unfold Ix.Kernel.quotSoundA at h; cases h

private theorem basisRoles_prelude :
    ∀ r ∈ TableInhabit.basisRoleOrder, r ∈ preludeRoles := by decide

private theorem addressOf_basis {t : RoleTable} (hpre : PreludePinned t)
    {r : Ix.Kernel.Role} (hr : r ∈ TableInhabit.basisRoleOrder) :
    t.addressOf? r = RoleVal.committedDefaultRoleTable.addressOf? r := by
  obtain ⟨b₀, t₀, hdef, hadm, hpin⟩ := hpre
  have ht₀ : t₀ = RoleVal.committedDefaultRoleTable :=
    RoleVal.admitBinding_committedDefault hdef hadm
  rw [hpin r (basisRoles_prelude r hr), ht₀]

private theorem theorem_read_shape {t : RoleTable} {E : Ixon.Env} {a : Address}
    {cv : ConstantVal .anon} {v : Expr .anon}
    (read : Reads t E a (.thmInfo cv v)) :
    ∃ c, recordOf E a = some c ∧ outsideBasis c = true := by
  obtain ⟨c, found, shape⟩ := read
  refine ⟨c, found, ?_⟩
  unfold outsideBasis
  cases h : c.info <;> rw [h] at shape
  case axio => obtain ⟨_, _, _, _, eq⟩ := shape; cases eq
  case quot =>
    obtain ⟨_, _, _, eq⟩ := shape
    exact (quotK_not_thm (List.mem_of_getElem? eq)).elim
  case iPrj => obtain ⟨_, _, _, _, _, _, _, eq⟩ := shape; cases eq
  case cPrj => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ := shape; cases eq
  case recr =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ := shape.2
    cases eq
  case rPrj =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ := shape
    cases eq

private theorem basisRows_exclude :
    TableInhabit.basisRoleOrder.all (fun r =>
      match RoleVal.committedDefaultRoleTable.addressOf? r with
      | some a => RoleVal.committedPreludeList.any (fun e => e.1 == a && !outsideBasis e.2)
      | none => false) = true := by decide +kernel

private theorem no_pin_at_loaded {V : View} {extra : List ByteArray}
    {callsA callsB : List (Call F)} {t : RoleTable} {R E : Ixon.Env}
    {envT env : Ix.Kernel.Env .anon} {a : Address} {c : Ixon.Constant} {ci : ConstantInfo .anon}
    (wf : t.wf = true) (shape : TableShape.{0} t (fun _ => True) R envT)
    (loaded : LoadedBy callsA E) (footprint : ∀ x ∈ committedFootprint, x ∈ extra)
    (noCol : ¬ GenuineCollision V extra (callsA ++ callsB))
    (record : recordOf E a = some c) (outside : outsideBasis c = true)
    (found : env.find? (keyOf t a) = some ci) : ¬ PinnedBasis ci := by
  rintro ⟨kind, mem⟩
  have names : TableInhabit.basisEnv.consts.map (·.name) =
      TableInhabit.basisRoleOrder.map Ix.Kernel.Key.role := rfl
  have hm : keyOf t a ∈ TableInhabit.basisEnv.consts.map (·.name) :=
    List.mem_map.mpr ⟨ci, TableInhabit.basisEnv_pins kind ci mem, Ix.Kernel.Semantics.Env.find?_name found⟩
  rw [names] at hm
  obtain ⟨r, hr, hk⟩ := List.mem_map.mp hm
  have ha := Core.addressOf_of_keyOf wf hk.symm
  have addr := (addressOf_basis shape.prelude hr).symm.trans ha
  have row := List.all_eq_true.mp basisRows_exclude r hr
  rw [addr] at row
  obtain ⟨e, he, ok⟩ := List.any_eq_true.mp row
  obtain ⟨atKey, notOutside⟩ := Bool.and_eq_true _ _ |>.mp ok
  have hp : (e.1, Ixon.serConstant e.2) ∈ committedRows := by
    rw [StoreInhabit.committedRows_eq]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hash : Address.blake3Pure (Ixon.serConstant e.2) = a :=
    (ClosedFacts.committedRows_hashed _ hp).trans (beq_iff_eq.mp atKey)
  obtain ⟨lc, hget, decode⟩ := Typing.recordOf_some record
  obtain ⟨hashed, address⟩ := loaded.1 a lc hget
  apply noCol
  refine .inl ⟨Ixon.serConstant e.2, lc.rawBytes,
    .inr (.inl (footprint _ (Typing.committedRows_footprint hp))),
    hashed_mono (fun _ h => List.mem_append_left _ h) hashed, ?_, address.trans hash.symm⟩
  intro eq
  rw [eq, (ClosedFacts.committedPrelude_rows e he).2] at decode
  cases decode
  simp [outside] at notOutside

/-- A seed that the caller reads as a block cannot disappear from the fold's store.
If it did, the fold would have kept the block itself as a single constant. -/
private theorem seed_at_fold {V : View} {extra : List ByteArray}
    {callsA callsB : List (Call F)} {t : RoleTable} {R E run : Ixon.Env}
    {envT env : Ix.Kernel.Env .anon} {binding seed target : Address}
    {seeds : List Address} {lim : Option Nat} {Top : Address → Prop} {rank : Address → Nat}
    (wf : t.wf = true) (shape : TableShape.{0} t (fun _ => True) R envT)
    (walk : Claim.TopWalkCore callsA binding t seeds run lim Top rank)
    (footprint : ∀ x ∈ committedFootprint, x ∈ extra)
    (noCol : ¬ GenuineCollision V extra (callsA ++ callsB))
    (agree : ∀ x c d, storeOver E R x = some c → recordOf V.env x = some d → c = d)
    (agreeRun : ∀ x c d, storeOver run R x = some c → recordOf V.env x = some d → c = d)
    (cover : ∀ x ∈ seeds, ∀ y, SeedConstant E x y →
      ∃ ci, env.find? (keyOf t y) = some ci ∧
        (PinnedBasis ci ∨ KeptIn t (storeOver E R) (blobOver E R) y ci))
    (mem : seed ∈ seeds) (covered : SeedConstant V.env seed target)
    (known : ∃ c, recordOf V.env target = some c ∧ outsideBasis c = true) :
    SeedConstant E seed target ∧ ∃ c, recordOf run target = some c ∧ outsideBasis c = true := by
  obtain ⟨c, hc, outside⟩ := known
  have root := walk.seedsTop seed mem
  obtain ⟨s, hs⟩ := walk.record seed root
  have transfer : ∀ x d, recordOf run x = some d → recordOf V.env x = some c → d = c :=
    fun x d hd => agreeRun x d c (by simp [storeOver, hd])
  rcases covered with ⟨rfl, solo⟩ | ⟨block, ms, i, m, blockRec, info, atIdx, loc⟩
  · refine ⟨.inl ⟨rfl, fun d ms hd => ?_⟩, s, hs, transfer _ _ hs hc ▸ outside⟩
    obtain rfl := agree _ d c (by simp [storeOver, hd]) hc
    exact solo d ms hc
  · have blockRun : recordOf run seed = some block := by
      rw [hs, agreeRun _ s block (by simp [storeOver, hs]) blockRec]
    have blockFold : recordOf E seed = some block := by
      cases h : recordOf E seed with
      | some d => rw [agree _ d block (by simp [storeOver, h]) blockRec]
      | none =>
        have single : SeedConstant E seed seed := .inl ⟨rfl, by simp [h]⟩
        obtain ⟨ci, found, pin | ⟨_, _, ⟨rec, hrec, reading⟩, _⟩⟩ := cover seed mem seed single
        · exact (no_pin_at_loaded wf shape walk.runStore.loaded footprint noCol blockRun
            (by simp [outsideBasis, info]) found pin).elim
        · have eq := agree _ rec block hrec blockRec
          rw [eq, info] at reading
          exact False.elim reading
    refine ⟨.inr ⟨block, ms, i, m, blockFold, info, atIdx, loc⟩, c, ?_, outside⟩
    obtain ⟨member, ctor⟩ := walk.members _ _ _ root blockRun info _ _ atIdx
    rcases loc with rfl | ⟨ind, j, hind, hj, rfl⟩
    · rw [member, transfer _ _ member hc]
    · have entry := ctor ind j hind hj
      rw [entry, transfer _ _ entry hc]

/-- The actual target record is hashed by the typing run. The fold stores
its theorem under the table key with the same universe parameters. Only
the annotated type is used in the model membership assertion. -/
def TheoremAt (V : View) (t : RoleTable) (callsA callsB : List (Call F))
    (binding : Address) (seeds : List Address) (seed target : Address)
    (cv : ConstantVal .anon) (proof : Expr .anon) : Prop :=
  ∃ (R E run : Ixon.Env) (envT env : Ix.Kernel.Env .anon) (lim : Option Nat)
      (Top : Address → Prop) (rank : Address → Nat) (lc : Ixon.LazyConstant)
      (stored : ConstantVal .anon) (body : Expr .anon),
    LoadedBy callsB R ∧ TableShape.{0} t (fun _ => True) R envT ∧
    Claim.TopWalkCore callsA binding t seeds run lim Top rank ∧
    V.env.consts.get? target = some lc ∧ Hashed callsA lc.rawBytes ∧
    Address.blake3Pure lc.rawBytes = target ∧
    LoadedBy callsA E ∧ SeedConstant E seed target ∧
    (env.consts.map (·.name)).Nodup ∧ (∀ ci ∈ envT.consts, ci ∈ env.consts) ∧
    (∀ ci ∈ (claimedEnv env).consts, (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (storeOver E R) (blobOver E R) a ci) ∧
    env.find? (keyOf t target) = some (.thmInfo stored body) ∧
    ReadsIn t (storeOver E R) (blobOver E R) target (.thmInfo cv proof) ∧
    stored.name = cv.name ∧ stored.levelParams = cv.levelParams ∧
    Annotates stored.type cv.type ∧ Annotates body proof ∧
    (∀ (W : Type) [SetTheory W], Nonempty (Ix.Kernel.Model W (claimedEnv env))) ∧
    ∀ (W : Type) [SetTheory W] (M : Ix.Kernel.Model W (claimedEnv env))
      (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → W),
      ∃ T, Ix.Kernel.Denotes M.cval (claimedEnv env) φ ρ stored.type T ∧
        M.cval cv.name φ ∈ˢ T

/-- The theorem consumer specialized to the typing trace and the binding
trace of one composed result. No second choice of observations is made. -/
theorem observed_theorem
    {spec : Address} {binding : Ix.Kernel.Admission.Binding} {c : Ix.Claim}
    {ctx : Ix.ClaimContext} {V : View} {t : RoleTable} {seeds : List Address}
    {seed target : Address} {cv : ConstantVal .anon} {proof : Expr .anon}
    {callsA callsB : List (Call F)} {valueA : Aiur.SourceValue F} {heapA : Aiur.Heap F}
    (evA : ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure c.ser))]
      [] valueA heapA callsA)
    (result :
      V.HashedCollision (c.ser :: (Ix.Claim.binding spec binding.address).ser :: committedFootprint)
        (callsA ++ callsB) ∨
      ComposedWith.{0} (fun t R envT => ConsistentReadOver.{0} callsA t R envT seeds)
        callsB binding.address)
    (wf : c.WF) (scope : InScopeTyping c)
    (context : c.context? = some ctx) (sameBinding : ctx.binding = binding.address)
    (selfHashed : SelfHashed V)
    (hasBinding : V.env.roleBinding = some ⟨binding.address, binding.bytes⟩)
    (admitted : Ix.Kernel.Admission.admitBinding Address.admissionHash binding = .ok t)
    (roots : ClaimSeeds c V seeds) (mem : seed ∈ seeds)
    (covered : SeedConstant V.env seed target) (read : Reads t V.env target (.thmInfo cv proof)) :
    let b := Ix.Claim.binding spec binding.address
    GenuineCollision V (c.ser :: b.ser :: committedFootprint) (callsA ++ callsB) ∨
      (Hashed callsB binding.bytes ∧ AllBound t ∧
        TheoremAt V t callsA callsB binding.address seeds seed target cv proof) := by
  intro b
  let extra := c.ser :: b.ser :: committedFootprint
  by_cases col : GenuineCollision V extra (callsA ++ callsB)
  · exact .inl col
  have noCol : ¬ V.HashedCollision extra (callsA ++ callsB) :=
    fun h => col (hashedCollision_genuine selfHashed h)
  obtain ⟨tb, t', R, envT, hashed, adm, allBound, loadB, shape, consistent⟩ :=
    result.resolve_left noCol
  obtain ⟨E, env, loadA, nodup, extendsT, provenance, cover, models⟩ := consistent
  obtain ⟨bytesEq, tableEq, agree, _, readings⟩ :=
    noCollision_agrees_with_view selfHashed col loadA loadB hashed adm hasBinding rfl admitted
  subst tb t'
  have roleWf := (Claim.admitBinding_inv admitted).2.2.2.2.2
  have ctxAdm : Ix.Kernel.Admission.admitBinding Address.admissionHash
      ⟨ctx.binding, binding.bytes⟩ = .ok t := by rw [sameBinding]; exact admitted
  have noWalkCol : ¬ V.HashedCollision (c.ser :: binding.bytes :: committedFootprint) callsA := by
    intro h
    refine noCol (hashedCollision_mono ?_ (fun _ h => List.mem_append_left _ h) h)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl List.mem_cons_self
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr (hashed_mono (fun _ h => List.mem_append_right _ h) hashed)
    · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  obtain ⟨lim, run, Top, rank, walk⟩ :=
    (Claim.claimPhase_typing_walk evA (Ix.Claim.de_ser _ wf) rfl scope roots context ctxAdm).resolve_left
      noWalkCol
  rw [sameBinding] at walk
  obtain ⟨_, _, runAgree, _, _⟩ :=
    noCollision_agrees_with_view selfHashed col walk.runStore.loaded loadB hashed adm hasBinding rfl admitted
  have footprint : ∀ x ∈ committedFootprint, x ∈ extra :=
    fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  obtain ⟨seedHere, record, inRun, outside⟩ :=
    seed_at_fold roleWf shape walk footprint col agree runAgree cover mem covered (theorem_read_shape read)
  obtain ⟨ci, lookup, pin | ⟨_, raw, storedRead, stored⟩⟩ := cover seed mem target seedHere
  · exact (no_pin_at_loaded roleWf shape walk.runStore.loaded footprint col inRun outside lookup pin).elim
  have rawEq : raw = .thmInfo cv proof := by
    rcases readings target raw _ storedRead read with eq | ⟨_, _, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩
    · exact eq
    · cases eq
    · cases eq
  subst raw
  obtain ⟨_, callerRecord, _⟩ := theorem_read_shape read
  obtain ⟨lc, atView, _⟩ := Typing.recordOf_some callerRecord
  obtain ⟨loaded, atRun, _⟩ := Typing.recordOf_some inRun
  obtain ⟨recordHash, address⟩ := walk.runStore.loaded.1 _ _ atRun
  have viewHash := selfHashed.1 _ _ atView
  have sameBytes : loaded.rawBytes = lc.rawBytes := by
    by_contra ne
    exact col (.inl ⟨lc.rawBytes, loaded.rawBytes,
      .inl (.inl ⟨lc, viewHash.symm ▸ atView, rfl⟩),
      hashed_mono (fun _ h => List.mem_append_left _ h) recordHash, ne, address.trans viewHash.symm⟩)
  obtain ⟨val, body⟩ := stored
  cases ci <;> try exact False.elim body
  rename_i cv' v'
  obtain ⟨name, levels, typ⟩ := val
  change cv'.name = cv.name at name
  refine .inr ⟨hashed, allBound, R, E, run, envT, env, lim, Top, rank, lc, cv', v',
    loadB, shape, walk, atView, sameBytes ▸ recordHash, viewHash, loadA, seedHere, nodup,
    extendsT, provenance, lookup, storedRead, name, levels, typ, body, models, ?_⟩
  intro W _ M φ ρ
  rw [← name]
  exact M.mem _ (seed_claimed lookup).1 φ ρ

/-- For either a direct target, a projected theorem, or a member of a
block seed, the two displayed claims cover the caller's theorem reading.
The collision alternative compares the actual calls with the caller's
view, both displayed serializations and the committed prelude. -/
theorem displayedConsumer_theorem
    {spec : Address} {binding : Ix.Kernel.Admission.Binding} {c : Ix.Claim}
    {ctx : Ix.ClaimContext} {V : View} {t : RoleTable} {seeds : List Address}
    {seed target : Address} {cv : ConstantVal .anon} {proof : Expr .anon}
    (consumer : DisplayedConsumer spec binding.address c)
    (wf : c.WF) (scope : InScopeTyping c)
    (context : c.context? = some ctx) (sameBinding : ctx.binding = binding.address)
    (selfHashed : SelfHashed V)
    (hasBinding : V.env.roleBinding = some ⟨binding.address, binding.bytes⟩)
    (admitted : Ix.Kernel.Admission.admitBinding Address.admissionHash binding = .ok t)
    (roots : ClaimSeeds c V seeds) (mem : seed ∈ seeds)
    (covered : SeedConstant V.env seed target) (read : Reads t V.env target (.thmInfo cv proof)) :
    let b := Ix.Claim.binding spec binding.address
    ∃ valueB heapB callsB,
      ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure b.ser))]
        [] valueB heapB callsB ∧
      ∃ valueA heapA callsA,
        ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure c.ser))]
          [] valueA heapA callsA ∧
        (GenuineCollision V (c.ser :: b.ser :: committedFootprint) (callsA ++ callsB) ∨
          (Hashed callsB binding.bytes ∧ AllBound t ∧
            TheoremAt V t callsA callsB binding.address seeds seed target cv proof)) := by
  intro b
  obtain ⟨vb, hb, callsB, evB, va, ha, callsA, evA, result⟩ := consumer
  refine ⟨vb, hb, callsB, evB, va, ha, callsA, evA, ?_⟩
  exact observed_theorem evA (result V seeds roots) wf scope context sameBinding selfHashed
    hasBinding admitted roots mem covered read

end IxVM.Refinement.Endpoint

#guard_kernel_axioms IxVM.Refinement.Endpoint.displayedConsumer_theorem [propext, Classical.choice, Quot.sound]
