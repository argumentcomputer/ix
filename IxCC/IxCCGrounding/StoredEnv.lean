import IxCC.Ground.StoredEnvB
import IxCK.Kernel.Model.Open.Tables
import IxCK.Kernel.Verify.Level
import IxCK.Kernel.Rules.TransportKit

/-! # `storedEnvB` is sound: it gives `StoredEnv` -/

namespace IxCC.Grounding

open Ix.Kernel Ix.Kernel.Open

theorem mem_of_find {env : KEnv} {n : Key .anon} {ci : ConstantInfo .anon}
    (h : env.find? n = some ci) : ci ∈ env.consts :=
  List.mem_of_find?_eq_some h

theorem name_of_find {env : KEnv} {n : Key .anon} {ci : ConstantInfo .anon}
    (h : env.find? n = some ci) : ci.name = n := by
  have := List.find?_some h
  simpa using this

theorem storedClosedB_sound {env : KEnv} (h : storedClosedB env = true) : StoredClosed env := by
  intro c hc
  have hc' := List.all_eq_true.mp h c hc
  simp only [closedAtB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc'
  refine ⟨⟨h1, h2⟩, fun cv v hint he => ?_, fun cv mI rP rules he r hr => ?_⟩
  · subst he
    simpa [Bool.and_eq_true] using h3
  · subst he
    have := List.all_eq_true.mp h3 r hr
    simpa [Bool.and_eq_true] using this

theorem storedAritiesB_sound {env : KEnv} (h : storedAritiesB env = true) : StoredArities env := by
  refine ⟨fun T cvT caps hT => ?_, fun r cv mI rP rules hr rl hrl hfire => ?_⟩
  · have := List.all_eq_true.mp h _ (mem_of_find hT)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    obtain ⟨hu, he⟩ := this
    exact ⟨fun h1 => hu.resolve_left (by simp [h1]), fun h1 => he.resolve_left (by simp [h1])⟩
  · have := List.all_eq_true.mp h _ (mem_of_find hr)
    have := List.all_eq_true.mp this rl hrl
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    exact this.resolve_left hfire

theorem towerO5B_sound {entry : ProjEntry .anon} (h : towerO5B entry = true) :
    Ix.Kernel.Model.TowerO5 entry := by
  intro hne ψ h0
  simp only [towerO5B, Bool.or_eq_true] at h
  rcases h with h | h
  · simp [h] at hne
  · have := Level.leq_sound (beq_iff_eq.mp h) ψ
    omega

theorem storedEtaRulesB_sound {env : KEnv} (h : storedEtaRulesB env = true) :
    StoredEtaRules env := by
  intro recName cv mI rP rules rl hr hrl he cvj cnP cnF hc T us₀ cvT caps hp hT
  have := List.all_eq_true.mp h _ (mem_of_find hr)
  have := List.all_eq_true.mp this rl hrl
  simp only [he, Bool.not_true, Bool.false_or, hc, hp, hT] at this
  exact beq_iff_eq.mp this

/-- A reachable table entry is an entry `entryOkB` checked. -/
theorem entryOk_of_findProj {env : KEnv} (h : storedTablesB env = true) {T : Key .anon} {i : Nat}
    {entry : ProjEntry .anon} (hP : env.findProj? T i = some entry) : entryOkB env T entry = true := by
  unfold Env.findProj? at hP
  split at hP
  · next tbl hf =>
    split at hP
    · next hi =>
      cases hP
      have hmem := mem_of_find hf
      have hname := name_of_find hf
      have := List.all_eq_true.mp h _ hmem
      have hT : tbl.structName = T := by
        simpa [ConstantInfo.name, ConstantInfo.toConstantVal, projTableName, auxKey] using hname
      subst hT
      simp only [ConstantInfo.name, ConstantInfo.toConstantVal, projTableName, auxKey, tableOwner?] at this
      exact List.all_eq_true.mp this i (List.mem_range.mpr hi)
    · cases hP
  · cases hP

theorem storedTablesB_sound {env : KEnv} (h : storedTablesB env = true) : StoredTables env := by
  intro T i entry hP
  have hE := entryOk_of_findProj h hP
  simp only [entryOkB, Bool.and_eq_true, beq_iff_eq] at hE
  obtain ⟨⟨⟨⟨⟨hsn, hO5⟩, hT⟩, hC⟩, -⟩, -⟩ := hE
  refine ⟨hsn, towerO5B_sound hO5, fun ci hci => ?_, fun cvC nP nF hci => ?_⟩
  · rw [hci] at hT
    cases ci <;> simp at hT
    next cvT capsT =>
      refine ⟨cvT, capsT, rfl, fun he => ?_⟩
      simp [he] at hT
      exact ⟨hT.1.1.1, hT.1.1.2, hT.1.2, hT.2⟩
  · rw [hci] at hC
    simp only [Bool.and_eq_true, beq_iff_eq] at hC
    obtain ⟨⟨⟨h1, h2⟩, h4⟩, h5⟩ := hC
    subst h1 h2
    split at h5
    · next bs r hs => exact ⟨rfl, rfl, h4, bs, by rw [hs, beq_iff_eq.mp h5]; rfl⟩
    · cases h5

theorem storedBodiesB_sound {env : KEnv} (h : storedTablesB env = true) : StoredBodies env := by
  intro T i entry hP
  have hE := entryOk_of_findProj h hP
  simp only [entryOkB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hE
  exact ⟨hE.1.2, hE.2⟩

theorem storedRulesB_sound {env : KEnv} (h : storedRulesB env = true) : StoredRules env := by
  intro r cv mI rP rules hr rl hrl hfire
  have := List.all_eq_true.mp h _ (mem_of_find hr)
  have := List.all_eq_true.mp this rl hrl
  have hfire' : (rl.fire == .inert) = false := by simpa using hfire
  simp only [hfire', Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨hle, hC⟩, hN⟩ := this
  refine ⟨hle, fun cvC nP nF hc => ?_, fun lvls pins hn => ?_⟩
  · rw [hc] at hC
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hC
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hC
    exact ⟨h1, h2, h3, fun hp => h4.resolve_left (· hp)⟩
  · rw [hn] at hN
    simp only [nestedShapeB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hN
    obtain ⟨⟨hlen, hpins⟩, hshape⟩ := hN
    refine ⟨hlen, fun pin hp => ?_, ?_⟩
    · simpa [Bool.and_eq_true] using hpins pin hp
    · split at hshape
      · next pre dom body bm hs =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hshape
        obtain ⟨hD, hA⟩ := hshape
        split at hD
        · next D lv hf => exact ⟨pre, dom, body, bm, D, hs, by rw [hf, beq_iff_eq.mp hD], hA⟩
        · cases hD
      · cases hshape

theorem storedEnvB_sound {env : KEnv} (h : storedEnvB env = true) : StoredEnv env := by
  simp only [storedEnvB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hc, ha⟩, ht⟩, he⟩, hr⟩ := h
  exact ⟨storedClosedB_sound hc, storedAritiesB_sound ha, storedTablesB_sound ht,
    storedEtaRulesB_sound he, storedBodiesB_sound ht, storedRulesB_sound hr⟩

/-- **`StoreClosed`, the premise of the indexed kernel's soundness**, from the same checks. -/
theorem storeClosed_of_storedEnvB {env : KEnv} (h : storedEnvB env = true) :
    Ix.Kernel.StoreClosed env := by
  have hse := storedEnvB_sound h
  refine ⟨fun hf => ?_, fun hf => ?_, fun hf rl hrl => ⟨?_, fun lvls pins hn p hp => ?_⟩,
    fun hP => (hse.bodies _ _ _ hP).1⟩
  · exact (hse.closed _ (mem_of_find hf)).1.1
  · exact ((hse.closed _ (mem_of_find hf)).2.1 _ _ _ rfl).1
  · exact ((hse.closed _ (mem_of_find hf)).2.2 _ _ _ _ rfl rl hrl).1
  · have hfire : rl.fire ≠ .inert := by rw [hn]; simp
    exact ((hse.rules _ _ _ _ _ hf rl hrl hfire).2.2 lvls pins hn).2.1 p hp |>.1


end IxCC.Grounding
