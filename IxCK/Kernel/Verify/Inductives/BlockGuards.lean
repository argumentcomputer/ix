module

public import IxCK.Kernel.Verify.EnvGuards

public section

/-!
# Environment guards across a block's install

The η-family invariant a block's install carries while its formers are
stored before their constructors (`EtaFamiliesClosedExceptL`, `BlockEtaInv`),
and the two distinctness facts the block's name checks yield: the kernel's
level-parameter distinctness test is `List.Nodup` (`nodup_of_levelParamNodup`),
and a list as long as a `Nodup` list it covers is `Nodup`
(`nodup_of_covering`).
-/

namespace Ix.Kernel

variable {md : Mode}

/-- The kernel's level-parameter distinctness check is `List.Nodup`'s. -/
theorem nodup_of_levelParamNodup :
    ∀ {ns : List LevelParam}, LevelParam.nodup ns = true → ns.Nodup
  | [], _ => List.nodup_nil
  | n :: ns, h => by
    simp only [LevelParam.nodup, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_of_levelParamNodup h.2⟩
    have := h.1
    simp [hm] at this

/-- **The pigeonhole**: a list as long as a `Nodup` list it covers is
itself `Nodup`. -/
theorem nodup_of_covering {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {L M : List α}, M.Nodup → M ⊆ L → L.length ≤ M.length → L.Nodup
  | [], _, _, _, _ => List.nodup_nil
  | a :: L', M, hM, hML, hlen => by
    have hdup : a ∉ L' := by
      intro ha
      have hsub : M ⊆ L' := by
        intro x hx
        rcases List.mem_cons.mp (hML hx) with rfl | h
        · exact ha
        · exact h
      have := List.Nodup.length_le_of_subset hM hsub
      simp only [List.length_cons] at hlen
      omega
    refine List.nodup_cons.mpr ⟨hdup, ?_⟩
    by_cases hmem : a ∈ M
    · refine nodup_of_covering (M := M.erase a) (List.Nodup.erase a hM) ?_ ?_
      · intro x hx
        rcases List.mem_cons.mp (hML (List.mem_of_mem_erase hx)) with rfl | h
        · exact absurd hx (List.Nodup.not_mem_erase hM)
        · exact h
      · rw [List.length_erase_of_mem hmem]
        simp only [List.length_cons] at hlen
        omega
    · exfalso
      have hsub : M ⊆ L' := by
        intro x hx
        rcases List.mem_cons.mp (hML hx) with rfl | h
        · exact absurd hx hmem
        · exact h
      have := List.Nodup.length_le_of_subset hM hsub
      simp only [List.length_cons] at hlen
      omega

/-- **`EtaFamiliesClosed` for every stored family outside `names`**: the
shape a block's install carries between its formers' conses and the last
member's constructors.  The block stores all `k` formers before any
constructor is looked at, so between those two points there are up to `k`
families whose capability constructor is still pending. -/
@[expose] def EtaFamiliesClosedExceptL (env : Env md) (names : List (Key md)) : Prop :=
  ∀ (T' : Key md) (cvT : ConstantVal md) (caps : IndCaps md),
    env.find? T' = some (.indInfo cvT caps) → T' ∉ names → caps.eta = true →
    reservedBasisNames.contains T' = false →
    ∃ C cvC, caps.etaCtor = some C ∧
      env.find? C = some (.ctorInfo cvC caps.etaParams caps.etaFields)

theorem EtaFamiliesClosed.exceptL {env : Env md} (h : EtaFamiliesClosed env)
    (names : List (Key md)) : EtaFamiliesClosedExceptL env names :=
  fun T' cvT caps hf _ he hr => h T' cvT caps hf he hr

/-- Prepending one fresh constant that is neither a non-reserved η-capable
former nor named outside `names` keeps the other families closed. -/
theorem EtaFamiliesClosedExceptL.cons {env : Env md} {names : List (Key md)}
    {c₀ : ConstantInfo md}
    (hE1 : EtaFamiliesClosedExceptL env names)
    (hfresh : env.find? c₀.name = none)
    (hknd : ∀ cv caps, c₀ = .indInfo cv caps → caps.eta = true →
      reservedBasisNames.contains c₀.name = true ∨ c₀.name ∈ names) :
    EtaFamiliesClosedExceptL (⟨c₀ :: env.consts⟩ : Env md) names := by
  intro T' cvT caps hf hne he hr
  rw [Env.find?_cons] at hf
  split at hf
  · next hh =>
    obtain rfl := Option.some.inj hf
    rcases hknd cvT caps rfl he with hres | hT
    · rw [← hh] at hr; rw [hres] at hr; exact nomatch hr
    · exact absurd (hh ▸ hT) hne
  · obtain ⟨C, cvC, hC, hfC⟩ := hE1 T' cvT caps hf hne he hr
    refine ⟨C, cvC, hC, ?_⟩
    rw [Env.find?_cons_of_isSome hfresh (by rw [hfC]; rfl)]
    exact hfC

/-- **The η invariant a block's constructor conses carry**: every stored
family outside the block is closed, and every stored member's η constructor
is one of that member's own constructors (`ctorsOf` at the member's key).
The second conjunct is what refutes "a fresh constructor completes an older
member's η family": at a block the older member is still η-pending, so its
η constructor is not stored and closure says nothing; what says it is that
the block's constructor keys are distinct, which the consumer supplies as
the disjointness premise `hout` of `BlockEtaInv.other`. -/
@[expose] def BlockEtaInv (env : Env md) (names : List (Key md))
    (ctorsOf : Key md → List (Key md)) : Prop :=
  EtaFamiliesClosedExceptL env names ∧
  ∀ (T' : Key md) (cvT : ConstantVal md) (caps : IndCaps md),
    env.find? T' = some (.indInfo cvT caps) → T' ∈ names → caps.eta = true →
    ∀ C, caps.etaCtor = some C → C ∈ ctorsOf T'

/-- A constructor's cons keeps the invariant: it is no former, so it
completes no family outside the block and changes no member's record. -/
theorem BlockEtaInv.cons {env : Env md} {names : List (Key md)}
    {ctorsOf : Key md → List (Key md)} {cvC : ConstantVal md} {nP nF : Nat}
    (h : BlockEtaInv env names ctorsOf) (hfresh : env.find? cvC.name = none) :
    BlockEtaInv (⟨.ctorInfo cvC nP nF :: env.consts⟩ : Env md) names ctorsOf := by
  refine ⟨h.1.cons hfresh (fun _ _ heq => nomatch heq), ?_⟩
  intro T' cvT caps hf hmem hcape
  rw [Env.find?_cons] at hf
  split at hf
  · exact nomatch (Option.some.inj hf)
  · exact h.2 T' cvT caps hf hmem hcape

/-- **The head is no stored family's η constructor.**  Outside the block the
family is closed, so its η constructor is stored and the head is fresh;
inside the block the η constructor of a member other than the one being
consed is one of that member's own constructors, and `hout` (the block's
distinct constructor keys) says the head is none of those. -/
theorem BlockEtaInv.other {env : Env md} {names : List (Key md)}
    {ctorsOf : Key md → List (Key md)} {cvC : ConstantVal md} {T T' : Key md}
    {cvT' : ConstantVal md} {caps' : IndCaps md}
    (h : BlockEtaInv env names ctorsOf) (hfresh : env.find? cvC.name = none)
    (hout : ∀ T'' ∈ names, T'' ≠ T → cvC.name ∉ ctorsOf T'')
    (hf : env.find? T' = some (.indInfo cvT' caps')) (hne : T' ≠ T)
    (hres : reservedBasisNames.contains T' = false) (hcape : caps'.eta = true) :
    caps'.etaCtor ≠ some cvC.name := by
  by_cases hmem : T' ∈ names
  · intro hh
    exact hout T' hmem hne (h.2 T' cvT' caps' hf hmem hcape _ hh)
  · obtain ⟨C, cvC', hC, hfC'⟩ := h.1 T' cvT' caps' hf hmem hcape hres
    intro hh
    rw [hh] at hC
    obtain rfl := Option.some.inj hC
    rw [hfresh] at hfC'
    exact nomatch hfC'

end Ix.Kernel
