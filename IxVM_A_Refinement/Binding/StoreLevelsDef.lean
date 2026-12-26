import IxVM_A_Refinement.Binding.FamilyFlatLocal

/-! # Level-parameter well-scopedness and inductive parameter coherence definitions

Leaf definitions for store-level level-parameter scoping (`FamilyRecon.StoreLevelsOk`),
inductive parameter coherence (`FamilyRecon.StoreIndParamsOk`), unit-level bundle
(`FamilyRecon.UnitLevelsAndParamsOk`), and the blob-independent store invariant
`Binding.StoreLevelsParams` carried on `StoredFamilies` and `FamilyAdmits`. -/

namespace IxVM.Refinement.Binding.FamilyRecon

open IxVM.Consistency
open IxVM.Refinement.Binding.FamilyFlat

set_option linter.unusedVariables false

/-- **Every expression of every record at an address in `S` has its level parameters within the
record's declared level count (below `2^32`)**, so `RawConvExpr` lifts directly to `TmOExact` and
`loadedAt`. -/
structure StoreLevelsOk (t : Ix.Kernel.RoleTable) (E : Ixon.Env)
    (S : _root_.Address → Prop) : Prop where
  defnVal : ∀ a c d, S a → recordOf E a = some c → c.info = .defn d → d.kind = .defn →
    d.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E.blobs.get? x) c id (soloSelf t a)).read d.value = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range d.lvls.toNat) = true
  dPrjVal : ∀ a c p cb ms d, S a → recordOf E a = some c → c.info = .dPrj p →
    recordOf E p.block = some cb → cb.info = .muts ms → ms[p.idx.toNat]? = some (.defn d) →
    d.kind = .defn →
    d.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E.blobs.get? x) cb id
        (blockSelf t p.block ms)).read d.value = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range d.lvls.toNat) = true
  indTy : ∀ a c p cb ms ind, S a → recordOf E a = some c → c.info = .iPrj p →
    recordOf E p.block = some cb → cb.info = .muts ms → ms[p.idx.toNat]? = some (.indc ind) →
    ind.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E.blobs.get? x) cb id
        (blockSelf t p.block ms)).read ind.typ = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range ind.lvls.toNat) = true
  ctorTy : ∀ (b : _root_.Address) (cb : Ixon.Constant) (ms : Array Ixon.MutConst)
      (i : Nat) (ind : Ixon.Inductive) (j : Nat) (ct : Ixon.Constructor),
    S b → recordOf E b = some cb → cb.info = .muts ms →
    ms[i]? = some (.indc ind) → ind.ctors[j]? = some ct →
    ct.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E.blobs.get? x) cb id
        (blockSelf t b ms)).read ct.typ = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range ct.lvls.toNat) = true
  recr : ∀ (rb : _root_.Address) (crb : Ixon.Constant) (rs : Array Ixon.MutConst)
      (k : Nat) (r : Ixon.Recursor),
    S rb → recordOf E rb = some crb → crb.info = .muts rs →
    rs[k]? = some (.recr r) →
    r.lvls.toNat < 4294967296 ∧
    (∀ E_rd, (exprReader t (fun x => E.blobs.get? x) crb id
        (blockSelf t rb rs)).read r.typ = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range r.lvls.toNat) = true) ∧
    (∀ (j : Nat) (ru : Ixon.RecursorRule) E_rd, r.rules[j]? = some ru →
      (exprReader t (fun x => E.blobs.get? x) crb id
        (blockSelf t rb rs)).read ru.rhs = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range r.lvls.toNat) = true)
  defnValLoaded : ∀ a c d w, S a → recordOf E a = some c → c.info = .defn d → d.kind = .defn →
    loadedAt t (fun x => E.blobs.get? x) c (soloSelf t a) d.lvls.toNat 1 d.value = some w →
    w.allLevelParamsDefined (List.range d.lvls.toNat) = true
  dPrjValLoaded : ∀ a c p cb ms d w, S a → recordOf E a = some c → c.info = .dPrj p →
    recordOf E p.block = some cb → cb.info = .muts ms → ms[p.idx.toNat]? = some (.defn d) →
    d.kind = .defn →
    loadedAt t (fun x => E.blobs.get? x) cb (blockSelf t p.block ms) d.lvls.toNat
      (mutsRoot ms p.idx.toNat + 1) d.value = some w →
    w.allLevelParamsDefined (List.range d.lvls.toNat) = true

/-- **Inductive parameter coherence over a store subset `S`**: every constructor of an inductive
block in `S` has the same parameter count as its parent inductive, and any two inductive members
of the same block in `S` share their parameter count. -/
structure StoreIndParamsOk (E : Ixon.Env) (S : _root_.Address → Prop) : Prop where
  ctorParams : ∀ (b : _root_.Address) (cb : Ixon.Constant) (ms : Array Ixon.MutConst)
      (i : Nat) (ind : Ixon.Inductive) (j : Nat) (ct : Ixon.Constructor),
    S b → recordOf E b = some cb → cb.info = .muts ms →
    ms[i]? = some (.indc ind) → ind.ctors[j]? = some ct → ct.params = ind.params
  blockParams : ∀ (b : _root_.Address) (cb : Ixon.Constant) (ms : Array Ixon.MutConst)
      (i₁ i₂ : Nat) (ind₁ ind₂ : Ixon.Inductive),
    S b → recordOf E b = some cb → cb.info = .muts ms →
    ms[i₁]? = some (.indc ind₁) → ms[i₂]? = some (.indc ind₂) → ind₁.params = ind₂.params

/-- Unit-level bundle capturing all level-parameter and inductive-parameter invariants of a
single record `c` at address `a`. -/
structure UnitLevelsAndParamsOk (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env)
    (a : _root_.Address) (c : Ixon.Constant) : Prop where
  defnVal : ∀ (d : Ixon.Definition), c.info = .defn d → d.kind = .defn →
    d.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) c id (soloSelf t a)).read d.value = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range d.lvls.toNat) = true
  mutDefn : ∀ (ms : Array Ixon.MutConst) (i : Nat) (d : Ixon.Definition),
    c.info = .muts ms → ms[i]? = some (.defn d) → d.kind = .defn →
    d.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) c id (blockSelf t a ms)).read d.value = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range d.lvls.toNat) = true
  mutInd : ∀ (ms : Array Ixon.MutConst) (i : Nat) (ind : Ixon.Inductive),
    c.info = .muts ms → ms[i]? = some (.indc ind) →
    (ind.lvls.toNat < 4294967296 ∧
      ∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) c id (blockSelf t a ms)).read ind.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range ind.lvls.toNat) = true) ∧
    (∀ (j : Nat) (ct : Ixon.Constructor), ind.ctors[j]? = some ct →
      ct.lvls.toNat < 4294967296 ∧
      (∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) c id (blockSelf t a ms)).read ct.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range ct.lvls.toNat) = true) ∧
      ct.params = ind.params) ∧
    (∀ (i₂ : Nat) (ind₂ : Ixon.Inductive), ms[i₂]? = some (.indc ind₂) → ind.params = ind₂.params)
  mutRecr : ∀ (ms : Array Ixon.MutConst) (k : Nat) (r : Ixon.Recursor),
    c.info = .muts ms → ms[k]? = some (.recr r) →
    r.lvls.toNat < 4294967296 ∧
    (∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) c id (blockSelf t a ms)).read r.typ = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range r.lvls.toNat) = true) ∧
    (∀ (j : Nat) (ru : Ixon.RecursorRule) E_rd, r.rules[j]? = some ru →
      (exprReader t (fun x => E₀.blobs.get? x) c id (blockSelf t a ms)).read ru.rhs = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range r.lvls.toNat) = true)
  defnValLoaded : ∀ (d : Ixon.Definition), c.info = .defn d → d.kind = .defn →
    ∀ w, loadedAt t (fun x => E₀.blobs.get? x) c (soloSelf t a) d.lvls.toNat 1 d.value = some w →
      w.allLevelParamsDefined (List.range d.lvls.toNat) = true
  mutDefnLoaded : ∀ (ms : Array Ixon.MutConst) (i : Nat) (d : Ixon.Definition),
    c.info = .muts ms → ms[i]? = some (.defn d) → d.kind = .defn →
    ∀ w, loadedAt t (fun x => E₀.blobs.get? x) c (blockSelf t a ms) d.lvls.toNat
      (mutsRoot ms i + 1) d.value = some w →
      w.allLevelParamsDefined (List.range d.lvls.toNat) = true

/-- **Any `UsedClosed` sub-store `R` of `E₀` whose records satisfy `UnitLevelsAndParamsOk`**
satisfies both `StoreLevelsOk t E₀ (Held R)` and `StoreIndParamsOk E₀ (Held R)`. -/
theorem storeLevelsOk_and_indParamsOk_of_units {t : Ix.Kernel.RoleTable} {E₀ R : Ixon.Env}
    (hRsub : ∀ y c, recordOf R y = some c → recordOf E₀ y = some c)
    (hcl : UsedClosed R)
    (hunits : ∀ a c, recordOf R a = some c → UnitLevelsAndParamsOk t E₀ a c) :
    StoreLevelsOk t E₀ (Held R) ∧ StoreIndParamsOk E₀ (Held R) := by
  have held_rec : ∀ a c, Held R a → recordOf E₀ a = some c → recordOf R a = some c := by
    intro a c ha hcE
    obtain ⟨cR, hcR⟩ := Option.isSome_iff_exists.mp ha
    have heq := Option.some.inj ((hRsub a cR hcR).symm.trans hcE)
    exact heq ▸ hcR
  have owner_held : ∀ a c, Held R a → recordOf E₀ a = some c → Held R (Ix.Cert.ownerOf a c) :=
    fun a c ha hcE => (hcl.1 a c (held_rec a c ha hcE)).1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a c d ha hcE hci hdk
    exact (hunits a c (held_rec a c ha hcE)).defnVal d hci hdk
  · intro a c p cb ms d ha hcE hci hcbE hms hi hdk
    have hpb : Held R p.block := by simpa [Ix.Cert.ownerOf, hci] using owner_held a c ha hcE
    exact (hunits p.block cb (held_rec p.block cb hpb hcbE)).mutDefn ms p.idx.toNat d hms hi hdk
  · intro a c p cb ms ind ha hcE hci hcbE hms hi
    have hpb : Held R p.block := by simpa [Ix.Cert.ownerOf, hci] using owner_held a c ha hcE
    exact ((hunits p.block cb (held_rec p.block cb hpb hcbE)).mutInd ms p.idx.toNat ind hms hi).1
  · intro b cb ms i ind j ct hb hcbE hms hi hj
    have hct := ((hunits b cb (held_rec b cb hb hcbE)).mutInd ms i ind hms hi).2.1 j ct hj
    exact ⟨hct.1, hct.2.1⟩
  · intro rb crb rs k r hrb hcrbE hrs hk
    exact (hunits rb crb (held_rec rb crb hrb hcrbE)).mutRecr rs k r hrs hk
  · intro a c d w ha hcE hci hdk hld
    exact (hunits a c (held_rec a c ha hcE)).defnValLoaded d hci hdk w hld
  · intro a c p cb ms d w ha hcE hci hcbE hms hi hdk hld
    have hpb : Held R p.block := by simpa [Ix.Cert.ownerOf, hci] using owner_held a c ha hcE
    exact (hunits p.block cb (held_rec p.block cb hpb hcbE)).mutDefnLoaded ms p.idx.toNat d hms hi hdk w hld
  · intro b cb ms i ind j ct hb hcbE hms hi hj
    exact (((hunits b cb (held_rec b cb hb hcbE)).mutInd ms i ind hms hi).2.1 j ct hj).2.2
  · intro b cb ms i₁ i₂ ind₁ ind₂ hb hcbE hms hi₁ hi₂
    exact ((hunits b cb (held_rec b cb hb hcbE)).mutInd ms i₁ ind₁ hms hi₁).2.2 i₂ ind₂ hi₂

end IxVM.Refinement.Binding.FamilyRecon

namespace IxVM.Refinement.Binding

open IxVM.Consistency

/-- **Blob-independent level-parameter well-scopedness and inductive parameter coherence on a
store `R`**: for every store `E` that holds every record of `R`, `StoreLevelsOk` and
`StoreIndParamsOk` hold over `Held R` in `E`. -/
def StoreLevelsParams (t : Ix.Kernel.RoleTable) (R : Ixon.Env) : Prop :=
  ∀ E : Ixon.Env, (∀ y c, recordOf R y = some c → recordOf E y = some c) →
    FamilyRecon.StoreLevelsOk t E (FamilyFlat.Held R) ∧
    FamilyRecon.StoreIndParamsOk E (FamilyFlat.Held R)

/-- **`StoreLevelsParams` from unit-level facts over arbitrary blob stores.** -/
theorem storeLevelsParams_of_units {t : Ix.Kernel.RoleTable} {R : Ixon.Env}
    (hcl : UsedClosed R)
    (hunits : ∀ E a c, recordOf R a = some c → FamilyRecon.UnitLevelsAndParamsOk t E a c) :
    StoreLevelsParams t R :=
  fun E hRE => FamilyRecon.storeLevelsOk_and_indParamsOk_of_units hRE hcl (hunits E)

/-- **`StoreLevelsParams` restricts to any `UsedClosed` sub-store.** -/
theorem StoreLevelsParams.of_usedClosed_sub {t : Ix.Kernel.RoleTable} {R₁ R₂ : Ixon.Env}
    (hcl : UsedClosed R₁)
    (hsub : ∀ y c, recordOf R₁ y = some c → recordOf R₂ y = some c)
    (h₂ : StoreLevelsParams t R₂) : StoreLevelsParams t R₁ := by
  intro E hRE
  let E' : Ixon.Env := { consts := R₂.consts, blobs := E.blobs }
  obtain ⟨hlv₂, hpar₂⟩ := h₂ E' (fun _ _ h => h)
  have hheld : ∀ a, FamilyFlat.Held R₁ a → FamilyFlat.Held R₂ a := by
    intro a ha
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ha
    exact Option.isSome_iff_exists.mpr ⟨c, hsub a c hc⟩
  have hrec_eq : ∀ a c, FamilyFlat.Held R₁ a → recordOf E a = some c → recordOf E' a = some c := by
    intro a c ha hcE
    obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp ha
    have ec : c₁ = c := Option.some.inj ((hRE a c₁ hc₁).symm.trans hcE)
    subst ec
    exact hsub a c₁ hc₁
  have howner : ∀ a c, FamilyFlat.Held R₁ a → recordOf E a = some c →
      FamilyFlat.Held R₁ (Ix.Cert.ownerOf a c) := by
    intro a c ha hcE
    obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp ha
    have ec : c₁ = c := Option.some.inj ((hRE a c₁ hc₁).symm.trans hcE)
    subst ec
    exact (hcl.1 a c₁ hc₁).1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a c d ha hc hci hdk
    exact hlv₂.defnVal a c d (hheld a ha) (hrec_eq a c ha hc) hci hdk
  · intro a c p cb ms d ha hc hci hcb hms hi hdk
    have hpb : FamilyFlat.Held R₁ p.block := by simpa [Ix.Cert.ownerOf, hci] using howner a c ha hc
    exact hlv₂.dPrjVal a c p cb ms d (hheld a ha) (hrec_eq a c ha hc) hci
      (hrec_eq p.block cb hpb hcb) hms hi hdk
  · intro a c p cb ms ind ha hc hci hcb hms hi
    have hpb : FamilyFlat.Held R₁ p.block := by simpa [Ix.Cert.ownerOf, hci] using howner a c ha hc
    exact hlv₂.indTy a c p cb ms ind (hheld a ha) (hrec_eq a c ha hc) hci
      (hrec_eq p.block cb hpb hcb) hms hi
  · intro b cb ms i ind j ct hb hcb hms hi hj
    exact hlv₂.ctorTy b cb ms i ind j ct (hheld b hb) (hrec_eq b cb hb hcb) hms hi hj
  · intro rb crb rs k r hrb hcrb hrs hk
    exact hlv₂.recr rb crb rs k r (hheld rb hrb) (hrec_eq rb crb hrb hcrb) hrs hk
  · intro a c d w ha hc hci hdk hld
    exact hlv₂.defnValLoaded a c d w (hheld a ha) (hrec_eq a c ha hc) hci hdk hld
  · intro a c p cb ms d w ha hc hci hcb hms hi hdk hld
    have hpb : FamilyFlat.Held R₁ p.block := by simpa [Ix.Cert.ownerOf, hci] using howner a c ha hc
    exact hlv₂.dPrjValLoaded a c p cb ms d w (hheld a ha) (hrec_eq a c ha hc) hci
      (hrec_eq p.block cb hpb hcb) hms hi hdk hld
  · intro b cb ms i ind j ct hb hcb hms hi hj
    exact hpar₂.ctorParams b cb ms i ind j ct (hheld b hb) (hrec_eq b cb hb hcb) hms hi hj
  · intro b cb ms i₁ i₂ ind₁ ind₂ hb hcb hms hi₁ hi₂
    exact hpar₂.blockParams b cb ms i₁ i₂ ind₁ ind₂ (hheld b hb) (hrec_eq b cb hb hcb) hms hi₁ hi₂

/-- **`StoreLevelsParams` depends on a store only through its constant map.** -/
theorem StoreLevelsParams.of_storeCongr {t : Ix.Kernel.RoleTable} {R R' : Ixon.Env}
    (hc : ∀ a, R.consts.get? a = R'.consts.get? a)
    (h : StoreLevelsParams t R) : StoreLevelsParams t R' := by
  have hrec : ∀ y, recordOf R y = recordOf R' y := fun y => by
    unfold recordOf; rw [hc y]
  have hheld : FamilyFlat.Held R = FamilyFlat.Held R' := by
    funext y; unfold FamilyFlat.Held; rw [hrec y]
  intro E hE
  rw [← hheld]
  exact h E (fun y c hy => hE y c (by rwa [← hrec y]))

/-- **`StoreLevelsParams` extends along any used-closed store extension `R ⊆ R₁`** when every
record new in `R₁` (`.defn` or `.muts`) satisfies `UnitLevelsAndParamsOk` over arbitrary blob
stores. -/
theorem StoreLevelsParams.extend {t : Ix.Kernel.RoleTable} {R R₁ : Ixon.Env}
    (hR : StoreLevelsParams t R) (hclR : UsedClosed R) (hcl₁ : UsedClosed R₁)
    (hsub : ∀ y c, recordOf R y = some c → recordOf R₁ y = some c)
    (hnew : ∀ (E_b : Ixon.Env) (a : _root_.Address) (c : Ixon.Constant),
      recordOf R₁ a = some c → recordOf R a = none →
      ((∃ d, c.info = .defn d) ∨ ∃ ms, c.info = .muts ms) →
      FamilyRecon.UnitLevelsAndParamsOk t E_b a c) :
    StoreLevelsParams t R₁ := by
  intro E hRE
  obtain ⟨hlvR, hparR⟩ := hR E (fun y c hy => hRE y c (hsub y c hy))
  have held₁_rec : ∀ a c, FamilyFlat.Held R₁ a → recordOf E a = some c → recordOf R₁ a = some c := by
    intro a c ha hcE
    obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp ha
    exact (Option.some.inj ((hRE a c₁ hc₁).symm.trans hcE)) ▸ hc₁
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- defnVal
    intro a c d ha hcE hci hdk
    have ha₁ := held₁_rec a c ha hcE
    cases hRa : recordOf R a with
    | some c₀ =>
      exact hlvR.defnVal a c d (by simp [FamilyFlat.Held, hRa]) hcE hci hdk
    | none =>
      exact (hnew E a c ha₁ hRa (Or.inl ⟨d, hci⟩)).defnVal d hci hdk
  · -- dPrjVal
    intro a c p cb ms d ha hcE hci hcbE hms hi hdk
    have ha₁ := held₁_rec a c ha hcE
    have hpb₁ : FamilyFlat.Held R₁ p.block := by
      simpa [Ix.Cert.ownerOf, hci] using (hcl₁.1 a c ha₁).1
    have hcb₁ := held₁_rec p.block cb hpb₁ hcbE
    cases hRb : recordOf R p.block with
    | some cb₀ =>
      have ecb : cb₀ = cb := Option.some.inj ((hsub p.block cb₀ hRb).symm.trans hcb₁)
      subst ecb
      have hmR := (hclR.2 p.block cb₀ ms hRb hms p.idx.toNat (.defn d) hi).1
      have hmE : recordOf E (IxVM.V05.memberAddr p.block p.idx.toNat (.defn d)) =
          some (memberProjection p.block p.idx.toNat (.defn d)) :=
        hRE _ _ (hsub _ _ hmR)
      have hidx_eq : p.idx.toNat.toUInt64.toNat = p.idx.toNat := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (UInt64.toNat_lt_size p.idx)]
      exact hlvR.dPrjVal (IxVM.V05.memberAddr p.block p.idx.toNat (.defn d))
        (memberProjection p.block p.idx.toNat (.defn d)) ⟨p.idx.toNat.toUInt64, p.block⟩ cb₀ ms d
        (by simp [FamilyFlat.Held, hmR]) hmE rfl hcbE hms (by rwa [hidx_eq]) hdk
    | none =>
      exact (hnew E p.block cb hcb₁ hRb (Or.inr ⟨ms, hms⟩)).mutDefn ms p.idx.toNat d hms hi hdk
  · -- indTy
    intro a c p cb ms ind ha hcE hci hcbE hms hi
    have ha₁ := held₁_rec a c ha hcE
    have hpb₁ : FamilyFlat.Held R₁ p.block := by
      simpa [Ix.Cert.ownerOf, hci] using (hcl₁.1 a c ha₁).1
    have hcb₁ := held₁_rec p.block cb hpb₁ hcbE
    cases hRb : recordOf R p.block with
    | some cb₀ =>
      have ecb : cb₀ = cb := Option.some.inj ((hsub p.block cb₀ hRb).symm.trans hcb₁)
      subst ecb
      have hmR := (hclR.2 p.block cb₀ ms hRb hms p.idx.toNat (.indc ind) hi).1
      have hmE : recordOf E (IxVM.V05.memberAddr p.block p.idx.toNat (.indc ind)) =
          some (memberProjection p.block p.idx.toNat (.indc ind)) :=
        hRE _ _ (hsub _ _ hmR)
      have hidx_eq : p.idx.toNat.toUInt64.toNat = p.idx.toNat := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (UInt64.toNat_lt_size p.idx)]
      exact hlvR.indTy (IxVM.V05.memberAddr p.block p.idx.toNat (.indc ind))
        (memberProjection p.block p.idx.toNat (.indc ind)) ⟨p.idx.toNat.toUInt64, p.block⟩ cb₀ ms ind
        (by simp [FamilyFlat.Held, hmR]) hmE rfl hcbE hms (by rwa [hidx_eq])
    | none =>
      exact ((hnew E p.block cb hcb₁ hRb (Or.inr ⟨ms, hms⟩)).mutInd ms p.idx.toNat ind hms hi).1
  · -- ctorTy
    intro b cb ms i ind j ct hb hcbE hms hi hj
    have hcb₁ := held₁_rec b cb hb hcbE
    cases hRb : recordOf R b with
    | some _ => exact hlvR.ctorTy b cb ms i ind j ct (by simp [FamilyFlat.Held, hRb]) hcbE hms hi hj
    | none =>
      have hct := ((hnew E b cb hcb₁ hRb (Or.inr ⟨ms, hms⟩)).mutInd ms i ind hms hi).2.1 j ct hj
      exact ⟨hct.1, hct.2.1⟩
  · -- recr
    intro rb crb rs k r hrb hcrbE hrs hk
    have hcrb₁ := held₁_rec rb crb hrb hcrbE
    cases hRb : recordOf R rb with
    | some _ => exact hlvR.recr rb crb rs k r (by simp [FamilyFlat.Held, hRb]) hcrbE hrs hk
    | none => exact (hnew E rb crb hcrb₁ hRb (Or.inr ⟨rs, hrs⟩)).mutRecr rs k r hrs hk
  · -- defnValLoaded
    intro a c d w ha hcE hci hdk hld
    have ha₁ := held₁_rec a c ha hcE
    cases hRa : recordOf R a with
    | some _ => exact hlvR.defnValLoaded a c d w (by simp [FamilyFlat.Held, hRa]) hcE hci hdk hld
    | none => exact (hnew E a c ha₁ hRa (Or.inl ⟨d, hci⟩)).defnValLoaded d hci hdk w hld
  · -- dPrjValLoaded
    intro a c p cb ms d w ha hcE hci hcbE hms hi hdk hld
    have ha₁ := held₁_rec a c ha hcE
    have hpb₁ : FamilyFlat.Held R₁ p.block := by
      simpa [Ix.Cert.ownerOf, hci] using (hcl₁.1 a c ha₁).1
    have hcb₁ := held₁_rec p.block cb hpb₁ hcbE
    cases hRb : recordOf R p.block with
    | some cb₀ =>
      have ecb : cb₀ = cb := Option.some.inj ((hsub p.block cb₀ hRb).symm.trans hcb₁)
      subst ecb
      have hmR := (hclR.2 p.block cb₀ ms hRb hms p.idx.toNat (.defn d) hi).1
      have hmE : recordOf E (IxVM.V05.memberAddr p.block p.idx.toNat (.defn d)) =
          some (memberProjection p.block p.idx.toNat (.defn d)) :=
        hRE _ _ (hsub _ _ hmR)
      have hidx_eq : p.idx.toNat.toUInt64.toNat = p.idx.toNat := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (UInt64.toNat_lt_size p.idx)]
      exact hlvR.dPrjValLoaded (IxVM.V05.memberAddr p.block p.idx.toNat (.defn d))
        (memberProjection p.block p.idx.toNat (.defn d)) ⟨p.idx.toNat.toUInt64, p.block⟩ cb₀ ms d w
        (by simp [FamilyFlat.Held, hmR]) hmE rfl hcbE hms (by rwa [hidx_eq]) hdk
        (by rwa [hidx_eq])
    | none =>
      exact (hnew E p.block cb hcb₁ hRb (Or.inr ⟨ms, hms⟩)).mutDefnLoaded ms p.idx.toNat d hms hi hdk w hld
  · -- ctorParams
    intro b cb ms i ind j ct hb hcbE hms hi hj
    have hcb₁ := held₁_rec b cb hb hcbE
    cases hRb : recordOf R b with
    | some _ => exact hparR.ctorParams b cb ms i ind j ct (by simp [FamilyFlat.Held, hRb]) hcbE hms hi hj
    | none => exact (((hnew E b cb hcb₁ hRb (Or.inr ⟨ms, hms⟩)).mutInd ms i ind hms hi).2.1 j ct hj).2.2
  · -- blockParams
    intro b cb ms i₁ i₂ ind₁ ind₂ hb hcbE hms hi₁ hi₂
    have hcb₁ := held₁_rec b cb hb hcbE
    cases hRb : recordOf R b with
    | some _ => exact hparR.blockParams b cb ms i₁ i₂ ind₁ ind₂ (by simp [FamilyFlat.Held, hRb]) hcbE hms hi₁ hi₂
    | none => exact ((hnew E b cb hcb₁ hRb (Or.inr ⟨ms, hms⟩)).mutInd ms i₁ ind₁ hms hi₁).2.2 i₂ ind₂ hi₂

end IxVM.Refinement.Binding
