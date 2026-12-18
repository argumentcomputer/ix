module

public import IxCK.Kernel.Model.Inductives.WrapModel
import IxCK.Kernel.Model.Annot.BitLevels

public section

/-!
# Stored recursors replaced by declared ones, anywhere in the store

`recDeclaredStep` replaces the recursor at the head of the store by re-running its install from
the model below it. A block's recursors are consed as one family, and no environment between
two of them is a model (a rule of one recursor may name another), so a family's recursors are
replaced in place instead. `EnvModelM.swapWrap` moves a model of a store to the store in which
some recursors carry a declared type and declared right-hand sides (`RecWrapPair`), with the same
leaves. It is `EnvModelM.swapP` with each replaced type read through `AW`, the capability laws
across the replaced types (`CapsOk.swapRec`), and each replaced recursor's rules through
`RecRuleLaw.wrapFire`; the store's two syntactic facts that mention the replaced terms, `EnvWF` and
`RecCtorsStored`, are premises.
-/

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (CheckMode Env Expr Key Level ConstantInfo ConstantVal RecRule IndCaps)
open Ix.Kernel.Model.Rules (PiChain teleFit_of_teleFitPA)

universe w

variable {V : Type w} [SetTheory V]

/-- **A stored constant and its counterpart**: the same constant, or a recursor at a name that is
not reserved, stored again under the same name, level parameters, major index and rule prefix,
whose declared type reads to an `AW`-relative of the generated type's reading, and each of whose
firing rules is a generated rule, at the same firing, with its right-hand side replaced by one
reading to an `AW`-relative. -/
@[expose] def RecWrapPair (acval : Key md → (LevelParam → Nat) → AnnotTerm) (Eg : Env md)
    (c₀ c : ConstantInfo md) : Prop :=
  c = c₀ ∨ ∃ (cvg cvd : ConstantVal md) (mI rP : Nat) (rg rd : List (RecRule md)),
    c₀ = .recInfo cvg mI rP rg ∧ c = .recInfo cvd mI rP rd ∧
    cvd.name = cvg.name ∧ cvd.levelParams = cvg.levelParams ∧
    Ix.Kernel.reservedBasisNames.contains cvg.name = false ∧
    (∀ ψ ta, denoteMeta acval Eg ψ 0 cvg.type = some ta →
      ∃ td, denoteMeta acval Eg ψ 0 cvd.type = some td ∧ AW ta td) ∧
    ∀ rl ∈ rd, rl.fire ≠ .inert → ∃ (r : RecRule md) (rhsG : Expr md),
      rl = { r with rhs := rl.rhs } ∧ { r with rhs := rhsG } ∈ rg ∧
      (∀ ψ ta, denoteMeta acval Eg ψ 0 cvg.type = some ta → PiChain (mI + 1) ta) ∧
      ∀ ψ ra, denoteMeta acval Eg ψ 0 rhsG = some ra →
        ∃ rd', denoteMeta acval Eg ψ 0 rl.rhs = some rd' ∧ AW ra rd'

theorem RecWrapPair.name {acval : Key md → (LevelParam → Nat) → AnnotTerm} {Eg : Env md}
    {c₀ c : ConstantInfo md} (h : RecWrapPair acval Eg c₀ c) : c.name = c₀.name := by
  rcases h with rfl | ⟨cvg, cvd, mI, rP, rg, rd, rfl, rfl, hn, -⟩
  · rfl
  · exact hn

/-- A pair's types: the counterpart's reads to an `AW`-relative of the constant's reading. -/
theorem RecWrapPair.type {acval : Key md → (LevelParam → Nat) → AnnotTerm} {Eg : Env md}
    {c₀ c : ConstantInfo md} (h : RecWrapPair acval Eg c₀ c) :
    ∀ ψ ta, denoteMeta acval Eg ψ 0 c₀.toConstantVal.type = some ta →
      ∃ td, denoteMeta acval Eg ψ 0 c.toConstantVal.type = some td ∧ AW ta td := by
  rcases h with rfl | ⟨cvg, cvd, mI, rP, rg, rd, rfl, rfl, -, -, -, hty, -⟩
  · exact fun _ ta h => ⟨ta, h, .refl ta⟩
  · exact hty

/-- Lists related position by position by a name-preserving relation are searched by name
alike. -/
theorem find?_forall₂ {R : ConstantInfo md → ConstantInfo md → Prop}
    (hname : ∀ a b, R a b → b.name = a.name) (n : Key md) :
    ∀ {l₁ l₂ : List (ConstantInfo md)}, Forall₂ R l₁ l₂ →
      (l₁.find? (·.name == n) = none ∧ l₂.find? (·.name == n) = none) ∨
      ∃ a b, l₁.find? (·.name == n) = some a ∧ l₂.find? (·.name == n) = some b ∧ R a b
  | _, _, .nil => Or.inl ⟨rfl, rfl⟩
  | a :: _, b :: _, .cons hab h => by
    have hb := hname a b hab
    cases hp : (a.name == n) with
    | true =>
      exact Or.inr ⟨a, b, by simp [hp], by simp [hb, hp], hab⟩
    | false =>
      simp only [List.find?_cons, hb, hp]
      exact find?_forall₂ hname n h

/-- Every member of the right list has a related member in the left one. -/
theorem mem_forall₂ {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil => fun _ hb => nomatch hb
  | a :: _, _ :: _, .cons hab h => fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hab⟩
    · obtain ⟨a', ha', h'⟩ := mem_forall₂ h b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

/-- **A fired rule at the generated type and rule is one at the declared type and rule, at any
firing**: `RecRuleLaw.wrap` with the rule's firing kept, plain or nested. A nested rule's pins are
the generated rule's, so their readings are unchanged; a fit at the declared type is one at the
generated type (`AW.teleFit`). -/
theorem RecRuleLaw.wrapFire {Eg Ed : Env md} (hcg : Ix.Kernel.SwapCongr Eg Ed)
    {mg : EnvModel V Eg} {mdl : EnvModel V Ed} (hac : mdl.acval = mg.acval)
    {φ : LevelParam → Nat} {n : Key md} {cvg cvd : ConstantVal md} {mI rP : Nat}
    {r : RecRule md} {rhsG rhsD : Expr md}
    (hlps : cvd.levelParams = cvg.levelParams)
    (htyG : ∀ ψ, ∃ ta, denoteMeta mg.acval Eg ψ 0 cvg.type = some ta)
    (htyOk : ∀ ψ ta, denoteMeta mg.acval Eg ψ 0 cvg.type = some ta →
      (∀ ρ : Nat → V, WellDenotedV V ρ ta) ∧ PiChain (mI + 1) ta)
    (hty : ∀ ψ ta, denoteMeta mg.acval Eg ψ 0 cvg.type = some ta →
      ∃ td, denoteMeta mg.acval Eg ψ 0 cvd.type = some td ∧ AW ta td)
    (hrhs : ∀ ψ ra, denoteMeta mg.acval Eg ψ 0 rhsG = some ra →
      ∃ rd, denoteMeta mg.acval Eg ψ 0 rhsD = some rd ∧ AW ra rd)
    (h : RecRuleLaw mg φ n cvg mI rP { r with rhs := rhsG }) :
    RecRuleLaw mdl φ n cvd mI rP { r with rhs := rhsD } := by
  have hde : ∀ (ψ : LevelParam → Nat) (d : Nat) (e : Expr md),
      denoteMeta mg.acval Eg ψ d e = denoteMeta mg.acval Ed ψ d e :=
    fun ψ d e => denoteMeta_swap hcg ψ d e
  have hcmp : ∀ (x : Expr md), Ix.Kernel.recFireComparands { r with rhs := x }
      = Ix.Kernel.recFireComparands { r with rhs := rhsG } := by
    intro x; funext lps us cvjLps args rP'; unfold Ix.Kernel.recFireComparands; rfl
  unfold RecRuleLaw at h ⊢
  obtain ⟨hle, h⟩ := h
  refine ⟨hle, fun us hus => ?_⟩
  have husg : us.length = cvg.levelParams.length := by rw [← hlps]; exact hus
  obtain ⟨Ra, hRa, hokRa, hnestG, hlaw⟩ := h us husg
  rw [denotePInstLevels mg] at hRa
  obtain ⟨Rd, hRd, hAWR⟩ := hrhs _ Ra hRa
  have hsemR : ∀ ρ : Nat → V, WellDenotedV V ρ Rd ∧ interp V ρ Ra = interp V ρ Rd :=
    fun ρ => hAWR.sem ρ (hokRa ρ)
  refine ⟨Rd, ?_, fun ρ => (hsemR ρ).1, ?_, ?_⟩
  · rw [denotePInstLevels mdl, hac, ← hde, hlps]; exact hRd
  · intro lvls pins hf i hi
    obtain ⟨vpa, hvpa, hwd⟩ := hnestG lvls pins hf i hi
    refine ⟨vpa, by rw [hac, ← hde, hlps]; exact hvpa, ?_⟩
    intro ρ zs TVa restR hzl hzwd hTVa hfit
    rw [denotePInstLevels mdl, hac, ← hde, hlps] at hTVa
    obtain ⟨TVg, hTVg⟩ := htyG (Level.substFn φ cvg.levelParams us)
    obtain ⟨hokG, hpcG⟩ := htyOk _ TVg hTVg
    obtain ⟨Td, hTd, hAWT⟩ := hty _ TVg hTVg
    obtain rfl : TVa = Td := Option.some.inj (hTVa.symm.trans hTd)
    have hzle : zs.length ≤ mI + 1 := by omega
    have hpcD : PiChain zs.length TVa := piChain_of_le hzle (hAWT.piChain (mI + 1) hpcG)
    obtain ⟨r', hfitG⟩ := AW.teleFit _ hAWT (hokG ρ) (teleFit_of_teleFitPA hpcD hfit)
    obtain ⟨restG, hfitPA⟩ := teleFitPA_of_teleFit (piChain_of_le hzle hpcG) hfitG
    exact hwd ρ zs TVg restG hzl hzwd (by rw [denotePInstLevels mg]; exact hTVg) hfitPA
  · intro cvj cnP cnF hfc usj ρ xs ys TVa TVja restR restC hxl hyl hujl hlev hplain hnest hidx
      hTVa hTVja hfitR hfitC
    rw [denotePInstLevels mdl, hac, ← hde, hlps] at hTVa
    obtain ⟨TVg, hTVg⟩ := htyG (Level.substFn φ cvg.levelParams us)
    obtain ⟨hokG, hpcG⟩ := htyOk _ TVg hTVg
    obtain ⟨Td, hTd, hAWT⟩ := hty _ TVg hTVg
    obtain rfl : TVa = Td := Option.some.inj (hTVa.symm.trans hTd)
    have hlen : (xs ++ [AnnotTerm.mkAppN (mdl.acval (RecRule.ctor { r with rhs := rhsD })
        (Level.substFn φ cvj.levelParams usj)) ys]).length = mI + 1 := by simp [hxl]
    have hpcD : PiChain (xs ++ [AnnotTerm.mkAppN (mdl.acval (RecRule.ctor { r with rhs := rhsD })
        (Level.substFn φ cvj.levelParams usj)) ys]).length TVa := by
      rw [hlen]; exact hAWT.piChain (mI + 1) hpcG
    have hfitV := teleFit_of_teleFitPA hpcD hfitR
    obtain ⟨r', hfitG⟩ := AW.teleFit _ hAWT (hokG ρ) hfitV
    obtain ⟨restG, hfitPA⟩ := teleFitPA_of_teleFit (by rw [hlen]; exact hpcG) hfitG
    rw [hac] at hfitPA hTVja
    rw [← hde] at hTVja
    rw [hlps, hcmp] at hlev
    obtain ⟨heq, hwd⟩ := hlaw cvj cnP cnF (hcg.findDown _ _ hfc (fun _ _ _ _ hcon => nomatch hcon))
      usj ρ xs ys TVg TVja restG restC hxl hyl hujl hlev hplain
      (fun lvls pins hf i hi vpa hv => hnest lvls pins hf i hi vpa
        (by rw [hac, ← hde, hlps]; exact hv)) hidx
      (by rw [denotePInstLevels mg]; exact hTVg) hTVja hfitPA hfitC
    rw [hac, hlps]
    refine ⟨heq.trans ?_, fun hxs hys => ?_⟩
    · rw [interp_mkAppN, interp_mkAppN, (hsemR ρ).2]
    · exact wellDenotedV_mkAppN_congr _ (hsemR ρ).1 (hsemR ρ).2 (hwd hxs hys)

set_option maxHeartbeats 3200000 in
/-- **Recursors replaced by declared ones, in place**: a model of `Eg` gives a model of `Ed`, with
the same leaves, when `Ed`'s constants are `Eg`'s position by position up to `RecWrapPair`, the
`String`-literal guard is unchanged, and `Ed` is syntactically well formed with its rules'
constructors stored. -/
theorem EnvModelM.swapWrap {μ : CheckMode} {Eg Ed : Env md} (mp : EnvModelM V μ Eg)
    (hcs : Forall₂ (RecWrapPair mp.base2.acval Eg) Eg.consts Ed.consts)
    (hstr : Ix.Kernel.strLitSupported Eg = Ix.Kernel.strLitSupported Ed)
    (hwf : EnvWF Ed) (hctors : Ix.Kernel.RecCtorsStored Ed) :
    ∃ mpd : EnvModelM V μ Ed, mpd.base2.acval = mp.base2.acval := by
  have hfind : ∀ n, (Eg.find? n = none ∧ Ed.find? n = none) ∨
      ∃ c₀ c, Eg.find? n = some c₀ ∧ Ed.find? n = some c ∧ RecWrapPair mp.base2.acval Eg c₀ c :=
    fun n => find?_forall₂ (fun _ _ h => h.name) n hcs
  have hcorr : ∀ n, Ed.find? n = Eg.find? n ∨
      ∃ (cv cv' : ConstantVal md) (mI rP : Nat) (r r' : List (RecRule md)),
        cv'.levelParams = cv.levelParams ∧ Eg.find? n = some (.recInfo cv mI rP r) ∧
        Ed.find? n = some (.recInfo cv' mI rP r') := by
    intro n
    rcases hfind n with ⟨h0, h3⟩ | ⟨c₀, c, h0, h3, hp⟩
    · exact Or.inl (h3.trans h0.symm)
    · rcases hp with rfl | ⟨cvg, cvd, mI, rP, rg, rd, rfl, rfl, -, hl, -⟩
      · exact Or.inl (h3.trans h0.symm)
      · exact Or.inr ⟨cvg, cvd, mI, rP, rg, rd, hl, h0, h3⟩
  have hcg := swapCongr_ofCorr hcorr hstr
  have hde : ∀ (ψ : LevelParam → Nat) (d : Nat) (e : Expr md),
      denoteMeta mp.base2.acval Eg ψ d e = denoteMeta mp.base2.acval Ed ψ d e :=
    fun ψ d e => denoteMeta_swap hcg ψ d e
  have hsame : ∀ (n : Key md) (ci : ConstantInfo md),
      (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
      (Ed.find? n = some ci ↔ Eg.find? n = some ci) :=
    fun n ci hnr => ⟨fun h => hcg.findDown n ci h hnr, fun h => hcg.findUp n ci h hnr⟩
  have hmem : ∀ c ∈ Ed.consts, ∃ c₀ ∈ Eg.consts, RecWrapPair mp.base2.acval Eg c₀ c :=
    mem_forall₂ hcs
  -- a stored type's reading at `Ed`, off its counterpart's at `Eg`
  have hread : ∀ c ∈ Ed.consts, ∀ ψ, ∃ c₀ ∈ Eg.consts, c.name = c₀.name ∧ ∃ ta td,
      denoteMeta mp.base2.acval Eg ψ 0 c₀.toConstantVal.type = some ta ∧
      denoteMeta mp.base2.acval Ed ψ 0 c.toConstantVal.type = some td ∧ AW ta td := by
    intro c hc ψ
    obtain ⟨c₀, hc₀, hp⟩ := hmem c hc
    obtain ⟨ta, hta⟩ := mp.type_reads c₀ hc₀ ψ
    obtain ⟨td, htd, hAW⟩ := hp.type ψ ta hta
    exact ⟨c₀, hc₀, hp.name, ta, td, hta, by rw [← hde]; exact htd, hAW⟩
  refine ⟨{ base2 :=
              { wf := hwf
                acval := mp.base2.acval
                cval_closedL := mp.base2.cval_closedL
                basis_pinnedL := ?_
                proj_ok := ?_
                rec_ctors := hctors
                acval_closed := mp.base2.acval_closed
                acval_params := ?_
                acval_wellDenoted := mp.base2.acval_wellDenoted }
            acval_validV := mp.acval_validV
            type_reads := ?_
            type_wellDenotedV := ?_
            mem_type := ?_
            defn_reads := ?_
            nat_heads := ?_
            nat_ops := ?_
            div_mod := ?_
            eq_law := ?_
            caps_ok := ?_
            rec_rules := ?_
            tower_ok := ?_
            lfpBlocks := mp.lfpBlocks
            lfp_ok := mp.lfp_ok_transport (fun n ci hf hnr => (hsame n ci hnr).mpr hf)
              (fun _ _ _ _ => rfl) (fun _ _ _ _ ψ _ hta => (hde ψ 0 _).symm.trans hta)
              (fun _ _ _ _ _ ψ _ hta => (hde ψ 0 _).symm.trans hta)
              (fun _ _ _ _ _ _ ψ d _ hta => (hde ψ d _).symm.trans hta) },
          rfl⟩
  · -- `basis_pinnedL`: a replaced recursor is never at a reserved name
    intro n ci hf hres
    refine mp.base2.basis_pinnedL n ci ?_ hres
    rcases hfind n with ⟨-, h3⟩ | ⟨c₀, c, h0, h3, hp⟩
    · rw [h3] at hf; exact nomatch hf
    · rw [h3] at hf
      obtain rfl := Option.some.inj hf
      rcases hp with rfl | ⟨cvg, cvd, mI, rP, rg, rd, rfl, rfl, -, -, hnres, -⟩
      · exact h0
      · have hn : cvg.name = n := Ix.Kernel.Semantics.Env.find?_name h0
        rw [hn, hres] at hnres
        exact nomatch hnres
  · -- `proj_ok`: projection tables are untouched
    intro n tbl hf i hi
    exact Ix.Kernel.TowerHead.mono (fun n ci hnr hf' => (hsame n ci hnr).mpr hf')
      (mp.base2.proj_ok n tbl ((hsame _ _
        (fun _ _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))).mp hf) i hi)
  · -- `acval_params`
    intro n ci hf ψ₁ ψ₂ hp
    rcases hcorr n with heq | ⟨cv, cv', mI, rP, r, r', hl, h0, h3⟩
    · exact mp.base2.acval_params n ci (by rw [← heq]; exact hf) ψ₁ ψ₂ hp
    · rw [h3] at hf
      obtain rfl := Option.some.inj hf
      exact mp.base2.acval_params n _ h0 ψ₁ ψ₂
        (fun q hq => hp q (by show q ∈ cv'.levelParams; rw [hl]; exact hq))
  · -- `type_reads`
    intro c hc ψ
    obtain ⟨-, -, -, -, td, -, htd, -⟩ := hread c hc ψ
    exact ⟨td, htd⟩
  · -- `type_wellDenotedV`
    intro c hc ψ td htd ρ
    obtain ⟨c₀, hc₀, -, ta, td', hta, htd', hAW⟩ := hread c hc ψ
    obtain rfl := Option.some.inj (htd.symm.trans htd')
    exact (hAW.sem ρ (mp.type_wellDenotedV c₀ hc₀ ψ ta hta ρ)).1
  · -- `mem_type`
    intro c hc ψ td htd ρ
    obtain ⟨c₀, hc₀, hname, ta, td', hta, htd', hAW⟩ := hread c hc ψ
    obtain rfl := Option.some.inj (htd.symm.trans htd')
    rw [← (hAW.sem ρ (mp.type_wellDenotedV c₀ hc₀ ψ ta hta ρ)).2]
    show interp V ρ (mp.base2.acval c.name ψ) ∈ˢ interp V ρ ta
    rw [hname]
    exact mp.mem_type c₀ hc₀ ψ ta hta ρ
  · -- `defn_reads`: a definition is never replaced
    intro ψ cv value hmemD
    have hmem₀ : ∃ hint : Ix.Kernel.ReducibilityHint,
        ConstantInfo.defnInfo cv value hint ∈ Eg.consts := by
      obtain ⟨hint, hd⟩ := hmemD
      obtain ⟨c₀, hc₀, hp⟩ := hmem _ hd
      rcases hp with rfl | ⟨cvg, cvd, mI, rP, rg, rd, -, heq, -⟩
      · exact ⟨hint, hc₀⟩
      · exact nomatch heq
    rw [← hde]
    exact mp.defn_reads ψ cv value hmem₀
  · -- `nat_heads`
    intro φ hsup ρ
    exact mp.nat_heads φ (hcg.natEq ▸ hsup) ρ
  · -- `nat_ops`
    intro φ c hc cv value hint hf
    obtain ⟨hgu, hlaw⟩ := mp.nat_ops φ c hc cv value hint
      ((hsame _ _ (fun _ _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))).mp hf)
    refine ⟨by rw [← hcg.guardEq]; exact hgu, ?_⟩
    intro eq heq
    obtain ⟨L, R, hL, hR, hval⟩ := hlaw eq heq
    exact ⟨L, R, by rw [← hde]; exact hL, by rw [← hde]; exact hR, hval⟩
  · -- `div_mod`
    intro φ c hc cv value hint hf
    obtain ⟨hgu, hlaw⟩ := mp.div_mod φ c hc cv value hint
      ((hsame _ _ (fun _ _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))).mp hf)
    exact ⟨by rw [← hcg.guardEq]; exact hgu, hlaw⟩
  · -- `eq_law`: `Eq` is stored as an `indInfo`, so it is never replaced
    intro hf
    exact mp.eq_law
      ((hsame eqName eqA
        (fun _ _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))).mp hf)
  · -- `caps_ok`
    exact CapsOk.swapRec hcg hcorr rfl mp.caps_ok
  · -- `rec_rules`: a replaced recursor's rules by `RecRuleLaw.wrapFire`, every other one's as stored
    intro φ n cv mI' rP' rules hf rl hrl hfire
    rcases hfind n with ⟨-, h3⟩ | ⟨c₀, c, h0, h3, hp⟩
    · rw [h3] at hf; exact nomatch hf
    · rw [h3] at hf
      obtain rfl := Option.some.inj hf
      rcases hp with heq | ⟨cvg, cvd, mI, rP, rg, rd, rfl, hc, -, hlps, -, hty, hrules⟩
      · subst heq
        exact RecRuleLaw.swapP hcg rfl (mp.rec_rules φ n cv mI' rP' rules h0 rl hrl hfire)
      · simp only [ConstantInfo.recInfo.injEq] at hc
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
        obtain ⟨r, rhsG, hrl', hmemR, hpc, hrhs⟩ := hrules rl hrl hfire
        have hmemG := Ix.Kernel.Semantics.Env.find?_mem h0
        have hlawG := mp.rec_rules φ n cvg mI' rP' rg h0 _ hmemR
          (by show r.fire ≠ .inert; rw [hrl'] at hfire; exact hfire)
        rw [hrl']
        exact RecRuleLaw.wrapFire hcg rfl hlps
          (fun ψ => mp.type_reads _ hmemG ψ)
          (fun ψ ta hta => ⟨mp.type_wellDenotedV _ hmemG ψ ta hta, hpc ψ ta hta⟩)
          hty hrhs hlawG
  · -- `tower_ok`: a table entry, a former and a constructor are never recursors
    intro φ T i entry hf
    have hfP : Eg.findProj? T i = some entry := by
      obtain ⟨tbl, h3, hi, rfl⟩ := Ix.Kernel.Env.findProj?_some hf
      have h0 := (hsame _ _
        (fun _ _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))).mp h3
      exact Ix.Kernel.Env.findProj?_of_table h0 hi
    obtain ⟨hsn, hidx, hlt, ⟨cvT, capsT, hfT, hlpsT⟩, hO5, cvC, hfC, hlpsC,
      hlaw, hetaL⟩ := mp.tower_ok φ T i entry hfP
    refine ⟨hsn, hidx, hlt, ⟨cvT, capsT, (hsame _ _
        (fun _ _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))).mpr hfT, hlpsT⟩,
      hO5, cvC, (hsame _ _
        (fun _ _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))).mpr hfC, hlpsC,
      fun us hus => ?_, ?_⟩
    · obtain ⟨⟨Ta, hTa, hA⟩, ⟨TCa, hTCa, hB⟩⟩ := hlaw us hus
      exact ⟨⟨Ta, by rw [← hde]; exact hTa, hA⟩, ⟨TCa, by rw [← hde]; exact hTCa, hB⟩⟩
    · intro hoff cvT' capsT' hfT' us hus
      obtain ⟨TVa, hTVa, hok, hlaw'⟩ := hetaL hoff cvT' capsT' ((hsame _ _
        (fun _ _ _ _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))).mp hfT') us hus
      exact ⟨TVa, by rw [← hde]; exact hTVa, hok, hlaw'⟩

end Ix.Kernel.Model
