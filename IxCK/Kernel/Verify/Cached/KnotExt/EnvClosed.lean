module

public import IxCK.Kernel.Verify.Cached.KnotExt.Defs
public import IxCK.Kernel.Verify.Cached.PushChain
import all IxCK.Kernel.Verify.Cached.KnotExt.Defs
import all IxCK.Kernel.Verify.Cached.PushChain
import IxCK.Kernel.Verify.EnvWF
import IxCK.Kernel.Verify.CheckerF
import all Init.LetFun

public section

/-!
# Environment closure (`EnvClosed`), `annotStepC` preservation, and `ClosedExt` construction

Provides the environment-level bridge between `IxCK`'s Phase-A driver
(`annotStepC` / `annotDeclStep` / `InstallRun`) and the `ClosedExt` hypothesis
of `coreKnotI_ext`:

* `EnvClosed.empty`, `EnvClosed.of_find?_eq`, `EnvClosed.push`, `EnvClosed.pushAll`;
* `EnvClosedInv`: the inductive invariant maintained across every step of
  `annotStepC` / `annotDeclStep` / `InstallRun` from `Env.empty` (implying
  `EnvClosed`), covering fast value installs, pinned `Nat` operations,
  basis blocks (`checkBasisDeclC`), and uniform inductive blocks (`checkBlockS`);
* `notOldProjAux`, `NoOldAuxPushed`, and `ClosedExt.of_pushChain_guards` so
  `PhaseAPar.lean` can assemble `ClosedExt feSnap fe` in `O(1)` at commit time.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

/-! ## Section 1: Basic `constsResolveFP`, `ConstClosed`, and `EnvClosed` helpers -/

theorem constsResolveFC_eq_FP {fe : FEnv md} {e : Expr md} :
    constsResolveFC fe e = constsResolveFP fe e := by
  rw [constsResolveFC_spec, constsResolveFP_spec]

private theorem isSome_of_ext
    {fe₁ fe₂ : FEnv md} (hExt : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {k : Key md} (h : (fe₁.find? k).isSome = true) :
    (fe₂.find? k).isSome = true := by
  cases hf : fe₁.find? k with
  | none => rw [hf] at h; exact nomatch h
  | some ci => rw [hExt k ci hf]; rfl

theorem ConstClosed.mono {fe₁ fe₂ : FEnv md}
    (hExt : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {ci : ConstantInfo md} (h : ConstClosed fe₁ ci) : ConstClosed fe₂ ci := by
  cases ci with
  | axiomInfo cv | thmInfo cv _ | indInfo cv _ | ctorInfo cv _ _ =>
    exact constsResolveFP_mono hExt h
  | defnInfo cv val _ =>
    exact ⟨constsResolveFP_mono hExt h.1, constsResolveFP_mono hExt h.2⟩
  | recInfo cv _ _ rules =>
    refine ⟨constsResolveFP_mono hExt h.1, fun rl hrl => ?_⟩
    obtain ⟨hrhs, hctor, hnest⟩ := h.2 rl hrl
    exact ⟨constsResolveFP_mono hExt hrhs, isSome_of_ext hExt hctor,
      fun lvls pins hfire p hp => constsResolveFP_mono hExt (hnest lvls pins hfire p hp)⟩
  | projInfo tbl =>
    exact ⟨isSome_of_ext hExt h.1, fun i b hb => constsResolveFP_mono hExt (h.2 i b hb)⟩

theorem ConstClosed.of_find?_eq {fe₁ fe₂ : FEnv md} (hfe : fe₁.find? = fe₂.find?)
    {ci : ConstantInfo md} (h : ConstClosed fe₁ ci) : ConstClosed fe₂ ci :=
  h.mono (fun _ _ hf => hfe ▸ hf)

private theorem optPred_mono_find? {f : Option (ConstantInfo md) → Bool}
    (hnone : f none = false) {fe₁ fe₂ : FEnv md}
    (hExt : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {k : Key md} (h : f (fe₁.find? k) = true) : f (fe₂.find? k) = true := by
  cases hf : fe₁.find? k with
  | none => rw [hf, hnone] at h; exact nomatch h
  | some ci => rw [hf] at h; rw [hExt k ci hf]; exact h

theorem natLitSupportedF_mono {fe₁ fe₂ : FEnv md}
    (hExt : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    (h : natLitSupportedF fe₁ = true) : natLitSupportedF fe₂ = true := by
  unfold natLitSupportedF at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨optPred_mono_find? rfl hExt h.1.1, optPred_mono_find? rfl hExt h.1.2⟩,
    optPred_mono_find? rfl hExt h.2⟩

theorem strLitSupportedF_mono {fe₁ fe₂ : FEnv md}
    (hExt : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    (h : strLitSupportedF fe₁ = true) : strLitSupportedF fe₂ = true := by
  unfold strLitSupportedF at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨natLitSupportedF_mono hExt h.1.1.1.1.1.1.1,
    optPred_mono_find? rfl hExt h.1.1.1.1.1.1.2⟩,
    optPred_mono_find? rfl hExt h.1.1.1.1.1.2⟩,
    optPred_mono_find? rfl hExt h.1.1.1.1.2⟩,
    optPred_mono_find? rfl hExt h.1.1.1.2⟩,
    optPred_mono_find? rfl hExt h.1.1.2⟩,
    optPred_mono_find? rfl hExt h.1.2⟩,
    optPred_mono_find? rfl hExt h.2⟩

theorem findProj?_mono {fe₁ fe₂ : FEnv md}
    (hExt : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {T : Key md} {i : Nat} {entry : ProjEntry md}
    (h : fe₁.findProj? T i = some entry) : fe₂.findProj? T i = some entry := by
  unfold FEnv.findProj? at h ⊢
  cases hf : fe₁.find? (projTableName T) with
  | none => rw [hf] at h; exact nomatch h
  | some ci => rw [hf] at h; rw [hExt _ ci hf]; exact h

theorem towerSlotsAllF_mono {fe₁ fe₂ : FEnv md}
    (hExt : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {T : Key md} {nF : Nat} (h : fe₁.towerSlotsAllF T nF = true) :
    fe₂.towerSlotsAllF T nF = true := by
  unfold FEnv.towerSlotsAllF at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro j hj
  have h1 := h j hj
  cases hp : fe₁.findProj? T j with
  | none => rw [hp] at h1; exact nomatch h1
  | some entry => rw [findProj?_mono hExt hp]; rfl

theorem recSlotsAllF_mono {fe₁ fe₂ : FEnv md}
    (hExt : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {T : Key md} {nF : Nat} (h : fe₁.recSlotsAllF T nF = true) :
    fe₂.recSlotsAllF T nF = true := by
  unfold FEnv.recSlotsAllF at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro j hj
  have h1 := h j hj
  cases hf : fe₁.find? (projFnName T j) with
  | none => rw [hf] at h1; exact nomatch h1
  | some ci => rw [hf] at h1; rw [hExt _ ci hf]; exact h1

theorem recRuleEtaOf_mono {fe₁ fe₂ : FEnv md}
    (hExt : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    {k ctor : Key md} (h : recRuleEtaOf fe₁.find? k ctor = true) :
    recRuleEtaOf fe₂.find? k ctor = true := by
  unfold recRuleEtaOf at h ⊢
  cases hc : fe₁.find? ctor with
  | none => rw [hc] at h; exact nomatch h
  | some ci =>
    rw [hc] at h; rw [hExt _ ci hc]
    cases ci with
    | ctorInfo cvj _ _ =>
      dsimp only at h ⊢
      cases hfn : (cvj.type.piResult).getAppFn with
      | const T us =>
        rw [hfn] at h
        dsimp only at h ⊢
        cases ht : fe₁.find? T with
        | none => rw [ht] at h; exact nomatch h
        | some ciT => rw [ht] at h; rw [hExt _ ciT ht]; exact h
      | _ => rw [hfn] at h; exact nomatch h
    | _ => exact nomatch h

theorem EnvClosed.empty : EnvClosed (mkFEnv (Env.empty (md := md))) where
  consts k ci hf := by rw [mkFEnv_find?] at hf; exact nomatch hf
  natOps op hst := by
    unfold natOpStoredF at hst
    rw [mkFEnv_find?] at hst
    exact nomatch hst
  etaSlots k cv mI rP rl hf := by rw [mkFEnv_find?] at hf; exact nomatch hf

theorem EnvClosed.of_find?_eq {fe₁ fe₂ : FEnv md} (hfe : fe₁.find? = fe₂.find?)
    (h : EnvClosed fe₁) : EnvClosed fe₂ where
  consts k ci hf :=
    (h.consts k ci (by rw [hfe]; exact hf)).of_find?_eq hfe
  natOps op hst := by
    have hst₁ : natOpStoredF fe₁ op.key = true := by
      unfold natOpStoredF at hst ⊢; rw [hfe]; exact hst
    obtain ⟨hnat, hbool⟩ := h.natOps op hst₁
    refine ⟨?_, ?_⟩
    · unfold natLitSupportedF at hnat ⊢; rw [← hfe]; exact hnat
    · intro hop; rw [← hfe]; exact hbool hop
  etaSlots k cv mI rP rl hrec heta cvj cnP cnF T us cvT caps hctor hres hind := by
    have hslot := h.etaSlots k cv mI rP rl (by rw [hfe]; exact hrec) heta
      cvj cnP cnF T us cvT caps (by rw [hfe]; exact hctor) hres (by rw [hfe]; exact hind)
    rcases hslot with ht | hr
    · left
      unfold FEnv.towerSlotsAllF FEnv.findProj? at ht ⊢
      rw [← hfe]; exact ht
    · right
      unfold FEnv.recSlotsAllF at hr ⊢
      rw [← hfe]; exact hr

/-! ## Section 2: `EnvClosedInv`, the inductive invariant of `annotStepC` / `InstallRun` -/

/-- Stronger inductive closure invariant maintained by every `annotStepC` and
`InstallRun` step from `Env.empty`:
* `consts` / `natOps`: same as `EnvClosed`;
* `indEtaSlots`: every stored inductive with `caps.eta = true` already has its
  full projection slots stored (`towerSlotsAllF` or `recSlotsAllF`);
* `recEtaSound`: every stored recursor rule stamped `rl.eta = true` satisfies
  `recRuleEtaOf fe.find? k rl.ctor = true`;
* `punitPair`: once `PUnit` is installed, `PUnit.rec` is already installed too. -/
structure EnvClosedInv (fe : FEnv md) : Prop where
  consts : ∀ k ci, fe.find? k = some ci → ConstClosed fe ci
  natOps : ∀ op : NatBinOp, natOpStoredF fe op.key = true →
    natLitSupportedF fe = true ∧
    (op = .beq ∨ op = .ble →
      (fe.find? boolTrueName).isSome = true ∧ (fe.find? boolFalseName).isSome = true)
  indEtaSlots : ∀ T cvT caps,
    fe.find? T = some (.indInfo cvT caps) →
    caps.eta = true →
    fe.towerSlotsAllF T caps.etaFields = true ∨ fe.recSlotsAllF T caps.etaFields = true
  recEtaSound : ∀ k cv mI rP rules,
    fe.find? k = some (.recInfo cv mI rP rules) →
    ∀ rl ∈ rules, rl.eta = true →
      recRuleEtaOf fe.find? k rl.ctor = true
  punitPair : (fe.find? punitName).isSome = true → (fe.find? punitRecName).isSome = true

theorem EnvClosedInv.toEnvClosed {fe : FEnv md} (h : EnvClosedInv fe) : EnvClosed fe where
  consts := h.consts
  natOps := h.natOps
  etaSlots k cv mI rP rl hrec heta cvj cnP cnF T us cvT caps hctor hres hind := by
    have hrecEta := h.recEtaSound k cv mI rP [rl] hrec rl List.mem_cons_self heta
    unfold recRuleEtaOf at hrecEta
    rw [hctor] at hrecEta
    dsimp only at hrecEta
    rw [hres] at hrecEta
    dsimp only at hrecEta
    rw [hind] at hrecEta
    simp only [Bool.and_eq_true] at hrecEta
    exact h.indEtaSlots T cvT caps hind hrecEta.1.1.1

theorem EnvClosedInv.empty : EnvClosedInv (mkFEnv (Env.empty (md := md))) where
  consts k ci hf := by rw [mkFEnv_find?] at hf; exact nomatch hf
  natOps op hst := by
    unfold natOpStoredF at hst; rw [mkFEnv_find?] at hst; exact nomatch hst
  indEtaSlots T cvT caps hf := by rw [mkFEnv_find?] at hf; exact nomatch hf
  recEtaSound k cv mI rP rules hf := by rw [mkFEnv_find?] at hf; exact nomatch hf
  punitPair hp := by rw [mkFEnv_find?] at hp; exact nomatch hp

theorem EnvClosedInv.of_find?_eq {fe₁ fe₂ : FEnv md} (hfe : fe₁.find? = fe₂.find?)
    (h : EnvClosedInv fe₁) : EnvClosedInv fe₂ where
  consts k ci hf := (h.consts k ci (by rw [hfe]; exact hf)).of_find?_eq hfe
  natOps op hst := by
    have hst₁ : natOpStoredF fe₁ op.key = true := by
      unfold natOpStoredF at hst ⊢; rw [hfe]; exact hst
    obtain ⟨hnat, hbool⟩ := h.natOps op hst₁
    exact ⟨by unfold natLitSupportedF at hnat ⊢; rw [← hfe]; exact hnat,
      fun hop => by rw [← hfe]; exact hbool hop⟩
  indEtaSlots T cvT caps hf heta := by
    have hs := h.indEtaSlots T cvT caps (by rw [hfe]; exact hf) heta
    rcases hs with ht | hr
    · left; unfold FEnv.towerSlotsAllF FEnv.findProj? at ht ⊢; rw [← hfe]; exact ht
    · right; unfold FEnv.recSlotsAllF at hr ⊢; rw [← hfe]; exact hr
  recEtaSound k cv mI rP rules hf rl hrl heta := by
    rw [← hfe]
    exact h.recEtaSound k cv mI rP rules (by rw [hfe]; exact hf) rl hrl heta
  punitPair hp := by rw [← hfe] at hp ⊢; exact h.punitPair hp

/-! ## Section 3: Canonical `FEnv.push`, `FEnv.pushAll`, and `EnvClosed` preservation -/

theorem find?_push_of_canon {fe : FEnv md} (hcanon : fe = mkFEnv fe.env)
    (ci : ConstantInfo md) (k : Key md) :
    (fe.push ci).find? k = if ci.name = k then some ci else fe.find? k := by
  have hpush : fe.push ci = mkFEnv ⟨ci :: fe.env.consts⟩ := by
    calc fe.push ci = (mkFEnv fe.env).push ci := by rw [← hcanon]
      _ = mkFEnv ⟨ci :: fe.env.consts⟩ := push_mkFEnv fe.env ci
  rw [hpush, mkFEnv_find?, Env.find?_cons]
  have hfe : fe.find? k = fe.env.find? k := by
    calc fe.find? k = (mkFEnv fe.env).find? k := by rw [← hcanon]
      _ = fe.env.find? k := mkFEnv_find? fe.env k
  rw [hfe]

theorem find?_push_ext {fe : FEnv md} (hcanon : fe = mkFEnv fe.env)
    {ci : ConstantInfo md} (hfresh : fe.find? ci.name = none) :
    ∀ k ci₀, fe.find? k = some ci₀ → (fe.push ci).find? k = some ci₀ := by
  intro k ci₀ hf
  rw [find?_push_of_canon hcanon ci k]
  by_cases heq : ci.name = k
  · subst heq; rw [hf] at hfresh; exact nomatch hfresh
  · rw [if_neg heq]; exact hf

theorem mkFEnv_push_eq {fe : FEnv md} (hcanon : fe = mkFEnv fe.env) (ci : ConstantInfo md) :
    fe.push ci = mkFEnv (fe.push ci).env := by
  calc fe.push ci = (mkFEnv fe.env).push ci := by rw [← hcanon]
    _ = mkFEnv (fe.push ci).env := push_mkFEnv fe.env ci

theorem find?_eq_some_name_of_canon {fe : FEnv md} (hcanon : fe = mkFEnv fe.env)
    {k : Key md} {ci : ConstantInfo md} (hf : fe.find? k = some ci) :
    ci.name = k := by
  have h1 : fe.env.find? k = some ci := by
    rw [← mkFEnv_find? fe.env k, ← hcanon]; exact hf
  exact eq_of_beq (List.find?_some (p := fun (x : ConstantInfo md) => x.name == k) h1)

theorem find?_pushAll_props :
    ∀ (L : List (ConstantInfo md)) {fe : FEnv md},
      fe = mkFEnv fe.env →
      FreshNames fe.env (L.map (·.name)) →
      FEnv.pushAll L fe = mkFEnv (FEnv.pushAll L fe).env ∧
      (∀ k ci, fe.find? k = some ci → (FEnv.pushAll L fe).find? k = some ci) ∧
      (∀ c ∈ L, (FEnv.pushAll L fe).find? c.name = some c) ∧
      (∀ k ci, (FEnv.pushAll L fe).find? k = some ci →
        (ci ∈ L ∧ ci.name = k) ∨ fe.find? k = some ci)
  | [], fe, hcanon, _ =>
    ⟨hcanon, fun _ _ h => h, (fun _ hm => nomatch hm), fun _ _ h => Or.inr h⟩
  | c :: rest, fe, hcanon, hfr => by
    have hfrC : fe.find? c.name = none := by
      have h1 := hfr.2 c.name List.mem_cons_self
      rw [← mkFEnv_find? fe.env c.name, ← hcanon] at h1
      exact h1
    have hcanon1 : fe.push c = mkFEnv (fe.push c).env := mkFEnv_push_eq hcanon c
    have hExt1 := find?_push_ext hcanon hfrC
    have hfrRest : FreshNames (fe.push c).env (rest.map (·.name)) :=
      FreshNames.step (c := c) hfr
    obtain ⟨hcanon', hExtRest, hInRest, hCasesRest⟩ :=
      find?_pushAll_props rest hcanon1 hfrRest
    refine ⟨hcanon', fun k ci hf => hExtRest k ci (hExt1 k ci hf), fun x hx => ?_, fun k ci hf => ?_⟩
    · rcases List.mem_cons.mp hx with hxc | hx'
      · rw [hxc]
        exact hExtRest c.name c (by rw [find?_push_of_canon hcanon c c.name, if_pos rfl])
      · exact hInRest x hx'
    · rcases hCasesRest k ci hf with ⟨hin, hnm⟩ | hf1
      · exact Or.inl ⟨List.mem_cons_of_mem _ hin, hnm⟩
      · rw [find?_push_of_canon hcanon c k] at hf1
        by_cases heq : c.name = k
        · rw [if_pos heq] at hf1
          obtain rfl := Option.some.inj hf1
          exact Or.inl ⟨List.mem_cons_self, heq⟩
        · rw [if_neg heq] at hf1
          exact Or.inr hf1

theorem natBinOp_mem_natOpNames_or_divMod {md : Mode} (op : NatBinOp) :
    (natOpNames (md := md)).contains op.key = true ∨
    (natDivModNames (md := md)).contains op.key = true := by
  cases op <;> simp [NatBinOp.key, natOpNames, natDivModNames]

theorem natOpGuardF_implies_natOps {fe : FEnv md} {op : NatBinOp}
    (hg : natOpGuardF fe op.key = true) :
    natLitSupportedF fe = true ∧
    (op = .beq ∨ op = .ble →
      (fe.find? boolTrueName).isSome = true ∧ (fe.find? boolFalseName).isSome = true) := by
  unfold natOpGuardF at hg
  simp only [Bool.and_eq_true] at hg
  refine ⟨hg.1.1, fun hop => ?_⟩
  have hcond :
      (decide (op.key (md := md) = natBeqName) ||
       decide (op.key (md := md) = natBleName) ||
       (natDivModNames (md := md)).contains op.key) = true := by
    rcases hop with rfl | rfl <;> simp [NatBinOp.key]
  have hb := hg.2
  rw [if_pos hcond] at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨hT, hF⟩ := hb
  refine ⟨?_, ?_⟩
  · cases hf : fe.find? boolTrueName with
    | none => rw [hf] at hT; exact nomatch hT
    | some _ => rfl
  · cases hf : fe.find? boolFalseName with
    | none => rw [hf] at hF; exact nomatch hF
    | some _ => rfl

/-- Pushing a single fresh constant `ci` onto a canonical closed `FEnv` preserves
`EnvClosed` given `ConstClosed`, the `NatBinOp` guard (only for `.defnInfo` at a
`NatBinOp.key`), and the `etaSlots` side condition (only when a new singleton
η-recursor or η-inductive target is introduced). -/
theorem EnvClosed.push {fe : FEnv md} (hcanon : fe = mkFEnv fe.env) (h : EnvClosed fe)
    {ci : ConstantInfo md} (hfresh : fe.find? ci.name = none)
    (hci : ConstClosed (fe.push ci) ci)
    (hNat : ∀ op : NatBinOp, ci.name = op.key → natOpStoredF (fe.push ci) op.key = true →
      natLitSupportedF (fe.push ci) = true ∧
      (op = .beq ∨ op = .ble →
        ((fe.push ci).find? boolTrueName).isSome = true ∧
        ((fe.push ci).find? boolFalseName).isSome = true))
    (hEta : ∀ k cv mI rP rl,
      (fe.push ci).find? k = some (.recInfo cv mI rP [rl]) →
      rl.eta = true →
      ∀ cvj cnP cnF T us cvT caps,
        (fe.push ci).find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
        (cvj.type.piResult).getAppFn = .const T us →
        (fe.push ci).find? T = some (.indInfo cvT caps) →
        (fe.push ci).towerSlotsAllF T caps.etaFields = true ∨
        (fe.push ci).recSlotsAllF T caps.etaFields = true) :
    EnvClosed (fe.push ci) := by
  have hExt := find?_push_ext hcanon hfresh
  refine ⟨?_, ?_, hEta⟩
  · intro k ci₀ hf
    rw [find?_push_of_canon hcanon ci k] at hf
    by_cases heq : ci.name = k
    · rw [if_pos heq] at hf
      obtain rfl := Option.some.inj hf
      exact hci
    · rw [if_neg heq] at hf
      exact (h.consts k ci₀ hf).mono hExt
  · intro op hst
    by_cases heq : ci.name = op.key
    · exact hNat op heq hst
    · have hst₀ : natOpStoredF fe op.key = true := by
        unfold natOpStoredF at hst ⊢
        rw [find?_push_of_canon hcanon ci op.key, if_neg heq] at hst
        exact hst
      obtain ⟨hnat, hbool⟩ := h.natOps op hst₀
      exact ⟨natLitSupportedF_mono hExt hnat, fun hop =>
        let ⟨hT, hF⟩ := hbool hop
        ⟨isSome_of_ext hExt hT, isSome_of_ext hExt hF⟩⟩

/-- Helper: pushing any non-rec, non-ctor, non-ind constant onto a closed
canonical `FEnv` preserves `EnvClosed.etaSlots` automatically. -/
private theorem etaSlots_push_nonIndCtorRec {fe : FEnv md} (hcanon : fe = mkFEnv fe.env)
    (h : EnvClosed fe) {ci : ConstantInfo md} (hfresh : fe.find? ci.name = none)
    (hnoInd : ∀ cv caps, ci ≠ .indInfo cv caps)
    (hnoCtor : ∀ cv nP nF, ci ≠ .ctorInfo cv nP nF)
    (hnoRec : ∀ cv mI rP rs, ci ≠ .recInfo cv mI rP rs) :
    ∀ k cv mI rP rl,
      (fe.push ci).find? k = some (.recInfo cv mI rP [rl]) →
      rl.eta = true →
      ∀ cvj cnP cnF T us cvT caps,
        (fe.push ci).find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
        (cvj.type.piResult).getAppFn = .const T us →
        (fe.push ci).find? T = some (.indInfo cvT caps) →
        (fe.push ci).towerSlotsAllF T caps.etaFields = true ∨
        (fe.push ci).recSlotsAllF T caps.etaFields = true := by
  have hExt := find?_push_ext hcanon hfresh
  intro k cv mI rP rl hrec heta cvj cnP cnF T us cvT caps hctor hres hind
  have hrec₀ : fe.find? k = some (.recInfo cv mI rP [rl]) := by
    rw [find?_push_of_canon hcanon ci k] at hrec
    split at hrec
    · exact absurd (Option.some.inj hrec) (hnoRec cv mI rP [rl])
    · exact hrec
  have hctor₀ : fe.find? rl.ctor = some (.ctorInfo cvj cnP cnF) := by
    rw [find?_push_of_canon hcanon ci rl.ctor] at hctor
    split at hctor
    · exact absurd (Option.some.inj hctor) (hnoCtor cvj cnP cnF)
    · exact hctor
  have hind₀ : fe.find? T = some (.indInfo cvT caps) := by
    rw [find?_push_of_canon hcanon ci T] at hind
    split at hind
    · exact absurd (Option.some.inj hind) (hnoInd cvT caps)
    · exact hind
  rcases h.etaSlots k cv mI rP rl hrec₀ heta cvj cnP cnF T us cvT caps hctor₀ hres hind₀ with
    ht | hr
  · exact Or.inl (towerSlotsAllF_mono hExt ht)
  · exact Or.inr (recSlotsAllF_mono hExt hr)

theorem EnvClosed.push_thm {fe : FEnv md} (hcanon : fe = mkFEnv fe.env) (h : EnvClosed fe)
    {cv : ConstantVal md} {val : Expr md}
    (hfresh : fe.find? cv.name = none) (hty : constsResolveFP fe cv.type = true) :
    EnvClosed (fe.push (.thmInfo cv val)) :=
  h.push hcanon (ci := .thmInfo cv val) hfresh
    (constsResolveFP_mono (find?_push_ext hcanon (ci := .thmInfo cv val) hfresh) hty)
    (fun op heq hst => by
      unfold natOpStoredF at hst
      rw [find?_push_of_canon hcanon _ op.key, if_pos heq] at hst
      exact nomatch hst)
    (etaSlots_push_nonIndCtorRec hcanon h (ci := .thmInfo cv val) hfresh
      (fun _ _ => nofun) (fun _ _ _ => nofun) (fun _ _ _ _ => nofun))

theorem EnvClosed.push_axiom {fe : FEnv md} (hcanon : fe = mkFEnv fe.env) (h : EnvClosed fe)
    {cv : ConstantVal md}
    (hfresh : fe.find? cv.name = none) (hty : constsResolveFP fe cv.type = true) :
    EnvClosed (fe.push (.axiomInfo cv)) :=
  h.push hcanon (ci := .axiomInfo cv) hfresh
    (constsResolveFP_mono (find?_push_ext hcanon (ci := .axiomInfo cv) hfresh) hty)
    (fun op heq hst => by
      unfold natOpStoredF at hst
      rw [find?_push_of_canon hcanon _ op.key, if_pos heq] at hst
      exact nomatch hst)
    (etaSlots_push_nonIndCtorRec hcanon h (ci := .axiomInfo cv) hfresh
      (fun _ _ => nofun) (fun _ _ _ => nofun) (fun _ _ _ _ => nofun))

theorem EnvClosed.push_defn_nonNatOp {fe : FEnv md} (hcanon : fe = mkFEnv fe.env)
    (h : EnvClosed fe) {cv : ConstantVal md} {val : Expr md} {hint : ReducibilityHint}
    (hfresh : fe.find? cv.name = none)
    (hty : constsResolveFP fe cv.type = true)
    (hval : constsResolveFP fe val = true)
    (hnotNat : (natOpNames.contains cv.name || natDivModNames.contains cv.name) = false) :
    EnvClosed (fe.push (.defnInfo cv val hint)) :=
  h.push hcanon (ci := .defnInfo cv val hint) hfresh
    ⟨constsResolveFP_mono (find?_push_ext hcanon (ci := .defnInfo cv val hint) hfresh) hty,
     constsResolveFP_mono (find?_push_ext hcanon (ci := .defnInfo cv val hint) hfresh) hval⟩
    (fun op heq _ => by
      have hmem := natBinOp_mem_natOpNames_or_divMod (md := md) op
      change cv.name = op.key at heq
      rw [← heq] at hmem
      simp only [Bool.or_eq_false_iff] at hnotNat
      rcases hmem with h1 | h2
      · rw [hnotNat.1] at h1; exact nomatch h1
      · rw [hnotNat.2] at h2; exact nomatch h2)
    (etaSlots_push_nonIndCtorRec hcanon h (ci := .defnInfo cv val hint) hfresh
      (fun _ _ => nofun) (fun _ _ _ => nofun) (fun _ _ _ _ => nofun))

/-- Pushing a fresh list `L` of constants onto a canonical closed `FEnv` preserves
`EnvClosed` given `ConstClosed` on each pushed constant, the `NatBinOp` guard on
newly pushed `.defnInfo`s, and `etaSlots` on the final environment. -/
theorem EnvClosed.pushAll {fe : FEnv md} (hcanon : fe = mkFEnv fe.env) (h : EnvClosed fe)
    {L : List (ConstantInfo md)} (hfr : FreshNames fe.env (L.map (·.name)))
    (hL : ∀ c ∈ L, ConstClosed (FEnv.pushAll L fe) c)
    (hNat : ∀ op : NatBinOp, ∀ c ∈ L, c.name = op.key →
      natOpStoredF (FEnv.pushAll L fe) op.key = true →
      natLitSupportedF (FEnv.pushAll L fe) = true ∧
      (op = .beq ∨ op = .ble →
        ((FEnv.pushAll L fe).find? boolTrueName).isSome = true ∧
        ((FEnv.pushAll L fe).find? boolFalseName).isSome = true))
    (hEta : ∀ k cv mI rP rl,
      (FEnv.pushAll L fe).find? k = some (.recInfo cv mI rP [rl]) →
      rl.eta = true →
      ∀ cvj cnP cnF T us cvT caps,
        (FEnv.pushAll L fe).find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
        (cvj.type.piResult).getAppFn = .const T us →
        (FEnv.pushAll L fe).find? T = some (.indInfo cvT caps) →
        (FEnv.pushAll L fe).towerSlotsAllF T caps.etaFields = true ∨
        (FEnv.pushAll L fe).recSlotsAllF T caps.etaFields = true) :
    EnvClosed (FEnv.pushAll L fe) := by
  obtain ⟨_, hExt, _, hCases⟩ := find?_pushAll_props L hcanon hfr
  refine ⟨?_, ?_, hEta⟩
  · intro k ci hf
    rcases hCases k ci hf with ⟨hin, _⟩ | hf₀
    · exact hL ci hin
    · exact (h.consts k ci hf₀).mono hExt
  · intro op hst
    unfold natOpStoredF at hst
    cases hf : (FEnv.pushAll L fe).find? op.key with
    | none => rw [hf] at hst; exact nomatch hst
    | some ci =>
      rw [hf] at hst
      rcases hCases op.key ci hf with ⟨hin, hnm⟩ | hf₀
      · exact hNat op ci hin hnm (by unfold natOpStoredF; rw [hf]; exact hst)
      · obtain ⟨hnat, hbool⟩ := h.natOps op (by unfold natOpStoredF; rw [hf₀]; exact hst)
        exact ⟨natLitSupportedF_mono hExt hnat, fun hop =>
          let ⟨hT, hF⟩ := hbool hop
          ⟨isSome_of_ext hExt hT, isSome_of_ext hExt hF⟩⟩

/-- Pushing a fresh list `L` onto a canonical `FEnv` preserves `EnvClosedInv`. -/
theorem EnvClosedInv.pushAll {fe : FEnv md} (hcanon : fe = mkFEnv fe.env) (h : EnvClosedInv fe)
    {L : List (ConstantInfo md)} (hfr : FreshNames fe.env (L.map (·.name)))
    (hL : ∀ c ∈ L, ConstClosed (FEnv.pushAll L fe) c)
    (hNat : ∀ op : NatBinOp, ∀ c ∈ L, c.name = op.key →
      natOpStoredF (FEnv.pushAll L fe) op.key = true →
      natLitSupportedF (FEnv.pushAll L fe) = true ∧
      (op = .beq ∨ op = .ble →
        ((FEnv.pushAll L fe).find? boolTrueName).isSome = true ∧
        ((FEnv.pushAll L fe).find? boolFalseName).isSome = true))
    (hInd : ∀ c ∈ L, ∀ cvT caps, c = .indInfo cvT caps → caps.eta = true →
      (FEnv.pushAll L fe).towerSlotsAllF cvT.name caps.etaFields = true ∨
      (FEnv.pushAll L fe).recSlotsAllF cvT.name caps.etaFields = true)
    (hRec : ∀ c ∈ L, ∀ cv mI rP rules, c = .recInfo cv mI rP rules →
      ∀ rl ∈ rules, rl.eta = true →
        recRuleEtaOf (FEnv.pushAll L fe).find? cv.name rl.ctor = true)
    (hPUnit : ∀ c ∈ L, c.name = punitName →
      ((FEnv.pushAll L fe).find? punitRecName).isSome = true) :
    EnvClosedInv (FEnv.pushAll L fe) := by
  obtain ⟨_, hExt, _, hCases⟩ := find?_pushAll_props L hcanon hfr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k ci hf
    rcases hCases k ci hf with ⟨hin, _⟩ | hf₀
    · exact hL ci hin
    · exact (h.consts k ci hf₀).mono hExt
  · intro op hst
    unfold natOpStoredF at hst
    cases hf : (FEnv.pushAll L fe).find? op.key with
    | none => rw [hf] at hst; exact nomatch hst
    | some ci =>
      rw [hf] at hst
      rcases hCases op.key ci hf with ⟨hin, hnm⟩ | hf₀
      · exact hNat op ci hin hnm (by unfold natOpStoredF; rw [hf]; exact hst)
      · obtain ⟨hnat, hbool⟩ := h.natOps op (by unfold natOpStoredF; rw [hf₀]; exact hst)
        exact ⟨natLitSupportedF_mono hExt hnat, fun hop =>
          let ⟨hT, hF⟩ := hbool hop
          ⟨isSome_of_ext hExt hT, isSome_of_ext hExt hF⟩⟩
  · intro T cvT caps hf heta
    rcases hCases T (.indInfo cvT caps) hf with ⟨hin, hnm⟩ | hf₀
    · have hT : cvT.name = T := hnm
      rw [← hT]
      exact hInd (.indInfo cvT caps) hin cvT caps rfl heta
    · rcases h.indEtaSlots T cvT caps hf₀ heta with ht | hr
      · exact Or.inl (towerSlotsAllF_mono hExt ht)
      · exact Or.inr (recSlotsAllF_mono hExt hr)
  · intro k cv mI rP rules hf rl hrl heta
    rcases hCases k (.recInfo cv mI rP rules) hf with ⟨hin, hnm⟩ | hf₀
    · have hk : cv.name = k := hnm
      rw [← hk]
      exact hRec (.recInfo cv mI rP rules) hin cv mI rP rules rfl rl hrl heta
    · exact recRuleEtaOf_mono hExt (h.recEtaSound k cv mI rP rules hf₀ rl hrl heta)
  · intro hp
    cases hf : (FEnv.pushAll L fe).find? punitName with
    | none => rw [hf] at hp; exact nomatch hp
    | some ci =>
      rcases hCases punitName ci hf with ⟨hin, hnm⟩ | hf₀
      · exact hPUnit ci hin hnm
      · exact isSome_of_ext hExt (h.punitPair (by rw [hf₀]; rfl))

theorem EnvClosedInv.push {fe : FEnv md} (hcanon : fe = mkFEnv fe.env) (h : EnvClosedInv fe)
    {ci : ConstantInfo md} (hfresh : fe.find? ci.name = none)
    (hci : ConstClosed (fe.push ci) ci)
    (hNat : ∀ op : NatBinOp, ci.name = op.key → natOpStoredF (fe.push ci) op.key = true →
      natLitSupportedF (fe.push ci) = true ∧
      (op = .beq ∨ op = .ble →
        ((fe.push ci).find? boolTrueName).isSome = true ∧
        ((fe.push ci).find? boolFalseName).isSome = true))
    (hInd : ∀ cvT caps, ci = .indInfo cvT caps → caps.eta = true →
      (fe.push ci).towerSlotsAllF cvT.name caps.etaFields = true ∨
      (fe.push ci).recSlotsAllF cvT.name caps.etaFields = true)
    (hRec : ∀ cv mI rP rules, ci = .recInfo cv mI rP rules →
      ∀ rl ∈ rules, rl.eta = true →
        recRuleEtaOf (fe.push ci).find? cv.name rl.ctor = true)
    (hPUnit : ci.name = punitName → ((fe.push ci).find? punitRecName).isSome = true) :
    EnvClosedInv (fe.push ci) := by
  have hfr : FreshNames fe.env ([ci].map (·.name)) := by
    refine ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun n hn => ?_⟩
    simp only [List.map_singleton, List.mem_singleton] at hn
    subst hn
    rw [← mkFEnv_find? fe.env ci.name, ← hcanon]
    exact hfresh
  exact h.pushAll hcanon hfr
    (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact hci)
    (fun op c hc heq hst => by simp only [List.mem_singleton] at hc; subst hc; exact hNat op heq hst)
    (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact hInd)
    (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact hRec)
    (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact hPUnit)

/-! ## Section 5: `NoOldAuxPushed` and `ClosedExt.of_pushChain_guards` -/

private theorem list_find?_append_of_nodup {k : Key md} {ci : ConstantInfo md} :
    ∀ (new base : List (ConstantInfo md)),
      ((new ++ base).map (·.name)).Nodup →
      base.find? (·.name == k) = some ci →
      (new ++ base).find? (·.name == k) = some ci
  | [], _, _, hb => hb
  | c :: rest, base, hnd, hb => by
    rw [List.cons_append, List.map_cons, List.nodup_cons] at hnd
    have hmem : ci ∈ base := List.mem_of_find?_eq_some hb
    have hkeq : (ci.name == k) = true :=
      List.find?_some (p := fun (x : ConstantInfo md) => x.name == k) hb
    have hcn : c.name ≠ k := by
      intro heq
      have hk : k ∈ ((rest ++ base).map (·.name)) :=
        List.mem_map.mpr ⟨ci, List.mem_append_right rest hmem, eq_of_beq hkeq⟩
      exact hnd.1 (heq ▸ hk)
    rw [List.cons_append, List.find?_cons, beq_false_of_ne hcn]
    exact list_find?_append_of_nodup rest base hnd.2 hb

private theorem list_find?_append_of_not_in_new {k : Key md} :
    ∀ (new base : List (ConstantInfo md)),
      (∀ c ∈ new, c.name ≠ k) →
      (new ++ base).find? (·.name == k) = base.find? (·.name == k)
  | [], _, _ => rfl
  | c :: rest, base, hne => by
    rw [List.cons_append, List.find?_cons, beq_false_of_ne (hne c List.mem_cons_self)]
    exact list_find?_append_of_not_in_new rest base (fun x hx => hne x (List.mem_cons_of_mem _ hx))

/-- `PushChain` from `Env.empty` through `feSnap` to `fe` preserves all lookups. -/
theorem PushChain.find?_ext {feSnap fe : FEnv md}
    (hSnap : PushChain Env.empty feSnap) (hStep : PushChain feSnap.env fe) :
    ∀ k ci, feSnap.find? k = some ci → fe.find? k = some ci := by
  intro k ci hfind
  rw [hSnap.find? k] at hfind
  rw [hStep.find? k]
  obtain ⟨new, hnew⟩ := hStep.2.1
  have hnd : NodupNames fe.env := hStep.2.2 (hSnap.2.2 List.nodup_nil)
  unfold NodupNames at hnd
  unfold Env.find? at hfind ⊢
  rw [hnew] at hnd ⊢
  exact list_find?_append_of_nodup new feSnap.env.consts hnd hfind

/-- For canonical `feSnap` and `fe` extending `feSnap` by `new`,
`newConstsC feSnap fe = new` and `fe.env.consts = newConstsC feSnap fe ++ feSnap.env.consts`. -/
theorem newConstsC_of_pushChain {feSnap fe : FEnv md}
    (hSnap : PushChain Env.empty feSnap) (hStep : PushChain feSnap.env fe) :
    fe.env.consts = newConstsC feSnap fe ++ feSnap.env.consts := by
  obtain ⟨new, hnew⟩ := hStep.2.1
  have hvsSnap : feSnap.visibleBelow = feSnap.env.consts.length := by
    calc feSnap.visibleBelow = (mkFEnv feSnap.env).visibleBelow := by rw [← hSnap.1]
      _ = feSnap.env.consts.length := mkFEnv_visibleBelow feSnap.env
  have hvsFe : fe.visibleBelow = fe.env.consts.length := by
    calc fe.visibleBelow = (mkFEnv fe.env).visibleBelow := by rw [← hStep.1]
      _ = fe.env.consts.length := mkFEnv_visibleBelow fe.env
  have hnc : newConstsC feSnap fe = new := by
    unfold newConstsC
    rw [hvsFe, hvsSnap, hnew, List.length_append, Nat.add_sub_cancel_right, List.take_left]
  rw [hnc, hnew]

theorem newConstsC_push_of_pushChain {feSnap fe : FEnv md}
    (hSnap : PushChain Env.empty feSnap) (hStep : PushChain feSnap.env fe)
    (ci : ConstantInfo md) :
    newConstsC feSnap (fe.push ci) = ci :: newConstsC feSnap fe := by
  have hvsSnap : feSnap.visibleBelow = feSnap.env.consts.length := by
    calc feSnap.visibleBelow = (mkFEnv feSnap.env).visibleBelow := by rw [← hSnap.1]
      _ = feSnap.env.consts.length := mkFEnv_visibleBelow feSnap.env
  have hvsFe : fe.visibleBelow = fe.env.consts.length := by
    calc fe.visibleBelow = (mkFEnv fe.env).visibleBelow := by rw [← hStep.1]
      _ = fe.env.consts.length := mkFEnv_visibleBelow fe.env
  obtain ⟨new, hnew⟩ := hStep.2.1
  unfold newConstsC
  show (ci :: fe.env.consts).take ((fe.visibleBelow + 1) - feSnap.visibleBelow) =
    ci :: fe.env.consts.take (fe.visibleBelow - feSnap.visibleBelow)
  have hle : feSnap.visibleBelow ≤ fe.visibleBelow := by
    rw [hvsSnap, hvsFe, hnew, List.length_append]; omega
  have hsub : fe.visibleBelow + 1 - feSnap.visibleBelow =
      (fe.visibleBelow - feSnap.visibleBelow) + 1 := by omega
  rw [hsub, List.take_succ_cons]

theorem newConstsC_trans_of_pushChain {feSnap fe fe' : FEnv md}
    (hSnap : PushChain Env.empty feSnap) (hStep : PushChain feSnap.env fe)
    (hNext : PushChain fe.env fe') :
    newConstsC feSnap fe' = newConstsC fe fe' ++ newConstsC feSnap fe := by
  have h1 := newConstsC_of_pushChain hSnap hStep
  have h2 := newConstsC_of_pushChain (hSnap.trans hStep) hNext
  have h3 := newConstsC_of_pushChain hSnap (hStep.trans hNext)
  rw [h1, ← List.append_assoc] at h2
  exact List.append_cancel_right (h3.symm.trans h2)

/-- O(1) check that key `k` is not a projection table (`projTableName T`) or
projection function (`projFnName T j`) for an inductive `T` already present
in `feSnap`. Immediately returns `true` for every key with `k.isProjFnShape = false`
without touching `feSnap`. -/
@[inline] def notOldProjAux (feSnap : FEnv md) : Key md → Bool
  | .aux T .projTable => (feSnap.find? T).isNone
  | .aux T (.projFn _) => (feSnap.find? T).isNone
  | _ => true

/-- None of the constants in `newConsts` is a projection table or projection
function for a type `T` already present in `feSnap`. -/
def NoOldAuxPushed (feSnap : FEnv md) (newConsts : List (ConstantInfo md)) : Prop :=
  ∀ c ∈ newConsts, notOldProjAux feSnap c.name = true

theorem notOldProjAux_of_not_isProjFnShape {feSnap : FEnv md} {k : Key md}
    (h : k.isProjFnShape = false) : notOldProjAux feSnap k = true := by
  cases k with
  | id _ | role _ => rfl
  | aux T d =>
    cases d <;> simp [Key.isProjFnShape, notOldProjAux] at h ⊢

theorem notOldProjAux_ne_projTable {feSnap : FEnv md} {k T : Key md}
    (h : notOldProjAux feSnap k = true) (hT : (feSnap.find? T).isSome = true) :
    k ≠ projTableName T := by
  intro heq
  subst heq
  simp only [projTableName, auxKey, notOldProjAux] at h
  cases hf : feSnap.find? T with
  | none => rw [hf] at hT; exact nomatch hT
  | some _ => rw [hf] at h; exact nomatch h

theorem notOldProjAux_ne_projFn {feSnap : FEnv md} {k T : Key md} {j : Nat}
    (h : notOldProjAux feSnap k = true) (hT : (feSnap.find? T).isSome = true) :
    k ≠ projFnName T j := by
  intro heq
  subst heq
  simp only [projFnName, auxKey, notOldProjAux] at h
  cases hf : feSnap.find? T with
  | none => rw [hf] at hT; exact nomatch hT
  | some _ => rw [hf] at h; exact nomatch h

theorem NoOldAuxPushed.nil (feSnap : FEnv md) : NoOldAuxPushed feSnap [] :=
  fun _ hm => nomatch hm

theorem NoOldAuxPushed.self (fe : FEnv md) :
    NoOldAuxPushed fe (newConstsC fe fe) := by
  have hnc : newConstsC fe fe = [] := by unfold newConstsC; simp
  rw [hnc]
  exact NoOldAuxPushed.nil fe

theorem NoOldAuxPushed.cons {feSnap : FEnv md} {c : ConstantInfo md}
    {cs : List (ConstantInfo md)}
    (hc : notOldProjAux feSnap c.name = true) (hcs : NoOldAuxPushed feSnap cs) :
    NoOldAuxPushed feSnap (c :: cs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hc
  · exact hcs x hx'

theorem NoOldAuxPushed.cons_of_not_isProjFnShape {feSnap : FEnv md} {c : ConstantInfo md}
    {cs : List (ConstantInfo md)}
    (hc : c.name.isProjFnShape = false) (hcs : NoOldAuxPushed feSnap cs) :
    NoOldAuxPushed feSnap (c :: cs) :=
  hcs.cons (notOldProjAux_of_not_isProjFnShape hc)

theorem NoOldAuxPushed.append {feSnap : FEnv md} {xs ys : List (ConstantInfo md)}
    (hx : NoOldAuxPushed feSnap xs) (hy : NoOldAuxPushed feSnap ys) :
    NoOldAuxPushed feSnap (xs ++ ys) := by
  intro c hc
  rcases List.mem_append.mp hc with h1 | h2
  · exact hx c h1
  · exact hy c h2

/-- O(|cs|) runtime check for `NoOldAuxPushed` (used e.g. on `.indDecl`/`.basisDecl`
added slices). -/
theorem NoOldAuxPushed.of_all {feSnap : FEnv md} {cs : List (ConstantInfo md)}
    (h : cs.all (fun c => notOldProjAux feSnap c.name) = true) :
    NoOldAuxPushed feSnap cs :=
  List.all_eq_true.mp h

/-- Pushing any non-projection-shaped constant (`.thmInfo`, `.defnInfo`, `.axiomInfo`,
etc.) preserves `NoOldAuxPushed feSnap (newConstsC feSnap fe)` in O(1). -/
theorem NoOldAuxPushed.push_nonProj {feSnap fe : FEnv md}
    (hSnap : PushChain Env.empty feSnap) (hStep : PushChain feSnap.env fe)
    {ci : ConstantInfo md} (hci : ci.name.isProjFnShape = false)
    (hPrev : NoOldAuxPushed feSnap (newConstsC feSnap fe)) :
    NoOldAuxPushed feSnap (newConstsC feSnap (fe.push ci)) := by
  rw [newConstsC_push_of_pushChain hSnap hStep ci]
  exact hPrev.cons_of_not_isProjFnShape hci

/-- Extending `fe` to `fe'` with an O(|added|) boolean check on `newConstsC fe fe'`
preserves `NoOldAuxPushed feSnap (newConstsC feSnap fe')`. -/
theorem NoOldAuxPushed.of_step_check {feSnap fe fe' : FEnv md}
    (hSnap : PushChain Env.empty feSnap) (hStep : PushChain feSnap.env fe)
    (hNext : PushChain fe.env fe')
    (hPrev : NoOldAuxPushed feSnap (newConstsC feSnap fe))
    (hCheck : (newConstsC fe fe').all (fun c => notOldProjAux feSnap c.name) = true) :
    NoOldAuxPushed feSnap (newConstsC feSnap fe') := by
  rw [newConstsC_trans_of_pushChain hSnap hStep hNext]
  exact (NoOldAuxPushed.of_all hCheck).append hPrev

/-- **O(1) `ClosedExt` construction from `PushChain` + `EnvClosed` + runtime guards.** -/
theorem ClosedExt.of_pushChain_guards {feSnap fe : FEnv md}
    (hSnap : PushChain Env.empty feSnap)
    (hStep : PushChain feSnap.env fe)
    (hClosed : EnvClosed feSnap)
    (hNat : natLitSupportedF fe = natLitSupportedF feSnap)
    (hStr : strLitSupportedF fe = strLitSupportedF feSnap)
    (hPUnit : (feSnap.find? punitName).isSome = true →
      (fe.find? punitRecName).isSome = (feSnap.find? punitRecName).isSome)
    (hNoAux : NoOldAuxPushed feSnap (newConstsC feSnap fe)) :
    ClosedExt feSnap fe where
  ext := PushChain.find?_ext hSnap hStep
  closed₁ := hClosed
  natLit := hNat
  strLit := hStr
  punitRec hpu := by
    have heq := hPUnit hpu
    cases hf : feSnap.find? punitRecName with
    | some ci => exact PushChain.find?_ext hSnap hStep punitRecName ci hf
    | none =>
      rw [hf] at heq
      exact Option.not_isSome_iff_eq_none.mp (by simp [heq])
  projTable T hT := by
    rw [hSnap.find?, hStep.find?]
    unfold Env.find?
    rw [newConstsC_of_pushChain hSnap hStep]
    exact list_find?_append_of_not_in_new _ _ fun c hc =>
      notOldProjAux_ne_projTable (hNoAux c hc) hT
  projFn T j hT := by
    rw [hSnap.find?, hStep.find?]
    unfold Env.find?
    rw [newConstsC_of_pushChain hSnap hStep]
    exact list_find?_append_of_not_in_new _ _ fun c hc =>
      notOldProjAux_ne_projFn (hNoAux c hc) hT

/-- When `feSnap` satisfies `EnvClosedInv`, `punitRec` is automatic (zero check needed). -/
theorem ClosedExt.of_pushChain_guards_inv {feSnap fe : FEnv md}
    (hSnap : PushChain Env.empty feSnap)
    (hStep : PushChain feSnap.env fe)
    (hInv : EnvClosedInv feSnap)
    (hNat : natLitSupportedF fe = natLitSupportedF feSnap)
    (hStr : strLitSupportedF fe = strLitSupportedF feSnap)
    (hNoAux : NoOldAuxPushed feSnap (newConstsC feSnap fe)) :
    ClosedExt feSnap fe :=
  ClosedExt.of_pushChain_guards hSnap hStep hInv.toEnvClosed hNat hStr
    (fun hpu => by
      have hpr := hInv.punitPair hpu
      rw [hpr, isSome_of_ext (PushChain.find?_ext hSnap hStep) hpr])
    hNoAux

/-- Transport `ClosedExt` across a view `feView` with `feView.find? = feSnap.find?`
(as used by `PhaseAPar.commitWindow`). -/
theorem ClosedExt.of_find?_eq_left {feView feSnap fe : FEnv md}
    (hView : feView.find? = feSnap.find?) (h : ClosedExt feSnap fe) :
    ClosedExt feView fe where
  ext k ci hf := h.ext k ci (by rw [← hView]; exact hf)
  closed₁ := h.closed₁.of_find?_eq hView.symm
  natLit := by
    have hEq : natLitSupportedF feView = natLitSupportedF feSnap := by
      unfold natLitSupportedF; rw [hView]
    rw [hEq]; exact h.natLit
  strLit := by
    have hEq : strLitSupportedF feView = strLitSupportedF feSnap := by
      unfold strLitSupportedF natLitSupportedF; rw [hView]
    rw [hEq]; exact h.strLit
  punitRec hpu := by
    rw [hView] at hpu ⊢; exact h.punitRec hpu
  projTable T hT := by
    rw [hView] at hT ⊢; exact h.projTable T hT
  projFn T j hT := by
    rw [hView] at hT ⊢; exact h.projFn T j hT

/-! ## Section 6: Basis declarations (`checkBasisDeclC`) -/

private def exprRolesIn (rs : List Role) : Expr md → Bool
  | .bvar _ | .sort _ => true
  | .lit _ => false
  | .const (.role r) _ => rs.contains r
  | .const _ _ => false
  | .fvar _ ty => exprRolesIn rs ty
  | .app f a => exprRolesIn rs f && exprRolesIn rs a
  | .lam ty b _ | .forallE ty b _ => exprRolesIn rs ty && exprRolesIn rs b
  | .letE ty v b _ => exprRolesIn rs ty && exprRolesIn rs v && exprRolesIn rs b
  | .proj (.role r) _ sub => rs.contains r && exprRolesIn rs sub
  | .proj _ _ _ => false

private theorem constsResolveFP_of_exprRolesIn {fe : FEnv md} {rs : List Role}
    (hrs : ∀ r ∈ rs, (fe.find? (roleKey r)).isSome = true) :
    ∀ {e : Expr md}, exprRolesIn rs e = true → constsResolveFP fe e = true := by
  intro e
  induction e with
  | bvar _ | sort _ => intro _; rfl
  | lit _ => intro h; exact nomatch h
  | const k us =>
    cases k with
    | role r =>
      intro h
      exact hrs r (by simpa [exprRolesIn] using h)
    | id _ | aux _ _ => intro h; exact nomatch h
  | fvar _ ty ih => intro h; exact ih h
  | app f a ihf iha =>
    intro h
    simp only [exprRolesIn, Bool.and_eq_true] at h
    simp only [constsResolveFP_app, Bool.and_eq_true]
    exact ⟨ihf h.1, iha h.2⟩
  | lam ty b _ iht ihb =>
    intro h
    simp only [exprRolesIn, Bool.and_eq_true] at h
    simp only [constsResolveFP_lam, Bool.and_eq_true]
    exact ⟨iht h.1, ihb h.2⟩
  | forallE ty b _ iht ihb =>
    intro h
    simp only [exprRolesIn, Bool.and_eq_true] at h
    simp only [constsResolveFP_forallE, Bool.and_eq_true]
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty v b _ iht ihv ihb =>
    intro h
    simp only [exprRolesIn, Bool.and_eq_true] at h
    simp only [constsResolveFP_letE, Bool.and_eq_true]
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj sn _ sub ih =>
    cases sn with
    | role r =>
      intro h
      simp only [exprRolesIn, Bool.and_eq_true] at h
      simp only [constsResolveFP_proj, Bool.and_eq_true]
      exact ⟨hrs r (by simpa using h.1), ih h.2⟩
    | id _ | aux _ _ => intro h; exact nomatch h

private def constRolesIn (rs : List Role) : ConstantInfo md → Bool
  | .axiomInfo cv | .thmInfo cv _ | .indInfo cv _ | .ctorInfo cv _ _ =>
    exprRolesIn rs cv.type
  | .defnInfo cv val _ => exprRolesIn rs cv.type && exprRolesIn rs val
  | .recInfo cv _ _ rules =>
    exprRolesIn rs cv.type &&
    rules.all fun rl =>
      exprRolesIn rs rl.rhs &&
      (match rl.ctor with | .role r => rs.contains r | _ => false) &&
      (match rl.fire with
       | .nested _ pins => pins.all (exprRolesIn rs)
       | _ => true)
  | .projInfo tbl =>
    (match tbl.ctor with | .role r => rs.contains r | _ => false) &&
    tbl.bodies.all (exprRolesIn rs)

private theorem constClosed_of_constRolesIn {fe : FEnv md} {rs : List Role}
    (hrs : ∀ r ∈ rs, (fe.find? (roleKey r)).isSome = true)
    {ci : ConstantInfo md} (h : constRolesIn rs ci = true) :
    ConstClosed fe ci := by
  cases ci with
  | axiomInfo cv | thmInfo cv _ | indInfo cv _ | ctorInfo cv _ _ =>
    exact constsResolveFP_of_exprRolesIn hrs h
  | defnInfo cv val _ =>
    simp only [constRolesIn, Bool.and_eq_true] at h
    exact ⟨constsResolveFP_of_exprRolesIn hrs h.1, constsResolveFP_of_exprRolesIn hrs h.2⟩
  | recInfo cv _ _ rules =>
    simp only [constRolesIn, Bool.and_eq_true] at h
    refine ⟨constsResolveFP_of_exprRolesIn hrs h.1, fun rl hrl => ?_⟩
    have hrule := List.all_eq_true.mp h.2 rl hrl
    simp only [Bool.and_eq_true] at hrule
    refine ⟨constsResolveFP_of_exprRolesIn hrs hrule.1.1, ?_, ?_⟩
    · cases hct : rl.ctor with
      | role r =>
        have hr := hrule.1.2
        rw [hct] at hr
        exact hrs r (by simpa using hr)
      | id _ | aux _ _ =>
        have hr := hrule.1.2
        rw [hct] at hr
        exact nomatch hr
    · intro lvls pins hfire p hp
      have hf := hrule.2
      rw [hfire] at hf
      exact constsResolveFP_of_exprRolesIn hrs (List.all_eq_true.mp hf p hp)
  | projInfo tbl =>
    simp only [constRolesIn, Bool.and_eq_true] at h
    refine ⟨?_, fun i b hb => ?_⟩
    · cases hct : tbl.ctor with
      | role r =>
        have hr := h.1
        rw [hct] at hr
        exact hrs r (by simpa using hr)
      | id _ | aux _ _ =>
        have hr := h.1
        rw [hct] at hr
        exact nomatch hr
    · exact constsResolveFP_of_exprRolesIn hrs
        ((Array.all_eq_true_iff_forall_mem.mp h.2) b (Array.mem_of_getElem? hb))

private def basisRoles : BasisKind → List Role
  | .eqK => [.eq, .eqRefl, .eqRec]
  | .natK => [.nat, .natZero, .natSucc, .natRec]
  | .punitK => [.punit, .punitUnit, .punitRec]
  | .emptyK => [.empty, .emptyRec]
  | .falseK => [.false, .falseRec]
  | .quotK => [.eq, .quot, .quotMk, .quotLift, .quotInd, .quotSound]

private theorem basisDeclsA_rolesIn (kind : BasisKind) :
    (kind.declsA (md := md)).all (constRolesIn (basisRoles kind)) = true := by
  cases kind <;> rfl

private theorem basisDeclsA_noDefn (kind : BasisKind) :
    (kind.declsA (md := md)).all (fun c => match c with | .defnInfo .. => false | _ => true) = true := by
  cases kind <;> rfl

private theorem basisDeclsA_indEtaZero (kind : BasisKind) :
    (kind.declsA (md := md)).all (fun c =>
      match c with | .indInfo _ caps => !caps.eta || caps.etaFields == 0 | _ => true) = true := by
  cases kind <;> rfl

private theorem basisDeclsA_notProjFnShape (kind : BasisKind) :
    (kind.declsA (md := md)).all (fun c => !c.name.isProjFnShape) = true := by
  cases kind <;> rfl

private theorem basisDeclsA_nonPUnit_noEta (kind : BasisKind) (h : kind ≠ .punitK) :
    (kind.declsA (md := md)).all (fun c =>
      match c with
      | .recInfo _ _ _ rules => rules.all (fun rl => !rl.eta)
      | _ => true) = true := by
  cases kind <;> first | rfl | exact absurd rfl h

private theorem basisDeclsA_nonPUnit_noPUnit (kind : BasisKind) (h : kind ≠ .punitK) :
    (kind.declsA (md := md)).all (fun c =>
      match c.name with | .role .punit => false | _ => true) = true := by
  cases kind <;> first | rfl | exact absurd rfl h

private theorem foldlM_installBasisDeclF :
    ∀ (L : List (ConstantInfo md)) (fe : FEnv md),
      fe = mkFEnv fe.env →
      Yields (L.foldlM (installBasisDeclF (m := CheckCM md)) fe)
        (fun fe' => fe' = FEnv.pushAll L fe ∧ FreshNames fe.env (L.map (·.name)))
  | [], fe, _ => by
    simp only [List.foldlM_nil]
    exact Yields.pure ⟨rfl, FreshNames.nil _⟩
  | c :: rest, fe, hcanon => by
    simp only [List.foldlM_cons]
    refine Yields.bind' (Q := fun fe₁ => fe₁ = fe.push c ∧ fe.find? c.name = none) ?_
      fun fe₁ hfe₁ => ?_
    · unfold installBasisDeclF
      yields
      all_goals exact Yields.pure ⟨rfl, Option.isNone_iff_eq_none.mp (by assumption)⟩
    · obtain ⟨rfl, hfrC⟩ := hfe₁
      refine Yields.mono (foldlM_installBasisDeclF rest (fe.push c) (mkFEnv_push_eq hcanon c)) ?_
      rintro fe' ⟨rfl, hfrRest⟩
      have hfrEnv : fe.env.find? c.name = none := by
        rw [← mkFEnv_find? fe.env c.name, ← hcanon]; exact hfrC
      exact ⟨rfl, FreshNames.cons_of (c := c) hfrEnv hfrRest⟩

theorem checkBasisDeclC_envClosedInv {fe : FEnv md} (hcanon : fe = mkFEnv fe.env)
    (hInv : EnvClosedInv fe) (kind : BasisKind) :
    Yields (checkBasisDeclC fe kind)
      (fun fe' =>
        fe' = FEnv.pushAll kind.declsA fe ∧
        FreshNames fe.env (kind.declsA.map (·.name)) ∧
        EnvClosedInv fe' ∧
        ∀ c ∈ kind.declsA (md := md), c.name.isProjFnShape = false) := by
  have hfold : (kind = .quotK → fe.find? eqName = some eqA) →
      Yields (kind.declsA.foldlM (installBasisDeclF (m := CheckCM md)) fe)
        (fun fe' =>
          fe' = FEnv.pushAll kind.declsA fe ∧
          FreshNames fe.env (kind.declsA.map (·.name)) ∧
          EnvClosedInv fe' ∧
          ∀ c ∈ kind.declsA (md := md), c.name.isProjFnShape = false) := by
    intro hquot
    refine Yields.mono (foldlM_installBasisDeclF kind.declsA fe hcanon) ?_
    rintro fe' ⟨rfl, hfr⟩
    obtain ⟨_, hExt, hIn, _⟩ := find?_pushAll_props kind.declsA hcanon hfr
    have hInKey : ∀ (c : ConstantInfo md) (k : Key md),
        c ∈ kind.declsA → c.name = k →
        (FEnv.pushAll kind.declsA fe).find? k = some c :=
      fun c k hc hnm => hnm ▸ hIn c hc
    have hrs : ∀ r ∈ basisRoles kind,
        ((FEnv.pushAll kind.declsA fe).find? (roleKey r)).isSome = true := by
      intro r hr
      cases kind with
      | eqK =>
        simp only [basisRoles, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · rw [hInKey eqA (roleKey .eq) (by simp [BasisKind.declsA]) rfl]; rfl
        · rw [hInKey eqReflA (roleKey .eqRefl) (by simp [BasisKind.declsA]) rfl]; rfl
        · rw [hInKey eqRecA (roleKey .eqRec) (by simp [BasisKind.declsA]) rfl]; rfl
      | natK =>
        simp only [basisRoles, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · rw [hInKey natA (roleKey .nat) (by simp [BasisKind.declsA]) rfl]; rfl
        · rw [hInKey natZeroA (roleKey .natZero) (by simp [BasisKind.declsA]) rfl]; rfl
        · rw [hInKey natSuccA (roleKey .natSucc) (by simp [BasisKind.declsA]) rfl]; rfl
        · rw [hInKey natRecA (roleKey .natRec) (by simp [BasisKind.declsA]) rfl]; rfl
      | punitK =>
        simp only [basisRoles, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · rw [hInKey punitA (roleKey .punit) (by simp [BasisKind.declsA]) rfl]; rfl
        · rw [hInKey punitUnitA (roleKey .punitUnit) (by simp [BasisKind.declsA]) rfl]; rfl
        · rw [hInKey punitRecA (roleKey .punitRec) (by simp [BasisKind.declsA]) rfl]; rfl
      | emptyK =>
        simp only [basisRoles, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hInKey emptyA (roleKey .empty) (by simp [BasisKind.declsA]) rfl]; rfl
        · rw [hInKey emptyRecA (roleKey .emptyRec) (by simp [BasisKind.declsA]) rfl]; rfl
      | falseK =>
        simp only [basisRoles, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hInKey falseA (roleKey .false) (by simp [BasisKind.declsA]) rfl]; rfl
        · rw [hInKey falseRecA (roleKey .falseRec) (by simp [BasisKind.declsA]) rfl]; rfl
      | quotK =>
        simp only [basisRoles, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hExt eqName eqA (hquot rfl)]; rfl
        · rw [hInKey quotA (roleKey .quot) (by simp [BasisKind.declsA]) rfl]; rfl
        · rw [hInKey quotMkA (roleKey .quotMk) (by simp [BasisKind.declsA]) rfl]; rfl
        · rw [hInKey quotLiftA (roleKey .quotLift) (by simp [BasisKind.declsA]) rfl]; rfl
        · rw [hInKey quotIndA (roleKey .quotInd) (by simp [BasisKind.declsA]) rfl]; rfl
        · rw [hInKey quotSoundA (roleKey .quotSound) (by simp [BasisKind.declsA]) rfl]; rfl
    refine ⟨rfl, hfr, hInv.pushAll hcanon hfr ?_ ?_ ?_ ?_ ?_, ?_⟩
    · intro c hc
      exact constClosed_of_constRolesIn hrs
        (List.all_eq_true.mp (basisDeclsA_rolesIn kind) c hc)
    · intro op c hc hnm hst
      have hnd := List.all_eq_true.mp (basisDeclsA_noDefn kind) c hc
      unfold natOpStoredF at hst
      rw [← hnm, hIn c hc] at hst
      cases c <;> simp at hnd hst
    · intro c hc cvT caps hci heta
      have h0 := List.all_eq_true.mp (basisDeclsA_indEtaZero kind) c hc
      subst hci
      simp only [heta, Bool.not_true, Bool.false_or, beq_iff_eq] at h0
      left
      rw [h0]
      rfl
    · intro c hc cv mI rP rules hci rl hrl heta
      by_cases hpu : kind = .punitK
      · subst hpu
        simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact nomatch hci
        · exact nomatch hci
        · have hpuInd := hInKey punitA punitName (by simp [BasisKind.declsA]) rfl
          have hpuCtor := hInKey punitUnitA punitUnitName (by simp [BasisKind.declsA]) rfl
          cases hci
          simp only [List.mem_singleton] at hrl
          subst hrl
          unfold recRuleEtaOf
          change (match (FEnv.pushAll BasisKind.punitK.declsA fe).find? punitUnitName with
            | some (.ctorInfo cvj _ _) => _
            | _ => false) = true
          rw [hpuCtor]
          change (match (FEnv.pushAll BasisKind.punitK.declsA fe).find? punitName with
            | some (.indInfo cvT caps) => _
            | _ => false) = true
          rw [hpuInd]
          rfl
      · have hne := List.all_eq_true.mp (basisDeclsA_nonPUnit_noEta kind hpu) c hc
        subst hci
        have hrlF := List.all_eq_true.mp hne rl hrl
        rw [heta] at hrlF
        exact nomatch hrlF
    · intro c hc hnm
      by_cases hpu : kind = .punitK
      · subst hpu
        rw [hInKey punitRecA punitRecName (by simp [BasisKind.declsA]) rfl]; rfl
      · have hnp := List.all_eq_true.mp (basisDeclsA_nonPUnit_noPUnit kind hpu) c hc
        rw [hnm] at hnp
        exact nomatch hnp
    · intro c hc
      have hnp := List.all_eq_true.mp (basisDeclsA_notProjFnShape kind) c hc
      cases hb : c.name.isProjFnShape <;> simp [hb] at hnp ⊢
  unfold checkBasisDeclC
  yields
  all_goals exact hfold (by intro hk; first | (subst hk; assumption) | exact absurd hk (by assumption))

/-! ## Section 7: Uniform inductive blocks (`checkBlockS`) -/

theorem notOldProjAux_anti {feSnap fe : FEnv md}
    (hExt : ∀ k ci, feSnap.find? k = some ci → fe.find? k = some ci)
    {k : Key md} (h : notOldProjAux fe k = true) : notOldProjAux feSnap k = true := by
  cases k with
  | id _ | role _ => rfl
  | aux T d =>
    cases d with
    | projTable | projFn _ =>
      simp only [notOldProjAux] at h ⊢
      cases hf : feSnap.find? T with
      | none => rfl
      | some ci => rw [hExt T ci hf] at h; exact nomatch h
    | _ => rfl

private theorem unwrapOr_yields {α : Type} (o : Option α) (e : CheckError md) :
    Yields (unwrapOr (m := CheckCM md) o e) (fun a => o = some a) := by
  cases o with
  | none => exact Yields.ofThrow
  | some a => exact Yields.pure rfl

private theorem pushAll_canon {fe : FEnv md} (hcanon : fe = mkFEnv fe.env) :
    ∀ (L : List (ConstantInfo md)),
      FEnv.pushAll L fe = mkFEnv (FEnv.pushAll L fe).env
  | [] => hcanon
  | c :: rest => pushAll_canon (mkFEnv_push_eq hcanon c) rest

private theorem freshNames_of_newNamesFreshC {fe : FEnv md} (hcanon : fe = mkFEnv fe.env)
    (L : List (ConstantInfo md)) (hc : newNamesFreshC fe (FEnv.pushAll L fe) = true) :
    FreshNames fe.env (L.map (·.name)) := by
  have hc' : indShapeKeysNodup {} (L.reverse.map (·.name)) = true ∧
      (L.reverse.map (·.name)).all (fun n => (fe.find? n).isNone) = true := by
    simpa only [newNamesFreshC, PushBlock.newConstsC_pushAll, Bool.and_eq_true] using hc
  obtain ⟨hnd, hall⟩ := hc'
  rw [indShapeKeysNodup_spec, List.map_reverse] at hnd
  rw [List.all_eq_true] at hall
  refine ⟨(List.reverse_perm _).nodup_iff.mp hnd.1, fun n hn => ?_⟩
  rw [← mkFEnv_find? fe.env n, ← hcanon]
  exact Option.isNone_iff_eq_none.mp
    (hall n (by rw [List.map_reverse, List.mem_reverse]; exact hn))

private theorem FreshNames.split_pushAll :
    ∀ (A B : List (ConstantInfo md)) {fe : FEnv md},
      FreshNames fe.env ((A ++ B).map (·.name)) →
      FreshNames fe.env (A.map (·.name)) ∧
      FreshNames (FEnv.pushAll A fe).env (B.map (·.name))
  | [], B, fe, h => ⟨FreshNames.nil _, h⟩
  | c :: rest, B, fe, h => by
    have hstep : FreshNames (fe.push c).env ((rest ++ B).map (·.name)) :=
      FreshNames.step (c := c) (by simpa [List.cons_append, List.map_cons] using h)
    obtain ⟨hA', hB'⟩ := FreshNames.split_pushAll rest B hstep
    have hfrC : fe.env.find? c.name = none := h.2 c.name (by simp)
    exact ⟨FreshNames.cons_of (c := c) hfrC hA', hB'⟩

private theorem FreshNames.append_pushAll :
    ∀ (A B : List (ConstantInfo md)) {fe : FEnv md},
      FreshNames fe.env (A.map (·.name)) →
      FreshNames (FEnv.pushAll A fe).env (B.map (·.name)) →
      FreshNames fe.env ((A ++ B).map (·.name))
  | [], B, _, _, hB => hB
  | c :: rest, B, fe, hA, hB => by
    have hfrC : fe.env.find? c.name = none := hA.2 c.name List.mem_cons_self
    have hA' : FreshNames (fe.push c).env (rest.map (·.name)) := FreshNames.step (c := c) hA
    have hRest := FreshNames.append_pushAll rest B hA' hB
    simpa [List.cons_append, List.map_cons] using FreshNames.cons_of (c := c) hfrC hRest

private theorem exprWFC_constsResolveFP {fe : FEnv md} {lps : List LevelParam} {k : Nat}
    {e : Expr md} (h : exprWFC fe lps k e = true) :
    constsResolveFP fe e = true := by
  unfold exprWFC at h
  simp only [Bool.and_eq_true] at h
  rw [← constsResolveFC_eq_FP]
  exact h.1.2

private theorem constWFC_type_resolve {fe : FEnv md} {c : ConstantInfo md}
    (h : constWFC fe c = true) :
    constsResolveFP fe c.toConstantVal.type = true := by
  unfold constWFC at h
  simp only [Bool.and_eq_true] at h
  exact exprWFC_constsResolveFP h.1

private theorem constWFC_rec_closed {fe : FEnv md} {cv : ConstantVal md} {mI rP : Nat}
    {rules : List (RecRule md)}
    (hwf : constWFC fe (.recInfo cv mI rP rules) = true)
    (hctors : ∀ rl ∈ rules, (fe.find? rl.ctor).isSome = true) :
    ConstClosed fe (.recInfo cv mI rP rules) := by
  unfold constWFC at hwf
  simp only [Bool.and_eq_true] at hwf
  refine ⟨exprWFC_constsResolveFP hwf.1, fun rl hrl => ?_⟩
  have hrule := List.all_eq_true.mp hwf.2 rl hrl
  simp only [Bool.and_eq_true] at hrule
  refine ⟨exprWFC_constsResolveFP hrule.1, hctors rl hrl, ?_⟩
  intro lvls pins hfire p hp
  have hn := hrule.2
  rw [hfire] at hn
  unfold nestedFireWFC at hn
  simp only [Bool.and_eq_true] at hn
  exact exprWFC_constsResolveFP (List.all_eq_true.mp hn.1.2 p hp)

private theorem constWFC_proj_closed {fe : FEnv md} {tbl : ProjTable md}
    (hwf : constWFC fe (.projInfo tbl) = true)
    (hctor : (fe.find? tbl.ctor).isSome = true) :
    ConstClosed fe (.projInfo tbl) := by
  unfold constWFC at hwf
  simp only [Bool.and_eq_true] at hwf
  refine ⟨hctor, fun i b hb => ?_⟩
  exact exprWFC_constsResolveFP
    ((Array.all_eq_true_iff_forall_mem.mp hwf.2.2) b (Array.mem_of_getElem? hb))

private theorem newConstsWFC_pushAll {fe : FEnv md} (L : List (ConstantInfo md))
    (hwf : newConstsWFC fe (FEnv.pushAll L fe) = true) :
    ∀ c ∈ L, constWFC (FEnv.pushAll L fe) c = true := by
  unfold newConstsWFC at hwf
  rw [PushBlock.newConstsC_pushAll] at hwf
  have hall := List.all_eq_true.mp hwf
  intro c hc
  exact hall c (List.mem_reverse.mpr hc)

private def blockIndInfos (p₁ : BlockShape md) (isRec : Bool) :
    List (ConstantVal md) → Nat → List (ConstantInfo md)
  | [], _ => []
  | cvTa :: rest, i =>
    .indInfo cvTa (blockCapsAt p₁ i isRec) :: blockIndInfos p₁ isRec rest (i + 1)

private theorem consBlockIndsF_eq_blockIndInfos (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat) (fe : FEnv md),
      consBlockIndsF p₁ isRec cvTas i fe = FEnv.pushAll (blockIndInfos p₁ isRec cvTas i) fe
  | [], _, _ => rfl
  | _ :: rest, i, _ => consBlockIndsF_eq_blockIndInfos p₁ isRec rest (i + 1) _

private theorem mem_blockIndInfos (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat) {c : ConstantInfo md},
      c ∈ blockIndInfos p₁ isRec cvTas i →
      ∃ k, ∃ hk : k < cvTas.length, c = .indInfo cvTas[k] (blockCapsAt p₁ (i + k) isRec)
  | [], _, _, hm => nomatch hm
  | cvTa :: rest, i, c, hm => by
    simp only [blockIndInfos, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact ⟨0, Nat.zero_lt_succ _, by simp⟩
    · obtain ⟨k, hk, hceq⟩ := mem_blockIndInfos p₁ isRec rest (i + 1) hm'
      exact ⟨k + 1, Nat.succ_lt_succ hk, by
        simpa [Nat.add_assoc, Nat.add_comm 1] using hceq⟩

private def blockCtorInfos (nP : Nat) :
    List (List (ConstantVal md × Nat)) → List (ConstantInfo md)
  | [] => []
  | cs :: rest =>
    cs.map (fun c => ConstantInfo.ctorInfo c.1 nP c.2) ++ blockCtorInfos nP rest

private theorem consBlockCtorsF_eq_blockCtorInfos (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))) (fe : FEnv md),
      consBlockCtorsF nP css fe = FEnv.pushAll (blockCtorInfos nP css) fe
  | [], _ => rfl
  | cs :: rest, fe => by
    simp only [consBlockCtorsF, blockCtorInfos]
    rw [consBlockCtorsF_eq_blockCtorInfos nP rest, PushBlock.consSumCtorsF_eq_pushAll,
      PushBlock.pushAllF_append]

private theorem mem_blockCtorInfos (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))) {c : ConstantInfo md},
      c ∈ blockCtorInfos nP css ↔
      ∃ cs ∈ css, ∃ ct ∈ cs, c = .ctorInfo ct.1 nP ct.2
  | [] => by simp [blockCtorInfos]
  | cs :: rest => by
    simp only [blockCtorInfos, List.mem_append, List.mem_map, mem_blockCtorInfos nP rest]
    constructor
    · rintro (⟨ct, hct, rfl⟩ | ⟨cs', hcs', ct, hct, rfl⟩)
      · exact ⟨cs, List.mem_cons_self, ct, hct, rfl⟩
      · exact ⟨cs', List.mem_cons_of_mem _ hcs', ct, hct, rfl⟩
    · rintro ⟨cs', hcs', ct, hct, rfl⟩
      rcases List.mem_cons.mp hcs' with rfl | hcs''
      · exact Or.inl ⟨ct, hct, rfl⟩
      · exact Or.inr ⟨cs', hcs'', ct, hct, rfl⟩

private theorem checkConstantValF_guards (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md)
    (cv : ConstantVal md) :
    Yields (checkConstantValF ops fe cv)
      (fun cvA => cvA.name = cv.name ∧ fe.find? cv.name = none ∧
        cv.name.isProjFnShape = false ∧ reservedBasisNames.contains cv.name = false) := by
  unfold checkConstantValF
  yields
  all_goals
    exact Yields.pure ⟨rfl,
      Option.not_isSome_iff_eq_none.mp (by assumption),
      Bool.eq_false_iff.mpr (by assumption),
      Bool.eq_false_iff.mpr (by assumption)⟩

private theorem checkSumTeleF_guards (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md)
    (cv : ConstantVal md) (n : Nat) (cvTa₀ : ConstantVal md)
    (h0 : cvTa₀.name = cv.name ∧ fe.find? cv.name = none ∧
      cv.name.isProjFnShape = false ∧ reservedBasisNames.contains cv.name = false) :
    Yields (checkSumTeleF ops fe cv n cvTa₀)
      (fun r => r.1.name = cv.name ∧ fe.find? cv.name = none ∧
        cv.name.isProjFnShape = false ∧ reservedBasisNames.contains cv.name = false) := by
  unfold checkSumTeleF
  split
  · exact Yields.pure h0
  · ybind
    refine Yields.bind' (checkConstantValF_guards ops fe _) fun cvTa hcv => ?_
    exact Yields.pure hcv

private theorem checkBlockTeleF_guards (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md)
    (nP : Nat) (ms : MemberShape md) :
    Yields (checkBlockTeleF ops fe nP ms)
      (fun r => r.1.name = ms.cvT.name ∧ fe.find? ms.cvT.name = none ∧
        ms.cvT.name.isProjFnShape = false ∧ reservedBasisNames.contains ms.cvT.name = false) := by
  unfold checkBlockTeleF
  refine Yields.bind' (checkConstantValF_guards ops fe ms.cvT) fun cvTa₀ h0 => ?_
  refine Yields.bind' (checkSumTeleF_guards ops fe ms.cvT _ cvTa₀ h0) fun r hr => ?_
  yields
  all_goals exact Yields.pure hr

private theorem checkBlockTelesF_guards (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md)
    (nP : Nat) :
    ∀ (mss : List (MemberShape md)),
      Yields (checkBlockTelesF ops fe nP mss)
        (fun rs => rs.length = mss.length ∧
          ∀ i (hi : i < rs.length),
            rs[i].1.name = (mss.getD i default).cvT.name ∧
            fe.find? rs[i].1.name = none ∧
            rs[i].1.name.isProjFnShape = false ∧
            reservedBasisNames.contains rs[i].1.name = false)
  | [] => by
    unfold checkBlockTelesF
    exact Yields.pure ⟨rfl, fun _ hi => nomatch hi⟩
  | ms :: rest => by
    unfold checkBlockTelesF
    refine Yields.bind' (checkBlockTeleF_guards ops fe nP ms) fun r hr => ?_
    refine Yields.bind' (checkBlockTelesF_guards ops fe nP rest) fun rs hrs => ?_
    refine Yields.pure ⟨by simp [hrs.1], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getD_cons_zero]
      exact ⟨hr.1, hr.1 ▸ hr.2.1, hr.1 ▸ hr.2.2.1, hr.1 ▸ hr.2.2.2⟩
    | succ j =>
      simp only [List.getElem_cons_succ, List.getD_cons_succ]
      exact hrs.2 j (Nat.lt_of_succ_lt_succ hi)

private theorem checkBlockIndsF_guards (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md)
    (p : BlockParts md) (isRec : Bool) :
    Yields (checkBlockIndsF ops fe p isRec)
      (fun r =>
        r.1 = FEnv.pushAll (blockIndInfos r.2.2 isRec r.2.1 0) fe ∧
        r.2.2.members = p.members ∧
        r.2.1.length = r.2.2.members.length ∧
        ∀ i (hi : i < r.2.1.length),
          r.2.1[i].name = (r.2.2.members.getD i default).cvT.name ∧
          fe.find? r.2.1[i].name = none ∧
          r.2.1[i].name.isProjFnShape = false ∧
          reservedBasisNames.contains r.2.1[i].name = false) := by
  unfold checkBlockIndsF
  cases hm : p.members with
  | nil => exact Yields.ofThrow
  | cons ms0 rest =>
    refine Yields.bind' (checkBlockTeleF_guards ops fe p.nP ms0) fun r0 hr0 => ?_
    refine Yields.bind' (checkBlockTelesF_guards ops fe p.nP rest) fun rs hrs => ?_
    ybind
    refine Yields.pure ⟨consBlockIndsF_eq_blockIndInfos _ _ _ _ _, by simp [hm],
      by simp [hm, hrs.1], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, BlockShape.withSort_members, hm, List.getD_cons_zero]
      exact ⟨hr0.1, hr0.1 ▸ hr0.2.1, hr0.1 ▸ hr0.2.2.1, hr0.1 ▸ hr0.2.2.2⟩
    | succ j =>
      simp only [List.getElem_cons_succ, List.getElem_map, BlockShape.withSort_members, hm,
        List.getD_cons_succ]
      exact hrs.2 j (by simp only [List.length_cons, List.length_map] at hi; omega)

private theorem checkBlockCtorF_guards (ops : (CheckerOps md) (CheckCM md)) (w : StructWalkers md)
    (fe₀ fe₁ : FEnv md) (p : BlockShape md) (ms : MemberShape md) (cvTa cvC : ConstantVal md)
    (nF : Nat) :
    Yields (checkBlockCtorF ops w fe₀ fe₁ p ms cvTa cvC nF)
      (fun r => r.1.name = cvC.name ∧ r.1.name.isProjFnShape = false ∧
        reservedBasisNames.contains r.1.name = false) := by
  unfold checkBlockCtorF
  refine Yields.bind' (checkConstantValF_guards ops fe₁ cvC) fun cvCa hcv => ?_
  repeat (first
    | yields_step
    | (apply Yields.pure; exact ⟨hcv.1, hcv.1 ▸ hcv.2.2.1, hcv.1 ▸ hcv.2.2.2⟩)
    | dsimp only)

private theorem checkBlockMemberCtorsF_guards (ops : (CheckerOps md) (CheckCM md))
    (w : StructWalkers md) (fe₀ fe₁ : FEnv md) (p : BlockShape md) (ms : MemberShape md)
    (cvTa : ConstantVal md) :
    ∀ (cs : List (ConstantVal md × Nat)),
      Yields (checkBlockMemberCtorsF ops w fe₀ fe₁ p ms cvTa cs)
        (fun r =>
          r.1.length = cs.length ∧
          r.2.1.length = cs.length ∧
          (∀ c ∈ r.1, c.1.name.isProjFnShape = false ∧
            reservedBasisNames.contains c.1.name = false) ∧
          (∀ c0, cs = [c0] → ∃ cA s0, r.1 = [cA] ∧ r.2.1 = [s0] ∧ cA.2 = c0.2))
  | [] => by
    unfold checkBlockMemberCtorsF
    exact Yields.pure ⟨rfl, rfl, (fun _ hm => nomatch hm), fun _ h => nomatch h⟩
  | c :: cs => by
    unfold checkBlockMemberCtorsF
    refine Yields.bind' (checkBlockCtorF_guards ops w fe₀ fe₁ p ms cvTa c.1 c.2) fun r1 h1 => ?_
    refine Yields.bind' (checkBlockMemberCtorsF_guards ops w fe₀ fe₁ p ms cvTa cs) fun r2 h2 => ?_
    refine Yields.pure ⟨by simp [h2.1], by simp [h2.2.1], fun x hx => ?_, fun c0 hcs => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact h1.2
      · exact h2.2.2.1 x hx'
    · cases cs with
      | nil =>
        have hnil1 : r2.1 = [] := List.eq_nil_of_length_eq_zero h2.1
        have hnil2 : r2.2.1 = [] := List.eq_nil_of_length_eq_zero h2.2.1
        obtain rfl := (List.cons.inj hcs).1
        exact ⟨(r1.1, c.2), r1.2.1, by simp [hnil1], by simp [hnil2], rfl⟩
      | cons _ _ => exact nomatch hcs

private theorem checkBlockCtorsF_guards (ops : (CheckerOps md) (CheckCM md))
    (w : StructWalkers md) (fe₀ fe₁ : FEnv md) (p : BlockShape md) :
    ∀ (xs : List (MemberShape md × ConstantVal md)),
      Yields (checkBlockCtorsF ops w fe₀ fe₁ p xs)
        (fun r =>
          r.1.length = xs.length ∧
          r.2.1.length = xs.length ∧
          (∀ cs ∈ r.1, ∀ c ∈ cs, c.1.name.isProjFnShape = false ∧
            reservedBasisNames.contains c.1.name = false) ∧
          (∀ (i : Nat) (ms : MemberShape md) (cvTa : ConstantVal md) (c0 : ConstantVal md × Nat),
            xs[i]? = some (ms, cvTa) → ms.ctors = [c0] →
            ∃ (cA : ConstantVal md × Nat) (s0 : List Level),
              r.1[i]? = some [cA] ∧ r.2.1[i]? = some [s0] ∧ cA.2 = c0.2))
  | [] => by
    unfold checkBlockCtorsF
    exact Yields.pure ⟨rfl, rfl, (fun _ hm => nomatch hm), fun _ _ _ _ h => nomatch h⟩
  | (ms, cvTa) :: rest => by
    unfold checkBlockCtorsF
    refine Yields.bind' (checkBlockMemberCtorsF_guards ops w fe₀ fe₁ p ms cvTa ms.ctors)
      fun r1 h1 => ?_
    refine Yields.bind' (checkBlockCtorsF_guards ops w fe₀ fe₁ p rest) fun r2 h2 => ?_
    refine Yields.pure ⟨by simp [h2.1], by simp [h2.2.1], fun cs hcs => ?_,
      fun i ms' cvTa' c0 hxi hct => ?_⟩
    · rcases List.mem_cons.mp hcs with rfl | hcs'
      · exact h1.2.2.1
      · exact h2.2.2.1 cs hcs'
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hxi
        obtain ⟨rfl, rfl⟩ := hxi
        obtain ⟨cA, s0, hr1, hs1, hnf⟩ := h1.2.2.2 c0 hct
        exact ⟨cA, s0, by simp [hr1], by simp [hs1], hnf⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hxi ⊢
        exact h2.2.2.2 j ms' cvTa' c0 hxi hct

private theorem list_mapM_option_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; intro _ hm; exact nomatch hm
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind] at h
    cases hfx : f x with
    | none => rw [hfx] at h; exact nomatch h
    | some y =>
      rw [hfx] at h
      simp only [Option.bind_some] at h
      cases hrest : xs.mapM f with
      | none => rw [hrest] at h; exact nomatch h
      | some ys' =>
        rw [hrest] at h
        simp only [Option.bind_some, pure, Option.some.injEq] at h
        subst h
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ⟨x, List.mem_cons_self, hfx⟩
        · obtain ⟨x', hx', hfx'⟩ := list_mapM_option_mem hrest z hz'
          exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩

private theorem targetCtorsOf_mem_isSome {fe : FEnv md} (hcanon : fe = mkFEnv fe.env)
    {I : Key md} {nPc : Nat} {ctors : List (ConstantVal md × Nat)}
    (h : targetCtorsOf fe I = some (nPc, ctors)) :
    ∀ c ∈ ctors, (fe.find? c.1.name).isSome = true := by
  unfold targetCtorsOf at h
  cases hind : fe.find? I with
  | none => rw [hind] at h; exact nomatch h
  | some ci =>
    rw [hind] at h
    cases ci with
    | indInfo cvI caps =>
      dsimp only at h
      cases hm : caps.ctors.mapM (fun n => (fe.find? n).bind (nestCtorEntry I)) with
      | none => rw [hm] at h; exact nomatch h
      | some cs =>
        rw [hm] at h
        cases cs with
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]; intro _ hc; exact nomatch hc
        | cons hd tl =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
          intro c hc
          obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hc
          obtain ⟨n, _, hbind⟩ := list_mapM_option_mem hm entry hentry
          cases hfn : fe.find? n with
          | none => rw [hfn] at hbind; exact nomatch hbind
          | some ciC =>
            rw [hfn] at hbind
            cases ciC with
            | ctorInfo cvC nP' nF' =>
              unfold nestCtorEntry at hbind
              dsimp only [Option.bind] at hbind
              cases hsp : cvC.type.stripPis (nP' + nF') with
              | none => rw [hsp] at hbind; exact nomatch hbind
              | some q =>
                obtain ⟨_, body⟩ := q
                rw [hsp] at hbind
                dsimp only at hbind
                cases hfn2 : body.getAppFn with
                | const nm _ =>
                  rw [hfn2] at hbind
                  dsimp only at hbind
                  split at hbind
                  · obtain rfl := Option.some.inj hbind
                    have hnm : cvC.name = n := find?_eq_some_name_of_canon hcanon hfn
                    rw [hnm, hfn]; rfl
                  · exact nomatch hbind
                | _ => rw [hfn2] at hbind; exact nomatch hbind
            | _ => exact nomatch hbind
    | _ => exact nomatch h

private theorem targetMajorOf_ctors {fe₁ : FEnv md} (hcanon : fe₁ = mkFEnv fe₁.env)
    (p : BlockShape md) (ctorsAs : List (List (ConstantVal md × Nat)))
    (pfvs fvs : List (Expr md)) (mty : Expr md) :
    Yields (targetMajorOf (m := CheckCM md) fe₁ p ctorsAs pfvs fvs mty)
      (fun M => ∀ c ∈ M.ctors,
        (∃ cs ∈ ctorsAs, c ∈ cs) ∨ (fe₁.find? c.1.name).isSome = true) := by
  unfold targetMajorOf
  dsimp only
  cases mty.getAppFn with
  | const I us =>
    dsimp only
    cases p.memberNames.findIdx? (· == I) with
    | some t =>
      ybind
      refine Yields.bind' (unwrapOr_yields ctorsAs[t]? _) fun ctorsA hctA => ?_
      yields
      all_goals
        apply Yields.pure
        exact fun c hc => Or.inl ⟨ctorsA, List.mem_of_getElem? hctA, hc⟩
    | none =>
      dsimp only
      split
      · exact Yields.ofThrow
      · cases htc : targetCtorsOf fe₁ I with
        | none =>
          dsimp only
          exact Yields.ofThrow
        | some pr =>
          obtain ⟨nPc, ctors⟩ := pr
          dsimp only
          yields
          all_goals
            apply Yields.pure
            exact fun c hc => Or.inr (targetCtorsOf_mem_isSome hcanon htc c hc)
  | _ => exact Yields.ofThrow

private theorem classMajors_ctors (ops : (CheckerOps md) (CheckCM md))
    {fe₁ : FEnv md} (hcanon : fe₁ = mkFEnv fe₁.env)
    (p : BlockShape md) (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs : List (Expr md)) :
    ∀ (keys : List (ClassKey md)),
      Yields (classMajors ops fe₁ p ctorsAs pfvs keys)
        (fun Ms => ∀ M ∈ Ms, ∀ c ∈ M.ctors,
          (∃ cs ∈ ctorsAs, c ∈ cs) ∨ (fe₁.find? c.1.name).isSome = true)
  | [] => by
    unfold classMajors
    exact Yields.pure (fun _ hm => nomatch hm)
  | key :: keys => by
    unfold classMajors
    refine Yields.bind' (targetMajorOf_ctors hcanon p ctorsAs pfvs pfvs _) fun M hM => ?_
    ybind
    refine Yields.bind' (classMajors_ctors ops hcanon p ctorsAs pfvs keys) fun Ms hMs => ?_
    refine Yields.pure fun M' hM' => ?_
    rcases List.mem_cons.mp hM' with rfl | hM''
    · exact hM
    · exact hMs M' hM''

private theorem checkBlockClasses_ctors (ops : (CheckerOps md) (CheckCM md))
    {fe₁ : FEnv md} (hcanon : fe₁ = mkFEnv fe₁.env) (env₁ : Env md)
    (p : BlockShape md) (params : List (Expr md))
    (ctorsAs : List (List (ConstantVal md × Nat))) :
    Yields (checkBlockClasses ops fe₁ env₁ p params ctorsAs)
      (fun r => ∀ M ∈ r.2.1, ∀ c ∈ M.ctors,
        (∃ cs ∈ ctorsAs, c ∈ cs) ∨ (fe₁.find? c.1.name).isSome = true) := by
  unfold checkBlockClasses
  ybind
  ybind
  refine Yields.bind' (classMajors_ctors ops hcanon p ctorsAs params _) fun Ms hMs => ?_
  repeat (first
    | yields_step
    | (apply Yields.pure; exact hMs)
    | dsimp only)

private theorem classesNfs_ctors (ops : (CheckerOps md) (CheckCM md)) (env : Env md)
    (p : BlockShape md) (formerTys : List (Expr md)) (tbl : List (NestCtorNf md)) :
    ∀ (Ms : List (TargetMajor md)),
      Yields (classesNfs ops env p formerTys tbl Ms)
        (fun Ms' => ∀ M' ∈ Ms', ∃ M ∈ Ms, M'.ctors = M.ctors)
  | [] => by
    unfold classesNfs
    exact Yields.pure (fun _ hm => nomatch hm)
  | M :: Ms => by
    unfold classesNfs
    ybind
    refine Yields.bind' (classesNfs_ctors ops env p formerTys tbl Ms) fun rest hrest => ?_
    refine Yields.pure fun M' hM' => ?_
    rcases List.mem_cons.mp hM' with rfl | hM''
    · exact ⟨M, List.mem_cons_self, rfl⟩
    · obtain ⟨M₀, hM₀, hct⟩ := hrest M' hM''
      exact ⟨M₀, List.mem_cons_of_mem _ hM₀, hct⟩

private theorem classRecTyOk_guards (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md)
    (g : ClassGen md) (k : Nat) (rc : RecShape md) (cvRi : ConstantVal md) (c : Nat) :
    Yields (classRecTyOk ops fe g k rc cvRi c)
      (fun cvG => cvG.name.isProjFnShape = false ∧ reservedBasisNames.contains cvG.name = false) := by
  unfold classRecTyOk
  repeat (first
    | (with_reducible refine Yields.bind' (checkConstantValF_guards ops fe _) fun cvG hcv => ?_)
    | yields_step
    | (apply Yields.pure; exact ⟨hcv.1 ▸ hcv.2.2.1, hcv.1 ▸ hcv.2.2.2⟩)
    | dsimp only)

private theorem classRecTysOk_guards (ops : (CheckerOps md) (CheckCM md)) (fe : FEnv md)
    (g : ClassGen md) (k : Nat) :
    ∀ (rcs : List (RecShape md)) (cvs : List (ConstantVal md)) (cs : List Nat),
      Yields (classRecTysOk ops fe g k rcs cvs cs)
        (fun cvGs => ∀ cv ∈ cvGs,
          cv.name.isProjFnShape = false ∧ reservedBasisNames.contains cv.name = false)
  | [], [], [] => by
    unfold classRecTysOk
    exact Yields.pure (fun _ hm => nomatch hm)
  | rc :: rcs, cvRi :: cvs, c :: cs => by
    unfold classRecTysOk
    refine Yields.bind' (classRecTyOk_guards ops fe g k rc cvRi c) fun x hx => ?_
    refine Yields.bind' (classRecTysOk_guards ops fe g k rcs cvs cs) fun xs hxs => ?_
    refine Yields.pure fun cv hcv => ?_
    rcases List.mem_cons.mp hcv with rfl | hcv'
    · exact hx
    · exact hxs cv hcv'
  | [], _ :: _, _ | [], [], _ :: _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by
    unfold classRecTysOk
    exact Yields.ofThrow

private theorem classRecsRulesOk_props (ops : (CheckerOps md) (CheckCM md))
    (w : StructWalkers md) (feT feR : FEnv md) (g : ClassGen md)
    (recOf : Nat → Option (Key md)) (pw : PropWhen) :
    ∀ (cvs : List (ConstantVal md)) (cs : List Nat),
      Yields (classRecsRulesOk ops w feT feR g recOf pw cvs cs)
        (fun out => ∀ x ∈ out, x.1 ∈ cvs ∧ (x.2.1 ∈ g.cls ∨ x.2.1 = default))
  | cvG :: cvs, c :: cs => by
    unfold classRecsRulesOk
    ybind
    refine Yields.bind' (classRecsRulesOk_props ops w feT feR g recOf pw cvs cs) fun xs hxs => ?_
    refine Yields.pure fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx'
    · refine ⟨List.mem_cons_self, ?_⟩
      cases hget : g.cls[c]? with
      | none => right; simp [List.getD, hget]
      | some M => left; simp only [List.getD, hget, Option.getD_some]; exact List.mem_of_getElem? hget
    · obtain ⟨h1, h2⟩ := hxs x hx'
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
  | [], _ => by
    unfold classRecsRulesOk
    exact Yields.pure (fun _ hm => nomatch hm)
  | _ :: _, [] => by
    unfold classRecsRulesOk
    exact Yields.pure (fun _ hm => nomatch hm)

private theorem genRecCheck_props (so : ShadowOps md (CheckCM md)) (fe : FEnv md)
    (p : BlockShape md) (nestedBit singleCtorSub : Bool) (params : List (Expr md))
    (tbl : List (NestCtorNf md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (auxList : List (AuxClassEntry md)) (cvTas : List (ConstantVal md))
    (block : List (ConstantInfo md)) :
    Yields (genRecCheck so fe p nestedBit singleCtorSub params tbl rd Ms auxList cvTas block)
      (fun r => ∀ x ∈ r.1,
        x.1.name.isProjFnShape = false ∧
        reservedBasisNames.contains x.1.name = false ∧
        (∀ c ∈ x.2.1.ctors, ∃ M ∈ Ms, c ∈ M.ctors)) := by
  unfold genRecCheck
  repeat (first
    | (with_reducible refine Yields.bind' (classesNfs_ctors _ _ _ _ _ Ms) fun Ms' hMs' => ?_)
    | (with_reducible refine Yields.bind' (classRecTysOk_guards _ _ _ _ _ _ _) fun cvGs hcvGs => ?_)
    | (with_reducible refine Yields.bind' (classRecsRulesOk_props _ _ _ _ _ _ _ cvGs rd.recCls) fun out hout => ?_)
    | yields_step
    | (apply Yields.pure; intro x hx;
       obtain ⟨hcv, hM⟩ := hout x hx;
       obtain ⟨hnp, hnr⟩ := hcvGs x.1 hcv;
       refine ⟨hnp, hnr, fun c hc => ?_⟩;
       rcases hM with hMin | hMdef;
       · obtain ⟨M₀, hM₀, hctEq⟩ := hMs' x.2.1 hMin; exact ⟨M₀, hM₀, hctEq ▸ hc⟩;
       · rw [hMdef] at hc; exact nomatch hc)
    | dsimp only)

private theorem list_getElem?_zip {α β : Type} :
    ∀ (xs : List α) (ys : List β) (i : Nat) {a : α} {b : β},
      xs[i]? = some a → ys[i]? = some b → (xs.zip ys)[i]? = some (a, b)
  | [], _, _, _, _, ha, _ => nomatch ha
  | _, [], _, _, _, _, hb => nomatch hb
  | _ :: _, _ :: _, 0, _, _, ha, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
    simp [ha, hb]
  | _ :: xs, _ :: ys, i + 1, _, _, ha, hb =>
    list_getElem?_zip xs ys i ha hb

private theorem ne_punitName_of_not_reserved {k : Key md}
    (h : reservedBasisNames.contains k = false) : k ≠ punitName := by
  intro heq; subst heq
  simp [reservedBasisNames, punitName] at h

private theorem sumRules_props (find? : Key md → Option (ConstantInfo md)) (recName : Key md)
    (nP mI rP : Nat) (recTy : Expr md) :
    ∀ (ctors : List (ConstantVal md × Nat)) (rhss : List (Expr md)) (rl : RecRule md),
      rl ∈ sumRules find? recName nP mI rP recTy ctors rhss →
      (∃ c ∈ ctors, rl.ctor = c.1.name) ∧
      (rl.eta = true → recRuleEtaOf find? recName rl.ctor = true)
  | [], _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | c :: cs, rhs :: rhss, rl, h => by
    simp only [sumRules, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact ⟨⟨c, List.mem_cons_self, rfl⟩, fun heta => by simpa [recRuleBits] using heta⟩
    · obtain ⟨⟨c', hc', hct⟩, heta⟩ :=
        sumRules_props find? recName nP mI rP recTy cs rhss rl hrest
      exact ⟨⟨c', List.mem_cons_of_mem _ hc', hct⟩, heta⟩

private theorem tgtStoredRules_props (find? : Key md → Option (ConstantInfo md))
    (resolves : Expr md → Bool) (cv : ConstantVal md) (mI rP : Nat) (M : TargetMajor md)
    (rhss : List (Expr md)) (rl : RecRule md)
    (h : rl ∈ tgtStoredRules find? resolves cv mI rP M rhss) :
    (∃ c ∈ M.ctors, rl.ctor = c.1.name) ∧
    (rl.eta = true → recRuleEtaOf find? cv.name rl.ctor = true) := by
  unfold tgtStoredRules at h
  cases hm : M.member with
  | some _ =>
    rw [hm] at h
    exact sumRules_props find? cv.name M.nPc mI rP cv.type M.ctors rhss rl h
  | none =>
    rw [hm] at h
    obtain ⟨rl₀, hrl₀, rfl⟩ := List.mem_map.mp h
    exact sumRules_props find? cv.name M.nPc mI rP cv.type M.ctors rhss rl₀ hrl₀

private theorem mem_blockRecInfosT (find? : Key md → Option (ConstantInfo md))
    (resolves : Expr md → Bool) (p : BlockShape md) :
    ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md)))
      {c : ConstantInfo md},
      c ∈ blockRecInfosT find? resolves p m out →
      ∃ x ∈ out, ∃ mI rP,
        c = .recInfo x.1 mI rP (tgtStoredRules find? resolves x.1 mI rP x.2.1 x.2.2)
  | _, [], _, h => nomatch h
  | m, (cv, M, rhss) :: rest, c, h => by
    simp only [blockRecInfosT, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact ⟨(cv, M, rhss), List.mem_cons_self, p.majorIdxAt m, p.rulePrefixAt m, rfl⟩
    · obtain ⟨x, hx, mI, rP, hc⟩ := mem_blockRecInfosT find? resolves p (m + 1) rest hrest
      exact ⟨x, List.mem_cons_of_mem _ hx, mI, rP, hc⟩

private theorem checkStructProjTableF_props (w : StructWalkers md)
    (T C : Key md) (lps : List LevelParam) (nP nF : Nat) (resSort : Level)
    (guards : List Level) (off : Nat) (cvCa : ConstantVal md) (fe : FEnv md) :
    Yields (checkStructProjTableF (m := CheckCM md) w T C lps nP nF resSort guards off cvCa fe)
      (fun fe' => ∃ tbl : ProjTable md,
        fe' = fe.push (.projInfo tbl) ∧
        fe.find? (projTableName T) = none ∧
        tbl.structName = T ∧ tbl.ctor = C ∧ tbl.numFields = nF) := by
  unfold checkStructProjTableF
  repeat (first
    | yields_step
    | (apply Yields.pure;
       exact ⟨_, rfl, Option.isNone_iff_eq_none.mp (by assumption), rfl, rfl, rfl⟩)
    | dsimp only)

private theorem checkBlockTablesF_props (w : StructWalkers md) (p : BlockShape md) :
    ∀ (items : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level)))
      {fe : FEnv md}, fe = mkFEnv fe.env →
      Yields (checkBlockTablesF (m := CheckCM md) w p items fe)
        (fun fe' => ∃ L_tbl : List (ConstantInfo md),
          fe' = FEnv.pushAll L_tbl fe ∧
          FreshNames fe.env (L_tbl.map (·.name)) ∧
          (∀ c ∈ L_tbl, ∃ (tbl : ProjTable md) (ms : MemberShape md) (cA : ConstantVal md × Nat)
              (sorts : List Level),
            c = .projInfo tbl ∧ (ms, [cA], [sorts]) ∈ items ∧
            tbl.structName = ms.cvT.name ∧ tbl.ctor = cA.1.name ∧ tbl.numFields = cA.2) ∧
          (∀ (ms : MemberShape md) (cA : ConstantVal md × Nat) (sorts : List Level),
            (ms, [cA], [sorts]) ∈ items → ms.nIdx = 0 →
            ∃ tbl : ProjTable md, (.projInfo tbl) ∈ L_tbl ∧
              tbl.structName = ms.cvT.name ∧ tbl.numFields = cA.2))
  | [], fe, _ => by
    unfold checkBlockTablesF
    exact Yields.pure ⟨[], rfl, FreshNames.nil _, (fun _ hm => nomatch hm),
      fun _ _ _ hm => nomatch hm⟩
  | (ms, ctorsA, sortss) :: rest, fe, hcanon => by
    unfold checkBlockTablesF
    cases ctorsA with
    | nil =>
      refine Yields.bind' (Yields.pure (P := fun fe₁ => fe₁ = fe) rfl) fun fe₁ hfe₁ => ?_
      subst hfe₁
      refine Yields.mono (checkBlockTablesF_props w p rest hcanon) ?_
      rintro fe' ⟨L, rfl, hfr, hall, hcov⟩
      exact ⟨L, rfl, hfr,
        fun c hc =>
          let ⟨tbl, ms', cA, s, h1, h2, h3, h4, h5⟩ := hall c hc
          ⟨tbl, ms', cA, s, h1, List.mem_cons_of_mem _ h2, h3, h4, h5⟩,
        fun ms' cA s hmem hn => by
          rcases List.mem_cons.mp hmem with hhead | htail
          · exact nomatch hhead
          · exact hcov ms' cA s htail hn⟩
    | cons cA ctorsRest =>
      cases ctorsRest with
      | cons _ _ =>
        refine Yields.bind' (Yields.pure (P := fun fe₁ => fe₁ = fe) rfl) fun fe₁ hfe₁ => ?_
        subst hfe₁
        refine Yields.mono (checkBlockTablesF_props w p rest hcanon) ?_
        rintro fe' ⟨L, rfl, hfr, hall, hcov⟩
        exact ⟨L, rfl, hfr,
          fun c hc =>
            let ⟨tbl, ms', cA', s, h1, h2, h3, h4, h5⟩ := hall c hc
            ⟨tbl, ms', cA', s, h1, List.mem_cons_of_mem _ h2, h3, h4, h5⟩,
          fun ms' cA' s hmem hn => by
            rcases List.mem_cons.mp hmem with hhead | htail
            · exact nomatch hhead
            · exact hcov ms' cA' s htail hn⟩
      | nil =>
        cases sortss with
        | nil =>
          refine Yields.bind' (Yields.pure (P := fun fe₁ => fe₁ = fe) rfl) fun fe₁ hfe₁ => ?_
          subst hfe₁
          refine Yields.mono (checkBlockTablesF_props w p rest hcanon) ?_
          rintro fe' ⟨L, rfl, hfr, hall, hcov⟩
          exact ⟨L, rfl, hfr,
            fun c hc =>
              let ⟨tbl, ms', cA', s, h1, h2, h3, h4, h5⟩ := hall c hc
              ⟨tbl, ms', cA', s, h1, List.mem_cons_of_mem _ h2, h3, h4, h5⟩,
            fun ms' cA' s hmem hn => by
              rcases List.mem_cons.mp hmem with hhead | htail
              · exact nomatch hhead
              · exact hcov ms' cA' s htail hn⟩
        | cons sorts sortssRest =>
          cases sortssRest with
          | cons _ _ =>
            refine Yields.bind' (Yields.pure (P := fun fe₁ => fe₁ = fe) rfl) fun fe₁ hfe₁ => ?_
            subst hfe₁
            refine Yields.mono (checkBlockTablesF_props w p rest hcanon) ?_
            rintro fe' ⟨L, rfl, hfr, hall, hcov⟩
            exact ⟨L, rfl, hfr,
              fun c hc =>
                let ⟨tbl, ms', cA', s, h1, h2, h3, h4, h5⟩ := hall c hc
                ⟨tbl, ms', cA', s, h1, List.mem_cons_of_mem _ h2, h3, h4, h5⟩,
              fun ms' cA' s hmem hn => by
                rcases List.mem_cons.mp hmem with hhead | htail
                · exact nomatch hhead
                · exact hcov ms' cA' s htail hn⟩
          | nil =>
            dsimp only
            by_cases hidx : ms.nIdx == 0
            · rw [if_pos hidx]
              refine Yields.bind'
                (checkStructProjTableF_props w ms.cvT.name cA.1.name p.lps p.nP cA.2 p.resSort _
                  1 cA.1 fe) fun fe₁ hfe₁ => ?_
              obtain ⟨tbl, rfl, hfr0, hst, hct, hnf⟩ := hfe₁
              refine Yields.mono (checkBlockTablesF_props w p rest (mkFEnv_push_eq hcanon _)) ?_
              rintro fe' ⟨L, rfl, hfrRest, hall, hcov⟩
              have hfrEnv : fe.env.find? (ConstantInfo.projInfo tbl).name = none := by
                show fe.env.find? (projTableName tbl.structName) = none
                rw [hst, ← mkFEnv_find? fe.env _, ← hcanon]
                exact hfr0
              refine ⟨.projInfo tbl :: L, rfl,
                FreshNames.cons_of (c := .projInfo tbl) hfrEnv hfrRest, ?_, ?_⟩
              · intro c hc
                rcases List.mem_cons.mp hc with rfl | hc'
                · exact ⟨tbl, ms, cA, sorts, rfl, List.mem_cons_self, hst, hct, hnf⟩
                · obtain ⟨tbl', ms', cA', s', h1, h2, h3, h4, h5⟩ := hall c hc'
                  exact ⟨tbl', ms', cA', s', h1, List.mem_cons_of_mem _ h2, h3, h4, h5⟩
              · intro ms' cA' s' hmem hn
                rcases List.mem_cons.mp hmem with hhead | htail
                · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at hhead
                  obtain ⟨rfl, rfl, rfl⟩ := hhead
                  exact ⟨tbl, List.mem_cons_self, hst, hnf⟩
                · obtain ⟨tbl', hmem', hst', hnf'⟩ := hcov ms' cA' s' htail hn
                  exact ⟨tbl', List.mem_cons_of_mem _ hmem', hst', hnf'⟩
            · rw [if_neg hidx]
              refine Yields.bind' (Yields.pure (P := fun fe₁ => fe₁ = fe) rfl) fun fe₁ hfe₁ => ?_
              subst hfe₁
              refine Yields.mono (checkBlockTablesF_props w p rest hcanon) ?_
              rintro fe' ⟨L, rfl, hfr, hall, hcov⟩
              exact ⟨L, rfl, hfr,
                fun c hc =>
                  let ⟨tbl, ms', cA', s, h1, h2, h3, h4, h5⟩ := hall c hc
                  ⟨tbl, ms', cA', s, h1, List.mem_cons_of_mem _ h2, h3, h4, h5⟩,
                fun ms' cA' s hmem hn => by
                  rcases List.mem_cons.mp hmem with hhead | htail
                  · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at hhead
                    obtain ⟨rfl, rfl, rfl⟩ := hhead
                    exact absurd (beq_iff_eq.mpr hn) hidx
                  · exact hcov ms' cA' s htail hn⟩

private structure BlockPassInv (fe : FEnv md) (isRec : Bool) (q : BlockPass md (FEnv md)) : Prop where
  fe₁_eq : q.env₁ = FEnv.pushAll (blockIndInfos q.p.toBlockShape isRec q.cvTas 0) fe
  wf₁ : newConstsWFC fe q.env₁ = true
  cvTas_len : q.cvTas.length = q.p.members.length
  cvTas_guards : ∀ i (hi : i < q.cvTas.length),
    q.cvTas[i].name = (q.p.members.getD i default).cvT.name ∧
    fe.find? q.cvTas[i].name = none ∧
    q.cvTas[i].name.isProjFnShape = false ∧
    reservedBasisNames.contains q.cvTas[i].name = false
  ctors_len : q.ctorsAs.length = q.p.members.length
  sortsss_len : q.sortsss.length = q.p.members.length
  ctors_guards : ∀ cs ∈ q.ctorsAs, ∀ c ∈ cs,
    c.1.name.isProjFnShape = false ∧ reservedBasisNames.contains c.1.name = false
  ctors_single : ∀ (i : Nat) (ms : MemberShape md) (c0 : ConstantVal md × Nat),
    q.p.members[i]? = some ms → ms.ctors = [c0] →
    ∃ (cA : ConstantVal md × Nat) (s0 : List Level),
      q.ctorsAs[i]? = some [cA] ∧ q.sortsss[i]? = some [s0] ∧ cA.2 = c0.2
  cls_ctors : ∀ M ∈ q.cls, ∀ c ∈ M.ctors,
    (∃ cs ∈ q.ctorsAs, c ∈ cs) ∨ (q.env₁.find? c.1.name).isSome = true

private theorem checkBlockPassS_inv (mode : CheckMode) {fe : FEnv md} (hcanon : fe = mkFEnv fe.env)
    (p₀ : BlockParts md) (isRec : Bool) :
    Yields (checkBlockPassS mode fe p₀ isRec) (BlockPassInv fe isRec) := by
  unfold checkBlockPassS
  refine Yields.bind' (checkBlockIndsF_guards (blockOpsC mode fe) fe p₀ isRec) fun r₁ hr₁ => ?_
  obtain ⟨fe₁, cvTas, p₁⟩ := r₁
  obtain ⟨hfe₁, _, hlen, hguards⟩ := hr₁
  dsimp only at hfe₁ hlen hguards ⊢
  have hcanon₁ : fe₁ = mkFEnv fe₁.env := hfe₁ ▸ pushAll_canon hcanon _
  split
  case isFalse => exact Yields.ofThrowBind
  case isTrue hwf₁ =>
    ybind
    refine Yields.bind'
      (checkBlockCtorsF_guards (blockOpsC mode fe₁) structWalkersC fe fe₁
        (p₀.complete p₁).toBlockShape ((p₀.complete p₁).members.zip cvTas)) fun r₂ hr₂ => ?_
    obtain ⟨ctorsAs, sortsss, singleCtorSub⟩ := r₂
    obtain ⟨hctLen, hstLen, hctGuards, hctSingle⟩ := hr₂
    dsimp only at hctLen hstLen hctGuards hctSingle ⊢
    ybind
    refine Yields.bind'
      (checkBlockClasses_ctors (blockOpsC mode fe₁) hcanon₁ fe₁.env
        (p₀.complete p₁).toBlockShape _ ctorsAs) fun r₃ hr₃ => ?_
    ybind
    ybind
    apply Yields.pure
    have hzipLen : ((p₀.complete p₁).members.zip cvTas).length = p₁.members.length := by
      show (p₁.members.zip cvTas).length = p₁.members.length
      simp [List.length_zip, hlen]
    refine ⟨hfe₁, hwf₁, hlen, hguards,
      hctLen.trans hzipLen, hstLen.trans hzipLen, hctGuards, ?_, hr₃⟩
    intro i ms c0 hmi hct
    have hlt : i < cvTas.length := by
      have : i < p₁.members.length := (List.getElem?_eq_some_iff.mp hmi).1
      omega
    have hzip : ((p₀.complete p₁).members.zip cvTas)[i]? = some (ms, cvTas[i]) :=
      list_getElem?_zip _ _ i hmi (List.getElem?_eq_getElem hlt)
    exact hctSingle i ms cvTas[i] c0 hzip hct

private theorem mem_zip3_of_getElem? {α β γ : Type} {xs : List α} {ys : List β} {zs : List γ}
    {i : Nat} {a : α} {b : β} {c : γ}
    (ha : xs[i]? = some a) (hb : ys[i]? = some b) (hc : zs[i]? = some c) :
    (a, b, c) ∈ xs.zip (ys.zip zs) :=
  List.mem_of_getElem? (list_getElem?_zip xs (ys.zip zs) i ha (list_getElem?_zip ys zs i hb hc))

private theorem checkBlockTailC_envClosedInv (mode : CheckMode) {fe : FEnv md}
    (hcanon : fe = mkFEnv fe.env) (hInv : EnvClosedInv fe)
    (block : List (ConstantInfo md)) {isRec : Bool} {q : BlockPass md (FEnv md)}
    (hq : BlockPassInv fe isRec q) :
    Yields (checkBlockTailC mode block fe q)
      (fun fe' => ∃ L : List (ConstantInfo md),
        fe' = FEnv.pushAll L fe ∧
        FreshNames fe.env (L.map (·.name)) ∧
        EnvClosedInv fe' ∧
        ∀ c ∈ L, notOldProjAux fe c.name = true) := by
  unfold checkBlockTailC
  ybind
  try dsimp only
  split
  case isFalse => exact Yields.ofThrowBind
  case isTrue hwf₂ =>
    ybind
    refine Yields.bind'
      (genRecCheck_props (blockShadowC mode) _ _ _ _ _ _ q.rd q.cls q.auxList q.cvTas block)
      fun rRec hrRec => ?_
    obtain ⟨out, feR, cvRis⟩ := rRec
    dsimp only at hrRec ⊢
    ybind
    ybind
    try dsimp only
    split
    case isFalse => exact Yields.ofThrowBind
    case isTrue hfr₃ =>
      have hL₁ : q.env₁ = FEnv.pushAll (blockIndInfos q.p.toBlockShape isRec q.cvTas 0) fe :=
        hq.fe₁_eq
      let L₁ := blockIndInfos q.p.toBlockShape isRec q.cvTas 0
      let L₂ := blockCtorInfos q.p.nP q.ctorsAs
      let recInfos := blockRecInfosT
        (consBlockCtorsF q.p.nP q.ctorsAs q.env₁).find?
        (structWalkersC.resolve (consBlockCtorsF q.p.nP q.ctorsAs q.env₁))
        q.p.toBlockShape 0 out
      have hfe₂_eq : consBlockCtorsF q.p.nP q.ctorsAs q.env₁ = FEnv.pushAll L₂ q.env₁ :=
        consBlockCtorsF_eq_blockCtorInfos q.p.nP q.ctorsAs q.env₁
      have hfe₃_eq : FEnv.pushAll recInfos (consBlockCtorsF q.p.nP q.ctorsAs q.env₁) =
          FEnv.pushAll (L₁ ++ L₂ ++ recInfos) fe := by
        rw [hfe₂_eq, hL₁, ← PushBlock.pushAllF_append, ← PushBlock.pushAllF_append, List.append_assoc]
      have hfr123 : FreshNames fe.env ((L₁ ++ L₂ ++ recInfos).map (·.name)) :=
        freshNames_of_newNamesFreshC hcanon (L₁ ++ L₂ ++ recInfos) (hfe₃_eq ▸ hfr₃)
      have hcanon₃ : FEnv.pushAll recInfos (consBlockCtorsF q.p.nP q.ctorsAs q.env₁) =
          mkFEnv (FEnv.pushAll recInfos (consBlockCtorsF q.p.nP q.ctorsAs q.env₁)).env :=
        hfe₃_eq ▸ pushAll_canon hcanon _
      refine Yields.bind'
        (checkBlockTablesF_props structWalkersC q.p.toBlockShape
          (q.p.members.zip (q.ctorsAs.zip q.sortsss)) hcanon₃) fun fe' hfe' => ?_
      obtain ⟨L_tbl, hfe'_eq, hfrTbl, hTblMem, hTblCov⟩ := hfe'
      split
      case isFalse => exact Yields.ofThrowBind
      case isTrue hwfFin =>
        apply Yields.pure
        let L_all := (L₁ ++ L₂ ++ recInfos) ++ L_tbl
        have hfe'_all : fe' = FEnv.pushAll L_all fe := by
          rw [hfe'_eq, hfe₃_eq, ← PushBlock.pushAllF_append]
        have hfrAll : FreshNames fe.env (L_all.map (·.name)) :=
          FreshNames.append_pushAll (L₁ ++ L₂ ++ recInfos) L_tbl hfr123 (hfe₃_eq ▸ hfrTbl)
        obtain ⟨hfr12, hfrRec⟩ := FreshNames.split_pushAll (L₁ ++ L₂) recInfos hfr123
        obtain ⟨hfr1, hfr2⟩ := FreshNames.split_pushAll L₁ L₂ hfr12
        have hcanon₁ : q.env₁ = mkFEnv q.env₁.env := hL₁ ▸ pushAll_canon hcanon L₁
        have hfe₂_all : consBlockCtorsF q.p.nP q.ctorsAs q.env₁ = FEnv.pushAll (L₁ ++ L₂) fe := by
          rw [hfe₂_eq, hL₁, PushBlock.pushAllF_append]
        have hcanon₂ : (consBlockCtorsF q.p.nP q.ctorsAs q.env₁) =
            mkFEnv (consBlockCtorsF q.p.nP q.ctorsAs q.env₁).env :=
          hfe₂_all ▸ pushAll_canon hcanon _
        obtain ⟨_, hExt12, hIn2, _⟩ := find?_pushAll_props L₂ hcanon₁ (hL₁ ▸ hfr2)
        have hfrRecTbl : FreshNames (consBlockCtorsF q.p.nP q.ctorsAs q.env₁).env
            ((recInfos ++ L_tbl).map (·.name)) :=
          FreshNames.append_pushAll recInfos L_tbl (hfe₂_all ▸ hfrRec) hfrTbl
        obtain ⟨_, hExt2Fin, _, _⟩ := find?_pushAll_props (recInfos ++ L_tbl) hcanon₂ hfrRecTbl
        have hfe'_from2 : fe' = FEnv.pushAll (recInfos ++ L_tbl) (consBlockCtorsF q.p.nP q.ctorsAs q.env₁) := by
          rw [hfe'_eq, PushBlock.pushAllF_append]
        have hExt1Fin : ∀ k ci, q.env₁.find? k = some ci → fe'.find? k = some ci := by
          intro k ci hf
          rw [hfe'_from2]
          exact hExt2Fin k ci (hfe₂_eq ▸ hExt12 k ci hf)
        have hExt2Fin' : ∀ k ci, (consBlockCtorsF q.p.nP q.ctorsAs q.env₁).find? k = some ci →
            fe'.find? k = some ci := by
          intro k ci hf
          rw [hfe'_from2]
          exact hExt2Fin k ci hf
        obtain ⟨_, _, hInAll, _⟩ := find?_pushAll_props L_all hcanon hfrAll
        have hwf1_mem : ∀ c ∈ L₁, constWFC q.env₁ c = true := by
          have h1 := hq.wf₁; rw [hL₁] at h1 ⊢; exact newConstsWFC_pushAll L₁ h1
        have hwf2_mem : ∀ c ∈ L₂, constWFC (consBlockCtorsF q.p.nP q.ctorsAs q.env₁) c = true := by
          have h2 := hwf₂; rw [hfe₂_eq] at h2 ⊢; exact newConstsWFC_pushAll L₂ h2
        have hwfFin_mem : ∀ c ∈ recInfos ++ L_tbl, constWFC fe' c = true := by
          have h3 := hwfFin; rw [hfe'_from2] at h3 ⊢; exact newConstsWFC_pushAll _ h3
        have hctorIn2 : ∀ cs ∈ q.ctorsAs, ∀ c ∈ cs,
            ((consBlockCtorsF q.p.nP q.ctorsAs q.env₁).find? c.1.name).isSome = true := by
          intro cs hcs c hc
          have hmem2 : ConstantInfo.ctorInfo c.1 q.p.nP c.2 ∈ L₂ :=
            (mem_blockCtorInfos q.p.nP q.ctorsAs).mpr ⟨cs, hcs, c, hc, rfl⟩
          have hfind := hIn2 _ hmem2
          simp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hfind
          rw [hfe₂_eq, hfind]; rfl
        refine ⟨L_all, hfe'_all, hfrAll, ?_, ?_⟩
        · rw [hfe'_all]
          refine hInv.pushAll hcanon hfrAll ?_ ?_ ?_ ?_ ?_
          · -- ConstClosed for every c ∈ L_all
            intro c hc
            rw [← hfe'_all]
            simp only [L_all, List.mem_append] at hc
            rcases hc with ((hc1 | hc2) | hc3) | hc4
            · obtain ⟨k, hk, rfl⟩ := mem_blockIndInfos q.p.toBlockShape isRec q.cvTas 0 hc1
              exact constsResolveFP_mono hExt1Fin (constWFC_type_resolve (hwf1_mem _ hc1))
            · obtain ⟨cs, _, ct, _, rfl⟩ := (mem_blockCtorInfos q.p.nP q.ctorsAs).mp hc2
              exact constsResolveFP_mono hExt2Fin' (constWFC_type_resolve (hwf2_mem _ hc2))
            · obtain ⟨x, hx, mI, rP, rfl⟩ := mem_blockRecInfosT _ _ _ 0 out hc3
              refine constWFC_rec_closed (hwfFin_mem _ (List.mem_append_left _ hc3)) ?_
              intro rl hrl
              obtain ⟨⟨ct, hct, hrlCtor⟩, _⟩ := tgtStoredRules_props _ _ _ _ _ _ _ rl hrl
              obtain ⟨M, hM, hctM⟩ := (hrRec x hx).2.2 ct hct
              rw [hrlCtor]
              rcases hq.cls_ctors M hM ct hctM with ⟨cs, hcs, hctIn⟩ | hIn1
              · exact isSome_of_ext hExt2Fin' (hctorIn2 cs hcs ct hctIn)
              · exact isSome_of_ext hExt1Fin hIn1
            · obtain ⟨tbl, ms, cA, sorts, rfl, hmemZip, _, hctorEq, _⟩ := hTblMem c hc4
              refine constWFC_proj_closed (hwfFin_mem _ (List.mem_append_right _ hc4)) ?_
              have hcsIn : [cA] ∈ q.ctorsAs := by
                have hp := List.of_mem_zip hmemZip
                exact (List.of_mem_zip hp.2).1
              rw [hctorEq]
              exact isSome_of_ext hExt2Fin' (hctorIn2 [cA] hcsIn cA List.mem_cons_self)
          · -- natOps: none of L_all is a defnInfo
            intro op c hc hnm hst
            unfold natOpStoredF at hst
            rw [← hnm, hInAll c hc] at hst
            simp only [L_all, List.mem_append] at hc
            rcases hc with ((hc1 | hc2) | hc3) | hc4
            · obtain ⟨_, _, rfl⟩ := mem_blockIndInfos _ _ _ 0 hc1; exact nomatch hst
            · obtain ⟨_, _, _, _, rfl⟩ := (mem_blockCtorInfos _ _).mp hc2; exact nomatch hst
            · obtain ⟨_, _, _, _, rfl⟩ := mem_blockRecInfosT _ _ _ 0 out hc3; exact nomatch hst
            · obtain ⟨_, _, _, _, rfl, _⟩ := hTblMem c hc4; exact nomatch hst
          · -- indEtaSlots: only L₁ has indInfo, and each eta=true former got its table in L_tbl
            intro c hc cvT caps hci heta
            rw [← hfe'_all]
            simp only [L_all, List.mem_append] at hc
            rcases hc with ((hc1 | hc2) | hc3) | hc4
            · obtain ⟨k, hk, hceq⟩ := mem_blockIndInfos q.p.toBlockShape isRec q.cvTas 0 hc1
              rw [hci] at hceq
              simp only [ConstantInfo.indInfo.injEq, Nat.zero_add] at hceq
              obtain ⟨rfl, rfl⟩ := hceq
              unfold blockCapsAt at heta ⊢
              cases hct : (q.p.members.getD k default).ctors with
              | nil => rw [hct] at heta; exact nomatch heta
              | cons c0 ctRest =>
                cases ctRest with
                | cons _ _ => rw [hct] at heta; exact nomatch heta
                | nil =>
                  rw [hct] at heta
                  simp only [Bool.and_eq_true, beq_iff_eq] at heta
                  have hnIdx : (q.p.members.getD k default).nIdx = 0 := heta.1.1
                  have hkMem : k < q.p.members.length := by rw [← hq.cvTas_len]; exact hk
                  have hmsGet : q.p.members[k]? = some (q.p.members.getD k default) := by
                    simp [List.getD, List.getElem?_eq_getElem hkMem]
                  obtain ⟨cA, s0, hctGet, hstGet, hnfEq⟩ :=
                    hq.ctors_single k (q.p.members.getD k default) c0 hmsGet hct
                  have hmemZip : (q.p.members.getD k default, [cA], [s0]) ∈
                      q.p.members.zip (q.ctorsAs.zip q.sortsss) :=
                    mem_zip3_of_getElem? hmsGet hctGet hstGet
                  obtain ⟨tbl, htblIn, htblName, htblNF⟩ :=
                    hTblCov (q.p.members.getD k default) cA s0 hmemZip hnIdx
                  have hnameEq : q.cvTas[k].name = tbl.structName :=
                    (hq.cvTas_guards k hk).1.trans htblName.symm
                  have hfindTbl : fe'.find? (projTableName q.cvTas[k].name) = some (.projInfo tbl) := by
                    rw [hfe'_all, hnameEq]
                    exact hInAll (.projInfo tbl) (List.mem_append_right _ htblIn)
                  left
                  unfold FEnv.towerSlotsAllF
                  rw [List.all_eq_true]
                  intro j hj
                  have hjLt : j < tbl.numFields := by
                    have hj' : j < c0.2 := List.mem_range.mp hj
                    omega
                  simp [FEnv.findProj?, hfindTbl, hjLt]
            · obtain ⟨_, _, _, _, hceq⟩ := (mem_blockCtorInfos _ _).mp hc2
              rw [hci] at hceq; exact nomatch hceq
            · obtain ⟨_, _, _, _, hceq⟩ := mem_blockRecInfosT _ _ _ 0 out hc3
              rw [hci] at hceq; exact nomatch hceq
            · obtain ⟨_, _, _, _, hceq, _⟩ := hTblMem c hc4
              rw [hci] at hceq; exact nomatch hceq
          · -- recEtaSound: only recInfos has recInfo, stamped with recRuleBits fe₂.find?
            intro c hc cv mI rP rules hci rl hrl heta
            rw [← hfe'_all]
            simp only [L_all, List.mem_append] at hc
            rcases hc with ((hc1 | hc2) | hc3) | hc4
            · obtain ⟨_, _, hceq⟩ := mem_blockIndInfos _ _ _ 0 hc1
              rw [hci] at hceq; exact nomatch hceq
            · obtain ⟨_, _, _, _, hceq⟩ := (mem_blockCtorInfos _ _).mp hc2
              rw [hci] at hceq; exact nomatch hceq
            · obtain ⟨x, _, mI', rP', hceq⟩ := mem_blockRecInfosT _ _ _ 0 out hc3
              rw [hci] at hceq
              simp only [ConstantInfo.recInfo.injEq] at hceq
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hceq
              have h2 := (tgtStoredRules_props _ _ _ _ _ _ _ rl hrl).2 heta
              exact recRuleEtaOf_mono hExt2Fin' h2
            · obtain ⟨_, _, _, _, hceq, _⟩ := hTblMem c hc4
              rw [hci] at hceq; exact nomatch hceq
          · -- punitPair: none of L_all has name punitName
            intro c hc hnm
            simp only [L_all, List.mem_append] at hc
            rcases hc with ((hc1 | hc2) | hc3) | hc4
            · obtain ⟨k, hk, rfl⟩ := mem_blockIndInfos _ _ _ 0 hc1
              exact absurd hnm (ne_punitName_of_not_reserved (hq.cvTas_guards k hk).2.2.2)
            · obtain ⟨cs, hcs, ct, hct, rfl⟩ := (mem_blockCtorInfos _ _).mp hc2
              exact absurd hnm (ne_punitName_of_not_reserved (hq.ctors_guards cs hcs ct hct).2)
            · obtain ⟨x, hx, _, _, rfl⟩ := mem_blockRecInfosT _ _ _ 0 out hc3
              exact absurd hnm (ne_punitName_of_not_reserved (hrRec x hx).2.1)
            · obtain ⟨tbl, _, _, _, rfl, _⟩ := hTblMem c hc4
              exact nomatch hnm
        · -- notOldProjAux fe c.name = true for every c ∈ L_all
          intro c hc
          simp only [L_all, List.mem_append] at hc
          rcases hc with ((hc1 | hc2) | hc3) | hc4
          · obtain ⟨k, hk, rfl⟩ := mem_blockIndInfos _ _ _ 0 hc1
            exact notOldProjAux_of_not_isProjFnShape (hq.cvTas_guards k hk).2.2.1
          · obtain ⟨cs, hcs, ct, hct, rfl⟩ := (mem_blockCtorInfos _ _).mp hc2
            exact notOldProjAux_of_not_isProjFnShape (hq.ctors_guards cs hcs ct hct).1
          · obtain ⟨x, hx, _, _, rfl⟩ := mem_blockRecInfosT _ _ _ 0 out hc3
            exact notOldProjAux_of_not_isProjFnShape (hrRec x hx).1
          · obtain ⟨tbl, ms, cA, sorts, rfl, hmemZip, hst, _, _⟩ := hTblMem c hc4
            have hmsMem : ms ∈ q.p.members := (List.of_mem_zip hmemZip).1
            obtain ⟨i, hi, hmsEq⟩ := List.mem_iff_getElem.mp hmsMem
            have hiCv : i < q.cvTas.length := by rw [hq.cvTas_len]; exact hi
            have hmsGetD : q.p.members.getD i default = ms := by
              simp [List.getD, List.getElem?_eq_getElem hi, hmsEq]
            have hfrT : fe.find? tbl.structName = none := by
              rw [hst, ← hmsGetD, ← (hq.cvTas_guards i hiCv).1]
              exact (hq.cvTas_guards i hiCv).2.1
            show notOldProjAux fe (projTableName tbl.structName) = true
            simp [projTableName, auxKey, notOldProjAux, hfrT]

theorem checkBlockS_envClosedInv (mode : CheckMode) {fe : FEnv md}
    (hcanon : fe = mkFEnv fe.env) (hInv : EnvClosedInv fe)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md) :
    Yields (checkBlockS mode fe block p₀)
      (fun fe' => ∃ L : List (ConstantInfo md),
        fe' = FEnv.pushAll L fe ∧
        FreshNames fe.env (L.map (·.name)) ∧
        EnvClosedInv fe' ∧
        ∀ c ∈ L, notOldProjAux fe c.name = true) := by
  unfold checkBlockS
  repeat (first
    | (with_reducible refine Yields.bind' (checkBlockPassS_inv mode hcanon p₀ _) fun q hq => ?_)
    | exact checkBlockTailC_envClosedInv mode hcanon hInv block hq
    | yields_step
    | dsimp only)

/-! ## Section 8: `checkDeclC`, `annotStepC`, `annotDeclStep`, and `InstallRun` -/

private theorem checkConstantValC_guards (mode : CheckMode) (fe : FEnv md)
    (cv : ConstantVal md) :
    Yields (checkConstantValC mode fe cv)
      (fun p => p.1.name = cv.name ∧
        fe.find? cv.name = none ∧
        reservedBasisNames.contains cv.name = false ∧
        cv.name.isProjFnShape = false ∧
        constsResolveFP fe p.1.type = true) := by
  unfold checkConstantValC
  yields
  all_goals
    apply Yields.pure
    refine ⟨rfl, Option.not_isSome_iff_eq_none.mp (by assumption),
      Bool.eq_false_iff.mpr (by assumption),
      Bool.eq_false_iff.mpr (by assumption), ?_⟩
    rw [← constsResolveFC_eq_FP]
    exact by assumption

private theorem annotConstantValC_guards (mode : CheckMode) (fe : FEnv md)
    (cv : ConstantVal md) :
    Yields (annotConstantValC mode fe cv)
      (fun p => p.1.name = cv.name ∧
        fe.find? cv.name = none ∧
        reservedBasisNames.contains cv.name = false ∧
        cv.name.isProjFnShape = false ∧
        constsResolveFP fe p.1.type = true) := by
  unfold annotConstantValC
  yields
  all_goals
    apply Yields.pure
    refine ⟨rfl, Option.not_isSome_iff_eq_none.mp (by assumption),
      Bool.eq_false_iff.mpr (by assumption),
      Bool.eq_false_iff.mpr (by assumption), ?_⟩
    rw [← constsResolveFC_eq_FP]
    exact by assumption

private theorem annotValC_resolve (mode : CheckMode) (fe : FEnv md)
    (cvA : ConstantVal md) (value : Expr md) :
    Yields (annotValC mode fe cvA value)
      (fun jv => constsResolveFP fe jv = true) := by
  unfold annotValC
  yields
  all_goals
    apply Yields.pure
    rw [← constsResolveFC_eq_FP]
    exact by assumption

private theorem annotValueC_guards (mode : CheckMode) (fe : FEnv md)
    (cv : ConstantVal md) (value : Expr md) :
    Yields (annotValueC mode fe cv value)
      (fun r => r.1.name = cv.name ∧
        fe.find? cv.name = none ∧
        reservedBasisNames.contains cv.name = false ∧
        cv.name.isProjFnShape = false ∧
        constsResolveFP fe r.1.type = true ∧
        constsResolveFP fe r.2.2 = true) := by
  unfold annotValueC
  ybind
  refine Yields.bind' (annotConstantValC_guards mode fe cv) fun p hp => ?_
  obtain ⟨cvA, jty⟩ := p
  refine Yields.bind' (annotValC_resolve mode fe cvA value) fun jv hjv => ?_
  exact Yields.pure ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, hjv⟩

private theorem checkDefnValC_props (mode : CheckMode) (fe : FEnv md)
    (cvA : ConstantVal md) (jty value : Expr md) (hint : ReducibilityHint) :
    Yields (checkDefnValC mode fe cvA jty value hint)
      (fun fe2 => ∃ vE : Expr md,
        fe2 = fe.push (.defnInfo cvA vE hint) ∧
        constsResolveFP fe vE = true) := by
  unfold checkDefnValC
  yields
  all_goals
    apply Yields.pure
    refine ⟨_, rfl, ?_⟩
    rw [← constsResolveFC_eq_FP]
    exact by assumption

private theorem checkThmValC_props (mode : CheckMode) (fe : FEnv md)
    (cvA : ConstantVal md) (jty value : Expr md) :
    Yields (checkThmValC mode fe cvA jty value)
      (fun fe2 => fe2 = fe.push (.thmInfo cvA value)) := by
  unfold checkThmValC
  yields
  all_goals exact Yields.pure rfl

private theorem checkOpaqueValC_props (mode : CheckMode) (fe : FEnv md)
    (cvA : ConstantVal md) (jty value : Expr md) :
    Yields (checkOpaqueValC mode fe cvA jty value)
      (fun fe2 => fe2 = fe.push (.axiomInfo cvA)) := by
  unfold checkOpaqueValC
  yields
  all_goals exact Yields.pure rfl

private theorem checkDivModEvidenceF_guard (ops : (CheckerOps md) (CheckCM md))
    (ev : Evidences md) (fe fe2 : FEnv md) (c : Key md) :
    Yields (checkDivModEvidenceF ops ev fe fe2 c)
      (fun _ => natOpGuardF fe2 c = true) := by
  unfold checkDivModEvidenceF
  split
  case isFalse => exact Yields.ofThrow
  case isTrue hg =>
    unfold divModEnvGuardF at hg
    simp only [Bool.and_eq_true] at hg
    exact fun _ _ _ _ => hg.1.1.1.1

/-- Pushing a `.defnInfo` onto a canonical `EnvClosedInv` environment preserves
`EnvClosedInv`, given either that its name is not a `NatBinOp` or that
`natOpGuardF` holds on the pushed environment. -/
theorem EnvClosedInv.push_defn {fe : FEnv md} (hcanon : fe = mkFEnv fe.env)
    (hInv : EnvClosedInv fe) {cvA : ConstantVal md} {vE : Expr md} {hint : ReducibilityHint}
    (hfr : fe.find? cvA.name = none)
    (hnotRes : reservedBasisNames.contains cvA.name = false)
    (hty : constsResolveFP fe cvA.type = true)
    (hval : constsResolveFP fe vE = true)
    (hNatGuard :
      (natOpNames.contains cvA.name = false ∧ natDivModNames.contains cvA.name = false) ∨
      natOpGuardF (fe.push (.defnInfo cvA vE hint)) cvA.name = true) :
    EnvClosedInv (fe.push (.defnInfo cvA vE hint)) := by
  have hExt := find?_push_ext hcanon (ci := .defnInfo cvA vE hint) hfr
  refine hInv.push hcanon hfr ?_ ?_ ?_ ?_ ?_
  · exact ⟨constsResolveFP_mono hExt hty, constsResolveFP_mono hExt hval⟩
  · intro op hnm _
    simp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hnm
    rcases hNatGuard with ⟨h1, h2⟩ | hg
    · have hmem := natBinOp_mem_natOpNames_or_divMod (md := md) op
      rw [← hnm] at hmem
      rcases hmem with hm | hm
      · rw [hm] at h1; exact nomatch h1
      · rw [hm] at h2; exact nomatch h2
    · exact natOpGuardF_implies_natOps (hnm ▸ hg)
  · intro _ _ hci; exact nomatch hci
  · intro _ _ _ _ hci; exact nomatch hci
  · intro hnm; exact absurd hnm (ne_punitName_of_not_reserved hnotRes)

/-- Pushing a `.thmInfo` onto a canonical `EnvClosedInv` environment preserves
`EnvClosedInv`. -/
theorem EnvClosedInv.push_thm {fe : FEnv md} (hcanon : fe = mkFEnv fe.env)
    (hInv : EnvClosedInv fe) {cvA : ConstantVal md} {value : Expr md}
    (hfr : fe.find? cvA.name = none)
    (hnotRes : reservedBasisNames.contains cvA.name = false)
    (hty : constsResolveFP fe cvA.type = true) :
    EnvClosedInv (fe.push (.thmInfo cvA value)) := by
  have hExt := find?_push_ext hcanon (ci := .thmInfo cvA value) hfr
  refine hInv.push hcanon hfr ?_ ?_ ?_ ?_ ?_
  · exact constsResolveFP_mono hExt hty
  · intro op hnm hst
    unfold natOpStoredF at hst
    rw [find?_push_of_canon hcanon (.thmInfo cvA value) op.key, if_pos hnm] at hst
    exact nomatch hst
  · intro _ _ hci; exact nomatch hci
  · intro _ _ _ _ hci; exact nomatch hci
  · intro hnm; exact absurd hnm (ne_punitName_of_not_reserved hnotRes)

/-- Pushing an `.axiomInfo` onto a canonical `EnvClosedInv` environment preserves
`EnvClosedInv`. -/
theorem EnvClosedInv.push_axiom {fe : FEnv md} (hcanon : fe = mkFEnv fe.env)
    (hInv : EnvClosedInv fe) {cvA : ConstantVal md}
    (hfr : fe.find? cvA.name = none)
    (hnotRes : reservedBasisNames.contains cvA.name = false)
    (hty : constsResolveFP fe cvA.type = true) :
    EnvClosedInv (fe.push (.axiomInfo cvA)) := by
  have hExt := find?_push_ext hcanon (ci := .axiomInfo cvA) hfr
  refine hInv.push hcanon hfr ?_ ?_ ?_ ?_ ?_
  · exact constsResolveFP_mono hExt hty
  · intro op hnm hst
    unfold natOpStoredF at hst
    rw [find?_push_of_canon hcanon (.axiomInfo cvA) op.key, if_pos hnm] at hst
    exact nomatch hst
  · intro _ _ hci; exact nomatch hci
  · intro _ _ _ _ hci; exact nomatch hci
  · intro hnm; exact absurd hnm (ne_punitName_of_not_reserved hnotRes)

private theorem envClosedStep_nil {fe : FEnv md} (hInv : EnvClosedInv fe) :
    ∃ L : List (ConstantInfo md),
      fe = FEnv.pushAll L fe ∧
      FreshNames fe.env (L.map (·.name)) ∧
      EnvClosedInv fe ∧
      ∀ c ∈ L, notOldProjAux fe c.name = true :=
  ⟨[], rfl, FreshNames.nil _, hInv, fun _ hm => nomatch hm⟩

private theorem envClosedStep_singleton {fe : FEnv md} (hcanon : fe = mkFEnv fe.env)
    {ci : ConstantInfo md} (hfr : fe.find? ci.name = none)
    (hInv' : EnvClosedInv (fe.push ci)) (hnotProj : ci.name.isProjFnShape = false) :
    ∃ L : List (ConstantInfo md),
      fe.push ci = FEnv.pushAll L fe ∧
      FreshNames fe.env (L.map (·.name)) ∧
      EnvClosedInv (fe.push ci) ∧
      ∀ c ∈ L, notOldProjAux fe c.name = true := by
  refine ⟨[ci], rfl, ?_, hInv', ?_⟩
  · refine ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun n hn => ?_⟩
    simp only [List.map_singleton, List.mem_singleton] at hn
    subst hn
    rw [← mkFEnv_find? fe.env ci.name, ← hcanon]
    exact hfr
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact notOldProjAux_of_not_isProjFnShape hnotProj

private theorem checkBasisDeclC_step {fe : FEnv md} (hcanon : fe = mkFEnv fe.env)
    (hInv : EnvClosedInv fe) (kind : BasisKind) :
    Yields (checkBasisDeclC fe kind)
      (fun fe' => ∃ L : List (ConstantInfo md),
        fe' = FEnv.pushAll L fe ∧
        FreshNames fe.env (L.map (·.name)) ∧
        EnvClosedInv fe' ∧
        ∀ c ∈ L, notOldProjAux fe c.name = true) :=
  fun s fe' s' h =>
    let ⟨heq, hfr, hInv', hnotProj⟩ := checkBasisDeclC_envClosedInv hcanon hInv kind s fe' s' h
    ⟨kind.declsA, heq, hfr, hInv', fun c hc => notOldProjAux_of_not_isProjFnShape (hnotProj c hc)⟩

/-- Every accepted `checkDeclC` step pushes a fresh list `L` preserving
`EnvClosedInv` and introducing no projection aux for pre-existing inductives. -/
theorem checkDeclC_envClosedInv (mode : CheckMode) (ev : Evidences md) {fe : FEnv md}
    (hcanon : fe = mkFEnv fe.env) (hInv : EnvClosedInv fe) (pd : Declaration md) :
    Yields (checkDeclC mode ev fe pd)
      (fun fe' => ∃ L : List (ConstantInfo md),
        fe' = FEnv.pushAll L fe ∧
        FreshNames fe.env (L.map (·.name)) ∧
        EnvClosedInv fe' ∧
        ∀ c ∈ L, notOldProjAux fe c.name = true) := by
  unfold checkDeclC
  cases pd with
  | defnDecl cv value hint =>
    simp only []
    by_cases hct : cv.name.isCompilerTrust = true
    · simp only [hct, ↓reduceIte]; exact Yields.ofThrowBind
    simp only [hct, Bool.false_eq_true, ↓reduceIte]
    refine Yields.bind' (checkConstantValC_guards mode fe cv) fun p hp => ?_
    obtain ⟨cvA, jty⟩ := p
    obtain ⟨hnm, hfr, hnotRes, hnotProj, hty⟩ := hp
    have hfrA : fe.find? cvA.name = none := by rw [hnm]; exact hfr
    have hnotResA : reservedBasisNames.contains cvA.name = false := by rw [hnm]; exact hnotRes
    have hnotProjA : cvA.name.isProjFnShape = false := by rw [hnm]; exact hnotProj
    simp only []
    by_cases hNatOrDiv : (natOpNames.contains cvA.name || natDivModNames.contains cvA.name) = true
    · rw [if_pos hNatOrDiv]
      refine Yields.bind' (checkDefnValC_props mode fe cvA jty value hint) fun fe2 hfe2 => ?_
      obtain ⟨vE, rfl, hval⟩ := hfe2
      by_cases hNatOp : natOpNames.contains cvA.name = true
      · rw [if_pos hNatOp]
        repeat (first
          | yields_step
          | (apply Yields.pure
             have hg : natOpGuardF (fe.push (.defnInfo cvA vE hint)) cvA.name = true := by
               have hAnd : (natOpGuardF (fe.push (.defnInfo cvA vE hint)) cvA.name &&
                   (natOpDeps cvA.name).all (natOpStoredOkF (fe.push (.defnInfo cvA vE hint)))) = true := by
                 assumption
               exact (Bool.and_eq_true _ _ |>.mp hAnd).1
             exact envClosedStep_singleton hcanon hfrA
               (hInv.push_defn hcanon hfrA hnotResA hty hval (Or.inr hg)) hnotProjA)
          | dsimp only)
      · have hDiv : natDivModNames.contains cvA.name = true := by
          simp only [Bool.or_eq_true] at hNatOrDiv
          exact hNatOrDiv.resolve_left hNatOp
        rw [if_neg hNatOp]
        simp only [if_pos hDiv]
        refine Yields.bind' (checkDivModEvidenceF_guard (sharedOpsC mode fe) ev fe
            (fe.push (.defnInfo cvA vE hint)) cvA.name) fun _ hg => ?_
        exact Yields.pure (envClosedStep_singleton hcanon hfrA
          (hInv.push_defn hcanon hfrA hnotResA hty hval (Or.inr hg)) hnotProjA)
    · rw [if_neg hNatOrDiv]
      have hBothFalse : natOpNames.contains cvA.name = false ∧
          natDivModNames.contains cvA.name = false := by
        have hf := Bool.eq_false_iff.mpr hNatOrDiv
        exact Bool.or_eq_false_iff.mp hf
      intro s fe2 s' hok
      obtain ⟨vE, rfl, hval⟩ := checkDefnValC_props mode fe cvA jty value hint s fe2 s' hok
      exact envClosedStep_singleton hcanon hfrA
        (hInv.push_defn hcanon hfrA hnotResA hty hval (Or.inl hBothFalse)) hnotProjA
  | thmDecl cv value =>
    simp only []
    by_cases hct : cv.name.isCompilerTrust = true
    · simp only [hct, ↓reduceIte]; exact Yields.ofThrowBind
    simp only [hct, Bool.false_eq_true, ↓reduceIte]
    refine Yields.bind' (checkConstantValC_guards mode fe cv) fun p hp => ?_
    obtain ⟨cvA, jty⟩ := p
    obtain ⟨hnm, hfr, hnotRes, hnotProj, hty⟩ := hp
    have hfrA : fe.find? cvA.name = none := by rw [hnm]; exact hfr
    have hnotResA : reservedBasisNames.contains cvA.name = false := by rw [hnm]; exact hnotRes
    have hnotProjA : cvA.name.isProjFnShape = false := by rw [hnm]; exact hnotProj
    intro s fe2 s' hok
    have hfe2 := checkThmValC_props mode fe cvA jty value s fe2 s' hok
    subst hfe2
    exact envClosedStep_singleton hcanon hfrA
      (hInv.push_thm hcanon hfrA hnotResA hty) hnotProjA
  | opaqueDecl cv value =>
    simp only []
    split
    · split
      · split
        · exact Yields.ofThrow
        · split
          · exact Yields.ofThrow
          · split
            · exact Yields.ofThrow
            · split
              · exact Yields.ofThrow
              · exact Yields.bind' (checkConstantValC_guards mode fe cv) fun _ _ =>
                  Yields.pure (envClosedStep_nil hInv)
      · exact Yields.ofThrow
    split
    · exact Yields.ofThrow
    refine Yields.bind' (checkConstantValC_guards mode fe cv) fun p hp => ?_
    obtain ⟨cvA, jty⟩ := p
    obtain ⟨hnm, hfr, hnotRes, hnotProj, hty⟩ := hp
    have hfrA : fe.find? cvA.name = none := by rw [hnm]; exact hfr
    have hnotResA : reservedBasisNames.contains cvA.name = false := by rw [hnm]; exact hnotRes
    have hnotProjA : cvA.name.isProjFnShape = false := by rw [hnm]; exact hnotProj
    intro s fe2 s' hok
    have hfe2 := checkOpaqueValC_props mode fe cvA jty value s fe2 s' hok
    subst hfe2
    exact envClosedStep_singleton hcanon hfrA
      (hInv.push_axiom hcanon hfrA hnotResA hty) hnotProjA
  | axiomDecl cv =>
    simp only []
    split
    · split
      · exact Yields.pure (envClosedStep_nil hInv)
      · exact Yields.ofThrow
    split
    · split
      · split
        · exact Yields.ofThrow
        · split
          · exact Yields.bind' (checkConstantValC_guards mode fe cv) fun _ _ =>
              Yields.pure (envClosedStep_nil hInv)
          · split
            · exact Yields.ofThrow
            · split
              · exact Yields.ofThrow
              · split
                · exact Yields.ofThrow
                · split
                  · exact Yields.ofThrow
                  · exact Yields.pure (envClosedStep_nil hInv)
      · exact Yields.ofThrow
    split
    · exact Yields.ofThrow
    refine Yields.bind' (checkConstantValC_guards mode fe cv) fun p hp => ?_
    obtain ⟨cvA, jty⟩ := p
    obtain ⟨hnm, hfr, hnotRes, hnotProj, hty⟩ := hp
    have hfrA : fe.find? cvA.name = none := by rw [hnm]; exact hfr
    have hnotResA : reservedBasisNames.contains cvA.name = false := by rw [hnm]; exact hnotRes
    have hnotProjA : cvA.name.isProjFnShape = false := by rw [hnm]; exact hnotProj
    simp only []
    split
    · exact Yields.pure (envClosedStep_singleton hcanon hfrA
        (hInv.push_axiom hcanon hfrA hnotResA hty) hnotProjA)
    · split
      · exact Yields.ofThrow
      · split
        · exact Yields.pure (envClosedStep_nil hInv)
        · exact Yields.ofThrow
  | basisDecl kind => exact checkBasisDeclC_step hcanon hInv kind
  | quotDecl k cv =>
    simp only []
    cases k <;>
      (split
       · first
         | exact checkBasisDeclC_step hcanon hInv .quotK
         | exact Yields.pure (envClosedStep_nil hInv)
       · exact Yields.ofThrow)
  | indDecl block nP =>
    simp only []
    refine Yields.bind' (checkIndShape_yields _ block) fun _ _ => ?_
    split
    · exact checkBasisDeclC_step hcanon hInv _
    · split
      · cases blockParts? nP block with
        | none => exact checkShapelessS_yields mode fe block _
        | some p => exact checkBlockS_envClosedInv mode hcanon hInv block p
      · exact Yields.ofThrow

theorem checkDeclStepC_envClosedInv (mode : CheckMode) (ev : Evidences md) {fe : FEnv md}
    (hcanon : fe = mkFEnv fe.env) (hInv : EnvClosedInv fe) (pd : Declaration md) :
    Yields (checkDeclStepC mode ev fe pd)
      (fun fe' => ∃ L : List (ConstantInfo md),
        fe' = FEnv.pushAll L fe ∧
        FreshNames fe.env (L.map (·.name)) ∧
        EnvClosedInv fe' ∧
        ∀ c ∈ L, notOldProjAux fe c.name = true) := by
  unfold checkDeclStepC
  ybind
  exact checkDeclC_envClosedInv mode ev hcanon hInv pd

/-- Every accepted `annotStepC` step preserves `EnvClosedInv` and only pushes fresh
constants satisfying `notOldProjAux fe`. -/
theorem annotStepC_envClosedInv (mode : CheckMode) (ev : Evidences md) (i : Nat)
    {fe : FEnv md} (hcanon : fe = mkFEnv fe.env) (hInv : EnvClosedInv fe)
    (pend : Array (PendingCheck md)) (pd : Declaration md) :
    Yields (annotStepC mode ev i fe pend pd)
      (fun r => ∃ L : List (ConstantInfo md),
        r.1 = FEnv.pushAll L fe ∧
        FreshNames fe.env (L.map (·.name)) ∧
        EnvClosedInv r.1 ∧
        ∀ c ∈ L, notOldProjAux fe c.name = true) := by
  have hord : ∀ pd', Yields (do pure (← checkDeclStepC mode ev fe pd', pend) :
      (CheckCM md) (FEnv md × Array (PendingCheck md)))
      (fun r => ∃ L : List (ConstantInfo md),
        r.1 = FEnv.pushAll L fe ∧
        FreshNames fe.env (L.map (·.name)) ∧
        EnvClosedInv r.1 ∧
        ∀ c ∈ L, notOldProjAux fe c.name = true) :=
    fun pd' => Yields.bind' (checkDeclStepC_envClosedInv mode ev hcanon hInv pd') fun fe' h' =>
      Yields.pure h'
  unfold annotStepC
  cases pd with
  | defnDecl cv value hint =>
    simp only []
    by_cases hNatOrDiv : (natOpNames.contains cv.name || natDivModNames.contains cv.name) = true
    · rw [if_pos hNatOrDiv]
      exact hord _
    · rw [if_neg hNatOrDiv]
      have hBothFalse : natOpNames.contains cv.name = false ∧
          natDivModNames.contains cv.name = false :=
        Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hNatOrDiv)
      refine Yields.bind' (annotValueC_guards mode fe cv value) fun r hr => ?_
      obtain ⟨cvA, jty, jv⟩ := r
      obtain ⟨hnm, hfr, hnotRes, hnotProj, hty, hval⟩ := hr
      have hfrA : fe.find? cvA.name = none := by rw [hnm]; exact hfr
      have hnotResA : reservedBasisNames.contains cvA.name = false := by rw [hnm]; exact hnotRes
      have hnotProjA : cvA.name.isProjFnShape = false := by rw [hnm]; exact hnotProj
      have hBothA : natOpNames.contains cvA.name = false ∧
          natDivModNames.contains cvA.name = false := by rw [hnm]; exact hBothFalse
      exact Yields.pure (envClosedStep_singleton hcanon hfrA
        (hInv.push_defn hcanon hfrA hnotResA hty hval (Or.inl hBothA)) hnotProjA)
  | thmDecl cv value =>
    simp only []
    ybind
    refine Yields.bind' (annotConstantValC_guards mode fe cv) fun r hr => ?_
    obtain ⟨cvA, jty⟩ := r
    obtain ⟨hnm, hfr, hnotRes, hnotProj, hty⟩ := hr
    have hfrA : fe.find? cvA.name = none := by rw [hnm]; exact hfr
    have hnotResA : reservedBasisNames.contains cvA.name = false := by rw [hnm]; exact hnotRes
    have hnotProjA : cvA.name.isProjFnShape = false := by rw [hnm]; exact hnotProj
    exact Yields.pure (envClosedStep_singleton hcanon hfrA
      (hInv.push_thm hcanon hfrA hnotResA hty) hnotProjA)
  | opaqueDecl cv value =>
    simp only []
    split
    · exact hord _
    · refine Yields.bind' (annotValueC_guards mode fe cv value) fun r hr => ?_
      obtain ⟨cvA, jty, jv⟩ := r
      obtain ⟨hnm, hfr, hnotRes, hnotProj, hty, _⟩ := hr
      have hfrA : fe.find? cvA.name = none := by rw [hnm]; exact hfr
      have hnotResA : reservedBasisNames.contains cvA.name = false := by rw [hnm]; exact hnotRes
      have hnotProjA : cvA.name.isProjFnShape = false := by rw [hnm]; exact hnotProj
      exact Yields.pure (envClosedStep_singleton hcanon hfrA
        (hInv.push_axiom hcanon hfrA hnotResA hty) hnotProjA)
  | axiomDecl _ => exact hord _
  | basisDecl _ => exact hord _
  | quotDecl _ _ => exact hord _
  | indDecl _ _ => exact hord _

theorem annotStepC_envClosed {mode : CheckMode} {ev : Evidences md} {i : Nat}
    {fe fe' : FEnv md} {pend pend' : Array (PendingCheck md)} {pd : Declaration md}
    {s s' : CState md}
    (hcanon : fe = mkFEnv fe.env) (hInv : EnvClosedInv fe)
    (hstep : annotStepC mode ev i fe pend pd s = .ok ((fe', pend'), s')) :
    EnvClosed fe' := by
  obtain ⟨_, _, _, hInv', _⟩ :=
    annotStepC_envClosedInv mode ev i hcanon hInv pend pd s (fe', pend') s' hstep
  exact hInv'.toEnvClosed

private theorem pushAll_env_consts :
    ∀ (L : List (ConstantInfo md)) (fe : FEnv md),
      (FEnv.pushAll L fe).env.consts = L.reverse ++ fe.env.consts
  | [], _ => rfl
  | c :: cs, fe => by
    show (FEnv.pushAll cs (fe.push c)).env.consts = (c :: cs).reverse ++ fe.env.consts
    rw [pushAll_env_consts cs (fe.push c), List.reverse_cons, List.append_assoc]
    rfl

private theorem pushChain_of_pushAll {fe : FEnv md} (hcanon : fe = mkFEnv fe.env) :
    ∀ (L : List (ConstantInfo md)), FreshNames fe.env (L.map (·.name)) →
      PushChain fe.env (FEnv.pushAll L fe)
  | [], _ => PushChain.self hcanon
  | c :: cs, hfr => by
    have hfrC : fe.find? c.name = none := by
      rw [hcanon, mkFEnv_find?]
      exact hfr.2 _ List.mem_cons_self
    have h1 : PushChain fe.env (fe.push c) := (PushChain.self hcanon).push hfrC
    have h2 : PushChain (fe.push c).env (FEnv.pushAll cs (fe.push c)) :=
      pushChain_of_pushAll h1.canon cs (FreshNames.step (c := c) hfr)
    exact h1.trans h2

/-- Every accepted `annotStepC` step preserves `NoOldAuxPushed feSnap (newConstsC feSnap fe)`
automatically with zero runtime checks. -/
theorem annotStepC_noOldAuxPushed {mode : CheckMode} {ev : Evidences md} {i : Nat}
    {feSnap fe fe' : FEnv md} {pend pend' : Array (PendingCheck md)} {pd : Declaration md}
    {s s' : CState md}
    (hSnap : PushChain Env.empty feSnap) (hStep : PushChain feSnap.env fe)
    (hInv : EnvClosedInv fe)
    (hPrev : NoOldAuxPushed feSnap (newConstsC feSnap fe))
    (hstep : annotStepC mode ev i fe pend pd s = .ok ((fe', pend'), s')) :
    NoOldAuxPushed feSnap (newConstsC feSnap fe') := by
  obtain ⟨L, hfe', hfr, _, hAux⟩ :=
    annotStepC_envClosedInv mode ev i hStep.canon hInv pend pd s (fe', pend') s' hstep
  dsimp only at hfe'
  have hNext : PushChain fe.env fe' := hfe' ▸ pushChain_of_pushAll hStep.canon L hfr
  rw [newConstsC_trans_of_pushChain hSnap hStep hNext]
  refine NoOldAuxPushed.append ?_ hPrev
  have hnc : newConstsC fe fe' = L.reverse := by
    have h1 := newConstsC_of_pushChain (hSnap.trans hStep) hNext
    have h2 : fe'.env.consts = L.reverse ++ fe.env.consts := hfe' ▸ pushAll_env_consts L fe
    exact List.append_cancel_right (h1.symm.trans h2)
  rw [hnc]
  intro c hc
  exact notOldProjAux_anti (PushChain.find?_ext hSnap hStep)
    (hAux c (List.mem_reverse.mp hc))

theorem annotDeclStep_envClosedInv {mode : CheckMode} {ev : Evidences md}
    {p q : Nat × FEnv md × Array (PendingCheck md)} {pd : Declaration md}
    {s s' : CState md}
    (hcanon : p.2.1 = mkFEnv p.2.1.env) (hInv : EnvClosedInv p.2.1)
    (hstep : annotDeclStep mode ev p pd s = .ok (q, s')) :
    EnvClosedInv q.2.1 := by
  obtain ⟨fe', pend', rfl, hstepC⟩ := annotDeclStep_ok hstep
  obtain ⟨_, _, _, hInv', _⟩ :=
    annotStepC_envClosedInv mode ev p.1 hcanon hInv p.2.2 pd s (fe', pend') s' hstepC
  exact hInv'

theorem annotDeclStep_envClosed {mode : CheckMode} {ev : Evidences md}
    {p q : Nat × FEnv md × Array (PendingCheck md)} {pd : Declaration md}
    {s s' : CState md}
    (hcanon : p.2.1 = mkFEnv p.2.1.env) (hInv : EnvClosedInv p.2.1)
    (hstep : annotDeclStep mode ev p pd s = .ok (q, s')) :
    EnvClosed q.2.1 :=
  (annotDeclStep_envClosedInv hcanon hInv hstep).toEnvClosed

theorem annotDeclStep_noOldAuxPushed {mode : CheckMode} {ev : Evidences md}
    {feSnap : FEnv md} {p q : Nat × FEnv md × Array (PendingCheck md)} {pd : Declaration md}
    {s s' : CState md}
    (hSnap : PushChain Env.empty feSnap) (hStep : PushChain feSnap.env p.2.1)
    (hInv : EnvClosedInv p.2.1)
    (hPrev : NoOldAuxPushed feSnap (newConstsC feSnap p.2.1))
    (hstep : annotDeclStep mode ev p pd s = .ok (q, s')) :
    NoOldAuxPushed feSnap (newConstsC feSnap q.2.1) := by
  obtain ⟨fe', pend', rfl, hstepC⟩ := annotDeclStep_ok hstep
  exact annotStepC_noOldAuxPushed hSnap hStep hInv hPrev hstepC

private theorem installRun_inv_aux {mode : CheckMode} {ev : Evidences md}
    {feSnap : FEnv md} (hSnap : PushChain Env.empty feSnap)
    {ds : List (Declaration md)}
    {p q : Nat × FEnv md × Array (PendingCheck md)} {s s' : CState md}
    (hRun : InstallRun mode ev ds p s q s')
    (hStep : PushChain feSnap.env p.2.1)
    (hInv : EnvClosedInv p.2.1)
    (hNoAux : NoOldAuxPushed feSnap (newConstsC feSnap p.2.1)) :
    EnvClosedInv q.2.1 ∧
    PushChain feSnap.env q.2.1 ∧
    NoOldAuxPushed feSnap (newConstsC feSnap q.2.1) := by
  induction hRun with
  | nil p s => exact ⟨hInv, hStep, hNoAux⟩
  | @cons pd ds p p₁ q s s₁ s' hstep rest ih =>
    obtain ⟨fe₁, pend₁, rfl, hstepC⟩ := annotDeclStep_ok hstep
    have hInv₁ : EnvClosedInv fe₁ :=
      annotDeclStep_envClosedInv hStep.canon hInv hstep
    have hStep₁ : PushChain feSnap.env fe₁ :=
      (annotStepC_push mode p.1 hStep p.2.2 pd s (fe₁, pend₁) s₁ hstepC).1
    have hNoAux₁ : NoOldAuxPushed feSnap (newConstsC feSnap fe₁) :=
      annotStepC_noOldAuxPushed hSnap hStep hInv hNoAux hstepC
    exact ih hStep₁ hInv₁ hNoAux₁

/-- Along any accepting `InstallRun` from a canonical `EnvClosedInv` environment `p.2.1`,
the final environment `q.2.1` satisfies `EnvClosedInv`, extends `p.2.1` by a `PushChain`,
and pushes no projection table or projection function for any type already in `p.2.1`. -/
theorem installRun_envClosedInv {mode : CheckMode} {ev : Evidences md}
    {ds : List (Declaration md)}
    {p q : Nat × FEnv md × Array (PendingCheck md)} {s s' : CState md}
    (hSnap : PushChain Env.empty p.2.1)
    (hInv : EnvClosedInv p.2.1)
    (hRun : InstallRun mode ev ds p s q s') :
    EnvClosedInv q.2.1 ∧
    PushChain p.2.1.env q.2.1 ∧
    NoOldAuxPushed p.2.1 (newConstsC p.2.1 q.2.1) := by
  have hnc0 : newConstsC p.2.1 p.2.1 = [] := by
    unfold newConstsC; simp
  exact installRun_inv_aux hSnap hRun (PushChain.self hSnap.canon) hInv
    (by rw [hnc0]; exact NoOldAuxPushed.nil _)

theorem installRun_envClosed {mode : CheckMode} {ev : Evidences md}
    {ds : List (Declaration md)}
    {p q : Nat × FEnv md × Array (PendingCheck md)} {s s' : CState md}
    (hSnap : PushChain Env.empty p.2.1)
    (hInv : EnvClosedInv p.2.1)
    (hRun : InstallRun mode ev ds p s q s') :
    EnvClosed q.2.1 :=
  (installRun_envClosedInv hSnap hInv hRun).1.toEnvClosed

/-- Any environment produced by an accepting `InstallRun` from `mkFEnv Env.empty`
automatically satisfies `EnvClosedInv`. -/
theorem installRun_empty_envClosedInv {mode : CheckMode} {ev : Evidences md}
    {ds : List (Declaration md)} {pos₀ : Nat} {pend₀ : Array (PendingCheck md)}
    {q : Nat × FEnv md × Array (PendingCheck md)} {s s' : CState md}
    (hRun : InstallRun mode ev ds (pos₀, mkFEnv Env.empty, pend₀) s q s') :
    EnvClosedInv q.2.1 :=
  (installRun_envClosedInv (PushChain.refl Env.empty) EnvClosedInv.empty hRun).1

/-- Any environment produced by an accepting `InstallRun` from `mkFEnv Env.empty`
automatically satisfies `EnvClosed`. -/
theorem installRun_empty_envClosed {mode : CheckMode} {ev : Evidences md}
    {ds : List (Declaration md)} {pos₀ : Nat} {pend₀ : Array (PendingCheck md)}
    {q : Nat × FEnv md × Array (PendingCheck md)} {s s' : CState md}
    (hRun : InstallRun mode ev ds (pos₀, mkFEnv Env.empty, pend₀) s q s') :
    EnvClosed q.2.1 :=
  (installRun_empty_envClosedInv hRun).toEnvClosed

/-- **O(1) `ClosedExt` across any accepting `InstallRun` segment**: only the two
literal-support equality guards (`natLitSupportedF` and `strLitSupportedF`) are
needed — `punitRec` and `NoOldAuxPushed` are both discharged automatically. -/
theorem ClosedExt.of_installRun_litGuards {mode : CheckMode} {ev : Evidences md}
    {ds : List (Declaration md)} {pos₀ pos₁ : Nat}
    {feSnap fe : FEnv md} {pend₀ pend₁ : Array (PendingCheck md)} {s s' : CState md}
    (hSnap : PushChain Env.empty feSnap)
    (hInv : EnvClosedInv feSnap)
    (hRun : InstallRun mode ev ds (pos₀, feSnap, pend₀) s (pos₁, fe, pend₁) s')
    (hNat : natLitSupportedF fe = natLitSupportedF feSnap)
    (hStr : strLitSupportedF fe = strLitSupportedF feSnap) :
    ClosedExt feSnap fe := by
  obtain ⟨_, hStep, hNoAux⟩ := installRun_envClosedInv hSnap hInv hRun
  exact ClosedExt.of_pushChain_guards_inv hSnap hStep hInv hNat hStr hNoAux

/-- Once `natLitSupportedF fe₁ = true`, equality `natLitSupportedF fe₂ = natLitSupportedF fe₁`
holds automatically for any monotone extension `fe₂` (zero runtime check needed). -/
theorem natLitSupportedF_eq_of_true {fe₁ fe₂ : FEnv md}
    (hExt : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    (h : natLitSupportedF fe₁ = true) :
    natLitSupportedF fe₂ = natLitSupportedF fe₁ := by
  rw [h, natLitSupportedF_mono hExt h]

/-- Once `strLitSupportedF fe₁ = true`, equality `strLitSupportedF fe₂ = strLitSupportedF fe₁`
holds automatically for any monotone extension `fe₂` (zero runtime check needed). -/
theorem strLitSupportedF_eq_of_true {fe₁ fe₂ : FEnv md}
    (hExt : ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci)
    (h : strLitSupportedF fe₁ = true) :
    strLitSupportedF fe₂ = strLitSupportedF fe₁ := by
  rw [h, strLitSupportedF_mono hExt h]

end Ix.Kernel.Cached
